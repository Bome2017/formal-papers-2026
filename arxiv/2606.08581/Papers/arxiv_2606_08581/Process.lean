module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# The Pile Process on Finite Graphs and Cycles

Defines the pile process Markov chain on a finite simple graph `G = (V, E)`: free vertices
`freeVertices G η`, minimum-height neighbors `minNeighbors G η x`, total free particle mass
`freeMass G η`, one-step transition kernel `pileKernel G`, mass conservation, closedness of
balanced configurations (`⌊m / |V|⌋` or `⌈m / |V|⌉`), and specialization to
`SimpleGraph.cycleGraph n` started from `n δ_o` with stabilization hitting time
`stabilizationTime n` and level sets `L_H`, `M_H`, and `M_0`.

## Main declarations

* `Papers.arxiv_2606_08581.totalParticles`: total number of particles `∑ v, η v`.
* `Papers.arxiv_2606_08581.freeVertices`, `Papers.arxiv_2606_08581.minNeighbors`,
  `Papers.arxiv_2606_08581.freeMass`: active vertices, minimum-height neighbors, and total free
  weight `S(η)`.
* `Papers.arxiv_2606_08581.stepConfig`: deterministic configuration update `η - δ_x + δ_y`.
* `Papers.arxiv_2606_08581.pilePMF`, `Papers.arxiv_2606_08581.pileKernel`: one-step transition
  PMF and Markov kernel.
* `Papers.arxiv_2606_08581.IsBalancedConfig`, `Papers.arxiv_2606_08581.isBalancedConfig_step`,
  `Papers.arxiv_2606_08581.isBalancedConfig_reachable`,
  `Papers.arxiv_2606_08581.isBalancedConfig_eq_const_of_dvd`: closed communicating class of
  balanced configurations on connected graphs and unique constant state when `|V| ∣ m`.
* `Papers.arxiv_2606_08581.cyclePileKernel`, `Papers.arxiv_2606_08581.initialPile`,
  `Papers.arxiv_2606_08581.uniformOne`, `Papers.arxiv_2606_08581.stabilizationTime`: cycle
  process, initial pile `n δ_o`, absorbing all-ones state, and stabilization hitting time `τ_n`.
* `Papers.arxiv_2606_08581.levelSet`, `Papers.arxiv_2606_08581.levelCount`,
  `Papers.arxiv_2606_08581.holeCount`: level sets `L_H`, counts `M_H`, and hole count `M_0`.

## Source correspondence

* `\label{sec:process}` in `Pile2.tex` (`arXiv:2606.08581`):
  definitions of `F(η)`, `M_x(η)`, `S(η)`, `P(η, η - δ_x + δ_y)`, closed balanced class,
  cycle specialization `C_n`, `η_0 = n δ_o`, `τ_n`, `L_H(t)`, `M_H(t)`, and `M_0(t)`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_08581

section StepUpdate

variable {V : Type*}

/-- Deterministic configuration update `η - δ_x + δ_y` moving one particle from `x` to `y`. -/
noncomputable def stepConfig (η : V → ℕ) (x y : V) : V → ℕ :=
  let _ := Classical.decEq V
  Function.update (Function.update η x (η x - 1)) y (Function.update η x (η x - 1) y + 1)

/-- Evaluation of `stepConfig η x y` at `x` when `x ≠ y`. -/
@[simp]
theorem stepConfig_apply_left {η : V → ℕ} {x y : V} (hxy : x ≠ y) :
    stepConfig η x y x = η x - 1 := by
  classical
  simp [stepConfig, Function.update_of_ne hxy]

/-- Evaluation of `stepConfig η x y` at `y`. -/
theorem stepConfig_apply_right (η : V → ℕ) (x y : V) :
    stepConfig η x y y =
      let _ := Classical.decEq V
      Function.update η x (η x - 1) y + 1 := by
  classical
  simp [stepConfig]

/-- Evaluation of `stepConfig η x y` at `y` when `x ≠ y`. -/
@[simp]
theorem stepConfig_apply_right_of_ne {η : V → ℕ} {x y : V} (hxy : x ≠ y) :
    stepConfig η x y y = η y + 1 := by
  classical
  simp [stepConfig, Function.update_of_ne hxy.symm]

/-- Evaluation of `stepConfig η x y` at `z ∉ {x, y}`. -/
theorem stepConfig_apply_of_ne {η : V → ℕ} {x y z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    stepConfig η x y z = η z := by
  classical
  simp [stepConfig, Function.update_of_ne hzy, Function.update_of_ne hzx]

end StepUpdate

section TotalParticles

variable {V : Type*} [Fintype V]

/-- Total number of particles `∑ v, η v` in a configuration `η : V → ℕ`. -/
def totalParticles (η : V → ℕ) : ℕ :=
  ∑ v : V, η v

/-- Definitional unfolding of `totalParticles`. -/
theorem totalParticles_def (η : V → ℕ) : totalParticles η = ∑ v : V, η v :=
  rfl

/-- Moving one particle from `x` to `y` (`0 < η x`) preserves `totalParticles`. -/
theorem totalParticles_stepConfig {η : V → ℕ} {x y : V}
    (hx : 0 < η x) :
    totalParticles (stepConfig η x y) = totalParticles η := by
  classical
  have h1 : ∑ v : V, Function.update η x (η x - 1) v = (∑ v : V, η v) - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ η (Finset.mem_univ x)]
    simp only [Function.update_self]
    have hrest : ∑ v ∈ Finset.univ.erase x, Function.update η x (η x - 1) v =
        ∑ v ∈ Finset.univ.erase x, η v :=
      Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _
    rw [hrest]
    omega
  have h2 : ∑ v : V, stepConfig η x y v = (∑ v : V, Function.update η x (η x - 1) v) + 1 := by
    dsimp only [stepConfig]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase _ (Function.update η x (η x - 1)) (Finset.mem_univ y)]
    simp only [Function.update_self]
    have hrest : ∑ v ∈ Finset.univ.erase y,
        Function.update (Function.update η x (η x - 1)) y
          (Function.update η x (η x - 1) y + 1) v =
        ∑ v ∈ Finset.univ.erase y, Function.update η x (η x - 1) v :=
      Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _
    rw [hrest]
    omega
  have hpos : 1 ≤ ∑ v : V, η v :=
    le_trans hx (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x))
  dsimp only [totalParticles]
  omega

/-- A configuration `η : V → ℕ` with total mass `m` is *balanced* if every vertex has height
`⌊m / |V|⌋` or `⌊m / |V|⌋ + 1`. -/
def IsBalancedConfig (m : ℕ) (η : V → ℕ) : Prop :=
  totalParticles η = m ∧
    ∀ v : V, η v = m / Fintype.card V ∨ η v = m / Fintype.card V + 1

/-- When `|V| ∣ m`, the only balanced configuration of total mass `m` is the constant
configuration `fun _ ↦ m / |V|`. -/
theorem isBalancedConfig_eq_const_of_dvd {m : ℕ} {η : V → ℕ}
    (hdvd : Fintype.card V ∣ m) (hbal : IsBalancedConfig m η) :
    η = fun _ ↦ m / Fintype.card V := by
  obtain ⟨hm, hrange⟩ := hbal
  have hle : ∀ v : V, m / Fintype.card V ≤ η v := fun v ↦ by
    rcases hrange v with h0 | h1 <;> omega
  have hsum_eq : ∑ v : V, η v = ∑ _v : V, (m / Fintype.card V) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_div_cancel' hdvd]
    exact hm
  ext v
  by_contra hne
  have hgt : m / Fintype.card V < η v := lt_of_le_of_ne (hle v) (Ne.symm hne)
  have hlt := Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨v, Finset.mem_univ v, hgt⟩
  omega

end TotalParticles

section GeneralGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The set `F(η)` of free vertices in `η`: vertices having a neighbor of strictly smaller
height. -/
def freeVertices (η : V → ℕ) : Finset V :=
  Finset.univ.filter fun x ↦ ∃ y : V, G.Adj x y ∧ η y < η x

/-- Membership characterization for `freeVertices G η`. -/
@[simp]
theorem mem_freeVertices {η : V → ℕ} {x : V} :
    x ∈ freeVertices G η ↔ ∃ y : V, G.Adj x y ∧ η y < η x := by
  simp [freeVertices]

/-- Every free vertex has strictly positive height. -/
theorem pos_of_mem_freeVertices {η : V → ℕ} {x : V} (hx : x ∈ freeVertices G η) :
    0 < η x := by
  obtain ⟨y, _, hy⟩ := (mem_freeVertices G).mp hx
  omega

/-- The set `M_x(η)` of neighbors `y ~ x` minimizing `η(y)` among all neighbors of `x`. -/
def minNeighbors (η : V → ℕ) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun y ↦ ∀ z ∈ G.neighborFinset x, η y ≤ η z

/-- Membership characterization for `minNeighbors G η x`. -/
@[simp]
theorem mem_minNeighbors {η : V → ℕ} {x y : V} :
    y ∈ minNeighbors G η x ↔ G.Adj x y ∧ ∀ z : V, G.Adj x z → η y ≤ η z := by
  simp [minNeighbors, SimpleGraph.mem_neighborFinset]

/-- If `x ∈ freeVertices G η`, then `minNeighbors G η x` is nonempty. -/
theorem minNeighbors_nonempty_of_mem_freeVertices {η : V → ℕ} {x : V}
    (hx : x ∈ freeVertices G η) :
    (minNeighbors G η x).Nonempty := by
  obtain ⟨y₀, hy₀, _⟩ := (mem_freeVertices G).mp hx
  have hne : (G.neighborFinset x).Nonempty := ⟨y₀, (G.mem_neighborFinset x y₀).mpr hy₀⟩
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image (G.neighborFinset x) η hne
  refine ⟨y, (mem_minNeighbors G).mpr ⟨(G.mem_neighborFinset x y).mp hy, ?_⟩⟩
  exact fun z hz ↦ hymin z ((G.mem_neighborFinset x z).mpr hz)

/-- If `x ∈ freeVertices G η` and `y ∈ minNeighbors G η x`, then `η y < η x` and `x ≠ y`. -/
theorem lt_of_mem_minNeighbors {η : V → ℕ} {x y : V} (hx : x ∈ freeVertices G η)
    (hy : y ∈ minNeighbors G η x) :
    η y < η x ∧ x ≠ y := by
  obtain ⟨z, hxz, hz⟩ := (mem_freeVertices G).mp hx
  obtain ⟨hxy, hmin⟩ := (mem_minNeighbors G).mp hy
  exact ⟨lt_of_le_of_lt (hmin z hxz) hz, G.ne_of_adj hxy⟩

/-- Total free particle mass `S(η) = ∑_{z ∈ F(η)} η(z)`. -/
def freeMass (η : V → ℕ) : ℕ :=
  ∑ z ∈ freeVertices G η, η z

/-- Definitional unfolding of `freeMass`. -/
theorem freeMass_def (η : V → ℕ) : freeMass G η = ∑ z ∈ freeVertices G η, η z :=
  rfl

/-- `0 < freeMass G η` iff `(freeVertices G η).Nonempty`. -/
theorem freeMass_pos_iff {η : V → ℕ} :
    0 < freeMass G η ↔ (freeVertices G η).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [freeMass, hemp] at h
  · exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨x, hx, pos_of_mem_freeVertices G hx⟩

/-- Single-step transition weights `w_η(η')` before normalization: `1` at `η` when `F(η) = ∅`, and
`∑_{x ∈ F(η)} ∑_{y ∈ M_x(η), stepConfig η x y = η'} (η(x) / |M_x(η)|)` otherwise. -/
noncomputable def pileStepWeight (η η' : V → ℕ) : ℝ≥0 :=
  if (freeVertices G η).Nonempty then
    ∑ x ∈ freeVertices G η, ∑ y ∈ minNeighbors G η x,
      if stepConfig η x y = η' then
        (η x : ℝ≥0) / ((minNeighbors G η x).card : ℝ≥0)
      else 0
  else if η' = η then 1 else 0

/-- Definitional unfolding of `pileStepWeight`. -/
theorem pileStepWeight_def (η η' : V → ℕ) :
    pileStepWeight G η η' =
      if (freeVertices G η).Nonempty then
        ∑ x ∈ freeVertices G η, ∑ y ∈ minNeighbors G η x,
          if stepConfig η x y = η' then
            (η x : ℝ≥0) / ((minNeighbors G η x).card : ℝ≥0)
          else 0
      else if η' = η then 1 else 0 :=
  rfl

/-- Support of `pileStepWeight G η` is finite. -/
theorem pileStepWeight_support_finite (η : V → ℕ) :
    (Function.support (pileStepWeight G η)).Finite := by
  classical
  let img : Finset (V → ℕ) := insert η
    ((freeVertices G η).biUnion fun x ↦ (minNeighbors G η x).image (stepConfig η x))
  refine img.finite_toSet.subset fun η' hη' ↦ ?_
  rw [Function.mem_support] at hη'
  simp only [Finset.coe_insert, Finset.coe_biUnion, Finset.coe_image, Set.mem_insert_iff,
    Set.mem_iUnion, Finset.mem_coe, Set.mem_image, img]
  dsimp only [pileStepWeight] at hη'
  split_ifs at hη' with hne
  · right
    by_contra hall
    push Not at hall
    have hzero : ∀ x ∈ freeVertices G η, ∀ y ∈ minNeighbors G η x,
        (if stepConfig η x y = η' then
          (η x : ℝ≥0) / ((minNeighbors G η x).card : ℝ≥0) else 0) = 0 := fun x hx y hy ↦
      ite_eq_right_iff.mpr fun hstep ↦ False.elim (hall x hx y hy hstep)
    have hsum : (∑ x ∈ freeVertices G η, ∑ y ∈ minNeighbors G η x,
        if stepConfig η x y = η' then
          (η x : ℝ≥0) / ((minNeighbors G η x).card : ℝ≥0) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ hzero x hx y hy
    exact hη' hsum
  · left; exact ‹η' = η›
  · exact False.elim (hη' rfl)

/-- `pileStepWeight G η` has finite total mass. -/
theorem pileStepWeight_summable (η : V → ℕ) :
    Summable (pileStepWeight G η) :=
  summable_of_ne_finset_zero (s := (pileStepWeight_support_finite G η).toFinset) fun _ hb ↦ by
    by_contra hne
    exact hb ((pileStepWeight_support_finite G η).mem_toFinset.mpr hne)

/-- Total mass of `pileStepWeight G η` is `freeMass G η` when `F(η) ≠ ∅`, and `1` otherwise. -/
theorem tsum_pileStepWeight (η : V → ℕ) :
    (∑' η', pileStepWeight G η η') =
      if (freeVertices G η).Nonempty then (freeMass G η : ℝ≥0) else 1 := by
  classical
  let img : Finset (V → ℕ) := insert η
    ((freeVertices G η).biUnion fun x ↦ (minNeighbors G η x).image (stepConfig η x))
  have hsupp : ∀ η' ∉ img, pileStepWeight G η η' = 0 := by
    intro η' hb
    by_contra hne
    have hmem : η' ∈ (pileStepWeight_support_finite G η).toFinset :=
      (pileStepWeight_support_finite G η).mem_toFinset.mpr hne
    simp only [Set.Finite.mem_toFinset, Function.mem_support] at hmem
    dsimp only [pileStepWeight] at hmem
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, img] at hb
    push Not at hb
    split_ifs at hmem with hfv
    · apply hmem
      refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      exact ite_eq_right_iff.mpr fun hstep ↦ False.elim (hb.2 x hx y hy hstep)
    · exact hb.1 ‹η' = η›
    · exact hmem rfl
  rw [tsum_eq_sum hsupp]
  dsimp only [pileStepWeight]
  split_ifs with hne
  · rw [Finset.sum_comm]
    have houter : ∀ x ∈ freeVertices G η,
        (∑ η' ∈ img, ∑ y ∈ minNeighbors G η x,
          if stepConfig η x y = η' then
            (η x : ℝ≥0) / ((minNeighbors G η x).card : ℝ≥0) else 0) = (η x : ℝ≥0) := by
      intro x hx
      rw [Finset.sum_comm]
      have hcard : ((minNeighbors G η x).card : ℝ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr (minNeighbors_nonempty_of_mem_freeVertices G hx).card_pos.ne'
      have hinner : ∀ y ∈ minNeighbors G η x,
          (∑ η' ∈ img, if stepConfig η x y = η' then
            (η x : ℝ≥0) / ((minNeighbors G η x).card : ℝ≥0) else 0) =
            (η x : ℝ≥0) / ((minNeighbors G η x).card : ℝ≥0) := fun y hy ↦ by
        rw [Finset.sum_eq_single (stepConfig η x y)]
        · simp
        · intro η' _ hne'
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h.symm)
        · intro hnot
          exfalso
          apply hnot
          simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, img]
          exact Or.inr ⟨x, hx, y, hy, rfl⟩
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
    rw [Finset.sum_congr rfl houter]
    simp [freeMass]
  · rw [Finset.sum_eq_single η]
    · simp
    · intro η' _ hne'
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne' h)
    · intro hnot
      exact False.elim (hnot (Finset.mem_insert_self η _))

/-- One-step transition `PMF (V → ℕ)` of the pile process at configuration `η`. -/
noncomputable def pilePMF (η : V → ℕ) : PMF (V → ℕ) :=
  ⟨fun η' ↦
    let Z : ℝ≥0 := if (freeVertices G η).Nonempty then (freeMass G η : ℝ≥0) else 1
    ((pileStepWeight G η η' / Z : ℝ≥0) : ℝ≥0∞), by
    classical
    let Z : ℝ≥0 := if (freeVertices G η).Nonempty then (freeMass G η : ℝ≥0) else 1
    have hZ : Z ≠ 0 := by
      dsimp only [Z]
      split_ifs with hne
      · exact Nat.cast_ne_zero.mpr ((freeMass_pos_iff G).mpr hne).ne'
      · exact one_ne_zero
    let S : Finset (V → ℕ) := (pileStepWeight_support_finite G η).toFinset
    have hsupp0 : ∀ η' ∉ S, pileStepWeight G η η' = 0 := fun η' hb ↦ by
      by_contra hne
      exact hb ((pileStepWeight_support_finite G η).mem_toFinset.mpr hne)
    have hsupp : ∀ η' ∉ S, pileStepWeight G η η' / Z = 0 := fun η' hb ↦ by
      simp [hsupp0 η' hb]
    have hfin : ∑ η' ∈ S, pileStepWeight G η η' / Z = 1 := by
      rw [← Finset.sum_div,
        ← (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) hsupp0).tsum_eq,
        tsum_pileStepWeight G η, div_self hZ]
    have hhas : HasSum (fun η' : V → ℕ ↦ ((pileStepWeight G η η' / Z : ℝ≥0) : ℝ≥0∞))
        ((1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← hfin]
      exact ENNReal.hasSum_coe.mpr (hasSum_sum_of_ne_finset_zero hsupp)
    simpa using hhas⟩

/-- Evaluation of `pilePMF G η` at `η'`. -/
theorem pilePMF_apply (η η' : V → ℕ) :
    pilePMF G η η' =
      ((pileStepWeight G η η' /
        (if (freeVertices G η).Nonempty then (freeMass G η : ℝ≥0) else 1) : ℝ≥0) : ℝ≥0∞) :=
  rfl

/-- At a configuration with no free vertices, `pilePMF G η` is the Dirac mass at `η`. -/
theorem pilePMF_eq_pure_of_not_nonempty {η : V → ℕ} (h : ¬(freeVertices G η).Nonempty) :
    pilePMF G η = PMF.pure η := by
  ext η'
  simp only [pilePMF_apply, pileStepWeight, ite_eq_right_iff.mpr fun hne ↦ False.elim (h hne),
    div_one, PMF.pure_apply]
  split_ifs <;> simp

/-- The one-step Markov transition kernel `pileKernel G : Kernel (V → ℕ) (V → ℕ)` of the pile
process on `G`. -/
noncomputable def pileKernel : Kernel (V → ℕ) (V → ℕ) :=
  Kernel.ofPMF (pilePMF G)

/-- Definitional unfolding of `pileKernel`. -/
theorem pileKernel_def : pileKernel G = Kernel.ofPMF (pilePMF G) :=
  rfl

/-- `pileKernel G` is a Markov kernel. -/
instance instIsMarkovKernelPileKernel : IsMarkovKernel (pileKernel G) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF (pilePMF G)))

/-- Uniqueness of the source-target pair `(x, y)` producing `stepConfig η x y` when `x ∈ F(η)`
and `y ∈ M_x(η)`. -/
theorem stepConfig_eq_iff {η : V → ℕ} {x y x' y' : V}
    (hx : x ∈ freeVertices G η) (hy : y ∈ minNeighbors G η x)
    (hx' : x' ∈ freeVertices G η) (hy' : y' ∈ minNeighbors G η x') :
    stepConfig η x' y' = stepConfig η x y ↔ x' = x ∧ y' = y := by
  refine ⟨fun heq ↦ ?_, fun ⟨hx_eq, hy_eq⟩ ↦ by subst hx_eq hy_eq; rfl⟩
  have hxy : x ≠ y := (lt_of_mem_minNeighbors G hx hy).2
  have hxy' : x' ≠ y' := (lt_of_mem_minNeighbors G hx' hy').2
  have hxpos' : 0 < η x' := pos_of_mem_freeVertices G hx'
  have hat_x' := congrFun heq x'
  rw [stepConfig_apply_left hxy'] at hat_x'
  have hx_eq : x' = x := by
    by_contra hne
    by_cases hvy : x' = y
    · rw [hvy, stepConfig_apply_right_of_ne hxy] at hat_x'
      omega
    · rw [stepConfig_apply_of_ne hne hvy] at hat_x'
      omega
  rcases hx_eq with rfl
  have hat_y' := congrFun heq y'
  rw [stepConfig_apply_right_of_ne hxy'] at hat_y'
  have hy_eq : y' = y := by
    by_contra hne
    by_cases hvx : y' = x'
    · exact hxy' hvx.symm
    · rw [stepConfig_apply_of_ne hvx hne] at hat_y'
      omega
  exact ⟨rfl, hy_eq⟩

/-- When `x ∈ F(η)` and `y ∈ M_x(η)`, the transition probability to `stepConfig η x y` is
`η(x) / (S(η) * |M_x(η)|)`. -/
theorem pileKernel_stepConfig {η : V → ℕ} {x y : V}
    (hx : x ∈ freeVertices G η) (hy : y ∈ minNeighbors G η x) :
    (pileKernel G η).real {stepConfig η x y} =
      (η x : ℝ) / ((freeMass G η : ℝ) * ((minNeighbors G η x).card : ℝ)) := by
  have hne : (freeVertices G η).Nonempty := ⟨x, hx⟩
  rw [Measure.real_def, pileKernel, Kernel.ofPMF_apply_singleton, pilePMF_apply,
    ENNReal.coe_toReal, NNReal.coe_div, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne),
    NNReal.coe_natCast]
  dsimp only [pileStepWeight]
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hne), Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      push_cast
      ring
    · intro y' hy' hyne
      rw [ite_eq_right_iff.mpr fun heq ↦
        False.elim (hyne ((stepConfig_eq_iff G hx hy hx hy').mp heq).2)]
    · intro hy'; exact False.elim (hy' hy)
  · intro x' hx' hxne
    refine Finset.sum_eq_zero fun y' hy' ↦ ?_
    rw [ite_eq_right_iff.mpr fun heq ↦
      False.elim (hxne ((stepConfig_eq_iff G hx hy hx' hy').mp heq).1)]
  · intro hx'; exact False.elim (hx' hx)

/-- Every legal move `η → stepConfig η x y` (`x ∈ F(η)`, `y ∈ M_x(η)`) has strictly positive
transition probability `0 < pilePMF G η (stepConfig η x y)`. -/
theorem pilePMF_stepConfig_pos {η : V → ℕ} {x y : V}
    (hx : x ∈ freeVertices G η) (hy : y ∈ minNeighbors G η x) :
    0 < pilePMF G η (stepConfig η x y) := by
  have hreal : (pilePMF G η (stepConfig η x y)).toReal =
      (η x : ℝ) / ((freeMass G η : ℝ) * ((minNeighbors G η x).card : ℝ)) := by
    simpa [Measure.real_def, pileKernel, Kernel.ofPMF_apply_singleton] using
      pileKernel_stepConfig G hx hy
  have hxpos : (0 : ℝ) < (η x : ℝ) := Nat.cast_pos.mpr (pos_of_mem_freeVertices G hx)
  have hSpos : (0 : ℝ) < (freeMass G η : ℝ) :=
    Nat.cast_pos.mpr ((freeMass_pos_iff G).mpr ⟨x, hx⟩)
  have hcard : (0 : ℝ) < ((minNeighbors G η x).card : ℝ) :=
    Nat.cast_pos.mpr (minNeighbors_nonempty_of_mem_freeVertices G hx).card_pos
  have hpos : 0 < (pilePMF G η (stepConfig η x y)).toReal := by
    rw [hreal]
    exact div_pos hxpos (mul_pos hSpos hcard)
  by_contra hle
  have hzero : pilePMF G η (stepConfig η x y) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  rw [hzero] at hpos
  simp at hpos

/-- Any legal step `η → stepConfig η x y` (`x ∈ F(η)`, `y ∈ M_x(η)`) from a balanced configuration
remains balanced (closedness of the balanced class). -/
theorem isBalancedConfig_step {m : ℕ} {η : V → ℕ} (hbal : IsBalancedConfig m η)
    {x y : V} (hx : x ∈ freeVertices G η) (hy : y ∈ minNeighbors G η x) :
    IsBalancedConfig m (stepConfig η x y) := by
  obtain ⟨hm, hrange⟩ := hbal
  obtain ⟨hylt, hxy⟩ := lt_of_mem_minNeighbors G hx hy
  have hxpos : 0 < η x := pos_of_mem_freeVertices G hx
  have hx_eq : η x = m / Fintype.card V + 1 := by
    rcases hrange x with h0 | h1 <;> rcases hrange y with hy0 | hy1 <;> omega
  have hy_eq : η y = m / Fintype.card V := by
    rcases hrange y with hy0 | hy1 <;> omega
  refine ⟨(totalParticles_stepConfig hxpos).trans hm, fun v ↦ ?_⟩
  by_cases hvx : v = x
  · subst hvx; left; simp [stepConfig_apply_left hxy, hx_eq]
  · by_cases hvy : v = y
    · subst hvy; right; rw [stepConfig_apply_right_of_ne hxy, hy_eq]
    · rw [stepConfig_apply_of_ne hvx hvy]; exact hrange v

/-- The constant configuration `fun _ ↦ c` has no free vertices. -/
theorem freeVertices_const (c : ℕ) :
    freeVertices G (fun _ : V ↦ c) = ∅ := by
  ext x; simp

/-- Every constant configuration `fun _ : V ↦ c` is absorbing for `pileKernel G`
(`Pile2.tex`, line 186). -/
theorem pileKernel_const (c : ℕ) :
    pileKernel G (fun _ : V ↦ c) = Measure.dirac (fun _ : V ↦ c) := by
  rw [pileKernel_def, Kernel.ofPMF_apply,
    pilePMF_eq_pure_of_not_nonempty G (by simp [freeVertices_const]), PMF.toMeasure_pure]

private noncomputable def swapPair (η : V → ℕ) (u w : V) (q : ℕ) : V → ℕ :=
  let _ := Classical.decEq V
  Function.update (Function.update η u q) w (q + 1)

omit [Fintype V] in
private lemma swapPair_apply_left {η : V → ℕ} {u w : V} (q : ℕ) (huw : u ≠ w) :
    swapPair η u w q u = q := by
  classical
  simp [swapPair, Function.update_of_ne huw]

omit [Fintype V] in
private lemma swapPair_apply_right {η : V → ℕ} {u w : V} (q : ℕ) :
    swapPair η u w q w = q + 1 := by
  classical
  simp [swapPair]

omit [Fintype V] in
private lemma swapPair_apply_of_ne {η : V → ℕ} {u w z : V} (q : ℕ) (hzu : z ≠ u) (hzw : z ≠ w) :
    swapPair η u w q z = η z := by
  classical
  simp [swapPair, Function.update_of_ne hzw, Function.update_of_ne hzu]

private lemma isBalancedConfig_swapPair {m : ℕ} {η : V → ℕ} (hbal : IsBalancedConfig m η)
    {u w : V} (hu : η u = m / Fintype.card V + 1) (hw : η w = m / Fintype.card V) :
    IsBalancedConfig m (swapPair η u w (m / Fintype.card V)) := by
  set q := m / Fintype.card V
  have huw : u ≠ w := fun h ↦ by rw [h] at hu; omega
  have hstep_eq : swapPair η u w q = stepConfig η u w := by
    ext z
    by_cases hzu : z = u
    · subst hzu
      rw [swapPair_apply_left q huw, stepConfig_apply_left huw, hu]
      omega
    · by_cases hzw : z = w
      · subst hzw
        rw [swapPair_apply_right q, stepConfig_apply_right_of_ne huw, hw]
      · rw [swapPair_apply_of_ne q hzu hzw, stepConfig_apply_of_ne hzu hzw]
  have hupos : 0 < η u := by omega
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [hstep_eq, totalParticles_stepConfig hupos, hbal.1]
  · by_cases hzu : z = u
    · subst hzu; left; exact swapPair_apply_left q huw
    · by_cases hzw : z = w
      · subst hzw; right; exact swapPair_apply_right q
      · rw [swapPair_apply_of_ne q hzu hzw]; exact hbal.2 z

private lemma balanced_step_of_adj {m : ℕ} {η : V → ℕ} (hbal : IsBalancedConfig m η)
    {u v : V} (hadj : G.Adj u v) (hu : η u = m / Fintype.card V + 1)
    (hv : η v = m / Fintype.card V) :
    u ∈ freeVertices G η ∧ v ∈ minNeighbors G η u ∧
      stepConfig η u v = swapPair η u v (m / Fintype.card V) := by
  set q := m / Fintype.card V
  have huv : u ≠ v := G.ne_of_adj hadj
  have huf : u ∈ freeVertices G η := (mem_freeVertices G).mpr ⟨v, hadj, by omega⟩
  have hvf : v ∈ minNeighbors G η u := (mem_minNeighbors G).mpr ⟨hadj, fun z _ ↦ by
    rcases hbal.2 z with h0 | h1 <;> omega⟩
  refine ⟨huf, hvf, ?_⟩
  ext z
  by_cases hzu : z = u
  · subst hzu
    rw [stepConfig_apply_left huv, swapPair_apply_left q huv, hu]
    omega
  · by_cases hzv : z = v
    · subst hzv
      rw [stepConfig_apply_right_of_ne huv, swapPair_apply_right q, hv]
    · rw [stepConfig_apply_of_ne hzu hzv, swapPair_apply_of_ne q hzu hzv]

private lemma balanced_swap_along_path {m : ℕ} {η : V → ℕ} (hbal : IsBalancedConfig m η)
    {u w : V} (p : G.Walk u w) (hp : p.IsPath)
    (hu : η u = m / Fintype.card V + 1) (hw : η w = m / Fintype.card V) :
    Relation.ReflTransGen (fun α β ↦ IsBalancedConfig m α ∧ 0 < pilePMF G α β)
      η (swapPair η u w (m / Fintype.card V)) := by
  set q := m / Fintype.card V
  induction p generalizing η with
  | nil =>
    rw [hu] at hw
    omega
  | @cons u v w hadj p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    have hu_not : u ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).1
    have huv : u ≠ v := fun heq ↦ hu_not (heq ▸ p'.start_mem_support)
    have huw : u ≠ w := fun heq ↦ hu_not (heq ▸ p'.end_mem_support)
    rcases hbal.2 v with hv0 | hv1
    · obtain ⟨huf, hvf, heq⟩ := balanced_step_of_adj G hbal hadj hu hv0
      have hpos : 0 < pilePMF G η (stepConfig η u v) := pilePMF_stepConfig_pos G huf hvf
      have hbal₁ : IsBalancedConfig m (stepConfig η u v) := isBalancedConfig_step G hbal huf hvf
      by_cases hvw : v = w
      · subst hvw
        rw [← heq]
        exact Relation.ReflTransGen.single ⟨hbal, hpos⟩
      · have hv₁ : stepConfig η u v v = q + 1 := by
          rw [stepConfig_apply_right_of_ne huv, hv0]
        have hw₁ : stepConfig η u v w = q := by
          rw [stepConfig_apply_of_ne huw.symm (Ne.symm hvw), hw]
        have htail := ih hbal₁ hp' hv₁ hw₁
        have hfin : swapPair (stepConfig η u v) v w q = swapPair η u w q := by
          ext z
          by_cases hzu : z = u
          · subst hzu
            rw [swapPair_apply_of_ne q huv huw, heq, swapPair_apply_left q huv,
              swapPair_apply_left q huw]
          · by_cases hzv : z = v
            · subst hzv
              rw [swapPair_apply_left q hvw, swapPair_apply_of_ne q hzu hvw, hv0]
            · by_cases hzw : z = w
              · subst hzw
                rw [swapPair_apply_right q, swapPair_apply_right q]
              · rw [swapPair_apply_of_ne q hzv hzw, heq, swapPair_apply_of_ne q hzu hzv,
                  swapPair_apply_of_ne q hzu hzw]
        rw [hfin] at htail
        exact Relation.ReflTransGen.head ⟨hbal, hpos⟩ htail
    · have htail := ih hbal hp' hv1 hw
      let η₁ := swapPair η v w q
      have hbal₁ : IsBalancedConfig m η₁ := isBalancedConfig_swapPair hbal hv1 hw
      have hvw : v ≠ w := fun heq ↦ by rw [heq] at hv1; omega
      have hu₁ : η₁ u = q + 1 := by
        dsimp only [η₁]
        rw [swapPair_apply_of_ne q huv huw, hu]
      have hv₁ : η₁ v = q := swapPair_apply_left q hvw
      obtain ⟨huf, hvf, heq⟩ := balanced_step_of_adj G hbal₁ hadj hu₁ hv₁
      have hpos : 0 < pilePMF G η₁ (stepConfig η₁ u v) := pilePMF_stepConfig_pos G huf hvf
      have hfin : stepConfig η₁ u v = swapPair η u w q := by
        rw [heq]
        ext z
        dsimp only [η₁]
        by_cases hzu : z = u
        · subst hzu
          rw [swapPair_apply_left q huv, swapPair_apply_left q huw]
        · by_cases hzv : z = v
          · subst hzv
            rw [swapPair_apply_right q, swapPair_apply_of_ne q hzu hvw, hv1]
          · by_cases hzw : z = w
            · subst hzw
              rw [swapPair_apply_of_ne q huw.symm (Ne.symm hvw),
                swapPair_apply_right q, swapPair_apply_right q]
            · rw [swapPair_apply_of_ne q hzu hzv, swapPair_apply_of_ne q hzv hzw,
                swapPair_apply_of_ne q hzu hzw]
      rw [← hfin]
      exact Relation.ReflTransGen.tail htail ⟨hbal₁, hpos⟩

/-- On a connected graph `G`, any two balanced configurations of total mass `m` communicate via
positive-probability legal transitions inside the balanced class (`Pile2.tex`, line 186). -/
theorem isBalancedConfig_reachable (hconn : G.Connected) {m : ℕ} {η η' : V → ℕ}
    (hη : IsBalancedConfig m η) (hη' : IsBalancedConfig m η') :
    Relation.ReflTransGen (fun α β ↦ IsBalancedConfig m α ∧ 0 < pilePMF G α β) η η' := by
  classical
  suffices h : ∀ k : ℕ, ∀ α : V → ℕ, IsBalancedConfig m α →
      (Finset.univ.filter fun v : V ↦ α v ≠ η' v).card = k →
      Relation.ReflTransGen (fun β γ ↦ IsBalancedConfig m β ∧ 0 < pilePMF G β γ) α η' from
    h _ η hη rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α hα hcard
    by_cases heq : α = η'
    · subst heq
      exact Relation.ReflTransGen.refl
    · have hex_u : ∃ u : V, η' u < α u := by
        by_contra hle
        push Not at hle
        apply heq
        ext v
        by_contra hvne
        have hvlt : α v < η' v := lt_of_le_of_ne (hle v) hvne
        have hsum_lt := Finset.sum_lt_sum (fun z _ ↦ hle z) ⟨v, Finset.mem_univ v, hvlt⟩
        have hm1 : ∑ z : V, α z = m := hα.1
        have hm2 : ∑ z : V, η' z = m := hη'.1
        omega
      have hex_w : ∃ w : V, α w < η' w := by
        by_contra hle
        push Not at hle
        apply heq
        ext v
        by_contra hvne
        have hvlt : η' v < α v := lt_of_le_of_ne (hle v) (Ne.symm hvne)
        have hsum_lt := Finset.sum_lt_sum (fun z _ ↦ hle z) ⟨v, Finset.mem_univ v, hvlt⟩
        have hm1 : ∑ z : V, α z = m := hα.1
        have hm2 : ∑ z : V, η' z = m := hη'.1
        omega
      obtain ⟨u, hu_lt⟩ := hex_u
      obtain ⟨w, hw_lt⟩ := hex_w
      have hu : α u = m / Fintype.card V + 1 := by
        rcases hα.2 u with h0 | h1 <;> rcases hη'.2 u with h0' | h1' <;> omega
      have hw : α w = m / Fintype.card V := by
        rcases hα.2 w with h0 | h1 <;> rcases hη'.2 w with h0' | h1' <;> omega
      have hu' : η' u = m / Fintype.card V := by
        rcases hη'.2 u with h0' | h1' <;> omega
      have hw' : η' w = m / Fintype.card V + 1 := by
        rcases hη'.2 w with h0' | h1' <;> omega
      obtain ⟨p⟩ := hconn u w
      let qp := p.toPath
      have hreach := balanced_swap_along_path G hα qp.val qp.property hu hw
      let α₁ := swapPair α u w (m / Fintype.card V)
      have hα₁ : IsBalancedConfig m α₁ := isBalancedConfig_swapPair hα hu hw
      have huw : u ≠ w := fun heq' ↦ by rw [heq'] at hu; omega
      have hsub : (Finset.univ.filter fun v : V ↦ α₁ v ≠ η' v) ⊂
          (Finset.univ.filter fun v : V ↦ α v ≠ η' v) := by
        refine (Finset.ssubset_iff_of_subset fun v hv ↦ ?_).mpr ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          dsimp only [α₁] at hv
          by_cases hvu : v = u
          · subst hvu
            exfalso
            apply hv
            rw [swapPair_apply_left (m / Fintype.card V) huw, hu']
          · by_cases hvw : v = w
            · subst hvw
              exfalso
              apply hv
              rw [swapPair_apply_right (m / Fintype.card V), hw']
            · rw [swapPair_apply_of_ne (m / Fintype.card V) hvu hvw] at hv
              exact hv
        · refine ⟨u, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            dsimp only [α₁]
            rw [swapPair_apply_left (m / Fintype.card V) huw, hu']
      have hlt : (Finset.univ.filter fun v : V ↦ α₁ v ≠ η' v).card < k := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      exact hreach.trans (ih _ hlt α₁ hα₁ rfl)

end GeneralGraph

section CycleProcess

/-- One-step Markov kernel of the pile process on the cycle `C_n = SimpleGraph.cycleGraph n`. -/
noncomputable def cyclePileKernel (n : ℕ) : Kernel (Fin n → ℕ) (Fin n → ℕ) :=
  pileKernel (SimpleGraph.cycleGraph n)

/-- Definitional unfolding of `cyclePileKernel`. -/
theorem cyclePileKernel_def (n : ℕ) :
    cyclePileKernel n = pileKernel (SimpleGraph.cycleGraph n) :=
  rfl

/-- Initial configuration `η_0 = n δ_o` with `n` particles at `o : Fin n` and `0` elsewhere. -/
def initialPile {n : ℕ} (o : Fin n) : Fin n → ℕ :=
  Function.update (0 : Fin n → ℕ) o n

/-- Definitional unfolding of `initialPile`. -/
theorem initialPile_def {n : ℕ} (o : Fin n) :
    initialPile o = Function.update (0 : Fin n → ℕ) o n :=
  rfl

/-- `totalParticles (initialPile o) = n`. -/
@[simp]
theorem totalParticles_initialPile {n : ℕ} (o : Fin n) :
    totalParticles (initialPile o) = n := by
  simp [totalParticles, initialPile, Finset.sum_update_of_mem (Finset.mem_univ o)]

/-- The unique absorbing configuration on `C_n` with `n` particles: height `1` at every vertex. -/
def uniformOne (n : ℕ) : Fin n → ℕ :=
  fun _ ↦ 1

/-- Definitional unfolding of `uniformOne`. -/
theorem uniformOne_def (n : ℕ) : uniformOne n = fun _ ↦ 1 :=
  rfl

/-- `uniformOne n` has no free vertices. -/
@[simp]
theorem freeVertices_uniformOne (n : ℕ) :
    freeVertices (SimpleGraph.cycleGraph n) (uniformOne n) = ∅ :=
  freeVertices_const (SimpleGraph.cycleGraph n) 1

/-- `uniformOne n` is absorbing for `cyclePileKernel n`. -/
theorem cyclePileKernel_uniformOne (n : ℕ) :
    cyclePileKernel n (uniformOne n) = Measure.dirac (uniformOne n) := by
  rw [cyclePileKernel_def, pileKernel_def, Kernel.ofPMF_apply,
    pilePMF_eq_pure_of_not_nonempty (SimpleGraph.cycleGraph n) (by simp), PMF.toMeasure_pure]

/-- The stabilization hitting time `τ_n = inf {t : η_t = 1}` in `WithTop ℕ`. -/
noncomputable def stabilizationTime (n : ℕ) : (ℕ → Fin n → ℕ) → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t ω ↦ ω t) {uniformOne n} 0

/-- Definitional unfolding of `stabilizationTime`. -/
theorem stabilizationTime_def (n : ℕ) :
    stabilizationTime n = MeasureTheory.hittingAfter (fun t ω ↦ ω t) {uniformOne n} 0 :=
  rfl

/-- Level set `L_H(η) = {x : Fin n | H ≤ η x}` for `H ≥ 1`. -/
def levelSet {n : ℕ} (H : ℕ) (η : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ H ≤ η x

/-- Membership characterization for `levelSet`. -/
@[simp]
theorem mem_levelSet {n : ℕ} {H : ℕ} {η : Fin n → ℕ} {x : Fin n} :
    x ∈ levelSet H η ↔ H ≤ η x := by
  simp [levelSet]

/-- Level count `M_H(η) = |L_H(η)|`. -/
def levelCount {n : ℕ} (H : ℕ) (η : Fin n → ℕ) : ℕ :=
  (levelSet H η).card

/-- Definitional unfolding of `levelCount`. -/
theorem levelCount_def {n : ℕ} (H : ℕ) (η : Fin n → ℕ) :
    levelCount H η = (levelSet H η).card :=
  rfl

/-- Number of holes `M_0(η) = |{x : Fin n | η x = 0}|`. -/
def holeCount {n : ℕ} (η : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun x ↦ η x = 0).card

/-- Definitional unfolding of `holeCount`. -/
theorem holeCount_def {n : ℕ} (η : Fin n → ℕ) :
    holeCount η = (Finset.univ.filter fun x ↦ η x = 0).card :=
  rfl

/-- Identity `∑_{H=1}^n M_H(η) = totalParticles η` whenever `∀ v, η v ≤ n`. -/
theorem sum_levelCount_eq_totalParticles {n : ℕ} {η : Fin n → ℕ} (hle : ∀ v, η v ≤ n) :
    ∑ H ∈ Finset.Icc 1 n, levelCount H η = totalParticles η := by
  have hcard_le : ∀ k ≤ n, ((Finset.Icc 1 n).filter (fun H ↦ H ≤ k)).card = k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
      omega
    | succ k ih =>
      intro hk
      have hins : (Finset.Icc 1 n).filter (fun H ↦ H ≤ k + 1) =
          insert (k + 1) ((Finset.Icc 1 n).filter (fun H ↦ H ≤ k)) := by
        ext H
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ (Finset.Icc 1 n).filter (fun H ↦ H ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hins, Finset.card_insert_of_notMem hnot, ih (Nat.le_of_succ_le hk)]
  dsimp only [levelCount, levelSet, totalParticles]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.card_filter]
  exact hcard_le (η v) (hle v)

/-- Mass balance on `n` vertices with `totalParticles η = n`:
`holeCount η = ∑ v, (η v - 1)`. -/
theorem holeCount_eq_sum_sub_one {n : ℕ} {η : Fin n → ℕ} (hmass : totalParticles η = n) :
    holeCount η = ∑ v : Fin n, (η v - 1) := by
  have h1 : ∑ v : Fin n, (if η v = 0 then 1 else 0) + ∑ v : Fin n, η v =
      ∑ v : Fin n, ((if η v = 0 then 1 else 0) + η v) :=
    (Finset.sum_add_distrib).symm
  have h2 : ∑ v : Fin n, ((if η v = 0 then 1 else 0) + η v) =
      n + ∑ v : Fin n, (η v - 1) := by
    have hpt : ∀ v : Fin n, (if η v = 0 then 1 else 0) + η v = 1 + (η v - 1) := fun v ↦ by
      by_cases hv : η v = 0 <;> simp [hv]; omega
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  dsimp only [holeCount]
  rw [Finset.card_filter]
  dsimp only [totalParticles] at hmass
  omega

/-- For an `n`-particle configuration `η : Fin n → ℕ`, `holeCount η = 0` iff `η = uniformOne n`. -/
theorem holeCount_eq_zero_iff {n : ℕ} {η : Fin n → ℕ} (hmass : totalParticles η = n) :
    holeCount η = 0 ↔ η = uniformOne n := by
  rw [holeCount_eq_sum_sub_one hmass, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ funext fun v ↦ ?_, fun h v _ ↦ by simp [h, uniformOne]⟩
  have hv := h v (Finset.mem_univ v)
  have hpos : η v ≠ 0 := by
    intro h0
    have hhc := holeCount_eq_sum_sub_one hmass
    rw [Finset.sum_eq_zero_iff.mpr h] at hhc
    have hmem : v ∈ Finset.univ.filter (fun u ↦ η u = 0) := by simp [h0]
    have hcard : 0 < holeCount η := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  dsimp only [uniformOne]
  omega

end CycleProcess

end Papers.arxiv_2606_08581
