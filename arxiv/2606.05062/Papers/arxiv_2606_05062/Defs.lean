module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume Llabrés, Maxi San Miguel, Raúl Toral,
   "Partisan voter model on complex networks: Dynamics of local ordering", arXiv:2606.05062
   (v2), https://arxiv.org/abs/2606.05062, DOI: https://doi.org/10.1016/j.chaos.2026.118987.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Partisan Voter Model on Complex Networks: Definitions and Observables

Formalizes Section 2 of Jaume Llabrés, Maxi San Miguel, and Raúl Toral,
*Partisan voter model on complex networks: Dynamics of local ordering* (`arXiv:2606.05062v2`).

## Main declarations

- `Spin`: binary state/preference value (`+1` or `-1`).
- `flipProb`, `nbhdFlipProb`: microscopic state-flip probabilities biased by fixed preference
  and preference strength `ε`.
- `classCount`, `classDensity`, `EqualPreference`: agent-class counts `N_s^p` and densities
  `x_s^p = N_s^p / N` under equal preference distribution.
- `imbalance`, `satisfiedDensity`, `magnetization`: macroscopic order parameters `Δ`, `Σ`, `m`.
- `totalLinks`, `activeDensity`, `activeDensityPlus`, `activeDensityMinus`, `activeDensitySat`,
  `activeDensityUnsat`: total active-link density `ρ` and its four preference/satisfaction
  components `ρ^+`, `ρ^-`, `ρ^s`, `ρ^u`.
- `activeDensity_eq_sum`: exact decomposition `ρ = ρ^+ + ρ^- + ρ^s + ρ^u`.

## Source correspondence

- `main_v3_arXiv.tex`, Section 2, Equations (1)–(7).
-/

public section

namespace Papers.arxiv_2606_05062

open Finset SimpleGraph

/-- Binary spin value representing either `+1` (`plus`) or `-1` (`minus`). -/
inductive Spin : Type
  | plus : Spin
  | minus : Spin
  deriving DecidableEq, Repr

instance : Fintype Spin where
  elems := {.plus, .minus}
  complete x := by cases x <;> simp

/-- Real-number embedding of `Spin` mapping `plus ↦ 1` and `minus ↦ -1`. -/
@[expose] def Spin.toReal : Spin → ℝ
  | .plus => 1
  | .minus => -1

/-- Spin negation mapping `plus ↦ minus` and `minus ↦ plus`. -/
@[expose] def Spin.neg : Spin → Spin
  | .plus => .minus
  | .minus => .plus

@[simp]
theorem Spin.toReal_plus : Spin.plus.toReal = 1 := rfl

@[simp]
theorem Spin.toReal_minus : Spin.minus.toReal = -1 := rfl

@[simp]
theorem Spin.neg_plus : Spin.plus.neg = .minus := rfl

@[simp]
theorem Spin.neg_minus : Spin.minus.neg = .plus := rfl

@[simp]
theorem Spin.neg_neg (x : Spin) : x.neg.neg = x := by
  cases x <;> rfl

@[simp]
theorem Spin.toReal_neg (x : Spin) : x.neg.toReal = -x.toReal := by
  cases x <;> norm_num [Spin.toReal]

@[simp]
theorem Spin.toReal_mul_self (x : Spin) : x.toReal * x.toReal = 1 := by
  cases x <;> norm_num [Spin.toReal]

@[simp]
theorem Spin.toReal_sq (x : Spin) : x.toReal ^ 2 = 1 := by
  cases x <;> norm_num [Spin.toReal]

theorem Spin.toReal_ne_zero (x : Spin) : x.toReal ≠ 0 := by
  cases x <;> norm_num [Spin.toReal]

theorem Spin.one_sub_mul_toReal_eq (x y : Spin) :
    1 - x.toReal * y.toReal = if x = y then 0 else 2 := by
  cases x <;> cases y <;> norm_num [Spin.toReal]

theorem Spin.one_add_mul_toReal_eq (x y : Spin) :
    1 + x.toReal * y.toReal = if x = y then 2 else 0 := by
  cases x <;> cases y <;> norm_num [Spin.toReal]

theorem Spin.sum_univ {α : Type*} [AddCommMonoid α] (f : Spin → α) :
    ∑ x : Spin, f x = f .plus + f .minus := by
  rw [Fintype.sum_eq_add_sum_compl Spin.plus]
  have hc : ({Spin.plus} : Finset Spin)ᶜ = {Spin.minus} := by
    ext x
    cases x <;> simp
  simp [hc]

/-- Microscopic flip probability `(1 - s * p * ε) / 2` when an agent of state `s` and preference
`p` selects a neighbor in the opposite state (`main_v3_arXiv.tex`, Eq. (1)). -/
@[expose] noncomputable def flipProb (ε : ℝ) (s p : Spin) : ℝ :=
  (1 - s.toReal * p.toReal * ε) / 2

theorem flipProb_def (ε : ℝ) (s p : Spin) :
    flipProb ε s p = (1 - s.toReal * p.toReal * ε) / 2 := rfl

@[simp]
theorem flipProb_aligned (ε : ℝ) (p : Spin) :
    flipProb ε p p = (1 - ε) / 2 := by
  simp [flipProb_def]

@[simp]
theorem flipProb_unaligned (ε : ℝ) (p : Spin) :
    flipProb ε p.neg p = (1 + ε) / 2 := by
  simp [flipProb_def]

@[simp]
theorem flipProb_voter (s p : Spin) :
    flipProb 0 s p = 1 / 2 := by
  simp [flipProb_def]

/-- At `ε = 1`, agents aligned with their preference never flip (`flipProb 1 p p = 0`). -/
theorem flipProb_zealot (p : Spin) :
    flipProb 1 p p = 0 := by
  simp

/-- For `ε ∈ [-1, 1]`, the microscopic flip probability lies in `[0, 1]`. -/
theorem flipProb_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc (-1) 1) (s p : Spin) :
    flipProb ε s p ∈ Set.Icc 0 1 := by
  rcases hε with ⟨h1, h2⟩
  cases s <;> cases p <;> constructor <;> simp [flipProb_def] <;> linarith

/-- Full neighborhood-conditioned transition probability `(n_{-s} / k) * (1 - s * p * ε) / 2`
for a node of class `(s, p)`, degree `k`, and `nOpp` neighbors in the opposite state
(`main_v3_arXiv.tex`, Eq. (17)). -/
@[expose] noncomputable def nbhdFlipProb (ε : ℝ) (s p : Spin) (k nOpp : ℕ) : ℝ :=
  (nOpp : ℝ) / (k : ℝ) * flipProb ε s p

theorem nbhdFlipProb_def (ε : ℝ) (s p : Spin) (k nOpp : ℕ) :
    nbhdFlipProb ε s p k nOpp = (nOpp : ℝ) / (k : ℝ) * flipProb ε s p := rfl

@[simp]
theorem nbhdFlipProb_consensus (ε : ℝ) (s p : Spin) (k : ℕ) :
    nbhdFlipProb ε s p k 0 = 0 := by
  simp [nbhdFlipProb_def]

@[simp]
theorem nbhdFlipProb_zealot (p : Spin) (k nOpp : ℕ) :
    nbhdFlipProb 1 p p k nOpp = 0 := by
  simp [nbhdFlipProb_def]

section Population

variable {V : Type*} [Fintype V]

/-- Number `N_s^p` of agents with state `σ` and fixed preference `π`. -/
@[expose] def classCount (s p : V → Spin) (σ π : Spin) : ℕ :=
  (Finset.univ.filter fun i : V ↦ s i = σ ∧ p i = π).card

theorem classCount_def (s p : V → Spin) (σ π : Spin) :
    classCount s p σ π = (Finset.univ.filter fun i : V ↦ s i = σ ∧ p i = π).card := rfl

/-- Global density `x_s^p = N_s^p / N` of agents with state `σ` and preference `π`. -/
@[expose] noncomputable def classDensity (s p : V → Spin) (σ π : Spin) : ℝ :=
  (classCount s p σ π : ℝ) / (Fintype.card V : ℝ)

theorem classDensity_def (s p : V → Spin) (σ π : Spin) :
    classDensity s p σ π = (classCount s p σ π : ℝ) / (Fintype.card V : ℝ) := rfl

theorem classDensity_nonneg (s p : V → Spin) (σ π : Spin) :
    0 ≤ classDensity s p σ π := by
  rw [classDensity_def]
  positivity

private theorem classCount_plus_add_minus (s p : V → Spin) (π : Spin) :
    classCount s p .plus π + classCount s p .minus π =
      (Finset.univ.filter fun i : V ↦ p i = π).card := by
  classical
  rw [classCount_def, classCount_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s i <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1.1] at h2

/-- The four agent classes partition the finite population `V`. -/
theorem sum_classCount (s p : V → Spin) :
    classCount s p .plus .plus + classCount s p .minus .plus +
      classCount s p .plus .minus + classCount s p .minus .minus = Fintype.card V := by
  classical
  have hplus := classCount_plus_add_minus s p .plus
  have hminus := classCount_plus_add_minus s p .minus
  have hall :
      (Finset.univ.filter fun i : V ↦ p i = .plus).card +
        (Finset.univ.filter fun i : V ↦ p i = .minus).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          (Finset.univ.filter fun i : V ↦ p i = .plus) ∪
            (Finset.univ.filter fun i : V ↦ p i = .minus) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases p i <;> simp
      rw [huniv, Finset.card_univ]
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      simp [h1] at h2
  linarith

/-- Conservation of total agent density `x_+^+ + x_-^+ + x_+^- + x_-^- = 1` when `V` is nonempty. -/
theorem sum_classDensity [Nonempty V] (s p : V → Spin) :
    classDensity s p .plus .plus + classDensity s p .minus .plus +
      classDensity s p .plus .minus + classDensity s p .minus .minus = 1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [classDensity_def]
  rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hN]
  exact_mod_cast sum_classCount s p

/-- Equal preference distribution: half the population has preference `+1` and half has `-1`. -/
@[expose] def EqualPreference (p : V → Spin) : Prop :=
  (Finset.univ.filter fun i : V ↦ p i = .plus).card * 2 = Fintype.card V ∧
  (Finset.univ.filter fun i : V ↦ p i = .minus).card * 2 = Fintype.card V

theorem EqualPreference.sum_plus_eq_half [Nonempty V] {p : V → Spin}
    (hp : EqualPreference p) (s : V → Spin) :
    classDensity s p .plus .plus + classDensity s p .minus .plus = 1 / 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreal : ((classCount s p .plus .plus + classCount s p .minus .plus : ℕ) : ℝ) * 2 =
      (Fintype.card V : ℝ) := by
    rw [classCount_plus_add_minus]
    exact_mod_cast hp.1
  simp only [classDensity_def]
  rw [← add_div, ← Nat.cast_add]
  field_simp [hN]
  linarith

theorem EqualPreference.sum_minus_eq_half [Nonempty V] {p : V → Spin}
    (hp : EqualPreference p) (s : V → Spin) :
    classDensity s p .plus .minus + classDensity s p .minus .minus = 1 / 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreal : ((classCount s p .plus .minus + classCount s p .minus .minus : ℕ) : ℝ) * 2 =
      (Fintype.card V : ℝ) := by
    rw [classCount_plus_add_minus]
    exact_mod_cast hp.2
  simp only [classDensity_def]
  rw [← add_div, ← Nat.cast_add]
  field_simp [hN]
  linarith

/-- Macroscopic imbalance `Δ = x_+^+ - x_-^-`. -/
@[expose] noncomputable def imbalance (s p : V → Spin) : ℝ :=
  classDensity s p .plus .plus - classDensity s p .minus .minus

theorem imbalance_def (s p : V → Spin) :
    imbalance s p = classDensity s p .plus .plus - classDensity s p .minus .minus := rfl

/-- Total density `Σ = x_+^+ + x_-^-` of satisfied agents (`s_i = p_i`). -/
@[expose] noncomputable def satisfiedDensity (s p : V → Spin) : ℝ :=
  classDensity s p .plus .plus + classDensity s p .minus .minus

theorem satisfiedDensity_def (s p : V → Spin) :
    satisfiedDensity s p = classDensity s p .plus .plus + classDensity s p .minus .minus := rfl

/-- Global magnetization `m = (1 / N) ∑_i s_i`. -/
@[expose] noncomputable def magnetization (s : V → Spin) : ℝ :=
  (∑ i : V, (s i).toReal) / (Fintype.card V : ℝ)

theorem magnetization_def (s : V → Spin) :
    magnetization s = (∑ i : V, (s i).toReal) / (Fintype.card V : ℝ) := rfl

theorem classDensity_plus_plus_eq (s p : V → Spin) :
    classDensity s p .plus .plus = (satisfiedDensity s p + imbalance s p) / 2 := by
  rw [satisfiedDensity_def, imbalance_def]
  ring

theorem classDensity_minus_minus_eq (s p : V → Spin) :
    classDensity s p .minus .minus = (satisfiedDensity s p - imbalance s p) / 2 := by
  rw [satisfiedDensity_def, imbalance_def]
  ring

theorem classDensity_minus_plus_eq [Nonempty V] {p : V → Spin} (hp : EqualPreference p)
    (s : V → Spin) :
    classDensity s p .minus .plus = (1 - satisfiedDensity s p - imbalance s p) / 2 := by
  have h1 := hp.sum_plus_eq_half s
  rw [satisfiedDensity_def, imbalance_def]
  linarith

theorem classDensity_plus_minus_eq [Nonempty V] {p : V → Spin} (hp : EqualPreference p)
    (s : V → Spin) :
    classDensity s p .plus .minus = (1 - satisfiedDensity s p + imbalance s p) / 2 := by
  have h1 := hp.sum_minus_eq_half s
  rw [satisfiedDensity_def, imbalance_def]
  linarith

/-- Under `EqualPreference`, magnetization satisfies `m = 2Δ`. -/
theorem magnetization_eq_two_mul_imbalance [Nonempty V] {p : V → Spin} (hp : EqualPreference p)
    (s : V → Spin) :
    magnetization s = 2 * imbalance s p := by
  classical
  have hsum :
      ∑ i : V, (s i).toReal =
        (classCount s p .plus .plus : ℝ) + (classCount s p .plus .minus : ℝ) -
          ((classCount s p .minus .plus : ℝ) + (classCount s p .minus .minus : ℝ)) := by
    have hpart : ∀ i : V,
        (s i).toReal =
          (if s i = .plus ∧ p i = .plus then (1 : ℝ) else 0) +
          (if s i = .plus ∧ p i = .minus then (1 : ℝ) else 0) -
          ((if s i = .minus ∧ p i = .plus then (1 : ℝ) else 0) +
           (if s i = .minus ∧ p i = .minus then (1 : ℝ) else 0)) := by
      intro i
      cases s i <;> cases p i <;> norm_num [Spin.toReal]
    simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole,
      classCount_def]
  have hmag :
      magnetization s =
        classDensity s p .plus .plus + classDensity s p .plus .minus -
          (classDensity s p .minus .plus + classDensity s p .minus .minus) := by
    rw [magnetization_def, hsum]
    simp only [classDensity_def]
    ring
  rw [hmag, classDensity_plus_plus_eq, classDensity_minus_minus_eq,
    classDensity_minus_plus_eq hp, classDensity_plus_minus_eq hp]
  ring

/-- Domain bounds `Δ ∈ [-1/2, 1/2]` and `Σ ∈ [0, 1]` under equal preferences. -/
theorem imbalance_and_satisfiedDensity_bounds [Nonempty V] {p : V → Spin} (hp : EqualPreference p)
    (s : V → Spin) :
    imbalance s p ∈ Set.Icc (-1 / 2) (1 / 2) ∧ satisfiedDensity s p ∈ Set.Icc 0 1 := by
  have hpp := classDensity_nonneg s p .plus .plus
  have hmm := classDensity_nonneg s p .minus .minus
  have hmp := classDensity_nonneg s p .minus .plus
  have hpm := classDensity_nonneg s p .plus .minus
  rw [classDensity_plus_plus_eq] at hpp
  rw [classDensity_minus_minus_eq] at hmm
  rw [classDensity_minus_plus_eq hp] at hmp
  rw [classDensity_plus_minus_eq hp] at hpm
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end Population

section ActiveLinks

variable {V : Type*} [Fintype V]

/-- Total number `E` of undirected links in `G`. -/
@[expose] def totalLinks (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

theorem totalLinks_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalLinks G = G.edgeFinset.card := rfl

theorem two_mul_totalLinks_eq_sum_degrees (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * totalLinks G = ∑ i : V, G.degree i := by
  rw [totalLinks_def, ← G.sum_degrees_eq_twice_card_edges]

/-- Total density `ρ` of active links (`main_v3_arXiv.tex`, Eq. (2)). -/
@[expose] noncomputable def activeDensity (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Spin) : ℝ :=
  (∑ i : V, ∑ j ∈ G.neighborFinset i, (1 - (s i).toReal * (s j).toReal)) /
    (4 * (totalLinks G : ℝ))

theorem activeDensity_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Spin) :
    activeDensity G s =
      (∑ i : V, ∑ j ∈ G.neighborFinset i, (1 - (s i).toReal * (s j).toReal)) /
        (4 * (totalLinks G : ℝ)) := rfl

/-- Density `ρ^+` of active links between agents with preference `p = +1` (Eq. (`eq:rhop_def`)). -/
@[expose] noncomputable def activeDensityPlus (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) : ℝ :=
  (∑ i : V, ∑ j ∈ G.neighborFinset i,
    (1 - (s i).toReal * (s j).toReal) * (1 + (p i).toReal) * (1 + (p j).toReal)) /
    (16 * (totalLinks G : ℝ))

theorem activeDensityPlus_def (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    activeDensityPlus G s p =
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) * (1 + (p i).toReal) * (1 + (p j).toReal)) /
        (16 * (totalLinks G : ℝ)) := rfl

/-- Density `ρ^-` of active links between agents with preference `p = -1` (Eq. (`eq:rhom_def`)). -/
@[expose] noncomputable def activeDensityMinus (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) : ℝ :=
  (∑ i : V, ∑ j ∈ G.neighborFinset i,
    (1 - (s i).toReal * (s j).toReal) * (1 - (p i).toReal) * (1 - (p j).toReal)) /
    (16 * (totalLinks G : ℝ))

theorem activeDensityMinus_def (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    activeDensityMinus G s p =
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) * (1 - (p i).toReal) * (1 - (p j).toReal)) /
        (16 * (totalLinks G : ℝ)) := rfl

/-- Density `ρ^s` of active links between satisfied agents `s_i = p_i` (Eq. (`eq:rhos_def`)). -/
@[expose] noncomputable def activeDensitySat (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) : ℝ :=
  (∑ i : V, ∑ j ∈ G.neighborFinset i,
    (1 - (s i).toReal * (s j).toReal) *
      (1 + (s i).toReal * (p i).toReal) * (1 + (s j).toReal * (p j).toReal)) /
    (16 * (totalLinks G : ℝ))

theorem activeDensitySat_def (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    activeDensitySat G s p =
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) *
          (1 + (s i).toReal * (p i).toReal) * (1 + (s j).toReal * (p j).toReal)) /
        (16 * (totalLinks G : ℝ)) := rfl

/-- Density `ρ^u` of active links between unsatisfied agents `s_i = -p_i` (Eq. (`eq:rhou_def`)). -/
@[expose] noncomputable def activeDensityUnsat (G : SimpleGraph V) [DecidableRel G.Adj]
    (s p : V → Spin) : ℝ :=
  (∑ i : V, ∑ j ∈ G.neighborFinset i,
    (1 - (s i).toReal * (s j).toReal) *
      (1 - (s i).toReal * (p i).toReal) * (1 - (s j).toReal * (p j).toReal)) /
    (16 * (totalLinks G : ℝ))

theorem activeDensityUnsat_def (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    activeDensityUnsat G s p =
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) *
          (1 - (s i).toReal * (p i).toReal) * (1 - (s j).toReal * (p j).toReal)) /
        (16 * (totalLinks G : ℝ)) := rfl

private theorem spin_active_kernel_sum (si sj pi pj : Spin) :
    (1 - si.toReal * sj.toReal) * (1 + pi.toReal) * (1 + pj.toReal) +
    (1 - si.toReal * sj.toReal) * (1 - pi.toReal) * (1 - pj.toReal) +
    (1 - si.toReal * sj.toReal) * (1 + si.toReal * pi.toReal) * (1 + sj.toReal * pj.toReal) +
    (1 - si.toReal * sj.toReal) * (1 - si.toReal * pi.toReal) * (1 - sj.toReal * pj.toReal) =
      4 * (1 - si.toReal * sj.toReal) := by
  cases si <;> cases sj <;> cases pi <;> cases pj <;> norm_num [Spin.toReal]

/-- Exact four-way decomposition `ρ = ρ^+ + ρ^- + ρ^s + ρ^u` (`main_v3_arXiv.tex`, Eq. (7)). -/
theorem activeDensity_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    activeDensity G s =
      activeDensityPlus G s p + activeDensityMinus G s p +
        activeDensitySat G s p + activeDensityUnsat G s p := by
  simp only [activeDensity_def, activeDensityPlus_def, activeDensityMinus_def,
    activeDensitySat_def, activeDensityUnsat_def]
  rw [← add_div, ← add_div, ← add_div]
  have hsum :
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) * (1 + (p i).toReal) * (1 + (p j).toReal)) +
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) * (1 - (p i).toReal) * (1 - (p j).toReal)) +
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) *
          (1 + (s i).toReal * (p i).toReal) * (1 + (s j).toReal * (p j).toReal)) +
      (∑ i : V, ∑ j ∈ G.neighborFinset i,
        (1 - (s i).toReal * (s j).toReal) *
          (1 - (s i).toReal * (p i).toReal) * (1 - (s j).toReal * (p j).toReal)) =
      4 * ∑ i : V, ∑ j ∈ G.neighborFinset i, (1 - (s i).toReal * (s j).toReal) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact spin_active_kernel_sum (s i) (s j) (p i) (p j)
  rw [hsum]
  ring

/-- In a consensus configuration `s ≡ σ`, all active link densities vanish. -/
theorem activeDensity_consensus (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Spin) :
    activeDensity G (fun _ ↦ σ) = 0 := by
  simp [activeDensity_def]

theorem activeDensityPlus_consensus (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Spin)
    (p : V → Spin) :
    activeDensityPlus G (fun _ ↦ σ) p = 0 := by
  simp [activeDensityPlus_def]

theorem activeDensityMinus_consensus (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Spin)
    (p : V → Spin) :
    activeDensityMinus G (fun _ ↦ σ) p = 0 := by
  simp [activeDensityMinus_def]

theorem activeDensitySat_consensus (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Spin)
    (p : V → Spin) :
    activeDensitySat G (fun _ ↦ σ) p = 0 := by
  simp [activeDensitySat_def]

theorem activeDensityUnsat_consensus (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Spin)
    (p : V → Spin) :
    activeDensityUnsat G (fun _ ↦ σ) p = 0 := by
  simp [activeDensityUnsat_def]

theorem activeDensityPlus_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    0 ≤ activeDensityPlus G s p := by
  rw [activeDensityPlus_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by positivity)
  cases s i <;> cases s j <;> cases p i <;> cases p j <;> norm_num [Spin.toReal]

theorem activeDensityMinus_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    0 ≤ activeDensityMinus G s p := by
  rw [activeDensityMinus_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by positivity)
  cases s i <;> cases s j <;> cases p i <;> cases p j <;> norm_num [Spin.toReal]

theorem activeDensitySat_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    0 ≤ activeDensitySat G s p := by
  rw [activeDensitySat_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by positivity)
  cases s i <;> cases s j <;> cases p i <;> cases p j <;> norm_num [Spin.toReal]

theorem activeDensityUnsat_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (s p : V → Spin) :
    0 ≤ activeDensityUnsat G s p := by
  rw [activeDensityUnsat_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by positivity)
  cases s i <;> cases s j <;> cases p i <;> cases p j <;> norm_num [Spin.toReal]

theorem activeDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Spin) :
    0 ≤ activeDensity G s := by
  rw [activeDensity_eq_sum G s s]
  have h1 := activeDensityPlus_nonneg G s s
  have h2 := activeDensityMinus_nonneg G s s
  have h3 := activeDensitySat_nonneg G s s
  have h4 := activeDensityUnsat_nonneg G s s
  linarith

theorem activeDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Spin) :
    activeDensity G s ≤ 1 := by
  rw [activeDensity_def]
  by_cases hE : totalLinks G = 0
  · simp [hE]
  · have hEpos : (0 : ℝ) < 4 * (totalLinks G : ℝ) := by positivity
    rw [div_le_one hEpos]
    have hterm :
        ∑ i : V, ∑ j ∈ G.neighborFinset i, (1 - (s i).toReal * (s j).toReal) ≤
          ∑ i : V, ∑ _j ∈ G.neighborFinset i, (2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      cases s i <;> cases s j <;> norm_num [Spin.toReal]
    have hdeg :
        (∑ i : V, ∑ _j ∈ G.neighborFinset i, (2 : ℝ)) = 4 * (totalLinks G : ℝ) := by
      simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
        ← Finset.sum_mul]
      have hd : (∑ i : V, (G.degree i : ℝ)) = 2 * (totalLinks G : ℝ) := by
        exact_mod_cast (two_mul_totalLinks_eq_sum_degrees G).symm
      rw [hd]
      ring
    linarith

end ActiveLinks

end Papers.arxiv_2606_05062
