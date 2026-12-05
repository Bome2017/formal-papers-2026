module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2608_00081.ScalarBasic
public import TauCeti.Analysis.Convex.CoordinateSimplex
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Core Probability-Body, Quasigroup, Read-Once, and Volume Definitions (`arXiv:2608.00081v1`)

This module re-exports `Papers.«arxiv-2608.00081».ScalarBasic` and defines the probability
simplex, descending atom rearrangement, invariant body, quasigroup and absorbing-zero quasigroup
convolutions, read-once formulas and polynomials, uniform-input value distributions, and
coordinate-chart volume fraction for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions
for read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* Probability simplex `probSimplex Q` (weight-function image of `Convexity.StdSimplex ℝ Q`),
  uniform law `uniformLaw`, descending rearrangement `sortedAtoms`, extremal atoms
  `largestAtom`, `secondLargestAtom`, `smallestAtom`, and invariant body `body Q`, together with
  `uniformLaw_mem_body`, `single_mem_body`, and `secondLargestAtom_le_capRoot`.
* Quasigroup predicates `IsQuasigroupOp` and `IsAbsorbingZeroQuasigroupOp` (with restriction
  characterization `isAbsorbingZeroQuasigroupOp_iff_restrict`), fiber convolutions `opConv`,
  `addConv`, and `mulConv`, read-once formulas `ReadOnceFormula` and multivariate polynomials
  `IsReadOncePoly`, and output value distribution `valueDist`.
* Coordinate-chart completion `completeLaw`, pullback `coordinateBody` inside
  `TauCeti.coordinateSimplex`, and relative volume fraction `volumeFraction`.

## Source Correspondence

* `eq:Bq-def` (`all_q_standalone.tex:146-149`): `probSimplex`, `sortedAtoms`, `largestAtom`,
  `secondLargestAtom`, `smallestAtom`, `body`.
* `sec:introduction` (`all_q_standalone.tex:119-185`): `IsQuasigroupOp`,
  `IsAbsorbingZeroQuasigroupOp`, `isAbsorbingZeroQuasigroupOp_iff_restrict`, `opConv`, `addConv`,
  `mulConv`, `ReadOnceFormula`, `IsReadOncePoly`, `valueDist`.
* `prop:B-base-laws` (`all_q_standalone.tex:499-502`): `uniformLaw_mem_body`, `single_mem_body`.
* `lem:member-cap` (`all_q_standalone.tex:579-582`): `secondLargestAtom_le_capRoot`.
* `app:lean-statement` (`all_q_standalone.tex:2584-2601`): `completeLaw`, `coordinateBody`,
  `volumeFraction`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Probability simplex, sorted atoms, and the invariant body -/

/-- The probability simplex in `Q → ℝ`, realized as the weight-function image of Mathlib's
canonical `Convexity.StdSimplex ℝ Q`. -/
def probSimplex (Q : Type*) : Set (Q → ℝ) :=
  Set.range (fun s : Convexity.StdSimplex ℝ Q ↦ ⇑s.weights)

theorem probSimplex_def (Q : Type*) :
    probSimplex Q = Set.range (fun s : Convexity.StdSimplex ℝ Q ↦ ⇑s.weights) := by rfl

@[simp, grind =]
theorem mem_probSimplex_iff {Q : Type*} [Fintype Q] {μ : Q → ℝ} :
    μ ∈ probSimplex Q ↔ (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

theorem convex_probSimplex (Q : Type*) : Convex ℝ (probSimplex Q) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ Q

theorem weights_mem_probSimplex {Q : Type*} (s : Convexity.StdSimplex ℝ Q) :
    (⇑s.weights : Q → ℝ) ∈ probSimplex Q :=
  ⟨s, rfl⟩

theorem mem_Icc_of_mem_probSimplex {Q : Type*} {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (x : Q) :
    μ x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hμ with ⟨s, rfl⟩
  exact ⟨s.weights_nonneg x, s.weights_apply_le_one x⟩

theorem single_mem_probSimplex {Q : Type*} [DecidableEq Q] (a : Q) :
    Pi.single a (1 : ℝ) ∈ probSimplex Q := by
  refine ⟨Convexity.StdSimplex.single a, ?_⟩
  ext x
  simp [Convexity.StdSimplex.single, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The uniform probability law `(Fintype.card Q)⁻¹` on a finite carrier `Q`. -/
noncomputable def uniformLaw (Q : Type*) [Fintype Q] : Q → ℝ :=
  fun _ ↦ (Fintype.card Q : ℝ)⁻¹

theorem uniformLaw_def (Q : Type*) [Fintype Q] :
    uniformLaw Q = fun _ ↦ (Fintype.card Q : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem uniformLaw_apply (Q : Type*) [Fintype Q] (x : Q) :
    uniformLaw Q x = (Fintype.card Q : ℝ)⁻¹ := by rfl

theorem uniformLaw_mem_probSimplex {Q : Type*} [Fintype Q] [Nonempty Q] :
    uniformLaw Q ∈ probSimplex Q := by
  refine ⟨Convexity.StdSimplex.barycenter, ?_⟩
  ext x
  simp [uniformLaw, Convexity.StdSimplex.weights_barycenter_apply]

/-- Nonincreasing rearrangement of the values of `μ : Q → ℝ` indexed by `Fin (Fintype.card Q)`. -/
noncomputable def sortedAtoms {Q : Type*} [Fintype Q] (μ : Q → ℝ) :
    Fin (Fintype.card Q) → ℝ :=
  let e := (Fintype.equivFin Q).symm
  (μ ∘ e) ∘ Tuple.sortDesc (μ ∘ e)

theorem antitone_sortedAtoms {Q : Type*} [Fintype Q] (μ : Q → ℝ) :
    Antitone (sortedAtoms μ) :=
  Tuple.antitone_sortDesc _

theorem exists_equiv_sortedAtoms {Q : Type*} [Fintype Q] (μ : Q → ℝ) :
    ∃ σ : Fin (Fintype.card Q) ≃ Q, sortedAtoms μ = μ ∘ σ := by
  let e := (Fintype.equivFin Q).symm
  exact ⟨(Tuple.sortDesc (μ ∘ e)).trans e, rfl⟩

theorem sortedAtoms_eq_of_equiv_antitone {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (σ : Fin (Fintype.card Q) ≃ Q) (hσ : Antitone (μ ∘ σ)) :
    sortedAtoms μ = μ ∘ σ := by
  obtain ⟨τ, hτ⟩ := exists_equiv_sortedAtoms μ
  let π : Equiv.Perm (Fin (Fintype.card Q)) := σ.trans τ.symm
  have hcomp : sortedAtoms μ ∘ π = μ ∘ σ := by
    ext i
    simp [π, hτ]
  have hanti : Antitone (sortedAtoms μ ∘ Equiv.refl _) := antitone_sortedAtoms μ
  have hanti' : Antitone (sortedAtoms μ ∘ π) := by simpa [hcomp] using hσ
  have hunique := Tuple.unique_antitone hanti hanti'
  simpa [hcomp] using hunique

@[simp]
theorem sortedAtoms_comp_perm {Q : Type*} [Fintype Q] (μ : Q → ℝ) (e : Q ≃ Q) :
    sortedAtoms (μ ∘ e) = sortedAtoms μ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms (μ ∘ e)
  have hanti : Antitone (μ ∘ (σ.trans e)) := by
    have : μ ∘ (σ.trans e) = sortedAtoms (μ ∘ e) := by
      ext i; exact (congr_fun hσ i).symm
    rw [this]
    exact antitone_sortedAtoms (μ ∘ e)
  rw [sortedAtoms_eq_of_equiv_antitone (σ.trans e) hanti, hσ]
  rfl

theorem sortedAtoms_comp_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q']
    (μ : Q → ℝ) (e : Q' ≃ Q) (i : Fin (Fintype.card Q')) :
    sortedAtoms (μ ∘ e) i = sortedAtoms μ (finCongr (Fintype.card_congr e) i) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms (μ ∘ e)
  let c := finCongr (Fintype.card_congr e)
  let σ' : Fin (Fintype.card Q) ≃ Q := c.symm.trans (σ.trans e)
  have hμσ' : μ ∘ σ' = sortedAtoms (μ ∘ e) ∘ c.symm := by
    ext j
    simp [σ', hσ]
  have hanti : Antitone (μ ∘ σ') := by
    rw [hμσ']
    intro j₁ j₂ hj
    exact antitone_sortedAtoms (μ ∘ e) (by simpa [c] using hj)
  have heq := sortedAtoms_eq_of_equiv_antitone σ' hanti
  have := congr_fun heq (c i)
  simpa [σ', c, hσ] using this.symm

@[simp]
theorem sum_sortedAtoms {Q : Type*} [Fintype Q] (μ : Q → ℝ) :
    ∑ i, sortedAtoms μ i = ∑ x, μ x := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  rw [hσ]
  exact σ.sum_comp μ

theorem sortedAtoms_nonneg_of_mem_probSimplex {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (i : Fin (Fintype.card Q)) :
    0 ≤ sortedAtoms μ i := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  rw [hσ]
  exact (mem_probSimplex_iff.mp hμ).1 (σ i)

theorem sortedAtoms_mem_probSimplex_iff {Q : Type*} [Fintype Q] {μ : Q → ℝ} :
    sortedAtoms μ ∈ probSimplex (Fin (Fintype.card Q)) ↔ μ ∈ probSimplex Q := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  simp only [mem_probSimplex_iff, sum_sortedAtoms]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, h.2⟩, fun h ↦ ⟨fun i ↦ ?_, h.2⟩⟩
  · have := h.1 (σ.symm x)
    simpa [hσ] using this
  · simpa [hσ] using h.1 (σ i)

/-- Largest value of `μ : Q → ℝ` (zero when `Q` is empty). -/
noncomputable def largestAtom {Q : Type*} [Fintype Q] (μ : Q → ℝ) : ℝ :=
  if hk : 1 ≤ Fintype.card Q then sortedAtoms μ ⟨0, hk⟩ else 0

/-- Second-largest value of `μ : Q → ℝ` (zero when `Fintype.card Q < 2`). -/
noncomputable def secondLargestAtom {Q : Type*} [Fintype Q] (μ : Q → ℝ) : ℝ :=
  if hk : 2 ≤ Fintype.card Q then sortedAtoms μ ⟨1, hk⟩ else 0

/-- Smallest value of `μ : Q → ℝ` (zero when `Q` is empty). -/
noncomputable def smallestAtom {Q : Type*} [Fintype Q] (μ : Q → ℝ) : ℝ :=
  if hk : 1 ≤ Fintype.card Q then
    sortedAtoms μ ⟨Fintype.card Q - 1, Nat.sub_lt hk zero_lt_one⟩
  else 0

theorem largestAtom_eq_sortedAtoms {Q : Type*} [Fintype Q] (μ : Q → ℝ)
    (hk : 1 ≤ Fintype.card Q) :
    largestAtom μ = sortedAtoms μ ⟨0, hk⟩ := by
  simp [largestAtom, hk]

theorem secondLargestAtom_eq_sortedAtoms {Q : Type*} [Fintype Q] (μ : Q → ℝ)
    (hk : 2 ≤ Fintype.card Q) :
    secondLargestAtom μ = sortedAtoms μ ⟨1, hk⟩ := by
  simp [secondLargestAtom, hk]

theorem smallestAtom_eq_sortedAtoms {Q : Type*} [Fintype Q] (μ : Q → ℝ)
    (hk : 1 ≤ Fintype.card Q) :
    smallestAtom μ = sortedAtoms μ ⟨Fintype.card Q - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  simp [smallestAtom, hk]

@[simp]
theorem largestAtom_comp_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q']
    (μ : Q → ℝ) (e : Q' ≃ Q) :
    largestAtom (μ ∘ e) = largestAtom μ := by
  have hcard : Fintype.card Q' = Fintype.card Q := Fintype.card_congr e
  by_cases hk : 1 ≤ Fintype.card Q'
  · have hk' : 1 ≤ Fintype.card Q := hcard ▸ hk
    rw [largestAtom_eq_sortedAtoms _ hk, largestAtom_eq_sortedAtoms _ hk',
      sortedAtoms_comp_equiv μ e ⟨0, hk⟩]
    rfl
  · have hk' : ¬ 1 ≤ Fintype.card Q := hcard ▸ hk
    simp [largestAtom, hk, hk']

@[simp]
theorem secondLargestAtom_comp_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q']
    (μ : Q → ℝ) (e : Q' ≃ Q) :
    secondLargestAtom (μ ∘ e) = secondLargestAtom μ := by
  have hcard : Fintype.card Q' = Fintype.card Q := Fintype.card_congr e
  by_cases hk : 2 ≤ Fintype.card Q'
  · have hk' : 2 ≤ Fintype.card Q := hcard ▸ hk
    rw [secondLargestAtom_eq_sortedAtoms _ hk, secondLargestAtom_eq_sortedAtoms _ hk',
      sortedAtoms_comp_equiv μ e ⟨1, hk⟩]
    rfl
  · have hk' : ¬ 2 ≤ Fintype.card Q := hcard ▸ hk
    simp [secondLargestAtom, hk, hk']

@[simp]
theorem smallestAtom_comp_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q']
    (μ : Q → ℝ) (e : Q' ≃ Q) :
    smallestAtom (μ ∘ e) = smallestAtom μ := by
  have hcard : Fintype.card Q' = Fintype.card Q := Fintype.card_congr e
  by_cases hk : 1 ≤ Fintype.card Q'
  · have hk' : 1 ≤ Fintype.card Q := hcard ▸ hk
    rw [smallestAtom_eq_sortedAtoms _ hk, smallestAtom_eq_sortedAtoms _ hk',
      sortedAtoms_comp_equiv μ e ⟨Fintype.card Q' - 1, Nat.sub_lt hk zero_lt_one⟩]
    congr 1
    ext
    simp [hcard]
  · have hk' : ¬ 1 ≤ Fintype.card Q := hcard ▸ hk
    simp [smallestAtom, hk, hk']

theorem le_largestAtom {Q : Type*} [Fintype Q] (μ : Q → ℝ) (x : Q) :
    μ x ≤ largestAtom μ := by
  have hk : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  rw [largestAtom_eq_sortedAtoms μ hk]
  have hle : (⟨0, hk⟩ : Fin (Fintype.card Q)) ≤ σ.symm x := Nat.zero_le _
  have := antitone_sortedAtoms μ hle
  simpa [hσ] using this

theorem smallestAtom_le {Q : Type*} [Fintype Q] (μ : Q → ℝ) (x : Q) :
    smallestAtom μ ≤ μ x := by
  have hk : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  rw [smallestAtom_eq_sortedAtoms μ hk]
  have hle : σ.symm x ≤ ⟨Fintype.card Q - 1, Nat.sub_lt hk zero_lt_one⟩ := by
    change (σ.symm x).1 ≤ Fintype.card Q - 1
    omega
  have := antitone_sortedAtoms μ hle
  simpa [hσ] using this

theorem exists_eq_largestAtom {Q : Type*} [Fintype Q] [Nonempty Q] (μ : Q → ℝ) :
    ∃ x : Q, μ x = largestAtom μ := by
  have hk : 1 ≤ Fintype.card Q := Fintype.card_pos
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  exact ⟨σ ⟨0, hk⟩, by simp [largestAtom_eq_sortedAtoms μ hk, hσ]⟩

theorem exists_eq_smallestAtom {Q : Type*} [Fintype Q] [Nonempty Q] (μ : Q → ℝ) :
    ∃ x : Q, μ x = smallestAtom μ := by
  have hk : 1 ≤ Fintype.card Q := Fintype.card_pos
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  refine ⟨σ ⟨Fintype.card Q - 1, Nat.sub_lt hk zero_lt_one⟩, ?_⟩
  simp [smallestAtom_eq_sortedAtoms μ hk, hσ]

theorem le_smallestAtom_iff {Q : Type*} [Fintype Q] [Nonempty Q] {μ : Q → ℝ} {c : ℝ} :
    c ≤ smallestAtom μ ↔ ∀ x, c ≤ μ x := by
  refine ⟨fun hc x ↦ hc.trans (smallestAtom_le μ x), fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_eq_smallestAtom μ
  exact hx ▸ h x

theorem largestAtom_le_iff {Q : Type*} [Fintype Q] [Nonempty Q] {μ : Q → ℝ} {c : ℝ} :
    largestAtom μ ≤ c ↔ ∀ x, μ x ≤ c := by
  refine ⟨fun hc x ↦ (le_largestAtom μ x).trans hc, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_eq_largestAtom μ
  exact hx ▸ h x

theorem smallestAtom_le_secondLargestAtom {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hk : 2 ≤ Fintype.card Q) :
    smallestAtom μ ≤ secondLargestAtom μ := by
  rw [smallestAtom_eq_sortedAtoms μ (by omega), secondLargestAtom_eq_sortedAtoms μ hk]
  exact antitone_sortedAtoms μ (show (1 : ℕ) ≤ Fintype.card Q - 1 by omega)

theorem secondLargestAtom_le_largestAtom {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hk : 2 ≤ Fintype.card Q) :
    secondLargestAtom μ ≤ largestAtom μ := by
  rw [secondLargestAtom_eq_sortedAtoms μ hk, largestAtom_eq_sortedAtoms μ (by omega)]
  exact antitone_sortedAtoms μ (show (0 : ℕ) ≤ 1 by omega)

theorem secondLargestAtom_mem_Icc {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) :
    secondLargestAtom μ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold secondLargestAtom
  split_ifs with hk
  · obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
    simpa [hσ] using mem_Icc_of_mem_probSimplex hμ (σ ⟨1, hk⟩)
  · exact ⟨le_rfl, zero_le_one⟩

theorem secondLargestAtom_le_of_exists_except {Q : Type*} [Fintype Q] {μ : Q → ℝ} {B : ℝ}
    (hk : 2 ≤ Fintype.card Q) (x₀ : Q) (h : ∀ x, x ≠ x₀ → μ x ≤ B) :
    secondLargestAtom μ ≤ B := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  let i₀ : Fin (Fintype.card Q) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card Q) := ⟨1, hk⟩
  rw [secondLargestAtom_eq_sortedAtoms μ hk]
  by_cases h1 : σ i₁ = x₀
  · have h0 : σ i₀ ≠ x₀ := by
      intro h0
      have hval := congr_arg Fin.val (σ.injective (h0.trans h1.symm))
      dsimp [i₀, i₁] at hval
      omega
    calc
      sortedAtoms μ i₁ ≤ sortedAtoms μ i₀ := antitone_sortedAtoms μ (show (0 : ℕ) ≤ 1 by omega)
      _ = μ (σ i₀) := congr_fun hσ i₀
      _ ≤ B := h (σ i₀) h0
  · exact (congr_fun hσ i₁).trans_le (h (σ i₁) h1)

theorem secondLargestAtom_eq_of_top_two {Q : Type*} [Fintype Q] {μ : Q → ℝ} {x₁ x₂ : Q}
    (hk : 2 ≤ Fintype.card Q) (hne : x₁ ≠ x₂) (h12 : μ x₂ ≤ μ x₁)
    (hrest : ∀ x, x ≠ x₁ → x ≠ x₂ → μ x ≤ μ x₂) :
    secondLargestAtom μ = μ x₂ := by
  apply le_antisymm
  · refine secondLargestAtom_le_of_exists_except hk x₁ (fun x hx₁ ↦ ?_)
    by_cases hx₂ : x = x₂
    · exact hx₂ ▸ le_rfl
    · exact hrest x hx₁ hx₂
  · obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
    let j₁ := σ.symm x₁
    let j₂ := σ.symm x₂
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (σ.symm.injective h)
    have hmax : (⟨1, hk⟩ : Fin (Fintype.card Q)) ≤ max j₁ j₂ := by
      change 1 ≤ (max j₁ j₂).1
      rw [Fin.val_max]
      by_contra hlt
      have h1 : j₁.1 = 0 := by omega
      have h2 : j₂.1 = 0 := by omega
      exact hj_ne (Fin.ext (h1.trans h2.symm))
    rw [secondLargestAtom_eq_sortedAtoms μ hk]
    refine le_trans ?_ (antitone_sortedAtoms μ hmax)
    rcases le_total j₁ j₂ with hj | hj
    · rw [max_eq_right hj, hσ]
      simp [j₂]
    · rw [max_eq_left hj, hσ]
      simpa [j₁] using h12

/-- The invariant body of probability laws `μ ∈ probSimplex Q` satisfying
`psi (Fintype.card Q) (secondLargestAtom μ) ≤ smallestAtom μ`. -/
noncomputable def body (Q : Type*) [Fintype Q] : Set (Q → ℝ) :=
  {μ ∈ probSimplex Q | psi (Fintype.card Q) (secondLargestAtom μ) ≤ smallestAtom μ}

theorem body_def (Q : Type*) [Fintype Q] :
    body Q = {μ ∈ probSimplex Q | psi (Fintype.card Q) (secondLargestAtom μ) ≤ smallestAtom μ} :=
  by rfl

@[simp, grind =]
theorem mem_body_iff {Q : Type*} [Fintype Q] {μ : Q → ℝ} :
    μ ∈ body Q ↔
      μ ∈ probSimplex Q ∧ psi (Fintype.card Q) (secondLargestAtom μ) ≤ smallestAtom μ :=
  Iff.rfl

theorem mem_probSimplex_of_mem_body {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hμ : μ ∈ body Q) : μ ∈ probSimplex Q :=
  hμ.1

theorem comp_equiv_mem_body_iff {Q Q' : Type*} [Fintype Q] [Fintype Q']
    {μ : Q → ℝ} (e : Q' ≃ Q) :
    μ ∘ e ∈ body Q' ↔ μ ∈ body Q := by
  have hcard : Fintype.card Q' = Fintype.card Q := Fintype.card_congr e
  have hstd : μ ∘ e ∈ probSimplex Q' ↔ μ ∈ probSimplex Q := by
    simp only [mem_probSimplex_iff]
    refine ⟨fun h ↦ ⟨fun x ↦ ?_, ?_⟩, fun h ↦ ⟨fun y ↦ h.1 (e y), ?_⟩⟩
    · simpa using h.1 (e.symm x)
    · simpa [e.sum_comp μ] using h.2
    · simp [e.sum_comp μ, h.2]
  simp [mem_body_iff, hstd, hcard]

theorem body_preimage_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q'] (e : Q' ≃ Q) :
    (fun μ : Q → ℝ ↦ μ ∘ e) ⁻¹' body Q' = body Q := by
  ext μ
  exact comp_equiv_mem_body_iff e

theorem sortedAtoms_mem_body_iff {Q : Type*} [Fintype Q] {μ : Q → ℝ} :
    sortedAtoms μ ∈ body (Fin (Fintype.card Q)) ↔ μ ∈ body Q := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  rw [hσ, comp_equiv_mem_body_iff]

/-- The uniform probability law belongs to `body Q` whenever `2 ≤ Fintype.card Q`. -/
theorem uniformLaw_mem_body {Q : Type*} [Fintype Q] (hk : 2 ≤ Fintype.card Q) :
    uniformLaw Q ∈ body Q := by
  have hne : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  have hstd : uniformLaw Q ∈ probSimplex Q := uniformLaw_mem_probSimplex
  refine ⟨hstd, ?_⟩
  have hsec : secondLargestAtom (uniformLaw Q) = (Fintype.card Q : ℝ)⁻¹ := by
    obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms (uniformLaw Q)
    rw [secondLargestAtom_eq_sortedAtoms _ hk, hσ]
    rfl
  have hmin : smallestAtom (uniformLaw Q) = (Fintype.card Q : ℝ)⁻¹ := by
    obtain ⟨x, hx⟩ := exists_eq_smallestAtom (uniformLaw Q)
    exact hx.symm
  have ht : (Fintype.card Q : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hsec]
    exact secondLargestAtom_mem_Icc hstd
  rw [hsec, hmin]
  exact psi_le_self hk ht

/-- Every point mass `Pi.single a 1` belongs to `body Q` whenever `2 ≤ Fintype.card Q`. -/
theorem single_mem_body {Q : Type*} [Fintype Q] [DecidableEq Q]
    (hk : 2 ≤ Fintype.card Q) (a : Q) :
    Pi.single a (1 : ℝ) ∈ body Q := by
  have hstd : Pi.single a (1 : ℝ) ∈ probSimplex Q := single_mem_probSimplex a
  refine ⟨hstd, ?_⟩
  have hsec_le : secondLargestAtom (Pi.single a (1 : ℝ)) ≤ 0 :=
    secondLargestAtom_le_of_exists_except hk a (fun x hx ↦ by simp [Pi.single_eq_of_ne hx])
  have hsec_ge : 0 ≤ secondLargestAtom (Pi.single a (1 : ℝ)) :=
    (secondLargestAtom_mem_Icc hstd).1
  have hsec : secondLargestAtom (Pi.single a (1 : ℝ)) = 0 := le_antisymm hsec_le hsec_ge
  have hne : Nonempty Q := ⟨a⟩
  rw [hsec, psi_zero, le_smallestAtom_iff]
  exact (mem_probSimplex_iff.mp hstd).1

/-- For any member `μ ∈ body Q`, the largest atom is bounded above by the sharp complement of
the second-largest atom. -/
theorem largestAtom_le_sharpComp_secondLargestAtom {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ body Q) :
    largestAtom μ ≤ sharpComp (Fintype.card Q) (secondLargestAtom μ) := by
  set k := Fintype.card Q
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  let S : Finset (Fin k) := {i₀, i₁}
  have hcardS : S.card = 2 := Finset.card_pair hi_ne
  have hcardSc : Sᶜ.card = k - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hcardS]
  have hsum_split : ∑ i ∈ S, sortedAtoms μ i + ∑ i ∈ Sᶜ, sortedAtoms μ i = 1 := by
    rw [Finset.sum_add_sum_compl, sum_sortedAtoms, (mem_probSimplex_iff.mp hμ.1).2]
  have hsum_S : ∑ i ∈ S, sortedAtoms μ i = largestAtom μ + secondLargestAtom μ := by
    rw [Finset.sum_pair hi_ne, ← largestAtom_eq_sortedAtoms μ (by omega),
      ← secondLargestAtom_eq_sortedAtoms μ hk]
  have hlow : ∀ i ∈ Sᶜ, psi k (secondLargestAtom μ) ≤ sortedAtoms μ i := by
    intro i _
    obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
    exact hμ.2.trans (by simpa [hσ] using smallestAtom_le μ (σ i))
  have hsum_Sc : ((k : ℝ) - 2) * psi k (secondLargestAtom μ) ≤ ∑ i ∈ Sᶜ, sortedAtoms μ i := by
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk, Nat.cast_ofNat]
    calc
      ((k : ℝ) - 2) * psi k (secondLargestAtom μ) =
          (Sᶜ.card : ℝ) * psi k (secondLargestAtom μ) := by rw [hcardSc, hcast]
      _ = ∑ _ ∈ Sᶜ, psi k (secondLargestAtom μ) := by simp
      _ ≤ ∑ i ∈ Sᶜ, sortedAtoms μ i := Finset.sum_le_sum hlow
  rw [sharpComp_eq]
  linarith

/-- Member-cap lemma: every `μ ∈ body Q` satisfies `secondLargestAtom μ ≤ capRoot (card Q)`. -/
theorem secondLargestAtom_le_capRoot {Q : Type*} [Fintype Q] {μ : Q → ℝ}
    (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ body Q) :
    secondLargestAtom μ ≤ capRoot (Fintype.card Q) := by
  rw [le_capRoot_iff hk (secondLargestAtom_mem_Icc hμ.1)]
  have h1 := secondLargestAtom_le_largestAtom (μ := μ) hk
  have h2 := largestAtom_le_sharpComp_secondLargestAtom hk hμ
  have hsum := capFunc_add_sharpComp (Fintype.card Q) (secondLargestAtom μ)
  linarith

/-! ## Quasigroup operations, convolutions, read-once formulas, and relative volume -/

/-- A binary operation on `Q` is a quasigroup operation when every left and right translation
is bijective. -/
def IsQuasigroupOp {Q : Type*} (op : Q → Q → Q) : Prop :=
  (∀ a, Function.Bijective (op a)) ∧ (∀ a, Function.Bijective (fun x ↦ op x a))

theorem isQuasigroupOp_def {Q : Type*} :
    IsQuasigroupOp (Q := Q) =
      fun op ↦ (∀ a, Function.Bijective (op a)) ∧ (∀ a, Function.Bijective (fun x ↦ op x a)) :=
  by rfl

@[simp, grind =]
theorem isQuasigroupOp_iff {Q : Type*} {op : Q → Q → Q} :
    IsQuasigroupOp op ↔
      (∀ a, Function.Bijective (op a)) ∧ (∀ a, Function.Bijective (fun x ↦ op x a)) :=
  Iff.rfl

theorem Quasigroup.isQuasigroupOp (Q : Type*) [_root_.Quasigroup Q] :
    IsQuasigroupOp ((· * ·) : Q → Q → Q) :=
  ⟨fun a ↦ (_root_.Quasigroup.leftMulPerm a).bijective,
    fun a ↦ (_root_.Quasigroup.rightMulPerm a).bijective⟩

theorem AddGroup.isQuasigroupOp (G : Type*) [_root_.AddGroup G] :
    IsQuasigroupOp ((· + ·) : G → G → G) :=
  ⟨fun a ↦ (Equiv.addLeft a).bijective, fun a ↦ (Equiv.addRight a).bijective⟩

theorem Group.isQuasigroupOp (G : Type*) [_root_.Group G] :
    IsQuasigroupOp ((· * ·) : G → G → G) :=
  ⟨fun a ↦ (Equiv.mulLeft a).bijective, fun a ↦ (Equiv.mulRight a).bijective⟩

/-- A binary operation on `Q` with distinguished element `z₀` is an absorbing-zero quasigroup
operation when `z₀` absorbs on both sides and left/right translations by elements `a ≠ z₀` are
injective on `Q`. -/
def IsAbsorbingZeroQuasigroupOp {Q : Type*} (z₀ : Q) (op : Q → Q → Q) : Prop :=
  (∀ x, op z₀ x = z₀) ∧ (∀ x, op x z₀ = z₀) ∧
    (∀ a, a ≠ z₀ → Function.Injective (op a)) ∧
    (∀ a, a ≠ z₀ → Function.Injective (fun x ↦ op x a))

theorem isAbsorbingZeroQuasigroupOp_def {Q : Type*} :
    IsAbsorbingZeroQuasigroupOp (Q := Q) =
      fun z₀ op ↦ (∀ x, op z₀ x = z₀) ∧ (∀ x, op x z₀ = z₀) ∧
        (∀ a, a ≠ z₀ → Function.Injective (op a)) ∧
        (∀ a, a ≠ z₀ → Function.Injective (fun x ↦ op x a)) :=
  by rfl

@[simp, grind =]
theorem isAbsorbingZeroQuasigroupOp_iff {Q : Type*} {z₀ : Q} {op : Q → Q → Q} :
    IsAbsorbingZeroQuasigroupOp z₀ op ↔
      (∀ x, op z₀ x = z₀) ∧ (∀ x, op x z₀ = z₀) ∧
        (∀ a, a ≠ z₀ → Function.Injective (op a)) ∧
        (∀ a, a ≠ z₀ → Function.Injective (fun x ↦ op x a)) :=
  Iff.rfl

theorem GroupWithZero.isAbsorbingZeroQuasigroupOp (G₀ : Type*) [_root_.GroupWithZero G₀] :
    IsAbsorbingZeroQuasigroupOp (0 : G₀) (· * ·) :=
  ⟨zero_mul, mul_zero, fun _ ha ↦ mul_right_injective₀ ha, fun _ ha ↦ mul_left_injective₀ ha⟩

theorem IsAbsorbingZeroQuasigroupOp.ne_zero {Q : Type*} {z₀ : Q} {op : Q → Q → Q}
    (h : IsAbsorbingZeroQuasigroupOp z₀ op) {x y : Q} (hx : x ≠ z₀) (hy : y ≠ z₀) :
    op x y ≠ z₀ := by
  rcases h with ⟨_, hz_right, hinj_left, _⟩
  intro hxy
  exact hy (hinj_left x hx (hxy.trans (hz_right x).symm))

theorem IsAbsorbingZeroQuasigroupOp.eq_zero_iff {Q : Type*} {z₀ : Q} {op : Q → Q → Q}
    (h : IsAbsorbingZeroQuasigroupOp z₀ op) {x y : Q} :
    op x y = z₀ ↔ x = z₀ ∨ y = z₀ := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    exact h.ne_zero hne.1 hne.2 hxy
  · rintro (rfl | rfl)
    · exact h.1 y
    · exact h.2.1 x

/-- On a finite carrier, an absorbing-zero quasigroup operation is equivalent to two-sided
absorption at `z₀` together with closure of `{x : Q // x ≠ z₀}` and the quasigroup property of
the induced operation on `{x : Q // x ≠ z₀}`. -/
theorem isAbsorbingZeroQuasigroupOp_iff_restrict {Q : Type*} [Finite Q]
    (z₀ : Q) (op : Q → Q → Q) :
    IsAbsorbingZeroQuasigroupOp z₀ op ↔
      (∀ x, op z₀ x = z₀) ∧ (∀ x, op x z₀ = z₀) ∧
        ∃ hclosed : ∀ ⦃x y⦄, x ≠ z₀ → y ≠ z₀ → op x y ≠ z₀,
          IsQuasigroupOp (fun a b : {x : Q // x ≠ z₀} ↦ ⟨op a.1 b.1, hclosed a.2 b.2⟩) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun _ _ hx hy ↦ h.ne_zero hx hy, ?_⟩, ?_⟩
  · refine ⟨fun a ↦ Finite.injective_iff_bijective.mp fun b₁ b₂ hb ↦ ?_,
      fun a ↦ Finite.injective_iff_bijective.mp fun b₁ b₂ hb ↦ ?_⟩
    · exact Subtype.ext (h.2.2.1 a.1 a.2 (congr_arg Subtype.val hb))
    · exact Subtype.ext (h.2.2.2 a.1 a.2 (congr_arg Subtype.val hb))
  · rintro ⟨hz_left, hz_right, hclosed, hq_left, hq_right⟩
    let rop : {u : Q // u ≠ z₀} → {u : Q // u ≠ z₀} → {u : Q // u ≠ z₀} :=
      fun a b ↦ ⟨op a.1 b.1, hclosed a.2 b.2⟩
    refine ⟨hz_left, hz_right, fun a ha x y hxy ↦ ?_, fun a ha x y hxy ↦ ?_⟩
    · by_cases hx : x = z₀ <;> by_cases hy : y = z₀
      · rw [hx, hy]
      · exfalso
        rw [hx, hz_right] at hxy
        exact hclosed ha hy hxy.symm
      · exfalso
        rw [hy, hz_right] at hxy
        exact hclosed ha hx hxy
      · have hsub : rop ⟨a, ha⟩ ⟨x, hx⟩ = rop ⟨a, ha⟩ ⟨y, hy⟩ := Subtype.ext hxy
        exact congr_arg Subtype.val ((hq_left ⟨a, ha⟩).injective hsub)
    · dsimp only at hxy
      by_cases hx : x = z₀ <;> by_cases hy : y = z₀
      · rw [hx, hy]
      · exfalso
        rw [hx, hz_left] at hxy
        exact hclosed hy ha hxy.symm
      · exfalso
        rw [hy, hz_left] at hxy
        exact hclosed hx ha hxy
      · have hsub : rop ⟨x, hx⟩ ⟨a, ha⟩ = rop ⟨y, hy⟩ ⟨a, ha⟩ := Subtype.ext hxy
        exact congr_arg Subtype.val ((hq_right ⟨a, ha⟩).injective hsub)

/-- Fiber convolution of two real-valued distributions on a finite carrier `Q` with respect to
an arbitrary binary operation `op`. -/
noncomputable def opConv {Q : Type*} [Fintype Q] (op : Q → Q → Q)
    (μ ν : Q → ℝ) : Q → ℝ :=
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  fun z ↦ ∑ x : Q, ∑ y : Q, if op x y = z then μ x * ν y else 0

@[simp]
theorem opConv_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (op : Q → Q → Q) (μ ν : Q → ℝ) (z : Q) :
    opConv op μ ν z = ∑ x : Q, ∑ y : Q, if op x y = z then μ x * ν y else 0 := by
  simp only [opConv]
  congr with x
  congr with y
  congr

/-- Additive convolution on a finite carrier equipped with `+`. -/
noncomputable def addConv {Q : Type*} [Fintype Q] [Add Q] (μ ν : Q → ℝ) : Q → ℝ :=
  opConv (· + ·) μ ν

theorem addConv_def {Q : Type*} [Fintype Q] [Add Q] :
    addConv (Q := Q) = opConv (· + ·) := by rfl

@[simp]
theorem addConv_apply {Q : Type*} [Fintype Q] [Add Q] [DecidableEq Q]
    (μ ν : Q → ℝ) (z : Q) :
    addConv μ ν z = ∑ x : Q, ∑ y : Q, if x + y = z then μ x * ν y else 0 :=
  opConv_apply (· + ·) μ ν z

/-- Multiplicative convolution on a finite carrier equipped with `*`. -/
noncomputable def mulConv {Q : Type*} [Fintype Q] [Mul Q] (μ ν : Q → ℝ) : Q → ℝ :=
  opConv (· * ·) μ ν

theorem mulConv_def {Q : Type*} [Fintype Q] [Mul Q] :
    mulConv (Q := Q) = opConv (· * ·) := by rfl

@[simp]
theorem mulConv_apply {Q : Type*} [Fintype Q] [Mul Q] [DecidableEq Q]
    (μ ν : Q → ℝ) (z : Q) :
    mulConv μ ν z = ∑ x : Q, ∑ y : Q, if x * y = z then μ x * ν y else 0 :=
  opConv_apply (· * ·) μ ν z

theorem opConv_mem_probSimplex {Q : Type*} [Fintype Q] (op : Q → Q → Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    opConv op μ ν ∈ probSimplex Q := by
  classical
  rcases mem_probSimplex_iff.mp hμ with ⟨hμ_nn, hμ_sum⟩
  rcases mem_probSimplex_iff.mp hν with ⟨hν_nn, hν_sum⟩
  rw [mem_probSimplex_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [opConv_apply]
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hμ_nn x) (hν_nn y)
    · exact le_rfl
  · simp only [opConv_apply]
    calc
      ∑ z : Q, ∑ x : Q, ∑ y : Q, (if op x y = z then μ x * ν y else 0) =
          ∑ x : Q, ∑ y : Q, ∑ z : Q, (if op x y = z then μ x * ν y else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x : Q, ∑ y : Q, μ x * ν y := by simp
      _ = (∑ x : Q, μ x) * (∑ y : Q, ν y) := by rw [Finset.sum_mul_sum]
      _ = 1 := by rw [hμ_sum, hν_sum, mul_one]

/-- Algebraic formula trees with constants in `R`, variables in `σ`, addition gates, and
multiplication gates. -/
inductive ReadOnceFormula (σ R : Type*) : Type _
  | const (c : R) : ReadOnceFormula σ R
  | var (i : σ) : ReadOnceFormula σ R
  | add (f g : ReadOnceFormula σ R) : ReadOnceFormula σ R
  | mul (f g : ReadOnceFormula σ R) : ReadOnceFormula σ R

/-- Set of variable indices occurring in an algebraic formula tree. -/
def ReadOnceFormula.vars {σ R : Type*} : ReadOnceFormula σ R → Set σ
  | .const _ => ∅
  | .var i => {i}
  | .add f g => f.vars ∪ g.vars
  | .mul f g => f.vars ∪ g.vars

@[simp, grind =] theorem ReadOnceFormula.vars_const {σ R : Type*} (c : R) :
    (ReadOnceFormula.const (σ := σ) c).vars = ∅ := by rfl

@[simp, grind =] theorem ReadOnceFormula.vars_var {σ R : Type*} (i : σ) :
    (ReadOnceFormula.var (R := R) i).vars = {i} := by rfl

@[simp, grind =] theorem ReadOnceFormula.vars_add {σ R : Type*} (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.add f g).vars = f.vars ∪ g.vars := by rfl

@[simp, grind =] theorem ReadOnceFormula.vars_mul {σ R : Type*} (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.mul f g).vars = f.vars ∪ g.vars := by rfl

/-- Read-once predicate on formula trees: every binary gate combines variable-disjoint
subtrees. -/
def ReadOnceFormula.IsReadOnce {σ R : Type*} : ReadOnceFormula σ R → Prop
  | .const _ => True
  | .var _ => True
  | .add f g => f.IsReadOnce ∧ g.IsReadOnce ∧ Disjoint f.vars g.vars
  | .mul f g => f.IsReadOnce ∧ g.IsReadOnce ∧ Disjoint f.vars g.vars

@[simp] theorem ReadOnceFormula.isReadOnce_const {σ R : Type*} (c : R) :
    (ReadOnceFormula.const (σ := σ) c).IsReadOnce := trivial

@[simp] theorem ReadOnceFormula.isReadOnce_var {σ R : Type*} (i : σ) :
    (ReadOnceFormula.var (R := R) i).IsReadOnce := trivial

@[simp, grind =] theorem ReadOnceFormula.isReadOnce_add {σ R : Type*}
    (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.add f g).IsReadOnce ↔
      f.IsReadOnce ∧ g.IsReadOnce ∧ Disjoint f.vars g.vars := Iff.rfl

@[simp, grind =] theorem ReadOnceFormula.isReadOnce_mul {σ R : Type*}
    (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.mul f g).IsReadOnce ↔
      f.IsReadOnce ∧ g.IsReadOnce ∧ Disjoint f.vars g.vars := Iff.rfl

/-- Evaluation of an algebraic formula tree on an assignment `x : σ → R`. -/
def ReadOnceFormula.eval {σ R : Type*} [Add R] [Mul R] (x : σ → R) :
    ReadOnceFormula σ R → R
  | .const c => c
  | .var i => x i
  | .add f g => f.eval x + g.eval x
  | .mul f g => f.eval x * g.eval x

@[simp, grind =] theorem ReadOnceFormula.eval_const {σ R : Type*} [Add R] [Mul R]
    (x : σ → R) (c : R) : (ReadOnceFormula.const c).eval x = c := by rfl

@[simp, grind =] theorem ReadOnceFormula.eval_var {σ R : Type*} [Add R] [Mul R]
    (x : σ → R) (i : σ) : (ReadOnceFormula.var i).eval x = x i := by rfl

@[simp, grind =] theorem ReadOnceFormula.eval_add {σ R : Type*} [Add R] [Mul R] (x : σ → R)
    (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.add f g).eval x = f.eval x + g.eval x := by rfl

@[simp, grind =] theorem ReadOnceFormula.eval_mul {σ R : Type*} [Add R] [Mul R] (x : σ → R)
    (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.mul f g).eval x = f.eval x * g.eval x := by rfl

/-- Multivariate polynomial represented by an algebraic formula tree. -/
noncomputable def ReadOnceFormula.toMvPolynomial {σ R : Type*} [CommSemiring R] :
    ReadOnceFormula σ R → MvPolynomial σ R
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .add f g => f.toMvPolynomial + g.toMvPolynomial
  | .mul f g => f.toMvPolynomial * g.toMvPolynomial

@[simp, grind =] theorem ReadOnceFormula.toMvPolynomial_const {σ R : Type*} [CommSemiring R]
    (c : R) : (ReadOnceFormula.const (σ := σ) c).toMvPolynomial = MvPolynomial.C c := by rfl

@[simp, grind =] theorem ReadOnceFormula.toMvPolynomial_var {σ R : Type*} [CommSemiring R]
    (i : σ) : (ReadOnceFormula.var (R := R) i).toMvPolynomial = MvPolynomial.X i := by rfl

@[simp, grind =] theorem ReadOnceFormula.toMvPolynomial_add {σ R : Type*} [CommSemiring R]
    (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.add f g).toMvPolynomial = f.toMvPolynomial + g.toMvPolynomial := by rfl

@[simp, grind =] theorem ReadOnceFormula.toMvPolynomial_mul {σ R : Type*} [CommSemiring R]
    (f g : ReadOnceFormula σ R) :
    (ReadOnceFormula.mul f g).toMvPolynomial = f.toMvPolynomial * g.toMvPolynomial := by rfl

@[simp, grind =]
theorem ReadOnceFormula.eval_toMvPolynomial {σ R : Type*} [CommSemiring R]
    (f : ReadOnceFormula σ R) (x : σ → R) :
    MvPolynomial.eval x f.toMvPolynomial = f.eval x := by
  induction f with
  | const c => simp
  | var i => simp
  | add f g ihf ihg => simp [ihf, ihg]
  | mul f g ihf ihg => simp [ihf, ihg]

theorem ReadOnceFormula.coe_vars_toMvPolynomial_subset {σ R : Type*} [CommSemiring R]
    (f : ReadOnceFormula σ R) :
    (f.toMvPolynomial.vars : Set σ) ⊆ f.vars := by
  classical
  induction f with
  | const c => simp
  | var i =>
    rcases subsingleton_or_nontrivial R with hR | hR
    · have h0 : (MvPolynomial.X i : MvPolynomial σ R) = 0 := Subsingleton.elim _ _
      simp [h0]
    · simp [MvPolynomial.vars_X]
  | add f g ihf ihg =>
    rw [toMvPolynomial_add, vars_add]
    exact (Finset.coe_subset.mpr
      (MvPolynomial.vars_add_subset f.toMvPolynomial g.toMvPolynomial)).trans
      ((Finset.coe_union _ _).subset.trans (Set.union_subset_union ihf ihg))
  | mul f g ihf ihg =>
    rw [toMvPolynomial_mul, vars_mul]
    exact (Finset.coe_subset.mpr
      (MvPolynomial.vars_mul f.toMvPolynomial g.toMvPolynomial)).trans
      ((Finset.coe_union _ _).subset.trans (Set.union_subset_union ihf ihg))

/-- Inductive class of read-once multivariate polynomials built from constants and variables by
variable-disjoint sums and products. -/
inductive IsReadOncePoly {σ R : Type*} [CommSemiring R] : MvPolynomial σ R → Prop
  | const (c : R) : IsReadOncePoly (MvPolynomial.C c)
  | var (i : σ) : IsReadOncePoly (MvPolynomial.X i)
  | add {p q : MvPolynomial σ R} :
      IsReadOncePoly p → IsReadOncePoly q → Disjoint p.vars q.vars → IsReadOncePoly (p + q)
  | mul {p q : MvPolynomial σ R} :
      IsReadOncePoly p → IsReadOncePoly q → Disjoint p.vars q.vars → IsReadOncePoly (p * q)

theorem ReadOnceFormula.isReadOncePoly_toMvPolynomial {σ R : Type*} [CommSemiring R]
    {f : ReadOnceFormula σ R} (hf : f.IsReadOnce) :
    IsReadOncePoly f.toMvPolynomial := by
  induction f with
  | const c => exact IsReadOncePoly.const c
  | var i => exact IsReadOncePoly.var i
  | add f g ihf ihg =>
    rcases hf with ⟨hf, hg, hdisj⟩
    refine IsReadOncePoly.add (ihf hf) (ihg hg) (Finset.disjoint_coe.mp ?_)
    exact hdisj.mono f.coe_vars_toMvPolynomial_subset g.coe_vars_toMvPolynomial_subset
  | mul f g ihf ihg =>
    rcases hf with ⟨hf, hg, hdisj⟩
    refine IsReadOncePoly.mul (ihf hf) (ihg hg) (Finset.disjoint_coe.mp ?_)
    exact hdisj.mono f.coe_vars_toMvPolynomial_subset g.coe_vars_toMvPolynomial_subset

/-- Output value distribution of `f : Ω → Q` under the uniform distribution on a finite sample
space `Ω`. -/
noncomputable def valueDist {Ω Q : Type*} [Fintype Ω] (f : Ω → Q) : Q → ℝ :=
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  fun z ↦ ((Finset.univ.filter (fun ω ↦ f ω = z)).card : ℝ) / (Fintype.card Ω : ℝ)

@[simp]
theorem valueDist_apply {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (f : Ω → Q) (z : Q) :
    valueDist f z =
      ((Finset.univ.filter (fun ω ↦ f ω = z)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  simp only [valueDist]
  have hfilt :
      @Finset.filter Ω (fun ω ↦ f ω = z)
        (fun a ↦ Classical.typeDecidableEq Q (f a) z) Finset.univ =
      Finset.univ.filter (fun ω ↦ f ω = z) := by
    ext ω
    simp
  rw [hfilt]

theorem valueDist_mem_probSimplex {Ω Q : Type*} [Fintype Ω] [Nonempty Ω] [Finite Q]
    (f : Ω → Q) :
    valueDist f ∈ probSimplex Q := by
  classical
  let _ := Fintype.ofFinite Q
  rw [mem_probSimplex_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [valueDist_apply]
    positivity
  · simp only [valueDist_apply, ← Finset.sum_div]
    have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_nat :
        ∑ z : Q, (Finset.univ.filter (fun ω : Ω ↦ f ω = z)).card = Fintype.card Ω := by
      simpa [Finset.card_univ] using
        (Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset Q))
          (f := f) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hsum :
        ∑ z : Q, ((Finset.univ.filter (fun ω : Ω ↦ f ω = z)).card : ℝ) = Fintype.card Ω := by
      exact_mod_cast hsum_nat
    rw [hsum, div_self hcard_ne]

/-- Standard affine completion restoring the omitted `0`-th atom `1 - ∑ i, x i` on
`Fin (m + 2)`. -/
def completeLaw (m : ℕ) (x : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cases (1 - ∑ i, x i) x

theorem completeLaw_def (m : ℕ) :
    completeLaw m = fun x : Fin (m + 1) → ℝ ↦ Fin.cases (1 - ∑ i, x i) x := by rfl

@[simp, grind =]
theorem completeLaw_zero (m : ℕ) (x : Fin (m + 1) → ℝ) :
    completeLaw m x 0 = 1 - ∑ i, x i :=
  Fin.cases_zero

@[simp, grind =]
theorem completeLaw_succ (m : ℕ) (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    completeLaw m x i.succ = x i :=
  Fin.cases_succ i

@[simp]
theorem sum_completeLaw (m : ℕ) (x : Fin (m + 1) → ℝ) :
    ∑ i, completeLaw m x i = 1 := by
  rw [Fin.sum_univ_succ, completeLaw_zero]
  simp [completeLaw_succ]

theorem completeLaw_mem_probSimplex_iff (m : ℕ) (x : Fin (m + 1) → ℝ) :
    completeLaw m x ∈ probSimplex (Fin (m + 2)) ↔
      x ∈ TauCeti.coordinateSimplex (Fin (m + 1)) := by
  rw [mem_probSimplex_iff, TauCeti.mem_coordinateSimplex]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩,
    fun h ↦ ⟨Fin.forall_fin_succ.mpr ⟨?_, ?_⟩, sum_completeLaw m x⟩⟩
  · simpa using h.1 i.succ
  · have h0 := h.1 0
    rw [completeLaw_zero] at h0
    linarith
  · rw [completeLaw_zero]
    linarith [h.2]
  · intro i
    simpa using h.1 i

@[simp]
theorem preimage_completeLaw_probSimplex (m : ℕ) :
    completeLaw m ⁻¹' probSimplex (Fin (m + 2)) =
      TauCeti.coordinateSimplex (Fin (m + 1)) := by
  ext x
  exact completeLaw_mem_probSimplex_iff m x

/-- Pullback of `body (Fin (m + 2))` to the coordinate chart `Fin (m + 1) → ℝ`. -/
noncomputable def coordinateBody (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  completeLaw m ⁻¹' body (Fin (m + 2))

theorem coordinateBody_def (m : ℕ) :
    coordinateBody m = completeLaw m ⁻¹' body (Fin (m + 2)) := by rfl

@[simp, grind =]
theorem mem_coordinateBody_iff (m : ℕ) (x : Fin (m + 1) → ℝ) :
    x ∈ coordinateBody m ↔ completeLaw m x ∈ body (Fin (m + 2)) := Iff.rfl

theorem coordinateBody_subset_coordinateSimplex (m : ℕ) :
    coordinateBody m ⊆ TauCeti.coordinateSimplex (Fin (m + 1)) := by
  intro x hx
  exact (completeLaw_mem_probSimplex_iff m x).mp hx.1

/-- Normalized relative Lebesgue volume of `body (Fin (m + 2))` inside the standard
`(m + 1)`-dimensional coordinate simplex. -/
noncomputable def volumeFraction (m : ℕ) : ℝ :=
  MeasureTheory.volume.real (coordinateBody m) /
    MeasureTheory.volume.real (TauCeti.coordinateSimplex (Fin (m + 1)))

theorem volumeFraction_def (m : ℕ) :
    volumeFraction m =
      MeasureTheory.volume.real (coordinateBody m) /
        MeasureTheory.volume.real (TauCeti.coordinateSimplex (Fin (m + 1))) := by rfl

end Papers.arxiv_2608_00081

end
