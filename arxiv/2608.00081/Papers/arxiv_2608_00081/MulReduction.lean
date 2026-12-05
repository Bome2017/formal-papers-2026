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

public import Papers.arxiv_2608_00081.Defs
import Papers.arxiv_2608_00081.AdditionGate

/-!
# Multiplicative Structural Reduction (`arXiv:2608.00081v1`)

This module develops the structural reduction of absorbing-zero quasigroup convolution on finite
carriers of cardinality at least `4` for Alexey Yashunsky and Dmitrii Tabalin, *Value distributions
for read-once polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* Nonzero block mass `nonzeroMass`, sorted nonzero block `sortedNonzeroBlock`, sorted residual
  block `sortedResidualBlock`, residual total `residualTotal`, common nonzero baseline
  `mulBaseline`, and sorted nonzero pairings `mulAntiAligned`, `mulAligned`, and `mulRunnerUp`.
* Product zero atom identity `opConv_zero_eq` and restricted quasigroup convolution decomposition
  `opConv_ne_zero_eq_mulBaseline_add` on `{x : Q // x ≠ z₀}`.
* The K/D dichotomy predicates `IsKType` and `IsDType`, their floor and residual consequences on
  `body Q`, and preservation of K-type dominance `isKType_opConv_of_left` and
  `isKType_opConv_of_right`.
* Multiplicative rearrangement `mul_rearrangement`, multiplicative runner-up pairing cap
  `mulRunnerUp_le_capRoot`, and D×D baseline inequalities `psi_opConv_zero_le_mulBaseline`,
  `mulBaseline_le_mulAntiAligned`, `mulBaseline_le_opConv_zero`, and `dd_baseline_bounds`.

## Source Correspondence

* `eq:floor-residual-one`, `eq:mul-baseline`, `eq:nonzero-convolution`
  (`all_q_standalone.tex:958-980`): `nonzeroMass`, `sortedNonzeroBlock`, `sortedResidualBlock`,
  `residualTotal`, `mulBaseline`, `opConv_zero_eq`, `opConv_ne_zero_eq_mulBaseline_add`.
* `eq:KD-dichotomy`, `eq:mul-AC`, `eq:mul-B` (`all_q_standalone.tex:984-1015`): `IsKType`,
  `IsDType`, `isKType_opConv_of_left`, `isKType_opConv_of_right`, `mulAntiAligned`, `mulAligned`,
  `mulRunnerUp`.
* `lem:mul-rearrangement` (`all_q_standalone.tex:1017-1027`): `mul_rearrangement`.
* `lem:mul-pairing-cap` (`all_q_standalone.tex:1042-1045`): `mulRunnerUp_le_capRoot`.
* `eq:DD-baseline`, `eq:z-ge-c` (`all_q_standalone.tex:1070-1085`):
  `psi_opConv_zero_le_mulBaseline`, `mulBaseline_le_mulAntiAligned`, `mulBaseline_le_opConv_zero`,
  `dd_baseline_bounds`.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators

/-! ## Zero/nonzero block decomposition, residuals, baseline, and pairings -/

/-- Total mass `1 - μ z₀` outside the distinguished zero element `z₀`. -/
def nonzeroMass {Q : Type*} (z₀ : Q) (μ : Q → ℝ) : ℝ :=
  1 - μ z₀

theorem nonzeroMass_def {Q : Type*} (z₀ : Q) :
    nonzeroMass z₀ = fun μ : Q → ℝ ↦ 1 - μ z₀ := by rfl

@[simp, grind =]
theorem nonzeroMass_apply {Q : Type*} (z₀ : Q) (μ : Q → ℝ) :
    nonzeroMass z₀ μ = 1 - μ z₀ := by rfl

theorem nonzeroMass_mem_Icc {Q : Type*} {z₀ : Q} {μ : Q → ℝ} (hμ : μ ∈ probSimplex Q) :
    nonzeroMass z₀ μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hz := mem_Icc_of_mem_probSimplex hμ z₀
  rw [nonzeroMass_apply]
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

private lemma card_subtype_ne {Q : Type*} [Fintype Q] [DecidableEq Q] (z₀ : Q) :
    Fintype.card {x : Q // x ≠ z₀} = Fintype.card Q - 1 := by
  have hc := Fintype.card_subtype_compl (fun x : Q ↦ x = z₀)
  have h1 : Fintype.card {x : Q // x = z₀} = 1 := Fintype.card_unique
  rw [h1] at hc
  exact hc

@[instance_reducible]
private noncomputable def fintypeSubtypeNe {Q : Type*} [Fintype Q] (z₀ : Q) :
    Fintype {x : Q // x ≠ z₀} :=
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  inferInstance

private lemma card_fintypeSubtypeNe {Q : Type*} [Fintype Q] (z₀ : Q) :
    @Fintype.card {x : Q // x ≠ z₀} (fintypeSubtypeNe z₀) = Fintype.card Q - 1 := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  exact card_subtype_ne z₀

/-- Nonincreasing rearrangement of the restriction of `μ : Q → ℝ` to `{x : Q // x ≠ z₀}`,
indexed by `Fin (Fintype.card Q - 1)`. -/
noncomputable def sortedNonzeroBlock {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    Fin (Fintype.card Q - 1) → ℝ :=
  fun i ↦ @sortedAtoms {x : Q // x ≠ z₀} (fintypeSubtypeNe z₀) (fun u ↦ μ u.1)
    ((finCongr (card_fintypeSubtypeNe z₀)).symm i)

theorem antitone_sortedNonzeroBlock {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    Antitone (sortedNonzeroBlock z₀ μ) := fun i j hij ↦
  @antitone_sortedAtoms {x : Q // x ≠ z₀} (fintypeSubtypeNe z₀) (fun u ↦ μ u.1)
    ((finCongr (card_fintypeSubtypeNe z₀)).symm i)
    ((finCongr (card_fintypeSubtypeNe z₀)).symm j)
    (by simpa using hij)

theorem exists_equiv_sortedNonzeroBlock {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    ∃ σ : Fin (Fintype.card Q - 1) ≃ {x : Q // x ≠ z₀},
      ∀ i, sortedNonzeroBlock z₀ μ i = μ (σ i).1 := by
  obtain ⟨τ, hτ⟩ :=
    @exists_equiv_sortedAtoms {x : Q // x ≠ z₀} (fintypeSubtypeNe z₀) (fun u ↦ μ u.1)
  refine ⟨(finCongr (card_fintypeSubtypeNe z₀)).symm.trans τ, fun i ↦ ?_⟩
  have h := congr_fun hτ ((finCongr (card_fintypeSubtypeNe z₀)).symm i)
  simpa [sortedNonzeroBlock] using h

theorem sortedNonzeroBlock_eq_of_equiv_antitone {Q : Type*} [Fintype Q] {z₀ : Q} {μ : Q → ℝ}
    (σ : Fin (Fintype.card Q - 1) ≃ {x : Q // x ≠ z₀})
    (hσ : Antitone (fun i ↦ μ (σ i).1)) :
    sortedNonzeroBlock z₀ μ = fun i ↦ μ (σ i).1 := by
  obtain ⟨τ, hτ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  let π : Equiv.Perm (Fin (Fintype.card Q - 1)) := σ.trans τ.symm
  have hcomp : sortedNonzeroBlock z₀ μ ∘ π = fun i ↦ μ (σ i).1 := by
    ext i; simp [π, hτ]
  have hanti : Antitone (sortedNonzeroBlock z₀ μ ∘ Equiv.refl _) :=
    antitone_sortedNonzeroBlock z₀ μ
  have hanti' : Antitone (sortedNonzeroBlock z₀ μ ∘ π) := by simpa [hcomp] using hσ
  have hunique := Tuple.unique_antitone hanti hanti'
  simpa [hcomp] using hunique

private lemma sortedNonzeroBlock_eq_sortedAtoms {Q : Type*} [Fintype Q] [DecidableEq Q]
    (z₀ : Q) (μ : Q → ℝ) (i : Fin (Fintype.card Q - 1)) :
    sortedNonzeroBlock z₀ μ i =
      sortedAtoms (fun u : {x : Q // x ≠ z₀} ↦ μ u.1)
        ((finCongr (card_subtype_ne z₀)).symm i) := by
  obtain ⟨τ, hτ⟩ := exists_equiv_sortedAtoms (fun u : {x : Q // x ≠ z₀} ↦ μ u.1)
  let c := (finCongr (card_subtype_ne z₀)).symm
  let σ : Fin (Fintype.card Q - 1) ≃ {x : Q // x ≠ z₀} := c.trans τ
  have hval : ∀ j, μ (σ j).1 = sortedAtoms (fun u : {x : Q // x ≠ z₀} ↦ μ u.1) (c j) :=
    fun j ↦ (congr_fun hτ (c j)).symm
  have hanti : Antitone (fun j ↦ μ (σ j).1) := fun j₁ j₂ hj ↦ by
    dsimp only
    rw [hval j₁, hval j₂]
    exact antitone_sortedAtoms _ (by simpa [c] using hj)
  rw [sortedNonzeroBlock_eq_of_equiv_antitone σ hanti]
  exact hval i

private lemma sum_subtype_ne_eq {Q : Type*} [Fintype Q] [DecidableEq Q] (z₀ : Q) (f : Q → ℝ) :
    (∑ u : {x : Q // x ≠ z₀}, f u.1) = (∑ x : Q, f x) - f z₀ := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x : Q ↦ x ≠ z₀) f
  have hcompl : (∑ u : {x : Q // ¬ x ≠ z₀}, f u.1) = f z₀ := by
    let e : {x : Q // ¬ x ≠ z₀} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨z₀, not_not.mpr rfl⟩
        left_inv := fun u ↦ Subtype.ext (not_not.mp u.2).symm
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp (fun u : {x : Q // ¬ x ≠ z₀} ↦ f u.1)]
    simp [e]
  linarith

@[simp]
theorem sum_sortedNonzeroBlock {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    ∑ i, sortedNonzeroBlock z₀ μ i = (∑ x : Q, μ x) - μ z₀ := by
  classical
  have hsum :
      ∑ i, sortedNonzeroBlock z₀ μ i =
        ∑ j, sortedAtoms (fun u : {x : Q // x ≠ z₀} ↦ μ u.1) j := by
    simp_rw [sortedNonzeroBlock_eq_sortedAtoms z₀ μ]
    exact Equiv.sum_comp (finCongr (card_subtype_ne z₀)).symm _
  rw [hsum, sum_sortedAtoms, sum_subtype_ne_eq]

theorem sum_sortedNonzeroBlock_eq_nonzeroMass {Q : Type*} [Fintype Q] (z₀ : Q) {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) :
    ∑ i, sortedNonzeroBlock z₀ μ i = nonzeroMass z₀ μ := by
  rw [sum_sortedNonzeroBlock, (mem_probSimplex_iff.mp hμ).2, nonzeroMass_apply]

theorem sortedNonzeroBlock_nonneg {Q : Type*} [Fintype Q] (z₀ : Q) {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (i : Fin (Fintype.card Q - 1)) :
    0 ≤ sortedNonzeroBlock z₀ μ i := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  rw [hσ i]
  exact (mem_probSimplex_iff.mp hμ).1 (σ i).1

theorem sortedNonzeroBlock_mem_Icc {Q : Type*} [Fintype Q] (z₀ : Q) {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (i : Fin (Fintype.card Q - 1)) :
    sortedNonzeroBlock z₀ μ i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  rw [hσ i]
  exact mem_Icc_of_mem_probSimplex hμ (σ i).1

theorem smallestAtom_le_sortedNonzeroBlock {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (i : Fin (Fintype.card Q - 1)) :
    smallestAtom μ ≤ sortedNonzeroBlock z₀ μ i := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  rw [hσ i]
  exact smallestAtom_le μ (σ i).1

theorem sortedNonzeroBlock_le_largestAtom {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (i : Fin (Fintype.card Q - 1)) :
    sortedNonzeroBlock z₀ μ i ≤ largestAtom μ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  rw [hσ i]
  exact le_largestAtom μ (σ i).1

theorem le_sortedNonzeroBlock_zero {Q : Type*} [Fintype Q] {z₀ : Q} (μ : Q → ℝ)
    (hk : 2 ≤ Fintype.card Q) {g : Q} (hg : g ≠ z₀) :
    μ g ≤ sortedNonzeroBlock z₀ μ ⟨0, by omega⟩ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  let j := σ.symm ⟨g, hg⟩
  have ha := antitone_sortedNonzeroBlock z₀ μ
    (show (⟨0, by omega⟩ : Fin (Fintype.card Q - 1)) ≤ j from Nat.zero_le j.1)
  have hval := hσ j
  simpa [j, hval] using ha

theorem sortedNonzeroBlock_last_le {Q : Type*} [Fintype Q] {z₀ : Q} (μ : Q → ℝ)
    (hk : 2 ≤ Fintype.card Q) {g : Q} (hg : g ≠ z₀) :
    sortedNonzeroBlock z₀ μ ⟨Fintype.card Q - 2, by omega⟩ ≤ μ g := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  let j := σ.symm ⟨g, hg⟩
  have hj : j ≤ ⟨Fintype.card Q - 2, by omega⟩ := by change j.1 ≤ Fintype.card Q - 2; omega
  have ha := antitone_sortedNonzeroBlock z₀ μ hj
  have hval := hσ j
  simpa [j, hval] using ha

theorem exists_ne_eq_sortedNonzeroBlock_zero {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (hk : 2 ≤ Fintype.card Q) :
    ∃ g : Q, g ≠ z₀ ∧ μ g = sortedNonzeroBlock z₀ μ ⟨0, by omega⟩ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  exact ⟨(σ ⟨0, by omega⟩).1, (σ ⟨0, by omega⟩).2, (hσ ⟨0, by omega⟩).symm⟩

theorem exists_ne_eq_sortedNonzeroBlock_last {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (hk : 2 ≤ Fintype.card Q) :
    ∃ g : Q, g ≠ z₀ ∧ μ g = sortedNonzeroBlock z₀ μ ⟨Fintype.card Q - 2, by omega⟩ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  exact ⟨(σ ⟨Fintype.card Q - 2, by omega⟩).1, (σ ⟨Fintype.card Q - 2, by omega⟩).2,
    (hσ ⟨Fintype.card Q - 2, by omega⟩).symm⟩

theorem sortedNonzeroBlock_zero_le_iff {Q : Type*} [Fintype Q] {z₀ : Q} {μ : Q → ℝ} {c : ℝ}
    (hk : 2 ≤ Fintype.card Q) :
    sortedNonzeroBlock z₀ μ ⟨0, by omega⟩ ≤ c ↔ ∀ g : Q, g ≠ z₀ → μ g ≤ c := by
  refine ⟨fun hc g hg ↦ (le_sortedNonzeroBlock_zero μ hk hg).trans hc, fun h ↦ ?_⟩
  obtain ⟨g, hg, hval⟩ := exists_ne_eq_sortedNonzeroBlock_zero z₀ μ hk
  exact hval ▸ h g hg

theorem le_sortedNonzeroBlock_last_iff {Q : Type*} [Fintype Q] {z₀ : Q} {μ : Q → ℝ} {c : ℝ}
    (hk : 2 ≤ Fintype.card Q) :
    c ≤ sortedNonzeroBlock z₀ μ ⟨Fintype.card Q - 2, by omega⟩ ↔
      ∀ g : Q, g ≠ z₀ → c ≤ μ g := by
  refine ⟨fun hc g hg ↦ hc.trans (sortedNonzeroBlock_last_le μ hk hg), fun h ↦ ?_⟩
  obtain ⟨g, hg, hval⟩ := exists_ne_eq_sortedNonzeroBlock_last z₀ μ hk
  exact hval ▸ h g hg

theorem smallestAtom_eq_min_sortedNonzeroBlock_last {Q : Type*} [Fintype Q] (z₀ : Q)
    (μ : Q → ℝ) (hk : 2 ≤ Fintype.card Q) :
    smallestAtom μ =
      min (μ z₀) (sortedNonzeroBlock z₀ μ ⟨Fintype.card Q - 2, by omega⟩) := by
  have _ : Nonempty Q := ⟨z₀⟩
  refine le_antisymm
    (le_min (smallestAtom_le μ z₀) (smallestAtom_le_sortedNonzeroBlock z₀ μ _))
    (le_smallestAtom_iff.mpr fun x ↦ ?_)
  by_cases hx : x = z₀
  · subst hx; exact min_le_left _ _
  · exact (min_le_right _ _).trans (sortedNonzeroBlock_last_le μ hk hx)

theorem largestAtom_eq_max_sortedNonzeroBlock_zero {Q : Type*} [Fintype Q] (z₀ : Q)
    (μ : Q → ℝ) (hk : 2 ≤ Fintype.card Q) :
    largestAtom μ = max (μ z₀) (sortedNonzeroBlock z₀ μ ⟨0, by omega⟩) := by
  have _ : Nonempty Q := ⟨z₀⟩
  refine le_antisymm (largestAtom_le_iff.mpr fun x ↦ ?_)
    (max_le (le_largestAtom μ z₀) (sortedNonzeroBlock_le_largestAtom z₀ μ _))
  by_cases hx : x = z₀
  · subst hx; exact le_max_left _ _
  · exact (le_sortedNonzeroBlock_zero μ hk hx).trans (le_max_right _ _)

theorem sortedNonzeroBlock_one_le_secondLargestAtom {Q : Type*} [Fintype Q] (z₀ : Q)
    (μ : Q → ℝ) (hk : 3 ≤ Fintype.card Q) :
    sortedNonzeroBlock z₀ μ ⟨1, by omega⟩ ≤ secondLargestAtom μ := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  obtain ⟨τ, hτ⟩ := exists_equiv_sortedAtoms μ
  let g₀ : Q := (σ ⟨0, by omega⟩).1
  let g₁ : Q := (σ ⟨1, by omega⟩).1
  have hg_ne : g₀ ≠ g₁ := fun h ↦ by
    have hval := congr_arg Fin.val (σ.injective (Subtype.ext h)); dsimp at hval; omega
  let j₀ := τ.symm g₀
  let j₁ := τ.symm g₁
  have hj_ne : j₀ ≠ j₁ := fun h ↦ hg_ne (τ.symm.injective h)
  have hmax : (⟨1, by omega⟩ : Fin (Fintype.card Q)) ≤ max j₀ j₁ := by
    change 1 ≤ (max j₀ j₁).1; rw [Fin.val_max]
    by_contra hlt
    exact hj_ne (Fin.ext (by omega))
  rw [secondLargestAtom_eq_sortedAtoms μ (by omega)]
  refine le_trans ?_ (antitone_sortedAtoms μ hmax)
  have h10 : μ g₁ ≤ μ g₀ := by
    rw [← hσ ⟨1, by omega⟩, ← hσ ⟨0, by omega⟩]
    exact antitone_sortedNonzeroBlock z₀ μ (show (0 : ℕ) ≤ 1 by omega)
  rcases le_total j₀ j₁ with hj | hj
  · rw [max_eq_right hj, hτ]; simp [j₁, g₁, hσ]
  · rw [max_eq_left hj, hτ]; simpa [j₀, g₀, hσ] using h10

theorem secondLargestAtom_le_max_sortedNonzeroBlock_one {Q : Type*} [Fintype Q] (z₀ : Q)
    (μ : Q → ℝ) (hk : 3 ≤ Fintype.card Q) :
    secondLargestAtom μ ≤ max (μ z₀) (sortedNonzeroBlock z₀ μ ⟨1, by omega⟩) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedNonzeroBlock z₀ μ
  let i₀ : Fin (Fintype.card Q - 1) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card Q - 1) := ⟨1, by omega⟩
  refine secondLargestAtom_le_of_exists_except (by omega) (σ i₀).1 fun x hx ↦ ?_
  by_cases hxz : x = z₀
  · subst hxz; exact le_max_left _ _
  · let j := σ.symm ⟨x, hxz⟩
    have hj_ne : j ≠ i₀ := fun h ↦ hx (by simpa [j] using congr_arg Subtype.val (congr_arg σ h))
    have hj_ge : i₁ ≤ j := by
      change 1 ≤ j.1
      have : j.1 ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
      omega
    have ha := antitone_sortedNonzeroBlock z₀ μ hj_ge
    have hval : sortedNonzeroBlock z₀ μ j = μ x := by simpa [j] using hσ j
    rw [hval] at ha
    exact ha.trans (le_max_right _ _)

/-- Sorted residual block `sortedNonzeroBlock z₀ μ i - smallestAtom μ` above the global floor. -/
noncomputable def sortedResidualBlock {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    Fin (Fintype.card Q - 1) → ℝ :=
  fun i ↦ sortedNonzeroBlock z₀ μ i - smallestAtom μ

theorem sortedResidualBlock_def {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    sortedResidualBlock z₀ μ = fun i ↦ sortedNonzeroBlock z₀ μ i - smallestAtom μ := by rfl

@[simp, grind =]
theorem sortedResidualBlock_apply {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (i : Fin (Fintype.card Q - 1)) :
    sortedResidualBlock z₀ μ i = sortedNonzeroBlock z₀ μ i - smallestAtom μ := by rfl

theorem sortedNonzeroBlock_eq_add_sortedResidualBlock {Q : Type*} [Fintype Q] (z₀ : Q)
    (μ : Q → ℝ) (i : Fin (Fintype.card Q - 1)) :
    sortedNonzeroBlock z₀ μ i = smallestAtom μ + sortedResidualBlock z₀ μ i := by
  rw [sortedResidualBlock_apply]; ring

theorem antitone_sortedResidualBlock {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    Antitone (sortedResidualBlock z₀ μ) := fun _ _ hij ↦
  sub_le_sub_right (antitone_sortedNonzeroBlock z₀ μ hij) _

theorem sortedResidualBlock_nonneg {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (i : Fin (Fintype.card Q - 1)) :
    0 ≤ sortedResidualBlock z₀ μ i :=
  sub_nonneg.mpr (smallestAtom_le_sortedNonzeroBlock z₀ μ i)

/-- Total nonzero residual mass `nonzeroMass z₀ μ - (card Q - 1) * smallestAtom μ` above the
global floor. -/
noncomputable def residualTotal {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) : ℝ :=
  nonzeroMass z₀ μ - ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ

theorem residualTotal_def {Q : Type*} [Fintype Q] (z₀ : Q) :
    residualTotal z₀ =
      fun μ : Q → ℝ ↦ nonzeroMass z₀ μ - ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ := by
  rfl

theorem residualTotal_eq {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    residualTotal z₀ μ =
      nonzeroMass z₀ μ - ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ := by rfl

theorem sum_sortedResidualBlock {Q : Type*} [Fintype Q] (z₀ : Q) {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) :
    ∑ i, sortedResidualBlock z₀ μ i = residualTotal z₀ μ := by
  simp_rw [sortedResidualBlock_apply]
  rw [Finset.sum_sub_distrib, sum_sortedNonzeroBlock_eq_nonzeroMass z₀ hμ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, residualTotal_eq]

theorem residualTotal_nonneg {Q : Type*} [Fintype Q] (z₀ : Q) {μ : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) :
    0 ≤ residualTotal z₀ μ := by
  rw [← sum_sortedResidualBlock z₀ hμ]
  exact Finset.sum_nonneg fun i _ ↦ sortedResidualBlock_nonneg z₀ μ i

/-- Common nonzero baseline `(card Q - 1) * m * ℓ + m * S + ℓ * R` of the multiplicative
convolution of `μ` and `ν`. -/
noncomputable def mulBaseline {Q : Type*} [Fintype Q] (z₀ : Q) (μ ν : Q → ℝ) : ℝ :=
  ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ * smallestAtom ν +
    smallestAtom μ * residualTotal z₀ ν +
    smallestAtom ν * residualTotal z₀ μ

theorem mulBaseline_def {Q : Type*} [Fintype Q] (z₀ : Q) :
    mulBaseline z₀ = fun μ ν : Q → ℝ ↦
      ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ * smallestAtom ν +
        smallestAtom μ * residualTotal z₀ ν +
        smallestAtom ν * residualTotal z₀ μ := by rfl

theorem mulBaseline_eq {Q : Type*} [Fintype Q] (z₀ : Q) (μ ν : Q → ℝ) :
    mulBaseline z₀ μ ν =
      ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ * smallestAtom ν +
        smallestAtom μ * residualTotal z₀ ν +
        smallestAtom ν * residualTotal z₀ μ := by rfl

theorem mulBaseline_eq_div {Q : Type*} [Fintype Q] (z₀ : Q) (hk : 2 ≤ Fintype.card Q)
    (μ ν : Q → ℝ) :
    mulBaseline z₀ μ ν =
      (nonzeroMass z₀ μ * nonzeroMass z₀ ν - residualTotal z₀ μ * residualTotal z₀ ν) /
        ((Fintype.card Q - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < ((Fintype.card Q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card Q - 1 by omega)
  rw [eq_div_iff hn_pos.ne', mulBaseline_eq, residualTotal_eq, residualTotal_eq]
  ring

theorem mulBaseline_comm {Q : Type*} [Fintype Q] (z₀ : Q) (μ ν : Q → ℝ) :
    mulBaseline z₀ μ ν = mulBaseline z₀ ν μ := by
  rw [mulBaseline_eq, mulBaseline_eq]; ring

theorem mulBaseline_nonneg {Q : Type*} [Fintype Q] (z₀ : Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    0 ≤ mulBaseline z₀ μ ν := by
  have _ : Nonempty Q := ⟨z₀⟩
  have hm : 0 ≤ smallestAtom μ := le_smallestAtom_iff.mpr (mem_probSimplex_iff.mp hμ).1
  have hℓ : 0 ≤ smallestAtom ν := le_smallestAtom_iff.mpr (mem_probSimplex_iff.mp hν).1
  have hR := residualTotal_nonneg z₀ hμ
  have hS := residualTotal_nonneg z₀ hν
  rw [mulBaseline_eq]
  positivity

/-- Anti-aligned inner product `∑ i, x i * y i.rev` on `Fin n`. -/
noncomputable def mulAntiAligned {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i.rev

theorem mulAntiAligned_def {n : ℕ} :
    mulAntiAligned (n := n) = fun x y : Fin n → ℝ ↦ ∑ i : Fin n, x i * y i.rev := by rfl

theorem mulAntiAligned_eq {n : ℕ} (x y : Fin n → ℝ) :
    mulAntiAligned x y = ∑ i : Fin n, x i * y i.rev := by rfl

theorem mulAntiAligned_comm {n : ℕ} (x y : Fin n → ℝ) :
    mulAntiAligned x y = mulAntiAligned y x := by
  rw [mulAntiAligned_eq, mulAntiAligned_eq, ← addAntiAligned_eq, ← addAntiAligned_eq]
  exact addAntiAligned_comm x y

/-- Aligned inner product `∑ i, x i * y i` on `Fin n`. -/
noncomputable def mulAligned {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

theorem mulAligned_def {n : ℕ} :
    mulAligned (n := n) = fun x y : Fin n → ℝ ↦ ∑ i : Fin n, x i * y i := by rfl

theorem mulAligned_eq {n : ℕ} (x y : Fin n → ℝ) :
    mulAligned x y = ∑ i : Fin n, x i * y i := by rfl

theorem mulAligned_comm {n : ℕ} (x y : Fin n → ℝ) :
    mulAligned x y = mulAligned y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Runner-up pairing `x 0 * y 1 + x 1 * y 0 + ∑_{i ≥ 2} x i * y i` on `Fin n`
(zero when `n < 2`). -/
noncomputable def mulRunnerUp {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  if hn : 2 ≤ n then
    x ⟨0, by omega⟩ * y ⟨1, hn⟩ + x ⟨1, hn⟩ * y ⟨0, by omega⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), x i * y i
  else 0

theorem mulRunnerUp_def {n : ℕ} :
    mulRunnerUp (n := n) = fun x y : Fin n → ℝ ↦
      if hn : 2 ≤ n then
        x ⟨0, by omega⟩ * y ⟨1, hn⟩ + x ⟨1, hn⟩ * y ⟨0, by omega⟩ +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), x i * y i
      else 0 := by rfl

theorem mulRunnerUp_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    mulRunnerUp x y =
      x ⟨0, by omega⟩ * y ⟨1, hn⟩ + x ⟨1, hn⟩ * y ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), x i * y i := by
  simp [mulRunnerUp, hn]

@[simp]
theorem mulRunnerUp_of_lt_two {n : ℕ} (hn : n < 2) (x y : Fin n → ℝ) :
    mulRunnerUp x y = 0 := by
  simp [mulRunnerUp, show ¬ 2 ≤ n by omega]

private lemma mulRunnerUp_eq_addRunnerUp {n : ℕ} (x y : Fin n → ℝ) :
    mulRunnerUp x y = addRunnerUp x y :=
  congr_fun (congr_fun (mulRunnerUp_def.trans addRunnerUp_def.symm) x) y

theorem mulRunnerUp_comm {n : ℕ} (x y : Fin n → ℝ) :
    mulRunnerUp x y = mulRunnerUp y x := by
  rw [mulRunnerUp_eq_addRunnerUp, mulRunnerUp_eq_addRunnerUp]
  exact addRunnerUp_comm x y

theorem mulRunnerUp_nonneg {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ mulRunnerUp x y := by
  rw [mulRunnerUp_eq_addRunnerUp]
  exact addRunnerUp_nonneg hx hy

private lemma sum_perm_sortedNonzeroBlock_eq {Q : Type*} [Fintype Q] (z₀ : Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q)
    (π : Equiv.Perm (Fin (Fintype.card Q - 1))) :
    ∑ i, sortedNonzeroBlock z₀ μ i * sortedNonzeroBlock z₀ ν (π i) =
      mulBaseline z₀ μ ν +
        ∑ i, sortedResidualBlock z₀ μ i * sortedResidualBlock z₀ ν (π i) := by
  have hexp :
      ∀ i, sortedNonzeroBlock z₀ μ i * sortedNonzeroBlock z₀ ν (π i) =
        smallestAtom μ * smallestAtom ν +
          smallestAtom μ * sortedResidualBlock z₀ ν (π i) +
          smallestAtom ν * sortedResidualBlock z₀ μ i +
          sortedResidualBlock z₀ μ i * sortedResidualBlock z₀ ν (π i) := fun i ↦ by
    rw [sortedNonzeroBlock_eq_add_sortedResidualBlock z₀ μ i,
      sortedNonzeroBlock_eq_add_sortedResidualBlock z₀ ν (π i)]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp π (sortedResidualBlock z₀ ν),
    sum_sortedResidualBlock z₀ hμ, sum_sortedResidualBlock z₀ hν, mulBaseline_eq]
  ring

theorem mulAntiAligned_sortedNonzeroBlock_eq_add {Q : Type*} [Fintype Q] (z₀ : Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) =
      mulBaseline z₀ μ ν +
        mulAntiAligned (sortedResidualBlock z₀ μ) (sortedResidualBlock z₀ ν) := by
  simpa [mulAntiAligned_eq, Fin.revPerm_apply] using
    sum_perm_sortedNonzeroBlock_eq z₀ hμ hν Fin.revPerm

theorem mulAligned_sortedNonzeroBlock_eq_add {Q : Type*} [Fintype Q] (z₀ : Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) =
      mulBaseline z₀ μ ν +
        mulAligned (sortedResidualBlock z₀ μ) (sortedResidualBlock z₀ ν) := by
  simpa [mulAligned_eq] using
    sum_perm_sortedNonzeroBlock_eq z₀ hμ hν (Equiv.refl _)

private lemma card_filter_two_le (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1)).card = n - 2 := by
  have hi : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  have hSc : ({⟨0, by omega⟩, ⟨1, hn⟩} : Finset (Fin n))ᶜ =
      Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1) := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [← hSc, Finset.card_compl, Fintype.card_fin, Finset.card_pair hi]

private lemma sum_fin_split_two_mr {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + f ⟨1, hn⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1), f i := by
  have hi : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  have hSc : ({⟨0, by omega⟩, ⟨1, hn⟩} : Finset (Fin n))ᶜ =
      Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.1) := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [← Finset.sum_add_sum_compl {⟨0, by omega⟩, ⟨1, hn⟩} f, Finset.sum_pair hi, hSc]

private lemma mulRunnerUp_eq_sum_swap {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    mulRunnerUp x y =
      ∑ i : Fin n, x i * y (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩ i) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  rw [sum_fin_split_two_mr hn (fun i ↦ x i * y (Equiv.swap i₀ i₁ i)), mulRunnerUp_eq_of_two_le hn]
  dsimp [i₀, i₁]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
  have h1 : i ≠ ⟨1, hn⟩ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega
  rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

theorem mulRunnerUp_sortedNonzeroBlock_eq_add {Q : Type*} [Fintype Q] (z₀ : Q)
    (hk : 3 ≤ Fintype.card Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) =
      mulBaseline z₀ μ ν +
        mulRunnerUp (sortedResidualBlock z₀ μ) (sortedResidualBlock z₀ ν) := by
  have hn : 2 ≤ Fintype.card Q - 1 := by omega
  rw [mulRunnerUp_eq_sum_swap hn, mulRunnerUp_eq_sum_swap hn]
  exact sum_perm_sortedNonzeroBlock_eq z₀ hμ hν (Equiv.swap ⟨0, by omega⟩ ⟨1, hn⟩)

/-! ## Absorbing-zero convolution at zero and on the nonzero carrier -/

/-- Restriction of an absorbing-zero quasigroup operation to `{x : Q // x ≠ z₀}`. -/
def restrictNonzeroOp {Q : Type*} {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) :
    {x : Q // x ≠ z₀} → {x : Q // x ≠ z₀} → {x : Q // x ≠ z₀} :=
  fun a b ↦ ⟨op a.1 b.1, hop.ne_zero a.2 b.2⟩

theorem restrictNonzeroOp_def {Q : Type*} {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) :
    restrictNonzeroOp hop = fun a b ↦ ⟨op a.1 b.1, hop.ne_zero a.2 b.2⟩ := by rfl

@[simp, grind =]
theorem restrictNonzeroOp_apply {Q : Type*} {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) (a b : {x : Q // x ≠ z₀}) :
    (restrictNonzeroOp hop a b).1 = op a.1 b.1 := by rfl

theorem isQuasigroupOp_restrictNonzeroOp {Q : Type*} [Finite Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) :
    IsQuasigroupOp (restrictNonzeroOp hop) := by
  obtain ⟨_, _, _, hq⟩ := (isAbsorbingZeroQuasigroupOp_iff_restrict z₀ op).mp hop
  exact hq

/-- Zero-atom formula `a + b - a * b` for convolution under an absorbing-zero quasigroup
operation on `probSimplex Q`. -/
theorem opConv_zero_eq_add_sub_mul {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    opConv op μ ν z₀ = μ z₀ + ν z₀ - μ z₀ * ν z₀ := by
  classical
  rcases isAbsorbingZeroQuasigroupOp_iff.mp hop with ⟨hzL, hzR, _, _⟩
  have hμ_sum := (mem_probSimplex_iff.mp hμ).2
  have hν_sum := (mem_probSimplex_iff.mp hν).2
  let row : Q → ℝ := fun x ↦ ∑ y : Q, if op x y = z₀ then μ x * ν y else 0
  have hout := sum_subtype_ne_eq z₀ row
  have hrow_z0 : row z₀ = μ z₀ := by
    dsimp [row]
    simp [hzL, ← Finset.mul_sum, hν_sum]
  have hrow_ne : ∀ u : {x : Q // x ≠ z₀}, row u.1 = μ u.1 * ν z₀ := fun u ↦ by
    have hin := sum_subtype_ne_eq z₀ (fun y ↦ if op u.1 y = z₀ then μ u.1 * ν y else 0)
    have hvan :
        (∑ v : {y : Q // y ≠ z₀}, if op u.1 v.1 = z₀ then μ u.1 * ν v.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [ite_eq_right_iff]
      exact fun h ↦ False.elim (hop.ne_zero u.2 v.2 h)
    have hz0 : (if op u.1 z₀ = z₀ then μ u.1 * ν z₀ else 0) = μ u.1 * ν z₀ := by simp [hzR]
    dsimp [row]
    linarith
  have hsum_ne : (∑ u : {x : Q // x ≠ z₀}, row u.1) = (1 - μ z₀) * ν z₀ := by
    simp_rw [hrow_ne, ← Finset.sum_mul, sum_subtype_ne_eq z₀ μ, hμ_sum]
  rw [opConv_apply]
  change ∑ x : Q, row x = _
  linarith

/-- Zero-atom formula `1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν` for absorbing-zero convolution
on `probSimplex Q`. -/
theorem opConv_zero_eq {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    opConv op μ ν z₀ = 1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν := by
  rw [opConv_zero_eq_add_sub_mul hop hμ hν, nonzeroMass_apply, nonzeroMass_apply]
  ring

/-- On `{x : Q // x ≠ z₀}`, absorbing-zero convolution agrees with ordinary quasigroup
convolution under `restrictNonzeroOp hop`. -/
theorem opConv_eq_opConv_restrictNonzeroOp {Q : Type*} [Fintype Q] [DecidableEq Q]
    {z₀ : Q} {op : Q → Q → Q} (hop : IsAbsorbingZeroQuasigroupOp z₀ op)
    (μ ν : Q → ℝ) (g : {x : Q // x ≠ z₀}) :
    opConv op μ ν g.1 =
      opConv (restrictNonzeroOp hop) (fun u ↦ μ u.1) (fun u ↦ ν u.1) g := by
  rcases isAbsorbingZeroQuasigroupOp_iff.mp hop with ⟨hzL, hzR, _, _⟩
  let row : Q → ℝ := fun x ↦ ∑ y : Q, if op x y = g.1 then μ x * ν y else 0
  have hout := sum_subtype_ne_eq z₀ row
  have hrow_z0 : row z₀ = 0 := by
    dsimp [row]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [hzL, ite_eq_right_iff]
    exact fun h ↦ False.elim (g.2 h.symm)
  have hrow_ne :
      ∀ u : {x : Q // x ≠ z₀},
        row u.1 =
          ∑ v : {y : Q // y ≠ z₀},
            if restrictNonzeroOp hop u v = g then μ u.1 * ν v.1 else 0 := fun u ↦ by
    have hin := sum_subtype_ne_eq z₀ (fun y ↦ if op u.1 y = g.1 then μ u.1 * ν y else 0)
    have hz0 : (if op u.1 z₀ = g.1 then μ u.1 * ν z₀ else 0) = 0 := by
      rw [hzR, ite_eq_right_iff]
      exact fun h ↦ False.elim (g.2 h.symm)
    have hcongr :
        (∑ v : {y : Q // y ≠ z₀}, if op u.1 v.1 = g.1 then μ u.1 * ν v.1 else 0) =
          ∑ v : {y : Q // y ≠ z₀},
            if restrictNonzeroOp hop u v = g then μ u.1 * ν v.1 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by simp [Subtype.ext_iff]
    dsimp [row]
    linarith
  rw [opConv_apply, opConv_apply]
  change ∑ x : Q, row x = _
  simp_rw [← hrow_ne]
  linarith

/-- For every nonzero output `g : {x : Q // x ≠ z₀}`, there is a bijection `σg` of
`{x : Q // x ≠ z₀}` solving `op u.1 (σg u).1 = g.1` and expressing `opConv op μ ν g.1` as
`∑ u, μ u.1 * ν (σg u).1`. -/
theorem exists_equiv_opConv_ne_zero {Q : Type*} [Fintype Q] [DecidableEq Q]
    {z₀ : Q} {op : Q → Q → Q} (hop : IsAbsorbingZeroQuasigroupOp z₀ op)
    (g : {x : Q // x ≠ z₀}) :
    ∃ σg : {x : Q // x ≠ z₀} ≃ {x : Q // x ≠ z₀},
      (∀ u, op u.1 (σg u).1 = g.1) ∧
        ∀ μ ν : Q → ℝ, opConv op μ ν g.1 = ∑ u, μ u.1 * ν (σg u).1 := by
  have hq := isQuasigroupOp_restrictNonzeroOp hop
  rcases isQuasigroupOp_iff.mp hq with ⟨hqL, hqR⟩
  let rx : {x : Q // x ≠ z₀} → ({x : Q // x ≠ z₀} ≃ {x : Q // x ≠ z₀}) :=
    fun u ↦ Equiv.ofBijective (restrictNonzeroOp hop u) (hqL u)
  let f : {x : Q // x ≠ z₀} → {x : Q // x ≠ z₀} := fun u ↦ (rx u).symm g
  have hf_eq : ∀ u, restrictNonzeroOp hop u (f u) = g := fun u ↦ (rx u).apply_symm_apply g
  have hf_inj : Function.Injective f := fun u₁ u₂ hu ↦
    (hqR (f u₁)).injective ((hf_eq u₁).trans (hu ▸ hf_eq u₂).symm)
  let σg : {x : Q // x ≠ z₀} ≃ {x : Q // x ≠ z₀} :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σg, fun u ↦ congr_arg Subtype.val (hf_eq u), fun μ ν ↦ ?_⟩
  rw [opConv_eq_opConv_restrictNonzeroOp hop μ ν g, opConv_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hiff : ∀ v, restrictNonzeroOp hop u v = g ↔ v = σg u := fun v ↦
    ⟨fun hv ↦ (hqL u).injective (hv.trans (hf_eq u).symm), fun hv ↦ hv ▸ hf_eq u⟩
  simp [hiff]

/-- Residual baseline decomposition `w = c • 1 + x̂ * ŷ` on `{x : Q // x ≠ z₀}` for
absorbing-zero quasigroup convolution of probability laws. -/
theorem opConv_ne_zero_eq_mulBaseline_add {Q : Type*} [Fintype Q] [DecidableEq Q]
    {z₀ : Q} {op : Q → Q → Q} (hop : IsAbsorbingZeroQuasigroupOp z₀ op)
    {μ ν : Q → ℝ} (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q)
    (g : {x : Q // x ≠ z₀}) :
    opConv op μ ν g.1 =
      mulBaseline z₀ μ ν +
        opConv (restrictNonzeroOp hop)
          (fun u ↦ μ u.1 - smallestAtom μ) (fun u ↦ ν u.1 - smallestAtom ν) g := by
  obtain ⟨σg, _, hconv⟩ := exists_equiv_opConv_ne_zero hop g
  have hres := hconv (fun x ↦ μ x - smallestAtom μ) (fun y ↦ ν y - smallestAtom ν)
  rw [opConv_eq_opConv_restrictNonzeroOp hop
    (fun x ↦ μ x - smallestAtom μ) (fun y ↦ ν y - smallestAtom ν) g] at hres
  rw [hconv μ ν, hres]
  have hsum_R :
      (∑ u : {x : Q // x ≠ z₀}, (μ u.1 - smallestAtom μ)) = residualTotal z₀ μ := by
    rw [Finset.sum_sub_distrib, sum_subtype_ne_eq z₀ μ, (mem_probSimplex_iff.mp hμ).2,
      Finset.sum_const, Finset.card_univ, card_subtype_ne z₀, nsmul_eq_mul,
      residualTotal_eq, nonzeroMass_apply]
  have hsum_S :
      (∑ u : {x : Q // x ≠ z₀}, (ν u.1 - smallestAtom ν)) = residualTotal z₀ ν := by
    rw [Finset.sum_sub_distrib, sum_subtype_ne_eq z₀ ν, (mem_probSimplex_iff.mp hν).2,
      Finset.sum_const, Finset.card_univ, card_subtype_ne z₀, nsmul_eq_mul,
      residualTotal_eq, nonzeroMass_apply]
  have hexp :
      ∀ u : {x : Q // x ≠ z₀},
        μ u.1 * ν (σg u).1 =
          smallestAtom μ * smallestAtom ν +
            smallestAtom μ * (ν (σg u).1 - smallestAtom ν) +
            smallestAtom ν * (μ u.1 - smallestAtom μ) +
            (μ u.1 - smallestAtom μ) * (ν (σg u).1 - smallestAtom ν) := fun _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, card_subtype_ne z₀, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp σg (fun v ↦ ν v.1 - smallestAtom ν),
    hsum_R, hsum_S, mulBaseline_eq]
  ring

/-! ## The K/D dichotomy and preservation of K-type dominance -/

/-- A function `μ : Q → ℝ` is K-type relative to `z₀` when its value at `z₀` dominates every
nonzero coordinate. -/
def IsKType {Q : Type*} (z₀ : Q) (μ : Q → ℝ) : Prop :=
  ∀ g : Q, g ≠ z₀ → μ g ≤ μ z₀

theorem isKType_def {Q : Type*} (z₀ : Q) :
    IsKType z₀ = fun μ : Q → ℝ ↦ ∀ g : Q, g ≠ z₀ → μ g ≤ μ z₀ := by rfl

@[simp, grind =]
theorem isKType_iff {Q : Type*} {z₀ : Q} {μ : Q → ℝ} :
    IsKType z₀ μ ↔ ∀ g : Q, g ≠ z₀ → μ g ≤ μ z₀ := Iff.rfl

/-- A function `μ : Q → ℝ` is D-type relative to `z₀` when it is not K-type, i.e., some nonzero
coordinate strictly exceeds `μ z₀`. -/
def IsDType {Q : Type*} (z₀ : Q) (μ : Q → ℝ) : Prop :=
  ¬ IsKType z₀ μ

theorem isDType_def {Q : Type*} (z₀ : Q) :
    IsDType z₀ = fun μ : Q → ℝ ↦ ¬ IsKType z₀ μ := by rfl

@[simp, grind =]
theorem isDType_iff {Q : Type*} {z₀ : Q} {μ : Q → ℝ} :
    IsDType z₀ μ ↔ ¬ IsKType z₀ μ := Iff.rfl

theorem isDType_iff_exists {Q : Type*} {z₀ : Q} {μ : Q → ℝ} :
    IsDType z₀ μ ↔ ∃ g : Q, g ≠ z₀ ∧ μ z₀ < μ g := by
  rw [isDType_iff, isKType_iff]; push Not; rfl

theorem isKType_or_isDType {Q : Type*} (z₀ : Q) (μ : Q → ℝ) :
    IsKType z₀ μ ∨ IsDType z₀ μ :=
  Classical.em (IsKType z₀ μ)

theorem isKType_iff_largestAtom_eq {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ) :
    IsKType z₀ μ ↔ largestAtom μ = μ z₀ := by
  have _ : Nonempty Q := ⟨z₀⟩
  refine ⟨fun hK ↦ le_antisymm (largestAtom_le_iff.mpr fun x ↦ ?_) (le_largestAtom μ z₀),
    fun heq g _ ↦ heq ▸ le_largestAtom μ g⟩
  by_cases hx : x = z₀
  · exact hx ▸ le_rfl
  · exact hK x hx

theorem isKType_iff_sortedNonzeroBlock_zero_le {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (hk : 2 ≤ Fintype.card Q) :
    IsKType z₀ μ ↔ sortedNonzeroBlock z₀ μ ⟨0, by omega⟩ ≤ μ z₀ := by
  rw [isKType_iff, sortedNonzeroBlock_zero_le_iff hk]

/-- For a K-type distribution on a carrier of cardinality at least `2`, the global
second-largest atom equals the largest nonzero atom. -/
theorem secondLargestAtom_eq_sortedNonzeroBlock_zero_of_isKType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q) (hK : IsKType z₀ μ) :
    secondLargestAtom μ = sortedNonzeroBlock z₀ μ ⟨0, by omega⟩ := by
  obtain ⟨g, hg, hval⟩ := exists_ne_eq_sortedNonzeroBlock_zero z₀ μ hk
  rw [← hval]
  refine secondLargestAtom_eq_of_top_two hk hg.symm (hK g hg) fun x hxz _ ↦ ?_
  rw [hval]
  exact le_sortedNonzeroBlock_zero μ hk hxz

/-- For a K-type distribution on a carrier of cardinality at least `2`, the global smallest
atom is attained on the nonzero block. -/
theorem smallestAtom_eq_sortedNonzeroBlock_last_of_isKType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q) (hK : IsKType z₀ μ) :
    smallestAtom μ = sortedNonzeroBlock z₀ μ ⟨Fintype.card Q - 2, by omega⟩ := by
  rw [smallestAtom_eq_min_sortedNonzeroBlock_last z₀ μ hk, min_eq_right_iff]
  exact (antitone_sortedNonzeroBlock z₀ μ (Nat.zero_le _)).trans
    ((isKType_iff_sortedNonzeroBlock_zero_le z₀ μ hk).mp hK)

/-- K-branch of the K/D dichotomy: for a K-type member `μ ∈ body Q`, the global floor is at
least `psi (card Q)` applied to the largest nonzero atom. -/
theorem psi_sortedNonzeroBlock_zero_le_smallestAtom_of_isKType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ body Q) (hK : IsKType z₀ μ) :
    psi (Fintype.card Q) (sortedNonzeroBlock z₀ μ ⟨0, by omega⟩) ≤ smallestAtom μ := by
  rw [← secondLargestAtom_eq_sortedNonzeroBlock_zero_of_isKType hk hK]
  exact (mem_body_iff.mp hμ).2

theorem sortedNonzeroBlock_zero_le_one_sub_sum_of_isKType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q)
    (hμ : μ ∈ probSimplex Q) (hK : IsKType z₀ μ) :
    sortedNonzeroBlock z₀ μ ⟨0, by omega⟩ ≤ 1 - ∑ i, sortedNonzeroBlock z₀ μ i := by
  rw [sum_sortedNonzeroBlock_eq_nonzeroMass z₀ hμ, nonzeroMass_apply, sub_sub_cancel]
  exact (isKType_iff_sortedNonzeroBlock_zero_le z₀ μ hk).mp hK

/-- For a D-type distribution on a carrier of cardinality at least `2`, the zero atom does not
exceed the global second-largest atom. -/
theorem apply_zero_le_secondLargestAtom_of_isDType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q) (hD : IsDType z₀ μ) :
    μ z₀ ≤ secondLargestAtom μ := by
  obtain ⟨g, hg, hlt⟩ := isDType_iff_exists.mp hD
  obtain ⟨τ, hτ⟩ := exists_equiv_sortedAtoms μ
  let j₀ := τ.symm z₀
  let j₁ := τ.symm g
  have hj_ne : j₀ ≠ j₁ := fun h ↦ hg (τ.symm.injective h).symm
  have hmax : (⟨1, hk⟩ : Fin (Fintype.card Q)) ≤ max j₀ j₁ := by
    change 1 ≤ (max j₀ j₁).1; rw [Fin.val_max]
    by_contra hcon
    exact hj_ne (Fin.ext (by omega))
  rw [secondLargestAtom_eq_sortedAtoms μ hk]
  refine le_trans ?_ (antitone_sortedAtoms μ hmax)
  rcases le_total j₀ j₁ with hj | hj
  · rw [max_eq_right hj, hτ]; simpa [j₁] using hlt.le
  · rw [max_eq_left hj, hτ]; simp [j₀]

/-- For a D-type distribution on a carrier of cardinality at least `3` whose second nonzero
atom does not exceed `μ z₀`, the global second-largest atom equals `μ z₀`. -/
theorem secondLargestAtom_eq_apply_zero_of_isDType_of_le {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 3 ≤ Fintype.card Q) (hD : IsDType z₀ μ)
    (hle : sortedNonzeroBlock z₀ μ ⟨1, by omega⟩ ≤ μ z₀) :
    secondLargestAtom μ = μ z₀ :=
  le_antisymm
    ((secondLargestAtom_le_max_sortedNonzeroBlock_one z₀ μ hk).trans (max_le le_rfl hle))
    (apply_zero_le_secondLargestAtom_of_isDType (by omega) hD)

/-- For a D-type member `μ ∈ body Q` (`4 ≤ card Q`), cap monotonicity yields
`psi (card Q) (μ z₀) ≤ smallestAtom μ`. -/
theorem psi_apply_zero_le_smallestAtom_of_isDType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 4 ≤ Fintype.card Q) (hμ : μ ∈ body Q) (hD : IsDType z₀ μ) :
    psi (Fintype.card Q) (μ z₀) ≤ smallestAtom μ := by
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hz_nn : 0 ≤ μ z₀ := (mem_Icc_of_mem_probSimplex hμ_s z₀).1
  have hz_le : μ z₀ ≤ secondLargestAtom μ :=
    apply_zero_le_secondLargestAtom_of_isDType (by omega) hD
  have hsec_cap : secondLargestAtom μ ≤ capRoot (Fintype.card Q) :=
    secondLargestAtom_le_capRoot (by omega) hμ
  exact (monotoneOn_psi_capRoot hk ⟨hz_nn, hz_le.trans hsec_cap⟩
    ⟨hz_nn.trans hz_le, hsec_cap⟩ hz_le).trans (mem_body_iff.mp hμ).2

/-- D-branch of the K/D dichotomy: for a D-type member `μ ∈ body Q` (`4 ≤ card Q`), the nonzero
residual total satisfies `residualTotal z₀ μ ≤ nonzeroMass z₀ μ ^ card Q`. -/
theorem residualTotal_le_nonzeroMass_pow_of_isDType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 4 ≤ Fintype.card Q) (hμ : μ ∈ body Q) (hD : IsDType z₀ μ) :
    residualTotal z₀ μ ≤ nonzeroMass z₀ μ ^ Fintype.card Q := by
  set k := Fintype.card Q
  set r := nonzeroMass z₀ μ
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpsi_le := psi_apply_zero_le_smallestAtom_of_isDType hk hμ hD
  have ha_eq : μ z₀ = 1 - r := by dsimp [r]; rw [nonzeroMass_apply]; ring
  rw [ha_eq, psi_one_sub, div_le_iff₀ hk1_pos] at hpsi_le
  rw [residualTotal_eq, hcast]; linarith

private lemma largestAtom_add_secondLargestAtom_le_one {Q : Type*} [Fintype Q]
    {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ probSimplex Q) :
    largestAtom μ + secondLargestAtom μ +
      ((Fintype.card Q : ℝ) - 2) * smallestAtom μ ≤ 1 := by
  set k := Fintype.card Q
  let S₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 2 ≤ i.1)
  have hsp := sum_fin_split_two_mr hk (sortedAtoms μ)
  rw [sum_sortedAtoms, (mem_probSimplex_iff.mp hμ).2,
    ← largestAtom_eq_sortedAtoms μ (by omega), ← secondLargestAtom_eq_sortedAtoms μ hk] at hsp
  have htail : ((k : ℝ) - 2) * smallestAtom μ ≤ ∑ i ∈ S₂, sortedAtoms μ i := by
    obtain ⟨τ, hτ⟩ := exists_equiv_sortedAtoms μ
    have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk, Nat.cast_ofNat]
    calc
      ((k : ℝ) - 2) * smallestAtom μ = (S₂.card : ℝ) * smallestAtom μ := by
        rw [card_filter_two_le k hk, hcast]
      _ = ∑ _ ∈ S₂, smallestAtom μ := by simp
      _ ≤ ∑ i ∈ S₂, sortedAtoms μ i :=
        Finset.sum_le_sum fun i _ ↦ by simpa [hτ] using smallestAtom_le μ (τ i)
  dsimp [S₂] at htail
  linarith

/-- Total-mass sign bound `2 * secondLargestAtom μ + (card Q - 2) * smallestAtom μ ≤ 1` for
every probability law on a carrier of cardinality at least `2`. -/
theorem two_mul_secondLargestAtom_add_mul_smallestAtom_le_one {Q : Type*} [Fintype Q]
    {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ probSimplex Q) :
    0 ≤ 1 - 2 * secondLargestAtom μ - ((Fintype.card Q : ℝ) - 2) * smallestAtom μ := by
  have h1 := largestAtom_add_secondLargestAtom_le_one hk hμ
  have h2 : secondLargestAtom μ ≤ largestAtom μ := secondLargestAtom_le_largestAtom hk
  linarith

theorem one_sub_secondLargestAtom_sub_le_residualTotal_of_isDType {Q : Type*} [Fintype Q]
    {z₀ : Q} {μ : Q → ℝ} (hk : 2 ≤ Fintype.card Q) (hD : IsDType z₀ μ) :
    1 - secondLargestAtom μ - ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ ≤
      residualTotal z₀ μ := by
  have hz := apply_zero_le_secondLargestAtom_of_isDType hk hD
  rw [residualTotal_eq, nonzeroMass_apply]; linarith

theorem sortedResidualBlock_zero_le {Q : Type*} [Fintype Q] (z₀ : Q) {μ : Q → ℝ}
    (hk : 2 ≤ Fintype.card Q) (hμ : μ ∈ probSimplex Q) :
    sortedResidualBlock z₀ μ ⟨0, by omega⟩ ≤
      1 - secondLargestAtom μ - ((Fintype.card Q - 1 : ℕ) : ℝ) * smallestAtom μ := by
  have h1 := largestAtom_add_secondLargestAtom_le_one hk hμ
  have hx0 : sortedNonzeroBlock z₀ μ ⟨0, by omega⟩ ≤ largestAtom μ :=
    sortedNonzeroBlock_le_largestAtom z₀ μ _
  have hcast1 : ((Fintype.card Q - 1 : ℕ) : ℝ) = (Fintype.card Q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [sortedResidualBlock_apply, hcast1]
  linarith

theorem sortedResidualBlock_one_le {Q : Type*} [Fintype Q] (z₀ : Q) (μ : Q → ℝ)
    (hk : 3 ≤ Fintype.card Q) :
    sortedResidualBlock z₀ μ ⟨1, by omega⟩ ≤ secondLargestAtom μ - smallestAtom μ := by
  rw [sortedResidualBlock_apply]
  exact sub_le_sub_right (sortedNonzeroBlock_one_le_secondLargestAtom z₀ μ hk) _

/-- If the left factor is K-type, the absorbing-zero convolution is K-type. -/
theorem isKType_opConv_of_left {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) (hK : IsKType z₀ μ) :
    IsKType z₀ (opConv op μ ν) := by
  classical
  have hν_prob := mem_probSimplex_iff.mp hν
  rw [isKType_iff]
  intro g hg
  obtain ⟨σg, _, hg_eq⟩ := exists_equiv_opConv_ne_zero hop ⟨g, hg⟩
  have hsum_le :
      (∑ u : {x : Q // x ≠ z₀}, μ u.1 * ν (σg u).1) ≤ μ z₀ * (1 - ν z₀) := by
    calc
      (∑ u : {x : Q // x ≠ z₀}, μ u.1 * ν (σg u).1) ≤
          ∑ u : {x : Q // x ≠ z₀}, μ z₀ * ν (σg u).1 :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hK u.1 u.2) (hν_prob.1 _)
      _ = μ z₀ * ∑ u : {x : Q // x ≠ z₀}, ν (σg u).1 := by rw [← Finset.mul_sum]
      _ = μ z₀ * ∑ v : {x : Q // x ≠ z₀}, ν v.1 := by rw [Equiv.sum_comp σg (fun v ↦ ν v.1)]
      _ = μ z₀ * (1 - ν z₀) := by rw [sum_subtype_ne_eq z₀ ν, hν_prob.2]
  rw [hg_eq μ ν, opConv_zero_eq_add_sub_mul hop hμ hν]
  have hb_nn : 0 ≤ ν z₀ := hν_prob.1 z₀
  linarith

/-- If the right factor is K-type, the absorbing-zero convolution is K-type. -/
theorem isKType_opConv_of_right {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) (hK : IsKType z₀ ν) :
    IsKType z₀ (opConv op μ ν) := by
  let op' : Q → Q → Q := fun x y ↦ op y x
  have hop' : IsAbsorbingZeroQuasigroupOp z₀ op' := by
    rcases isAbsorbingZeroQuasigroupOp_iff.mp hop with ⟨hzL, hzR, hinjL, hinjR⟩
    exact isAbsorbingZeroQuasigroupOp_iff.mpr ⟨hzR, hzL, hinjR, hinjL⟩
  have hconv_eq : opConv op' ν μ = opConv op μ ν := by
    classical
    ext z
    rw [opConv_apply, opConv_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [op', mul_comm]
  rw [← hconv_eq]
  exact isKType_opConv_of_left hop' hν hμ hK

/-! ## Multiplicative rearrangement and runner-up pairing cap -/

/-- Rearrangement bounds for the sorted nonzero block of an absorbing-zero quasigroup
convolution on a carrier of cardinality at least `4`: the minimum, maximum, and second-largest
nonzero output values are bounded respectively below by `mulAntiAligned`, above by
`mulAligned`, and above by `mulRunnerUp`. -/
theorem mul_rearrangement {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) (hk : 4 ≤ Fintype.card Q) (μ ν : Q → ℝ) :
    mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤
        sortedNonzeroBlock z₀ (opConv op μ ν) ⟨Fintype.card Q - 2, by omega⟩ ∧
      sortedNonzeroBlock z₀ (opConv op μ ν) ⟨0, by omega⟩ ≤
        mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ∧
      sortedNonzeroBlock z₀ (opConv op μ ν) ⟨1, by omega⟩ ≤
        mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) := by
  classical
  let Qnz := {x : Q // x ≠ z₀}
  have hcard : Fintype.card Qnz = Fintype.card Q - 1 := card_subtype_ne z₀
  have hcard2 : 2 ≤ Fintype.card Qnz := by omega
  let μnz : Qnz → ℝ := fun u ↦ μ u.1
  let νnz : Qnz → ℝ := fun u ↦ ν u.1
  let wnz : Qnz → ℝ := opConv (restrictNonzeroOp hop) μnz νnz
  have hrearr := opConv_rearrangement (isQuasigroupOp_restrictNonzeroOp hop) hcard2 μnz νnz
  have hwnz_eq : (fun u : Qnz ↦ opConv op μ ν u.1) = wnz := by
    ext u; exact opConv_eq_opConv_restrictNonzeroOp hop μ ν u
  let c := finCongr hcard
  have hx_eq : sortedAtoms μnz = sortedNonzeroBlock z₀ μ ∘ c := by
    ext j; simpa [μnz, c] using (sortedNonzeroBlock_eq_sortedAtoms z₀ μ (c j)).symm
  have hy_eq : sortedAtoms νnz = sortedNonzeroBlock z₀ ν ∘ c := by
    ext j; simpa [νnz, c] using (sortedNonzeroBlock_eq_sortedAtoms z₀ ν (c j)).symm
  have hA :
      addAntiAligned (sortedAtoms μnz) (sortedAtoms νnz) =
        mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) := by
    rw [addAntiAligned_eq, mulAntiAligned_eq, hx_eq, hy_eq,
      ← c.sum_comp (fun i ↦ sortedNonzeroBlock z₀ μ i * sortedNonzeroBlock z₀ ν i.rev)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrev : c j.rev = (c j).rev := by ext; simp [c, Fin.val_rev, hcard]
    simp [hrev]
  have hC :
      (∑ j, sortedAtoms μnz j * sortedAtoms νnz j) =
        mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) := by
    rw [mulAligned_eq, hx_eq, hy_eq,
      ← c.sum_comp (fun i ↦ sortedNonzeroBlock z₀ μ i * sortedNonzeroBlock z₀ ν i)]
    rfl
  have hB :
      addRunnerUp (sortedAtoms μnz) (sortedAtoms νnz) =
        mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) := by
    have hn2 : 2 ≤ Fintype.card Q - 1 := by omega
    rw [addRunnerUp_eq_of_two_le hcard2, mulRunnerUp_eq_of_two_le hn2, hx_eq, hy_eq]
    have h0 : c ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; simp [c]
    have h1 : c ⟨1, hcard2⟩ = ⟨1, hn2⟩ := by ext; simp [c]
    have htail :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card Qnz) ↦ 2 ≤ j.1),
            sortedNonzeroBlock z₀ μ (c j) * sortedNonzeroBlock z₀ ν (c j)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card Q - 1) ↦ 2 ≤ i.1),
            sortedNonzeroBlock z₀ μ i * sortedNonzeroBlock z₀ ν i :=
      Finset.sum_bij (fun j _ ↦ c j)
        (fun j hj ↦ by simpa [c] using hj)
        (fun _ _ _ _ h ↦ c.injective h)
        (fun i hi ↦ ⟨c.symm i, by simpa [c] using hi, by simp⟩)
        (fun _ _ ↦ rfl)
    simp only [Function.comp_apply, h0, h1, htail]
  have hw_min :
      smallestAtom wnz =
        sortedNonzeroBlock z₀ (opConv op μ ν) ⟨Fintype.card Q - 2, by omega⟩ := by
    rw [smallestAtom_eq_sortedAtoms wnz (by omega), ← hwnz_eq,
      sortedNonzeroBlock_eq_sortedAtoms z₀ (opConv op μ ν)]
    congr 1; ext; dsimp; omega
  have hw_max :
      largestAtom wnz = sortedNonzeroBlock z₀ (opConv op μ ν) ⟨0, by omega⟩ := by
    rw [largestAtom_eq_sortedAtoms wnz (by omega), ← hwnz_eq,
      sortedNonzeroBlock_eq_sortedAtoms z₀ (opConv op μ ν)]
    congr 1
  have hw_sec :
      secondLargestAtom wnz = sortedNonzeroBlock z₀ (opConv op μ ν) ⟨1, by omega⟩ := by
    rw [secondLargestAtom_eq_sortedAtoms wnz hcard2, ← hwnz_eq,
      sortedNonzeroBlock_eq_sortedAtoms z₀ (opConv op μ ν)]
    congr 1
  exact ⟨by linarith [hrearr.1, hA, hw_min], by linarith [hrearr.2.1, hC, hw_max],
    by linarith [hrearr.2.2, hB, hw_sec]⟩

theorem mulAntiAligned_le_opConv_ne_zero {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) (hk : 4 ≤ Fintype.card Q)
    (μ ν : Q → ℝ) {g : Q} (hg : g ≠ z₀) :
    mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤ opConv op μ ν g :=
  (mul_rearrangement hop hk μ ν).1.trans (sortedNonzeroBlock_last_le _ (by omega) hg)

theorem opConv_ne_zero_le_mulAligned {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) (hk : 4 ≤ Fintype.card Q)
    (μ ν : Q → ℝ) {g : Q} (hg : g ≠ z₀) :
    opConv op μ ν g ≤ mulAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) :=
  (le_sortedNonzeroBlock_zero _ (by omega) hg).trans (mul_rearrangement hop hk μ ν).2.1

/-- Multiplicative pairing-cap bound: for any two members `μ, ν ∈ body Q` (`4 ≤ card Q`), the
runner-up pairing of their sorted nonzero blocks is at most `capRoot (Fintype.card Q)`. -/
theorem mulRunnerUp_le_capRoot {Q : Type*} [Fintype Q] (z₀ : Q) (hk : 4 ≤ Fintype.card Q)
    {μ ν : Q → ℝ} (hμ : μ ∈ body Q) (hν : ν ∈ body Q) :
    mulRunnerUp (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ≤
      capRoot (Fintype.card Q) := by
  set k := Fintype.card Q
  have hk2 : 2 ≤ k := by omega
  have hn2 : 2 ≤ k - 1 := by omega
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  set x := sortedNonzeroBlock z₀ μ
  set y := sortedNonzeroBlock z₀ ν
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  let i₁ : Fin (k - 1) := ⟨1, hn2⟩
  let S₂ : Finset (Fin (k - 1)) := Finset.univ.filter (fun i : Fin (k - 1) ↦ 2 ≤ i.1)
  have hx₁_cap : x i₁ ≤ capRoot k :=
    (sortedNonzeroBlock_one_le_secondLargestAtom z₀ μ (by omega)).trans
      (secondLargestAtom_le_capRoot hk2 hμ)
  have hy₁_sec : y i₁ ≤ secondLargestAtom ν :=
    sortedNonzeroBlock_one_le_secondLargestAtom z₀ ν (by omega)
  have hy₁_cap : y i₁ ≤ capRoot k := hy₁_sec.trans (secondLargestAtom_le_capRoot hk2 hν)
  have hy₁_nn : 0 ≤ y i₁ := sortedNonzeroBlock_nonneg z₀ hν_s i₁
  have hpsi_y₁ : psi k (y i₁) ≤ smallestAtom ν :=
    (monotoneOn_psi_capRoot hk ⟨hy₁_nn, hy₁_cap⟩
      ⟨hy₁_nn.trans hy₁_sec, secondLargestAtom_le_capRoot hk2 hν⟩ hy₁_sec).trans
      (mem_body_iff.mp hν).2
  have hcard_S₂ : S₂.card = k - 3 := by
    have hc := card_filter_two_le (k - 1) hn2
    dsimp [S₂]; omega
  have hy₀_sharp : y i₀ ≤ sharpComp k (y i₁) := by
    have hy_sp := sum_fin_split_two_mr hn2 y
    rw [sum_sortedNonzeroBlock_eq_nonzeroMass z₀ hν_s, nonzeroMass_apply] at hy_sp
    have hz_floor : psi k (y i₁) ≤ ν z₀ := hpsi_y₁.trans (smallestAtom_le ν z₀)
    have htail_y : ((k - 3 : ℕ) : ℝ) * psi k (y i₁) ≤ ∑ i ∈ S₂, y i := by
      calc
        ((k - 3 : ℕ) : ℝ) * psi k (y i₁) = (S₂.card : ℝ) * psi k (y i₁) := by rw [hcard_S₂]
        _ = ∑ _ ∈ S₂, psi k (y i₁) := by simp
        _ ≤ ∑ i ∈ S₂, y i :=
          Finset.sum_le_sum fun i _ ↦ hpsi_y₁.trans (smallestAtom_le_sortedNonzeroBlock z₀ ν i)
    have hcast3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hcast3] at htail_y
    rw [sharpComp_eq]
    dsimp [i₀, i₁, S₂] at hy_sp htail_y ⊢
    linarith
  have hx_sum_le : x i₀ + x i₁ + ∑ i ∈ S₂, x i ≤ 1 := by
    have hx_sp := sum_fin_split_two_mr hn2 x
    rw [sum_sortedNonzeroBlock_eq_nonzeroMass z₀ hμ_s, nonzeroMass_apply] at hx_sp
    have hz_nn : 0 ≤ μ z₀ := (mem_Icc_of_mem_probSimplex hμ_s z₀).1
    dsimp [i₀, i₁, S₂] at hx_sp ⊢
    linarith
  have htail_xy : ∑ i ∈ S₂, x i * y i ≤ (1 - x i₀ - x i₁) * y i₁ := by
    calc
      ∑ i ∈ S₂, x i * y i ≤ ∑ i ∈ S₂, x i * y i₁ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact mul_le_mul_of_nonneg_left
          (antitone_sortedNonzeroBlock z₀ ν (show (1 : ℕ) ≤ i.1 by omega))
          (sortedNonzeroBlock_nonneg z₀ hμ_s i)
      _ = (∑ i ∈ S₂, x i) * y i₁ := by rw [← Finset.sum_mul]
      _ ≤ (1 - x i₀ - x i₁) * y i₁ :=
        mul_le_mul_of_nonneg_right (by linarith [hx_sum_le]) hy₁_nn
  have hB_step1 : mulRunnerUp x y ≤ y i₁ + x i₁ * (y i₀ - y i₁) := by
    rw [mulRunnerUp_eq_of_two_le hn2]
    have hexp : x i₀ * y i₁ + x i₁ * y i₀ + (1 - x i₀ - x i₁) * y i₁ =
        y i₁ + x i₁ * (y i₀ - y i₁) := by ring
    dsimp [i₀, i₁, S₂] at htail_xy hexp ⊢
    linarith
  have hy1_le_y0 : y i₁ ≤ y i₀ := antitone_sortedNonzeroBlock z₀ ν (show (0 : ℕ) ≤ 1 by omega)
  have hT_pos : 0 < capRoot k := (capRoot_mem_Ioo hk2).1
  have hB_step2 :
      y i₁ + x i₁ * (y i₀ - y i₁) ≤ y i₁ + capRoot k * (sharpComp k (y i₁) - y i₁) := by
    have h1 := mul_le_mul_of_nonneg_right hx₁_cap (sub_nonneg.mpr hy1_le_y0)
    have h2 := mul_le_mul_of_nonneg_left
      (show y i₀ - y i₁ ≤ sharpComp k (y i₁) - y i₁ by linarith) hT_pos.le
    linarith
  set t := y i₁
  set T := capRoot k
  let b : ℝ := t / T
  have hb0 : 0 ≤ b := div_nonneg hy₁_nn hT_pos.le
  have ha0 : 0 ≤ 1 - b := sub_nonneg.mpr ((div_le_one hT_pos).mpr hy₁_cap)
  have hcomb : b * T = t := div_mul_cancel₀ t hT_pos.ne'
  have hpsi_conc : b * psi k T ≤ psi k t := by
    have hc := (concaveOn_psi hk2).2 ⟨le_rfl, zero_le_one⟩ (capRoot_mem_Icc k) ha0 hb0
      (sub_add_cancel 1 b)
    have hc' : (1 - b) * psi k 0 + b * psi k T ≤ psi k ((1 - b) * 0 + b * T) := hc
    simpa [hcomb, psi_zero] using hc'
  have hk2_nn : 0 ≤ (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith
  have hcap_conc : b ≤ capFunc k t := by
    have h1 : b * capFunc k T ≤ capFunc k t := by
      rw [capFunc_eq, capFunc_eq]
      linarith [mul_le_mul_of_nonneg_left hpsi_conc hk2_nn, hcomb]
    rwa [capFunc_capRoot hk2, mul_one] at h1
  have ht_le_T_cap : t ≤ T * capFunc k t := by
    linarith [mul_le_mul_of_nonneg_left hcap_conc hT_pos.le, hcomb]
  have hB_step3 : t + T * (sharpComp k t - t) ≤ T := by
    have hsharp : sharpComp k t - t = 1 - capFunc k t := by linarith [capFunc_add_sharpComp k t]
    rw [hsharp]; linarith
  exact hB_step1.trans (hB_step2.trans hB_step3)

/-! ## Baseline inequalities after rearrangement -/

/-- For any two probability laws `μ, ν ∈ probSimplex Q`, the common nonzero baseline is at most
the anti-aligned pairing of their sorted nonzero blocks. -/
theorem mulBaseline_le_mulAntiAligned {Q : Type*} [Fintype Q] (z₀ : Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    mulBaseline z₀ μ ν ≤
      mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) := by
  rw [mulAntiAligned_sortedNonzeroBlock_eq_add z₀ hμ hν]
  have hnn : 0 ≤ mulAntiAligned (sortedResidualBlock z₀ μ) (sortedResidualBlock z₀ ν) := by
    rw [mulAntiAligned_eq]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sortedResidualBlock_nonneg z₀ μ i) (sortedResidualBlock_nonneg z₀ ν i.rev)
  linarith

/-- For two D-type members `μ, ν ∈ body Q` (`4 ≤ card Q`), the common nonzero baseline dominates
`psi (card Q)` applied to `1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν`. -/
theorem psi_opConv_zero_le_mulBaseline {Q : Type*} [Fintype Q] {z₀ : Q}
    (hk : 4 ≤ Fintype.card Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ body Q) (hν : ν ∈ body Q) (hDμ : IsDType z₀ μ) (hDν : IsDType z₀ ν) :
    psi (Fintype.card Q) (1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν) ≤ mulBaseline z₀ μ ν := by
  set k := Fintype.card Q
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  set r := nonzeroMass z₀ μ
  set s := nonzeroMass z₀ ν
  set R := residualTotal z₀ μ
  set S := residualTotal z₀ ν
  have hS_nn : 0 ≤ S := residualTotal_nonneg z₀ hν_s
  have hr_nn : 0 ≤ r := (nonzeroMass_mem_Icc hμ_s).1
  have hR_le : R ≤ r ^ k := residualTotal_le_nonzeroMass_pow_of_isDType hk hμ hDμ
  have hS_le : S ≤ s ^ k := residualTotal_le_nonzeroMass_pow_of_isDType hk hν hDν
  have hRS_le : R * S ≤ (r * s) ^ k := by
    rw [mul_pow]
    exact mul_le_mul hR_le hS_le hS_nn (pow_nonneg hr_nn k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [psi_one_sub, mulBaseline_eq_div z₀ (by omega), hcast,
    div_le_div_iff_of_pos_right hk1_pos]
  linarith

/-- Absorbing-zero convolution form of `psi_opConv_zero_le_mulBaseline`. -/
theorem psi_opConv_apply_zero_le_mulBaseline {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) (hk : 4 ≤ Fintype.card Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ body Q) (hν : ν ∈ body Q) (hDμ : IsDType z₀ μ) (hDν : IsDType z₀ ν) :
    psi (Fintype.card Q) (opConv op μ ν z₀) ≤ mulBaseline z₀ μ ν := by
  rw [opConv_zero_eq hop (mem_probSimplex_of_mem_body hμ) (mem_probSimplex_of_mem_body hν)]
  exact psi_opConv_zero_le_mulBaseline hk hμ hν hDμ hDν

/-- For any two probability laws `μ, ν ∈ probSimplex Q` on a carrier of cardinality at least `2`,
the common nonzero baseline does not exceed the product zero mass
`1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν`. -/
theorem mulBaseline_le_opConv_zero {Q : Type*} [Fintype Q] (z₀ : Q)
    (hk : 2 ≤ Fintype.card Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    mulBaseline z₀ μ ν ≤ 1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν := by
  set k := Fintype.card Q
  set r := nonzeroMass z₀ μ
  set s := nonzeroMass z₀ ν
  set R := residualTotal z₀ μ
  set S := residualTotal z₀ ν
  have hr := nonzeroMass_mem_Icc (z₀ := z₀) hμ
  have hs := nonzeroMass_mem_Icc (z₀ := z₀) hν
  have hR_nn : 0 ≤ R := residualTotal_nonneg z₀ hμ
  have hS_nn : 0 ≤ S := residualTotal_nonneg z₀ hν
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk; linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hRS_ge : (k : ℝ) * r * s - ((k : ℝ) - 1) ≤ R * S := by
    by_cases hlow : (k : ℝ) * r * s - ((k : ℝ) - 1) ≤ 0
    · exact hlow.trans (mul_nonneg hR_nn hS_nn)
    · push Not at hlow
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hm_le : smallestAtom μ ≤ 1 - r := by
        have h := smallestAtom_le μ z₀; dsimp [r]; rw [nonzeroMass_apply]; linarith
      have hℓ_le : smallestAtom ν ≤ 1 - s := by
        have h := smallestAtom_le ν z₀; dsimp [s]; rw [nonzeroMass_apply]; linarith
      have hR_low : (k : ℝ) * r - ((k : ℝ) - 1) ≤ R := by
        have hmul := mul_le_mul_of_nonneg_left hm_le hk1_pos.le
        dsimp [R]; rw [residualTotal_eq, hcast]; linarith
      have hS_low : (k : ℝ) * s - ((k : ℝ) - 1) ≤ S := by
        have hmul := mul_le_mul_of_nonneg_left hℓ_le hk1_pos.le
        dsimp [S]; rw [residualTotal_eq, hcast]; linarith
      have hks_pos : 0 ≤ (k : ℝ) * s - ((k : ℝ) - 1) := by
        have hmul_le : (k : ℝ) * r * s ≤ (k : ℝ) * 1 * s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr.2 hk_nn) hs.1
        linarith
      have hprod_le :
          ((k : ℝ) * r - ((k : ℝ) - 1)) * ((k : ℝ) * s - ((k : ℝ) - 1)) ≤ R * S :=
        mul_le_mul hR_low hS_low hks_pos hR_nn
      have hid :
          ((k : ℝ) * r - ((k : ℝ) - 1)) * ((k : ℝ) * s - ((k : ℝ) - 1)) -
              ((k : ℝ) * r * s - ((k : ℝ) - 1)) =
            (k : ℝ) * ((k : ℝ) - 1) * (1 - r) * (1 - s) := by ring
      have hexcess : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * (1 - r) * (1 - s) := by
        have : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
        have : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        positivity
      linarith
  rw [mulBaseline_eq_div z₀ hk, hcast, div_le_iff₀ hk1_pos]
  linarith

/-- Absorbing-zero convolution form of `mulBaseline_le_opConv_zero`. -/
theorem mulBaseline_le_opConv_apply_zero {Q : Type*} [Fintype Q] {z₀ : Q} {op : Q → Q → Q}
    (hop : IsAbsorbingZeroQuasigroupOp z₀ op) (hk : 2 ≤ Fintype.card Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ probSimplex Q) (hν : ν ∈ probSimplex Q) :
    mulBaseline z₀ μ ν ≤ opConv op μ ν z₀ := by
  rw [opConv_zero_eq hop hμ hν]
  exact mulBaseline_le_opConv_zero z₀ hk hμ hν

/-- Combined D×D baseline estimates: for two D-type members `μ, ν ∈ body Q` (`4 ≤ card Q`),
`psi (card Q) z ≤ c ≤ A` and `c ≤ z`, where `z = 1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν` and
`c = mulBaseline z₀ μ ν`. -/
theorem dd_baseline_bounds {Q : Type*} [Fintype Q] {z₀ : Q}
    (hk : 4 ≤ Fintype.card Q) {μ ν : Q → ℝ}
    (hμ : μ ∈ body Q) (hν : ν ∈ body Q) (hDμ : IsDType z₀ μ) (hDν : IsDType z₀ ν) :
    psi (Fintype.card Q) (1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν) ≤ mulBaseline z₀ μ ν ∧
      mulBaseline z₀ μ ν ≤
        mulAntiAligned (sortedNonzeroBlock z₀ μ) (sortedNonzeroBlock z₀ ν) ∧
      mulBaseline z₀ μ ν ≤ 1 - nonzeroMass z₀ μ * nonzeroMass z₀ ν := by
  have hμ_s := mem_probSimplex_of_mem_body hμ
  have hν_s := mem_probSimplex_of_mem_body hν
  exact ⟨psi_opConv_zero_le_mulBaseline hk hμ hν hDμ hDν,
    mulBaseline_le_mulAntiAligned z₀ hμ_s hν_s,
    mulBaseline_le_opConv_zero z₀ (by omega) hμ_s hν_s⟩

end Papers.arxiv_2608_00081

end
