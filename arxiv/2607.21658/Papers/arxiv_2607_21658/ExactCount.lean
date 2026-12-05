module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.LengthFormula
public import Papers.arxiv_2607_21658.Constants

import Papers.arxiv_2607_21658.Variational
import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact Fiber Counts, Filtered Counting, and Binomial-Entropy Estimates

Establishes the exact closed-form combinatorial decomposition of directional word-ball fibers,
word-sphere fibers, and filtered word-ball subsets in `L_F = F ≀ ℤ`, proves
positivity of sphere fibers for `n ≥ 3` (while recording the exceptional vanishing `S_0(2) = 0`),
establishes the non-asymptotic binomial-entropy sandwich (`\eqref{eq:entropy}`), and embeds every
feasible counting term inside the rescaled variational polytope `Δ_{j / (n + 2)}`.

## Main declarations

* `Papers.arxiv_2607_21658.forcedSiteFinset`,
  `Papers.arxiv_2607_21658.interiorSiteFinset`,
  `Papers.arxiv_2607_21658.fiberTermCount`,
  `Papers.arxiv_2607_21658.fiberTermFilterCount`,
  `Papers.arxiv_2607_21658.sphereTermCount`.
* `Papers.arxiv_2607_21658.configFiberEquiv`,
  `Papers.arxiv_2607_21658.natCard_configFiber`,
  `Papers.arxiv_2607_21658.card_fiberFinset_filter_lamplighter`,
  `Papers.arxiv_2607_21658.card_wordBall_filter_lamplighter`,
  `Papers.arxiv_2607_21658.fiberCount_lamplighter_eq`,
  `Papers.arxiv_2607_21658.sphereFiberCount_lamplighter_eq`.
* `Papers.arxiv_2607_21658.one_le_fiberCount_lamplighter`,
  `Papers.arxiv_2607_21658.one_le_sphereFiberCount_abs_eq`,
  `Papers.arxiv_2607_21658.one_le_sphereFiberCount_lamplighter`,
  `Papers.arxiv_2607_21658.sphereFiberCount_zero_two_lamplighter`,
  `Papers.arxiv_2607_21658.le_fiberCount_of_fiberTerm`,
  `Papers.arxiv_2607_21658.le_sphereFiberCount_of_fiberTerm`.
* `Papers.arxiv_2607_21658.choose_mul_pow_le_exp_lampEntropy`,
  `Papers.arxiv_2607_21658.exp_lampEntropy_div_le_choose_mul_pow`,
  `Papers.arxiv_2607_21658.mem_variationalPolytope_of_fiberTerm`,
  `Papers.arxiv_2607_21658.variationalFunctional_mul_of_fiberTerm`,
  `Papers.arxiv_2607_21658.variationalFunctional_of_fiberTerm_le`,
  `Papers.arxiv_2607_21658.spectrum_of_fiberTerm_le`,
  `Papers.arxiv_2607_21658.fiberTermFilterCount_cast_le_of_forall`,
  `Papers.arxiv_2607_21658.fiberCount_cast_le_exp_spectrum`.

## Source correspondence

Corresponds to Section 2 (`\label{lem:count}`, `\eqref{eq:entropy}`, lines 190–210) and the
combinatorial upper-bound estimates in Section 4 (lines 281–285) and Section 5 (lines 368–371,
409–410) of `arXiv:2607.21658v1`.

## Formalization Notes

None for the results in this module.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2607_21658

/-! ### 1. Site Finsets, Term Counts, and Arithmetic Guards -/

section TermCounts

/-- For a nontrivial finite type `F`, `1 ≤ Fintype.card F - 1`. -/
theorem one_le_card_sub_one {F : Type*} [Fintype F] [Nontrivial F] :
    1 ≤ Fintype.card F - 1 := by
  have hlt : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- `forcedEndCount eMinus ePlus ≤ eMinus + ePlus`. -/
theorem forcedEndCount_le_add (eMinus ePlus : ℕ) :
    forcedEndCount eMinus ePlus ≤ eMinus + ePlus := by
  rw [forcedEndCount_apply]
  split_ifs <;> omega

/-- The interior site count `j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus` is always
at least `1`. -/
theorem one_le_interiorSiteCount (j eMinus ePlus : ℕ) :
    1 ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus := by
  have hf := forcedEndCount_le_add eMinus ePlus
  omega

/-- `j ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus` for all `j, eMinus, ePlus`. -/
theorem j_le_interiorSiteCount (j eMinus ePlus : ℕ) :
    j ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus := by
  have hf := forcedEndCount_le_add eMinus ePlus
  omega

/-- The forced endpoint sites for nonnegative cursor `j` and extensions `(eMinus, ePlus)`. -/
def forcedSiteFinset (j eMinus ePlus : ℕ) : Finset ℤ :=
  (if 0 < eMinus then {-(eMinus : ℤ)} else ∅) ∪
    (if 0 < ePlus then {(j : ℤ) + (ePlus : ℤ)} else ∅)

/-- Definitional unfolding of `forcedSiteFinset`. -/
theorem forcedSiteFinset_def (j eMinus ePlus : ℕ) :
    forcedSiteFinset j eMinus ePlus =
      (if 0 < eMinus then {-(eMinus : ℤ)} else ∅) ∪
        (if 0 < ePlus then {(j : ℤ) + (ePlus : ℤ)} else ∅) := by rfl

/-- Membership characterization for `forcedSiteFinset`. -/
@[simp, grind =]
theorem mem_forcedSiteFinset_iff {j eMinus ePlus : ℕ} {i : ℤ} :
    i ∈ forcedSiteFinset j eMinus ePlus ↔
      (0 < eMinus ∧ i = -(eMinus : ℤ)) ∨ (0 < ePlus ∧ i = (j : ℤ) + (ePlus : ℤ)) := by
  rw [forcedSiteFinset_def, Finset.mem_union]
  by_cases hm : 0 < eMinus <;> by_cases hp : 0 < ePlus <;> simp [hm, hp]

/-- Cardinality of `forcedSiteFinset j eMinus ePlus` equals `forcedEndCount eMinus ePlus`. -/
theorem card_forcedSiteFinset (j eMinus ePlus : ℕ) :
    (forcedSiteFinset j eMinus ePlus).card = forcedEndCount eMinus ePlus := by
  rw [forcedSiteFinset_def, forcedEndCount_apply]
  split_ifs with hm hp
  · have hdisj : Disjoint ({-(eMinus : ℤ)} : Finset ℤ) {(j : ℤ) + (ePlus : ℤ)} := by
      rw [Finset.disjoint_singleton]
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_singleton]
  · simp
  · simp
  · simp

/-- The interior sites for nonnegative cursor `j` and extensions `(eMinus, ePlus)`. -/
def interiorSiteFinset (j eMinus ePlus : ℕ) : Finset ℤ :=
  Finset.Icc (if 0 < eMinus then -(eMinus : ℤ) + 1 else -(eMinus : ℤ))
    (if 0 < ePlus then (j : ℤ) + (ePlus : ℤ) - 1 else (j : ℤ) + (ePlus : ℤ))

/-- Definitional unfolding of `interiorSiteFinset`. -/
theorem interiorSiteFinset_def (j eMinus ePlus : ℕ) :
    interiorSiteFinset j eMinus ePlus =
      Finset.Icc (if 0 < eMinus then -(eMinus : ℤ) + 1 else -(eMinus : ℤ))
        (if 0 < ePlus then (j : ℤ) + (ePlus : ℤ) - 1 else (j : ℤ) + (ePlus : ℤ)) := by rfl

/-- Membership characterization for `interiorSiteFinset`. -/
@[simp, grind =]
theorem mem_interiorSiteFinset_iff {j eMinus ePlus : ℕ} {i : ℤ} :
    i ∈ interiorSiteFinset j eMinus ePlus ↔
      -(eMinus : ℤ) ≤ i ∧ i ≤ (j : ℤ) + (ePlus : ℤ) ∧
        (0 < eMinus → i ≠ -(eMinus : ℤ)) ∧ (0 < ePlus → i ≠ (j : ℤ) + (ePlus : ℤ)) := by
  rw [interiorSiteFinset_def, Finset.mem_Icc]
  split_ifs <;> omega

/-- `forcedSiteFinset` and `interiorSiteFinset` are disjoint. -/
theorem disjoint_forcedSiteFinset_interiorSiteFinset (j eMinus ePlus : ℕ) :
    Disjoint (forcedSiteFinset j eMinus ePlus) (interiorSiteFinset j eMinus ePlus) := by
  rw [Finset.disjoint_left]
  intro i hf hi
  rw [mem_forcedSiteFinset_iff] at hf
  rw [mem_interiorSiteFinset_iff] at hi
  rcases hf with ⟨hm, rfl⟩ | ⟨hp, rfl⟩
  · exact hi.2.2.1 hm rfl
  · exact hi.2.2.2 hp rfl

/-- The forced and interior sites partition `[-(eMinus : ℤ), (j : ℤ) + (ePlus : ℤ)]`. -/
theorem forcedSiteFinset_union_interiorSiteFinset (j eMinus ePlus : ℕ) :
    forcedSiteFinset j eMinus ePlus ∪ interiorSiteFinset j eMinus ePlus =
      Finset.Icc (-(eMinus : ℤ)) ((j : ℤ) + (ePlus : ℤ)) := by
  ext i
  simp only [Finset.mem_union, mem_forcedSiteFinset_iff, mem_interiorSiteFinset_iff,
    Finset.mem_Icc]
  constructor
  · rintro ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨h1, h2, _⟩)
    · omega
    · omega
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases hm : 0 < eMinus ∧ i = -(eMinus : ℤ)
    · exact Or.inl (Or.inl hm)
    · by_cases hp : 0 < ePlus ∧ i = (j : ℤ) + (ePlus : ℤ)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨h1, h2, fun h heq ↦ hm ⟨h, heq⟩, fun h heq ↦ hp ⟨h, heq⟩⟩

/-- Cardinality of `interiorSiteFinset j eMinus ePlus`. -/
theorem card_interiorSiteFinset (j eMinus ePlus : ℕ) :
    (interiorSiteFinset j eMinus ePlus).card =
      j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus := by
  rw [interiorSiteFinset_def, Int.card_Icc, forcedEndCount_apply]
  split_ifs <;> omega

/-- Filtered binomial-sum term indexed by `(j, eMinus, ePlus)` in the ball of radius `n`,
filtering `(hullLength, lampCount)` by `P`. -/
def fiberTermFilterCount (r j eMinus ePlus n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] : ℕ :=
  let L := j + eMinus + ePlus
  let f := forcedEndCount eMinus ePlus
  let M := L + 1 - f
  if 2 * L + f ≤ n + j then
    r ^ f *
      ∑ k ∈ (Finset.range (min M (n + j - 2 * L - f) + 1)).filter (fun k ↦ P (L, k + f)),
        M.choose k * r ^ k
  else 0

/-- Definitional unfolding of `fiberTermFilterCount`. -/
theorem fiberTermFilterCount_def (r j eMinus ePlus n : ℕ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    fiberTermFilterCount r j eMinus ePlus n P =
      let L := j + eMinus + ePlus
      let f := forcedEndCount eMinus ePlus
      let M := L + 1 - f
      if 2 * L + f ≤ n + j then
        r ^ f *
          ∑ k ∈ (Finset.range (min M (n + j - 2 * L - f) + 1)).filter (fun k ↦ P (L, k + f)),
            M.choose k * r ^ k
      else 0 := by rfl

/-- Expanded evaluation of `fiberTermFilterCount`. -/
theorem fiberTermFilterCount_apply (r j eMinus ePlus n : ℕ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    fiberTermFilterCount r j eMinus ePlus n P =
      if 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus ≤ n + j then
        r ^ forcedEndCount eMinus ePlus *
          ∑ k ∈ (Finset.range (min (j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus)
              (n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus) + 1)).filter
              (fun k ↦ P (j + eMinus + ePlus, k + forcedEndCount eMinus ePlus)),
            (j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k * r ^ k
      else 0 := by rfl

/-- Unfiltered binomial-sum term indexed by `(j, eMinus, ePlus)` in the ball of radius `n`. -/
def fiberTermCount (r j eMinus ePlus n : ℕ) : ℕ :=
  let L := j + eMinus + ePlus
  let f := forcedEndCount eMinus ePlus
  let M := L + 1 - f
  if 2 * L + f ≤ n + j then
    r ^ f * ∑ k ∈ Finset.range (min M (n + j - 2 * L - f) + 1), M.choose k * r ^ k
  else 0

/-- Definitional unfolding of `fiberTermCount`. -/
theorem fiberTermCount_def (r j eMinus ePlus n : ℕ) :
    fiberTermCount r j eMinus ePlus n =
      let L := j + eMinus + ePlus
      let f := forcedEndCount eMinus ePlus
      let M := L + 1 - f
      if 2 * L + f ≤ n + j then
        r ^ f * ∑ k ∈ Finset.range (min M (n + j - 2 * L - f) + 1), M.choose k * r ^ k
      else 0 := by rfl

/-- Expanded evaluation of `fiberTermCount`. -/
theorem fiberTermCount_apply (r j eMinus ePlus n : ℕ) :
    fiberTermCount r j eMinus ePlus n =
      if 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus ≤ n + j then
        r ^ forcedEndCount eMinus ePlus *
          ∑ k ∈ Finset.range (min (j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus)
              (n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus) + 1),
            (j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k * r ^ k
      else 0 := by rfl

/-- Specializing `fiberTermFilterCount` to `fun _ ↦ True` gives `fiberTermCount`. -/
@[simp]
theorem fiberTermFilterCount_true (r j eMinus ePlus n : ℕ) :
    fiberTermFilterCount r j eMinus ePlus n (fun _ ↦ True) =
      fiberTermCount r j eMinus ePlus n := by
  simp [fiberTermFilterCount_apply, fiberTermCount_apply]

/-- Single binomial term indexed by `(j, eMinus, ePlus)` on the sphere of radius `n`. -/
def sphereTermCount (r j eMinus ePlus n : ℕ) : ℕ :=
  let L := j + eMinus + ePlus
  let f := forcedEndCount eMinus ePlus
  let M := L + 1 - f
  if 2 * L + f ≤ n + j ∧ n + j - 2 * L - f ≤ M then
    r ^ f * (M.choose (n + j - 2 * L - f) * r ^ (n + j - 2 * L - f))
  else 0

/-- Definitional unfolding of `sphereTermCount`. -/
theorem sphereTermCount_def (r j eMinus ePlus n : ℕ) :
    sphereTermCount r j eMinus ePlus n =
      let L := j + eMinus + ePlus
      let f := forcedEndCount eMinus ePlus
      let M := L + 1 - f
      if 2 * L + f ≤ n + j ∧ n + j - 2 * L - f ≤ M then
        r ^ f * (M.choose (n + j - 2 * L - f) * r ^ (n + j - 2 * L - f))
      else 0 := by rfl

/-- Expanded evaluation of `sphereTermCount`. -/
theorem sphereTermCount_apply (r j eMinus ePlus n : ℕ) :
    sphereTermCount r j eMinus ePlus n =
      if 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus ≤ n + j ∧
          n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus ≤
            j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus then
        r ^ forcedEndCount eMinus ePlus *
          ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose
            (n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus) *
              r ^ (n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus))
      else 0 := by rfl

/-- Specializing `fiberTermFilterCount` to the word-sphere condition gives `sphereTermCount`. -/
@[simp]
theorem fiberTermFilterCount_sphere (r j eMinus ePlus n : ℕ) :
    fiberTermFilterCount r j eMinus ePlus n (fun p ↦ p.2 + 2 * p.1 - j = n) =
      sphereTermCount r j eMinus ePlus n := by
  rw [fiberTermFilterCount_apply, sphereTermCount_apply]
  set L := j + eMinus + ePlus
  set f := forcedEndCount eMinus ePlus
  set M := L + 1 - f
  by_cases h1 : 2 * L + f ≤ n + j
  · simp only [h1, ↓reduceIte, true_and]
    set k₀ := n + j - 2 * L - f
    have hcond : ∀ k : ℕ, k + f + 2 * L - j = n ↔ k = k₀ := by
      intro k
      have hjL : j ≤ 2 * L := by omega
      omega
    by_cases h2 : k₀ ≤ M
    · have hmin : min M k₀ = k₀ := min_eq_right h2
      have hfilt : (Finset.range (min M k₀ + 1)).filter (fun k ↦ k + f + 2 * L - j = n) =
          {k₀} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmin]
        rw [hcond k]
        omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hfilt, Finset.sum_singleton]
    · have hfilt : (Finset.range (min M k₀ + 1)).filter (fun k ↦ k + f + 2 * L - j = n) =
          ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rw [hcond k]
        intro ⟨hk1, hk2⟩
        have hmin_le : min M k₀ ≤ M := min_le_left M k₀
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), hfilt, Finset.sum_empty, mul_zero]
  · have h1' : ¬ (2 * L + f ≤ n + j ∧ n + j - 2 * L - f ≤ M) := fun h ↦ h1 h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h1')]

end TermCounts

/-! ### 2. Master Combinatorial Bijection and Exact Counting Formulas -/

section MasterBijection

private lemma hullLeft_eq_of_cursor_nat {F : Type*} [Group F] {x : Lamplighter F}
    {j eMinus : ℕ} (hcur : cursor x = (j : ℤ)) (hl : leftExt x = eMinus) :
    hullLeft x = -(eMinus : ℤ) := by
  have h := coe_leftExt x
  rw [hcur, hl] at h
  have hmin : min (0 : ℤ) (j : ℤ) = 0 := min_eq_left (Int.natCast_nonneg j)
  omega

private lemma hullRight_eq_of_cursor_nat {F : Type*} [Group F] {x : Lamplighter F}
    {j ePlus : ℕ} (hcur : cursor x = (j : ℤ)) (hr : rightExt x = ePlus) :
    hullRight x = (j : ℤ) + (ePlus : ℤ) := by
  have h := coe_rightExt x
  rw [hcur, hr] at h
  have hmax : max (0 : ℤ) (j : ℤ) = (j : ℤ) := max_eq_right (Int.natCast_nonneg j)
  omega

private lemma interiorSites_eq_interiorSiteFinset {F : Type*} [Group F] {x : Lamplighter F}
    {j eMinus ePlus : ℕ} (hcur : cursor x = (j : ℤ)) (hl : leftExt x = eMinus)
    (hr : rightExt x = ePlus) :
    interiorSites x = interiorSiteFinset j eMinus ePlus := by
  rw [interiorSites_def, interiorSiteFinset_def, hl, hr,
    hullLeft_eq_of_cursor_nat hcur hl, hullRight_eq_of_cursor_nat hcur hr]

private lemma hullLength_eq_of_cursor_nat {F : Type*} [Group F] {x : Lamplighter F}
    {j eMinus ePlus : ℕ} (hcur : cursor x = (j : ℤ)) (hl : leftExt x = eMinus)
    (hr : rightExt x = ePlus) :
    hullLength x = j + eMinus + ePlus := by
  rw [hullLength_eq_abs_add_ext, hcur, hl, hr]
  simp

private lemma forcedSiteFinset_subset_lampSupport {F : Type*} [Group F] {x : Lamplighter F}
    {j eMinus ePlus : ℕ} (hcur : cursor x = (j : ℤ)) (hl : leftExt x = eMinus)
    (hr : rightExt x = ePlus) :
    forcedSiteFinset j eMinus ePlus ⊆ lampSupport x := by
  intro i hi
  rw [mem_forcedSiteFinset_iff] at hi
  rcases hi with ⟨hm, rfl⟩ | ⟨hp, rfl⟩
  · rw [← hullLeft_eq_of_cursor_nat hcur hl]
    exact hullLeft_mem_lampSupport_of_leftExt_pos (hl ▸ hm)
  · rw [← hullRight_eq_of_cursor_nat hcur hr]
    exact hullRight_mem_lampSupport_of_rightExt_pos (hr ▸ hp)

private lemma lampSupport_subset_forced_union_interior {F : Type*} [Group F] {x : Lamplighter F}
    {j eMinus ePlus : ℕ} (hcur : cursor x = (j : ℤ)) (hl : leftExt x = eMinus)
    (hr : rightExt x = ePlus) :
    lampSupport x ⊆ forcedSiteFinset j eMinus ePlus ∪ interiorSiteFinset j eMinus ePlus := by
  rw [forcedSiteFinset_union_interiorSiteFinset]
  intro i hi
  have hmem := mem_Icc_hull_of_mem_lampSupport hi
  rw [hullLeft_eq_of_cursor_nat hcur hl, hullRight_eq_of_cursor_nat hcur hr] at hmem
  exact Finset.mem_Icc.mpr hmem

private lemma sigma_powersetCard_ext {α β : Type*} {S : Finset α} {k : ℕ}
    {T₁ T₂ : S.powersetCard k} {f₁ : ↥T₁.1 → β} {f₂ : ↥T₂.1 → β}
    (hT : T₁.1 = T₂.1)
    (hf : ∀ i (hi₁ : i ∈ T₁.1) (hi₂ : i ∈ T₂.1), f₁ ⟨i, hi₁⟩ = f₂ ⟨i, hi₂⟩) :
    (⟨T₁, f₁⟩ : Σ T : S.powersetCard k, (↥T.1 → β)) = ⟨T₂, f₂⟩ := by
  obtain ⟨T₁, h1⟩ := T₁
  obtain ⟨T₂, h2⟩ := T₂
  dsimp only at hT hf ⊢
  subst hT
  congr 1
  ext ⟨i, hi⟩
  exact hf i hi hi

private noncomputable def buildConfig {F : Type*} [Group F] (j eMinus ePlus k : ℕ)
    (fForced : ↥(forcedSiteFinset j eMinus ePlus) → {c : F // c ≠ 1})
    (T : (interiorSiteFinset j eMinus ePlus).powersetCard k)
    (fInt : ↥T.1 → {c : F // c ≠ 1}) : Lamplighter F := by
  let η : ℤ → F := fun i ↦
    if hiF : i ∈ forcedSiteFinset j eMinus ePlus then (fForced ⟨i, hiF⟩).1
    else if hiT : i ∈ T.1 then (fInt ⟨i, hiT⟩).1
    else 1
  have hfin : (Function.mulSupport (fun m : Multiplicative ℤ ↦
      η (Multiplicative.toAdd m))).Finite := by
    refine Set.Finite.subset
      (((forcedSiteFinset j eMinus ePlus ∪ T.1).image Multiplicative.ofAdd).finite_toSet)
      fun m hm ↦ ?_
    rw [Function.mem_mulSupport] at hm
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨Multiplicative.toAdd m, Finset.mem_union.mpr ?_, by simp⟩
    dsimp only [η] at hm
    by_cases hiF : Multiplicative.toAdd m ∈ forcedSiteFinset j eMinus ePlus
    · exact Or.inl hiF
    · by_cases hiT : Multiplicative.toAdd m ∈ T.1
      · exact Or.inr hiT
      · exfalso
        apply hm
        simp only [hiF, hiT, ↓reduceDIte]
  exact ⟨⟨fun m ↦ η (Multiplicative.toAdd m), Subgroup.mem_restrictedPi.mpr hfin⟩,
    Multiplicative.ofAdd (j : ℤ)⟩

private lemma buildConfig_left_apply {F : Type*} [Group F] (j eMinus ePlus k : ℕ)
    (fForced : ↥(forcedSiteFinset j eMinus ePlus) → {c : F // c ≠ 1})
    (T : (interiorSiteFinset j eMinus ePlus).powersetCard k)
    (fInt : ↥T.1 → {c : F // c ≠ 1}) (i : ℤ) :
    ((buildConfig j eMinus ePlus k fForced T fInt).left : Multiplicative ℤ → F)
        (Multiplicative.ofAdd i) =
      if hiF : i ∈ forcedSiteFinset j eMinus ePlus then (fForced ⟨i, hiF⟩).1
      else if hiT : i ∈ T.1 then (fInt ⟨i, hiT⟩).1
      else 1 := by
  dsimp only [buildConfig]
  simp only [toAdd_ofAdd]

private lemma cursor_buildConfig {F : Type*} [Group F] (j eMinus ePlus k : ℕ)
    (fForced : ↥(forcedSiteFinset j eMinus ePlus) → {c : F // c ≠ 1})
    (T : (interiorSiteFinset j eMinus ePlus).powersetCard k)
    (fInt : ↥T.1 → {c : F // c ≠ 1}) :
    cursor (buildConfig j eMinus ePlus k fForced T fInt) = (j : ℤ) := by
  simp [buildConfig, cursor_def]

private lemma lampSupport_buildConfig {F : Type*} [Group F] (j eMinus ePlus k : ℕ)
    (fForced : ↥(forcedSiteFinset j eMinus ePlus) → {c : F // c ≠ 1})
    (T : (interiorSiteFinset j eMinus ePlus).powersetCard k)
    (fInt : ↥T.1 → {c : F // c ≠ 1}) :
    lampSupport (buildConfig j eMinus ePlus k fForced T fInt) =
      forcedSiteFinset j eMinus ePlus ∪ T.1 := by
  classical
  ext i
  rw [mem_lampSupport_iff, buildConfig_left_apply, Finset.mem_union]
  by_cases hiF : i ∈ forcedSiteFinset j eMinus ePlus
  · simp [hiF, (fForced ⟨i, hiF⟩).2]
  · by_cases hiT : i ∈ T.1
    · simp [hiF, hiT, (fInt ⟨i, hiT⟩).2]
    · simp [hiF, hiT]

/-- Master bijection decomposing lamplighter elements with fixed nonnegative cursor `j`,
hull extensions `(eMinus, ePlus)`, and interior lamp count `k` into forced endpoint lamp values,
a `k`-element subset of interior sites, and interior lamp values. -/
noncomputable def configFiberEquiv {F : Type*} [Group F] (j eMinus ePlus k : ℕ) :
    {x : Lamplighter F //
      cursor x = (j : ℤ) ∧ leftExt x = eMinus ∧ rightExt x = ePlus ∧
        interiorLampCount x = k} ≃
      ((↥(forcedSiteFinset j eMinus ePlus) → {c : F // c ≠ 1}) ×
        Σ T : (interiorSiteFinset j eMinus ePlus).powersetCard k,
          (↥T.1 → {c : F // c ≠ 1})) := by
  classical
  refine
    { toFun := fun ⟨x, hcur, hl, hr, hk⟩ ↦
        let fForced : ↥(forcedSiteFinset j eMinus ePlus) → {c : F // c ≠ 1} := fun ⟨i, hi⟩ ↦
          ⟨(x.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i),
            mem_lampSupport_iff.mp (forcedSiteFinset_subset_lampSupport hcur hl hr hi)⟩
        let Tval : Finset ℤ := lampSupport x ∩ interiorSiteFinset j eMinus ePlus
        have hTmem : Tval ∈ (interiorSiteFinset j eMinus ePlus).powersetCard k := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.inter_subset_right, ?_⟩
          dsimp only [Tval]
          rw [← interiorSites_eq_interiorSiteFinset hcur hl hr, ← interiorLampCount_def]
          exact hk
        let fInt : ↥Tval → {c : F // c ≠ 1} := fun ⟨i, hi⟩ ↦
          ⟨(x.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i),
            mem_lampSupport_iff.mp (Finset.mem_inter.mp hi).1⟩
        (fForced, ⟨⟨Tval, hTmem⟩, fInt⟩)
      invFun := fun ⟨fForced, ⟨T, fInt⟩⟩ ↦
        let x := buildConfig j eMinus ePlus k fForced T fInt
        have hx_cur : cursor x = (j : ℤ) := cursor_buildConfig j eMinus ePlus k fForced T fInt
        have hx_supp : lampSupport x = forcedSiteFinset j eMinus ePlus ∪ T.1 :=
          lampSupport_buildConfig j eMinus ePlus k fForced T fInt
        have hT_sub : T.1 ⊆ interiorSiteFinset j eMinus ePlus :=
          (Finset.mem_powersetCard.mp T.2).1
        have hIcc : ∀ i ∈ hullFinset x,
            i ∈ Finset.Icc (-(eMinus : ℤ)) ((j : ℤ) + (ePlus : ℤ)) := by
          intro i hi
          rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert, hx_cur, hx_supp,
            Finset.mem_union] at hi
          rw [Finset.mem_Icc]
          rcases hi with rfl | rfl | hiF | hiT
          · omega
          · omega
          · exact Finset.mem_Icc.mp (forcedSiteFinset_union_interiorSiteFinset j eMinus ePlus ▸
              Finset.mem_union_left _ hiF)
          · exact Finset.mem_Icc.mp (forcedSiteFinset_union_interiorSiteFinset j eMinus ePlus ▸
              Finset.mem_union_right _ (hT_sub hiT))
        have hx_left_mem : -(eMinus : ℤ) ∈ hullFinset x := by
          by_cases hm : 0 < eMinus
          · apply lampSupport_subset_hullFinset
            rw [hx_supp, Finset.mem_union, mem_forcedSiteFinset_iff]
            exact Or.inl (Or.inl ⟨hm, rfl⟩)
          · have hm0 : eMinus = 0 := by omega
            subst hm0
            simpa using zero_mem_hullFinset x
        have hx_right_mem : (j : ℤ) + (ePlus : ℤ) ∈ hullFinset x := by
          by_cases hp : 0 < ePlus
          · apply lampSupport_subset_hullFinset
            rw [hx_supp, Finset.mem_union, mem_forcedSiteFinset_iff]
            exact Or.inl (Or.inr ⟨hp, rfl⟩)
          · have hp0 : ePlus = 0 := by omega
            subst hp0
            simpa [hx_cur] using cursor_mem_hullFinset x
        have hx_hl : hullLeft x = -(eMinus : ℤ) := by
          apply le_antisymm
          · rw [hullLeft_def]; exact Finset.min'_le _ _ hx_left_mem
          · rw [hullLeft_def, Finset.le_min'_iff]
            intro i hi
            exact (Finset.mem_Icc.mp (hIcc i hi)).1
        have hx_hr : hullRight x = (j : ℤ) + (ePlus : ℤ) := by
          apply le_antisymm
          · rw [hullRight_def, Finset.max'_le_iff]
            intro i hi
            exact (Finset.mem_Icc.mp (hIcc i hi)).2
          · rw [hullRight_def]; exact Finset.le_max' _ _ hx_right_mem
        have hx_l : leftExt x = eMinus := by
          have h := coe_leftExt x
          rw [hx_cur, hx_hl] at h
          have hmin : min (0 : ℤ) (j : ℤ) = 0 := min_eq_left (Int.natCast_nonneg j)
          omega
        have hx_r : rightExt x = ePlus := by
          have h := coe_rightExt x
          rw [hx_cur, hx_hr] at h
          have hmax : max (0 : ℤ) (j : ℤ) = (j : ℤ) := max_eq_right (Int.natCast_nonneg j)
          omega
        have hx_inter : lampSupport x ∩ interiorSites x = T.1 := by
          rw [interiorSites_eq_interiorSiteFinset hx_cur hx_l hx_r, hx_supp,
            Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp
              (disjoint_forcedSiteFinset_interiorSiteFinset j eMinus ePlus),
            Finset.empty_union, Finset.inter_eq_left.mpr hT_sub]
        have hx_k : interiorLampCount x = k := by
          rw [interiorLampCount_def, hx_inter]
          exact (Finset.mem_powersetCard.mp T.2).2
        ⟨x, hx_cur, hx_l, hx_r, hx_k⟩
      left_inv := by
        rintro ⟨x, hcur, hl, hr, hk⟩
        apply Subtype.ext
        apply SemidirectProduct.ext
        · refine RestrictedBase.ext fun m ↦ ?_
          have hm : m = Multiplicative.ofAdd (Multiplicative.toAdd m) := (ofAdd_toAdd m).symm
          rw [hm, buildConfig_left_apply]
          set i := Multiplicative.toAdd m
          by_cases hiF : i ∈ forcedSiteFinset j eMinus ePlus
          · simp [hiF]
          · by_cases hiT : i ∈ lampSupport x ∩ interiorSiteFinset j eMinus ePlus
            · simp [hiF, hiT]
            · simp only [hiF, ↓reduceDIte, hiT]
              symm
              by_contra hne
              have hmem : i ∈ lampSupport x := mem_lampSupport_iff.mpr hne
              have hsub := lampSupport_subset_forced_union_interior hcur hl hr hmem
              rw [Finset.mem_union] at hsub
              rcases hsub with hiF' | hiI
              · exact hiF hiF'
              · exact hiT (Finset.mem_inter.mpr ⟨hmem, hiI⟩)
        · apply Multiplicative.toAdd.injective
          rw [cursor_def] at hcur
          simpa [buildConfig] using hcur.symm
      right_inv := by
        rintro ⟨fForced, ⟨T, fInt⟩⟩
        apply Prod.ext
        · funext ⟨i, hi⟩
          apply Subtype.ext
          dsimp only
          rw [buildConfig_left_apply]
          simp [hi]
        · have hT_sub : T.1 ⊆ interiorSiteFinset j eMinus ePlus :=
            (Finset.mem_powersetCard.mp T.2).1
          have hT_eq :
              lampSupport (buildConfig j eMinus ePlus k fForced T fInt) ∩
                interiorSiteFinset j eMinus ePlus = T.1 := by
            rw [lampSupport_buildConfig, Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp
                (disjoint_forcedSiteFinset_interiorSiteFinset j eMinus ePlus),
              Finset.empty_union, Finset.inter_eq_left.mpr hT_sub]
          refine sigma_powersetCard_ext hT_eq fun i _ hi₂ ↦ ?_
          apply Subtype.ext
          have hiF : i ∉ forcedSiteFinset j eMinus ePlus :=
            Finset.disjoint_right.mp (disjoint_forcedSiteFinset_interiorSiteFinset j eMinus ePlus)
              (hT_sub hi₂)
          dsimp only
          rw [buildConfig_left_apply]
          simp [hiF, hi₂] }

private lemma card_ne_one {F : Type*} [One F] [Fintype F] [DecidableEq F] :
    Fintype.card {c : F // c ≠ (1 : F)} = Fintype.card F - 1 := by
  have h :
      Fintype.card {c : F // c = (1 : F)} + Fintype.card {c : F // c ≠ (1 : F)} =
        Fintype.card F := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter_add_card_filter_not,
      Finset.card_univ]
  have h1 : Fintype.card {c : F // c = (1 : F)} = 1 := Fintype.card_unique
  omega

/-- Exact cardinality of a single combinatorial block `{x : cursor = j, e_- = eMinus,
e_+ = ePlus, interiorLampCount = k}`. -/
theorem natCard_configFiber {F : Type*} [Group F] [Fintype F] (j eMinus ePlus k : ℕ) :
    Nat.card {x : Lamplighter F //
        cursor x = (j : ℤ) ∧ leftExt x = eMinus ∧ rightExt x = ePlus ∧
          interiorLampCount x = k} =
      (Fintype.card F - 1) ^ forcedEndCount eMinus ePlus *
        ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k *
          (Fintype.card F - 1) ^ k) := by
  classical
  rw [Nat.card_congr (configFiberEquiv j eMinus ePlus k), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_sigma]
  have hne1 : Fintype.card {c : F // c ≠ (1 : F)} = Fintype.card F - 1 := card_ne_one
  have hcardF :
      Fintype.card ↥(forcedSiteFinset j eMinus ePlus) = forcedEndCount eMinus ePlus := by
    rw [Fintype.card_coe, card_forcedSiteFinset]
  rw [hne1, hcardF]
  congr 1
  have hsum :
      (∑ T : (interiorSiteFinset j eMinus ePlus).powersetCard k,
          Fintype.card (↥T.1 → {c : F // c ≠ 1})) =
        ∑ _T : (interiorSiteFinset j eMinus ePlus).powersetCard k, (Fintype.card F - 1) ^ k := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Fintype.card_fun, hne1, Fintype.card_coe, (Finset.mem_powersetCard.mp T.2).2]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    card_interiorSiteFinset, smul_eq_mul]

private def allowedTripleFinset (j n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Finset ((_ : ℕ) × (_ : ℕ) × ℕ) :=
  (Finset.range (n + 1)).sigma fun e1 ↦
    (Finset.range (n + 1)).sigma fun e2 ↦
      if 2 * (j + e1 + e2) + forcedEndCount e1 e2 ≤ n + j then
        (Finset.range (min (j + e1 + e2 + 1 - forcedEndCount e1 e2)
          (n + j - 2 * (j + e1 + e2) - forcedEndCount e1 e2) + 1)).filter
          (fun k ↦ P (j + e1 + e2, k + forcedEndCount e1 e2))
      else ∅

private lemma mem_allowedTripleFinset_iff {j n : ℕ} {P : ℕ × ℕ → Prop} [DecidablePred P]
    {t : (_ : ℕ) × (_ : ℕ) × ℕ} :
    t ∈ allowedTripleFinset j n P ↔
      t.1 ∈ Finset.range (n + 1) ∧ t.2.1 ∈ Finset.range (n + 1) ∧
        2 * (j + t.1 + t.2.1) + forcedEndCount t.1 t.2.1 ≤ n + j ∧
        t.2.2 ∈
          (Finset.range (min (j + t.1 + t.2.1 + 1 - forcedEndCount t.1 t.2.1)
            (n + j - 2 * (j + t.1 + t.2.1) - forcedEndCount t.1 t.2.1) + 1)).filter
            (fun k ↦ P (j + t.1 + t.2.1, k + forcedEndCount t.1 t.2.1)) := by
  rcases t with ⟨e1, ⟨e2, k⟩⟩
  rw [allowedTripleFinset, Finset.mem_sigma, Finset.mem_sigma]
  dsimp only
  by_cases hc : 2 * (j + e1 + e2) + forcedEndCount e1 e2 ≤ n + j
  · simp only [hc, ↓reduceIte, true_and]
  · simp only [hc, ↓reduceIte, Finset.notMem_empty, false_and, and_false]

private noncomputable def fiberFilterEquiv {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] (j n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ↥((fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter
        (fun x ↦ P (hullLength x, lampCount x))) ≃
      Σ t : ↥(allowedTripleFinset j n P),
        {x : Lamplighter F //
          cursor x = (j : ℤ) ∧ leftExt x = t.1.1 ∧ rightExt x = t.1.2.1 ∧
            interiorLampCount x = t.1.2.2} where
  toFun := fun ⟨x, hx⟩ ↦
    let hx' := Finset.mem_filter.mp hx
    let hxf := mem_fiberFinset_iff.mp hx'.1
    have hcur : cursor x = (j : ℤ) := by
      rw [← toAdd_cursorHom]
      exact hxf.2.2
    have hlen : Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤ n := hxf.2.1
    have hL : hullLength x = j + leftExt x + rightExt x :=
      hullLength_eq_of_cursor_nat hcur rfl rfl
    have hm : lampCount x = interiorLampCount x + forcedEndCount (leftExt x) (rightExt x) :=
      lampCount_eq_interiorLampCount_add_forcedEndCount x
    have hword :
        Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x =
          interiorLampCount x + forcedEndCount (leftExt x) (rightExt x) +
            2 * (j + leftExt x + rightExt x) - j := by
      rw [wordLength_lamplighter_eq, hcur, hm, hL]
      simp
    have hbudget :
        interiorLampCount x + forcedEndCount (leftExt x) (rightExt x) +
          2 * (j + leftExt x + rightExt x) ≤ n + j := by
      omega
    have hcond1 : 2 * (j + leftExt x + rightExt x) + forcedEndCount (leftExt x) (rightExt x) ≤
        n + j := by omega
    have he1 : leftExt x ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    have he2 : rightExt x ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    have hk_le_M : interiorLampCount x ≤
        j + leftExt x + rightExt x + 1 - forcedEndCount (leftExt x) (rightExt x) := by
      have hk := interiorLampCount_le_hullLength_add_one_sub x
      rwa [hL] at hk
    have hk_mem : interiorLampCount x ∈
        (Finset.range (min (j + leftExt x + rightExt x + 1 -
            forcedEndCount (leftExt x) (rightExt x))
          (n + j - 2 * (j + leftExt x + rightExt x) -
            forcedEndCount (leftExt x) (rightExt x)) + 1)).filter
          (fun k ↦ P (j + leftExt x + rightExt x,
            k + forcedEndCount (leftExt x) (rightExt x))) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simpa [hL, hm] using hx'.2
    have ht_mem : ⟨leftExt x, ⟨rightExt x, interiorLampCount x⟩⟩ ∈
        allowedTripleFinset j n P :=
      mem_allowedTripleFinset_iff.mpr ⟨he1, he2, hcond1, hk_mem⟩
    ⟨⟨⟨leftExt x, ⟨rightExt x, interiorLampCount x⟩⟩, ht_mem⟩,
      ⟨x, hcur, rfl, rfl, rfl⟩⟩
  invFun := fun ⟨t, ⟨x, hcur, hl, hr, hk⟩⟩ ↦
    have hmem := mem_allowedTripleFinset_iff.mp t.2
    have hL : hullLength x = j + t.1.1 + t.1.2.1 := hullLength_eq_of_cursor_nat hcur hl hr
    have hm : lampCount x = t.1.2.2 + forcedEndCount t.1.1 t.1.2.1 := by
      rw [lampCount_eq_interiorLampCount_add_forcedEndCount, hl, hr, hk]
    have hfilt := Finset.mem_filter.mp hmem.2.2.2
    have hk_lt := Finset.mem_range.mp hfilt.1
    have hlen : Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤ n := by
      rw [wordLength_lamplighter_eq, hcur, hm, hL]
      have : (j : ℤ).natAbs = j := by simp
      rw [this]
      omega
    have hx_mem : x ∈ (fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter
        (fun x ↦ P (hullLength x, lampCount x)) := by
      rw [Finset.mem_filter, mem_fiberFinset_iff]
      refine ⟨⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _, hlen, ?_⟩, ?_⟩
      · rw [toAdd_cursorHom]; exact hcur
      · simpa [hL, hm] using hfilt.2
    ⟨x, hx_mem⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := by
    rintro ⟨⟨⟨e1, ⟨e2, k⟩⟩, ht⟩, ⟨x, hcur, hl, hr, hk⟩⟩
    dsimp only at hl hr hk
    cases hl; cases hr; cases hk
    rfl

/-- Master filtered ball fiber count for nonnegative cursor `j` and radius `n`. -/
theorem card_fiberFinset_filter_lamplighter {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] (j n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter
        (fun x ↦ P (hullLength x, lampCount x))).card =
      ∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
        fiberTermFilterCount (Fintype.card F - 1) j eMinus ePlus n P := by
  classical
  have hcard :
      ((fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter
          (fun x ↦ P (hullLength x, lampCount x))).card =
        Nat.card (Σ t : ↥(allowedTripleFinset j n P),
          {x : Lamplighter F //
            cursor x = (j : ℤ) ∧ leftExt x = t.1.1 ∧ rightExt x = t.1.2.1 ∧
              interiorLampCount x = t.1.2.2}) := by
    rw [← Fintype.card_coe ((fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter
        (fun x ↦ P (hullLength x, lampCount x))), ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (fiberFilterEquiv j n P)
  let w : ((_ : ℕ) × (_ : ℕ) × ℕ) → ℕ := fun t ↦
    (Fintype.card F - 1) ^ forcedEndCount t.1 t.2.1 *
      ((j + t.1 + t.2.1 + 1 - forcedEndCount t.1 t.2.1).choose t.2.2 *
        (Fintype.card F - 1) ^ t.2.2)
  have h_eq :
      Nat.card (Σ t : ↥(allowedTripleFinset j n P),
          {x : Lamplighter F //
            cursor x = (j : ℤ) ∧ leftExt x = t.1.1 ∧ rightExt x = t.1.2.1 ∧
              interiorLampCount x = t.1.2.2}) =
        ∑ t : ↥(allowedTripleFinset j n P), w t.1 := by
    have : ∀ t : ↥(allowedTripleFinset j n P),
        Finite {x : Lamplighter F //
          cursor x = (j : ℤ) ∧ leftExt x = t.1.1 ∧ rightExt x = t.1.2.1 ∧
            interiorLampCount x = t.1.2.2} := fun t ↦
      Finite.of_equiv _ (configFiberEquiv j t.1.1 t.1.2.1 t.1.2.2).symm
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun t _ ↦ natCard_configFiber j t.1.1 t.1.2.1 t.1.2.2
  rw [hcard, h_eq, Finset.sum_coe_sort (allowedTripleFinset j n P) w, allowedTripleFinset,
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun eMinus _ ↦ ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun ePlus _ ↦ ?_
  rw [fiberTermFilterCount_apply]
  split_ifs with hc
  · rw [Finset.mul_sum]
  · simp

/-- Filtered fiber counts in `L_F` are symmetric in `j ↦ -j`. -/
theorem card_fiberFinset_filter_neg_lamplighter {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] (j : ℤ) (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((fiberFinset (stdGenFinset F) cursorHom (-j) n).filter
        (fun x ↦ P (hullLength x, lampCount x))).card =
      ((fiberFinset (stdGenFinset F) cursorHom j n).filter
        (fun x ↦ P (hullLength x, lampCount x))).card := by
  refine Finset.card_bij (fun x _ ↦ flipAut F x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, mem_fiberFinset_iff] at hx ⊢
    have hcur : cursor x = -j := by rw [← toAdd_cursorHom]; exact hx.1.2.2
    refine ⟨⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _, ?_, ?_⟩, ?_⟩
    · rw [wordLength_flipAut]; exact hx.1.2.1
    · rw [toAdd_cursorHom, cursor_flipAut, hcur, neg_neg]
    · simpa [hullLength_flipAut, lampCount_flipAut] using hx.2
  · intro _ _ _ _ hxy
    exact (flipAut F).injective hxy
  · intro y hy
    refine ⟨flipAut F y, ?_, flipAut_flipAut y⟩
    rw [Finset.mem_filter, mem_fiberFinset_iff] at hy ⊢
    have hcur : cursor y = j := by rw [← toAdd_cursorHom]; exact hy.1.2.2
    refine ⟨⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _, ?_, ?_⟩, ?_⟩
    · rw [wordLength_flipAut]; exact hy.1.2.1
    · rw [toAdd_cursorHom, cursor_flipAut, hcur]
    · simpa [hullLength_flipAut, lampCount_flipAut] using hy.2

/-- Exact filtered word-ball cardinality over `(|cursor x|, hullLength x, lampCount x)`. -/
theorem card_wordBall_filter_lamplighter {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] (n : ℕ) (Q : ℕ × ℕ × ℕ → Prop) [DecidablePred Q] :
    ((Group.wordBall (stdGenFinset F) n).filter
        (fun x ↦ Q ((cursor x).natAbs, hullLength x, lampCount x))).card =
      (∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
          fiberTermFilterCount (Fintype.card F - 1) 0 eMinus ePlus n
            (fun p ↦ Q (0, p.1, p.2))) +
        2 * ∑ j ∈ Finset.Ico 1 (n + 1), ∑ eMinus ∈ Finset.range (n + 1),
          ∑ ePlus ∈ Finset.range (n + 1),
            fiberTermFilterCount (Fintype.card F - 1) j eMinus ePlus n
              (fun p ↦ Q (j, p.1, p.2)) := by
  classical
  have hpart :
      ((Group.wordBall (stdGenFinset F) n).filter
          (fun x ↦ Q ((cursor x).natAbs, hullLength x, lampCount x))).card =
        ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ((fiberFinset (stdGenFinset F) cursorHom j n).filter
            (fun x ↦ Q (j.natAbs, hullLength x, lampCount x))).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ cursor x)
      (t := Finset.Icc (-(n : ℤ)) (n : ℤ))]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, mem_fiberFinset_iff, Group.mem_wordBall_iff]
      rw [toAdd_cursorHom]
      constructor
      · rintro ⟨⟨hx, hQ⟩, hcur⟩
        exact ⟨⟨hx.1, hx.2, hcur⟩, by rwa [← hcur]⟩
      · rintro ⟨⟨hcl, hlen, hcur⟩, hQ⟩
        exact ⟨⟨⟨hcl, hlen⟩, by rwa [hcur]⟩, hcur⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Group.mem_wordBall_iff] at hx
      have hle := abs_toAdd_le_wordLength (π := cursorHom (F := F))
        (S := (stdGenFinset F : Set (Lamplighter F)))
        (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs)
        hx.1.1
      rw [toAdd_cursorHom] at hle
      have hle' : |cursor x| ≤ (n : ℤ) := hle.trans (Int.ofNat_le.mpr hx.1.2)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp hle'))
  have hIcc :
      Finset.Icc (-(n : ℤ)) (n : ℤ) =
        insert 0 ((Finset.Ico 1 (n + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
          (Finset.Ico 1 (n + 1)).image (fun k : ℕ ↦ -(k : ℤ))) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hz1, hz2⟩
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · exact Or.inr (Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩)
    · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj_img :
      Disjoint ((Finset.Ico 1 (n + 1)).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.Ico 1 (n + 1)).image (fun k : ℕ ↦ -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image, Finset.mem_Ico] at hz1 hz2
    rcases hz1 with ⟨k₁, hk₁, rfl⟩
    rcases hz2 with ⟨k₂, hk₂, heq⟩
    omega
  have h0_notMem :
      (0 : ℤ) ∉ (Finset.Ico 1 (n + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Ico 1 (n + 1)).image (fun k : ℕ ↦ -(k : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or]
    constructor
    · rintro ⟨k, hk, hk0⟩; omega
    · rintro ⟨k, hk, hk0⟩; omega
  have hsplit :
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ((fiberFinset (stdGenFinset F) cursorHom j n).filter
            (fun x ↦ Q (j.natAbs, hullLength x, lampCount x))).card) =
        ((fiberFinset (stdGenFinset F) cursorHom 0 n).filter
            (fun x ↦ Q (0, hullLength x, lampCount x))).card +
          ∑ j ∈ Finset.Ico 1 (n + 1),
            (((fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter
                (fun x ↦ Q (j, hullLength x, lampCount x))).card +
              ((fiberFinset (stdGenFinset F) cursorHom (-(j : ℤ)) n).filter
                (fun x ↦ Q (j, hullLength x, lampCount x))).card) := by
    rw [hIcc, Finset.sum_insert h0_notMem, Finset.sum_union hdisj_img,
      Finset.sum_image (f := fun j : ℤ ↦ ((fiberFinset (stdGenFinset F) cursorHom j n).filter
        (fun x ↦ Q (j.natAbs, hullLength x, lampCount x))).card)
        (g := fun k : ℕ ↦ (k : ℤ)) (fun a _ b _ h ↦ Int.ofNat.inj h),
      Finset.sum_image (f := fun j : ℤ ↦ ((fiberFinset (stdGenFinset F) cursorHom j n).filter
        (fun x ↦ Q (j.natAbs, hullLength x, lampCount x))).card)
        (g := fun k : ℕ ↦ -(k : ℤ)) (fun a _ b _ h ↦ Int.ofNat.inj (neg_inj.mp h))]
    simp only [Int.natAbs_zero, Int.natAbs_natCast, Int.natAbs_neg]
    rw [← Finset.sum_add_distrib]
  rw [hpart, hsplit]
  have h0_eq := card_fiberFinset_filter_lamplighter (F := F) 0 n (fun p ↦ Q (0, p.1, p.2))
  simp only [Nat.cast_zero] at h0_eq
  rw [h0_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [card_fiberFinset_filter_neg_lamplighter (F := F) (j : ℤ) n (fun p ↦ Q (j, p.1, p.2)),
    card_fiberFinset_filter_lamplighter (F := F) j n (fun p ↦ Q (j, p.1, p.2))]
  ring

/-- Upper bound for filtered word-ball cardinality as `2` times the nonnegative fiber sum. -/
theorem card_wordBall_filter_lamplighter_le {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] (n : ℕ) (Q : ℕ × ℕ × ℕ → Prop) [DecidablePred Q] :
    ((Group.wordBall (stdGenFinset F) n).filter
        (fun x ↦ Q ((cursor x).natAbs, hullLength x, lampCount x))).card ≤
      2 * ∑ j ∈ Finset.range (n + 1), ∑ eMinus ∈ Finset.range (n + 1),
        ∑ ePlus ∈ Finset.range (n + 1),
          fiberTermFilterCount (Fintype.card F - 1) j eMinus ePlus n
            (fun p ↦ Q (j, p.1, p.2)) := by
  rw [card_wordBall_filter_lamplighter]
  have hsplit (f : ℕ → ℕ) :
      ∑ j ∈ Finset.range (n + 1), f j = f 0 + ∑ j ∈ Finset.Ico 1 (n + 1), f j := by
    rw [show Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  rw [hsplit fun j ↦ ∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
    fiberTermFilterCount (Fintype.card F - 1) j eMinus ePlus n (fun p ↦ Q (j, p.1, p.2))]
  omega

/-- Exact fiber-count formula for nonnegative cursor `j` and radius `n`. -/
theorem fiberCount_lamplighter_eq {F : Type*} [Group F] [Fintype F] (j n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom (j : ℤ) n =
      ∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
        fiberTermCount (Fintype.card F - 1) j eMinus ePlus n := by
  classical
  rw [← card_fiberFinset]
  have hfilt : fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n =
      (fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter (fun _ ↦ True) := by
    simp
  rw [hfilt, card_fiberFinset_filter_lamplighter (F := F) j n (fun _ ↦ True)]
  simp only [fiberTermFilterCount_true]

/-- Exact sphere-fiber-count formula for nonnegative cursor `j` and radius `n`. -/
theorem sphereFiberCount_lamplighter_eq {F : Type*} [Group F] [Fintype F] (j n : ℕ) :
    sphereFiberCount (stdGenFinset F) cursorHom (j : ℤ) n =
      ∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
        sphereTermCount (Fintype.card F - 1) j eMinus ePlus n := by
  classical
  rw [← card_sphereFiberFinset]
  have heq :
      sphereFiberFinset (stdGenFinset F) cursorHom (j : ℤ) n =
        (fiberFinset (stdGenFinset F) cursorHom (j : ℤ) n).filter
          (fun x ↦ lampCount x + 2 * hullLength x - j = n) := by
    ext x
    simp only [mem_sphereFiberFinset_iff, Finset.mem_filter, mem_fiberFinset_iff]
    constructor
    · rintro ⟨hcl, hlen, hcur⟩
      refine ⟨⟨hcl, hlen.le, hcur⟩, ?_⟩
      have hcx : cursor x = (j : ℤ) := by rw [← toAdd_cursorHom]; exact hcur
      rw [← hlen, wordLength_lamplighter_eq, hcx]
      simp
    · rintro ⟨⟨hcl, _, hcur⟩, hlen⟩
      have hcx : cursor x = (j : ℤ) := by rw [← toAdd_cursorHom]; exact hcur
      refine ⟨hcl, ?_, hcur⟩
      rw [wordLength_lamplighter_eq, hcx]
      simpa using hlen
  rw [heq, card_fiberFinset_filter_lamplighter (F := F) j n (fun p ↦ p.2 + 2 * p.1 - j = n)]
  simp only [fiberTermFilterCount_sphere]

/-- Each `fiberTermCount` for `(j, eMinus, ePlus)` bounds `fiberCount` from below. -/
theorem fiberTermCount_le_fiberCount {F : Type*} [Group F] [Fintype F] (j eMinus ePlus n : ℕ) :
    fiberTermCount (Fintype.card F - 1) j eMinus ePlus n ≤
      fiberCount (stdGenFinset F) cursorHom (j : ℤ) n := by
  rw [fiberCount_lamplighter_eq]
  by_cases hcond : 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus ≤ n + j
  · have he1 : eMinus ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    have he2 : ePlus ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    exact (Finset.single_le_sum
        (f := fun ep ↦ fiberTermCount (Fintype.card F - 1) j eMinus ep n)
        (fun _ _ ↦ Nat.zero_le _) he2).trans
      (Finset.single_le_sum
        (f := fun em ↦ ∑ ep ∈ Finset.range (n + 1),
          fiberTermCount (Fintype.card F - 1) j em ep n)
        (fun _ _ ↦ Nat.zero_le _) he1)
  · rw [fiberTermCount_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    exact Nat.zero_le _

/-- Each `sphereTermCount` for `(j, eMinus, ePlus)` bounds `sphereFiberCount` from below. -/
theorem sphereTermCount_le_sphereFiberCount {F : Type*} [Group F] [Fintype F]
    (j eMinus ePlus n : ℕ) :
    sphereTermCount (Fintype.card F - 1) j eMinus ePlus n ≤
      sphereFiberCount (stdGenFinset F) cursorHom (j : ℤ) n := by
  rw [sphereFiberCount_lamplighter_eq]
  by_cases hcond :
      2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus ≤ n + j ∧
        n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus ≤
          j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus
  · have he1 : eMinus ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    have he2 : ePlus ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    exact (Finset.single_le_sum
        (f := fun ep ↦ sphereTermCount (Fintype.card F - 1) j eMinus ep n)
        (fun _ _ ↦ Nat.zero_le _) he2).trans
      (Finset.single_le_sum
        (f := fun em ↦ ∑ ep ∈ Finset.range (n + 1),
          sphereTermCount (Fintype.card F - 1) j em ep n)
        (fun _ _ ↦ Nat.zero_le _) he1)
  · rw [sphereTermCount_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    exact Nat.zero_le _

/-- Single-term lower bound on `fiberCount` for any feasible tuple `(j, eMinus, ePlus, k)`. -/
theorem le_fiberCount_of_fiberTerm {F : Type*} [Group F] [Fintype F]
    {j eMinus ePlus k n : ℕ}
    (hkM : k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus)
    (hbudget : 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus + k ≤ n + j) :
    (Fintype.card F - 1) ^ forcedEndCount eMinus ePlus *
        ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k *
          (Fintype.card F - 1) ^ k) ≤
      fiberCount (stdGenFinset F) cursorHom (j : ℤ) n := by
  have h1 : 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus ≤ n + j := by omega
  have h2 : k < min (j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus)
      (n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus) + 1 := by omega
  have hterm :
      (Fintype.card F - 1) ^ forcedEndCount eMinus ePlus *
          ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k *
            (Fintype.card F - 1) ^ k) ≤
        fiberTermCount (Fintype.card F - 1) j eMinus ePlus n := by
    rw [fiberTermCount_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    refine Nat.mul_le_mul_left _ ?_
    exact Finset.single_le_sum
      (f := fun i ↦ (j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose i *
        (Fintype.card F - 1) ^ i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr h2)
  exact hterm.trans (fiberTermCount_le_fiberCount j eMinus ePlus n)

/-- Single-term lower bound on `sphereFiberCount` for any exact-length tuple
`(j, eMinus, ePlus, k)`. -/
theorem le_sphereFiberCount_of_fiberTerm {F : Type*} [Group F] [Fintype F]
    {j eMinus ePlus k n : ℕ}
    (hkM : k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus)
    (hbudget : 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus + k = n + j) :
    (Fintype.card F - 1) ^ forcedEndCount eMinus ePlus *
        ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k *
          (Fintype.card F - 1) ^ k) ≤
      sphereFiberCount (stdGenFinset F) cursorHom (j : ℤ) n := by
  have hk_eq : k = n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus := by omega
  have hcond :
      2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus ≤ n + j ∧
        n + j - 2 * (j + eMinus + ePlus) - forcedEndCount eMinus ePlus ≤
          j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus :=
    ⟨by omega, hk_eq ▸ hkM⟩
  have hterm :
      (Fintype.card F - 1) ^ forcedEndCount eMinus ePlus *
          ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k *
            (Fintype.card F - 1) ^ k) =
        sphereTermCount (Fintype.card F - 1) j eMinus ePlus n := by
    rw [sphereTermCount_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), ← hk_eq]
  exact hterm.le.trans (sphereTermCount_le_sphereFiberCount j eMinus ePlus n)

/-- For all `n : ℕ` and `|j| ≤ n`, the ball fiber `N_j(n)` is nonempty. -/
theorem one_le_fiberCount_lamplighter {F : Type*} [Group F] [Fintype F]
    {j : ℤ} {n : ℕ} (hj : |j| ≤ (n : ℤ)) :
    1 ≤ fiberCount (stdGenFinset F) cursorHom j n := by
  have hnonneg : ∀ k : ℕ, k ≤ n → 1 ≤ fiberCount (stdGenFinset F) cursorHom (k : ℤ) n := by
    intro k hk
    have hle := le_fiberCount_of_fiberTerm (F := F) (j := k) (eMinus := 0) (ePlus := 0)
      (k := 0) (n := n) (Nat.zero_le _) (by simp; omega)
    simpa [forcedEndCount_apply] using hle
  have ⟨hj1, hj2⟩ := abs_le.mp hj
  rcases le_total 0 j with hj0 | hj0
  · have hle : j.toNat ≤ n := by
      have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      omega
    rw [← Int.toNat_of_nonneg hj0]
    exact hnonneg j.toNat hle
  · have hle : (-j).toNat ≤ n := by
      have : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (neg_nonneg.mpr hj0)
      omega
    rw [← neg_neg j, fiberCount_neg_lamplighter, ← Int.toNat_of_nonneg (neg_nonneg.mpr hj0)]
    exact hnonneg (-j).toNat hle

/-- At the boundary `j = ±n`, the sphere fiber `S_{±n}(n)` is nonempty for all `n : ℕ`. -/
theorem one_le_sphereFiberCount_abs_eq {F : Type*} [Group F] [Fintype F] (n : ℕ) :
    1 ≤ sphereFiberCount (stdGenFinset F) cursorHom (n : ℤ) n ∧
      1 ≤ sphereFiberCount (stdGenFinset F) cursorHom (-(n : ℤ)) n := by
  have hpos : 1 ≤ sphereFiberCount (stdGenFinset F) cursorHom (n : ℤ) n := by
    have hle := le_sphereFiberCount_of_fiberTerm (F := F) (j := n) (eMinus := 0) (ePlus := 0)
      (k := 0) (n := n) (Nat.zero_le _) (by simp [forcedEndCount_apply]; omega)
    simpa [forcedEndCount_apply] using hle
  exact ⟨hpos, by rwa [sphereFiberCount_neg_lamplighter]⟩

/-- For a nontrivial finite group `F`, `n ≥ 3`, and `|j| ≤ n`, the sphere fiber `S_j(n)` is
nonempty. -/
theorem one_le_sphereFiberCount_lamplighter {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {j : ℤ} {n : ℕ} (hn : 3 ≤ n) (hj : |j| ≤ (n : ℤ)) :
    1 ≤ sphereFiberCount (stdGenFinset F) cursorHom j n := by
  have hr : 1 ≤ Fintype.card F - 1 := one_le_card_sub_one (F := F)
  have hnonneg : ∀ k : ℕ, k ≤ n →
      1 ≤ sphereFiberCount (stdGenFinset F) cursorHom (k : ℤ) n := by
    intro k hk
    by_cases hsmall : n ≤ 2 * k + 1
    · have hkM : n - k ≤ k + 0 + 0 + 1 - forcedEndCount 0 0 := by
        rw [forcedEndCount_apply]; simp; omega
      have hbud : 2 * (k + 0 + 0) + forcedEndCount 0 0 + (n - k) = n + k := by
        rw [forcedEndCount_apply]; simp; omega
      have hle := le_sphereFiberCount_of_fiberTerm (F := F) (j := k) (eMinus := 0) (ePlus := 0)
        (k := n - k) (n := n) hkM hbud
      have hpos : 1 ≤ (Fintype.card F - 1) ^ forcedEndCount 0 0 *
          ((k + 0 + 0 + 1 - forcedEndCount 0 0).choose (n - k) *
            (Fintype.card F - 1) ^ (n - k)) := by
        have hc : 1 ≤ (k + 0 + 0 + 1 - forcedEndCount 0 0).choose (n - k) :=
          Nat.choose_pos hkM
        have hp1 : 1 ≤ (Fintype.card F - 1) ^ forcedEndCount 0 0 := Nat.one_le_pow _ _ hr
        have hp2 : 1 ≤ (Fintype.card F - 1) ^ (n - k) := Nat.one_le_pow _ _ hr
        exact Nat.succ_le_of_lt (Nat.mul_pos hp1 (Nat.mul_pos hc hp2))
      exact hpos.trans hle
    · let eP : ℕ := (n - k - 1) / 2
      let m : ℕ := (n - k - 1) % 2
      have heP_pos : 0 < eP := by
        dsimp only [eP]
        omega
      have hf_eq : forcedEndCount 0 eP = 1 := by
        rw [forcedEndCount_apply, ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd heP_pos h)]
      have hm_le : m ≤ k + 0 + eP + 1 - forcedEndCount 0 eP := by
        rw [hf_eq]
        have hm2 : m < 2 := Nat.mod_lt _ (by decide)
        omega
      have hbud : 2 * (k + 0 + eP) + forcedEndCount 0 eP + m = n + k := by
        rw [hf_eq]
        have hdiv : 2 * eP + m = n - k - 1 := Nat.div_add_mod (n - k - 1) 2
        omega
      have hle := le_sphereFiberCount_of_fiberTerm (F := F) (j := k) (eMinus := 0) (ePlus := eP)
        (k := m) (n := n) hm_le hbud
      have hpos : 1 ≤ (Fintype.card F - 1) ^ forcedEndCount 0 eP *
          ((k + 0 + eP + 1 - forcedEndCount 0 eP).choose m *
            (Fintype.card F - 1) ^ m) := by
        have hc : 1 ≤ (k + 0 + eP + 1 - forcedEndCount 0 eP).choose m := Nat.choose_pos hm_le
        have hp1 : 1 ≤ (Fintype.card F - 1) ^ forcedEndCount 0 eP := Nat.one_le_pow _ _ hr
        have hp2 : 1 ≤ (Fintype.card F - 1) ^ m := Nat.one_le_pow _ _ hr
        exact Nat.succ_le_of_lt (Nat.mul_pos hp1 (Nat.mul_pos hc hp2))
      exact hpos.trans hle
  have ⟨hj1, hj2⟩ := abs_le.mp hj
  rcases le_total 0 j with hj0 | hj0
  · have hle : j.toNat ≤ n := by
      have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      omega
    rw [← Int.toNat_of_nonneg hj0]
    exact hnonneg j.toNat hle
  · have hle : (-j).toNat ≤ n := by
      have : ((-j).toNat : ℤ) = -j := Int.toNat_of_nonneg (neg_nonneg.mpr hj0)
      omega
    rw [← neg_neg j, sphereFiberCount_neg_lamplighter,
      ← Int.toNat_of_nonneg (neg_nonneg.mpr hj0)]
    exact hnonneg (-j).toNat hle

/-- Exceptional empty sphere fiber `S_0(2) = 0` for every finite group `F`. -/
theorem sphereFiberCount_zero_two_lamplighter {F : Type*} [Group F] [Fintype F] :
    sphereFiberCount (stdGenFinset F) cursorHom 0 2 = 0 := by
  classical
  rw [← card_sphereFiberFinset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_sphereFiberFinset_iff] at hx
  have hcur : cursor x = 0 := by rw [← toAdd_cursorHom]; exact hx.2.2
  have hlen : lampCount x + 2 * hullLength x = 2 := by
    have hw := wordLength_lamplighter_eq x
    rw [hcur, hx.2.1] at hw
    simpa using hw.symm
  have hm_le := lampCount_le_hullLength_add_one x
  rcases Nat.lt_trichotomy (hullLength x) 1 with hL0 | hL1 | hL2
  · have hL : hullLength x = 0 := by omega
    rw [hL] at hm_le hlen
    omega
  · have hm_ge : 1 ≤ lampCount x := by
      have hL : leftExt x + rightExt x = 1 := by
        have := hullLength_eq_abs_add_ext x
        rw [hcur, hL1] at this
        simpa using this.symm
      have hf : 1 ≤ forcedEndCount (leftExt x) (rightExt x) := by
        rw [forcedEndCount_apply]
        split_ifs <;> omega
      rw [lampCount_eq_interiorLampCount_add_forcedEndCount]
      omega
    omega
  · omega

end MasterBijection

/-! ### 3. Binomial-Entropy Sandwich and Rescaled Polytope Bounds -/

section EntropyAndPolytope

/-- Upper binomial-entropy bound (`\eqref{eq:entropy}`):
`C(M, k) * r^k ≤ exp(M * lampEntropy r (k / M))` for `r ≥ 1`, `M > 0`, `k ≤ M`. -/
theorem choose_mul_pow_le_exp_lampEntropy {r M k : ℕ} (hr : 1 ≤ r) (hM : 0 < M) (hk : k ≤ M) :
    (M.choose k : ℝ) * (r : ℝ) ^ k ≤
      Real.exp ((M : ℝ) * lampEntropy (r : ℝ) ((k : ℝ) / M)) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hexp :
      (M : ℝ) * lampEntropy (r : ℝ) ((k : ℝ) / M) =
        (M : ℝ) * Real.binEntropy ((k : ℝ) / M) + (k : ℝ) * Real.log (r : ℝ) := by
    rw [lampEntropy_def, mul_add]
    congr 1
    calc
      (M : ℝ) * ((k : ℝ) / M * Real.log (r : ℝ))
          = ((M : ℝ) * ((k : ℝ) / M)) * Real.log (r : ℝ) := by ring
      _ = (k : ℝ) * Real.log (r : ℝ) := by rw [mul_div_cancel₀ _ hM_ne]
  have hpow : Real.exp ((k : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ k := by
    rw [Real.exp_nat_mul, Real.exp_log hr_pos]
  rw [hexp, Real.exp_add, hpow]
  exact mul_le_mul_of_nonneg_right (Real.choose_le_exp_mul_binEntropy hM hk) (by positivity)

/-- Lower binomial-entropy bound (`\eqref{eq:entropy}`):
`exp(M * lampEntropy r (k / M)) / (M + 1) ≤ C(M, k) * r^k` for `r ≥ 1`, `M > 0`, `k ≤ M`. -/
theorem exp_lampEntropy_div_le_choose_mul_pow {r M k : ℕ} (hr : 1 ≤ r) (hM : 0 < M)
    (hk : k ≤ M) :
    Real.exp ((M : ℝ) * lampEntropy (r : ℝ) ((k : ℝ) / M)) / (M + 1 : ℝ) ≤
      (M.choose k : ℝ) * (r : ℝ) ^ k := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hexp :
      (M : ℝ) * lampEntropy (r : ℝ) ((k : ℝ) / M) =
        (M : ℝ) * Real.binEntropy ((k : ℝ) / M) + (k : ℝ) * Real.log (r : ℝ) := by
    rw [lampEntropy_def, mul_add]
    congr 1
    calc
      (M : ℝ) * ((k : ℝ) / M * Real.log (r : ℝ))
          = ((M : ℝ) * ((k : ℝ) / M)) * Real.log (r : ℝ) := by ring
      _ = (k : ℝ) * Real.log (r : ℝ) := by rw [mul_div_cancel₀ _ hM_ne]
  have hpow : Real.exp ((k : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ k := by
    rw [Real.exp_nat_mul, Real.exp_log hr_pos]
  rw [hexp, Real.exp_add, hpow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_mul_binEntropy_div_le_choose hM hk) (by positivity)

/-- Every feasible counting triple `(eMinus, ePlus, k)` over cursor `j` in `B(n)` defines a
point `(M / (n + 2), k / (n + 2))` inside the variational polytope `Δ_{j / (n + 2)}`. -/
theorem mem_variationalPolytope_of_fiberTerm {j eMinus ePlus k n : ℕ}
    (hk : k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus)
    (hbudget : 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus + k ≤ n + j) :
    (((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) / (n + 2 : ℝ),
        (k : ℝ) / (n + 2 : ℝ)) ∈
      variationalPolytope ((j : ℝ) / (n + 2 : ℝ)) := by
  set L := j + eMinus + ePlus
  set f := forcedEndCount eMinus ePlus
  set M := L + 1 - f
  have hn2_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hjM : j ≤ M := j_le_interiorSiteCount j eMinus ePlus
  have hf_le_L1 : f ≤ L + 1 := by
    have := forcedEndCount_le_add eMinus ePlus
    omega
  have hbud_nat : k + 2 * M - j ≤ n + 2 := by omega
  have hbud_real : (k : ℝ) + 2 * (M : ℝ) - (j : ℝ) ≤ (n + 2 : ℝ) := by
    have hj2M : j ≤ k + 2 * M := by omega
    have hcast : ((k + 2 * M - j : ℕ) : ℝ) = (k : ℝ) + 2 * (M : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hj2M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [← hcast]
    exact_mod_cast hbud_nat
  rw [mem_variationalPolytope_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hjM) hn2_pos.le
  · positivity
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hn2_pos.le
  · rw [show (k : ℝ) / (n + 2 : ℝ) + 2 * ((M : ℝ) / (n + 2 : ℝ)) - (j : ℝ) / (n + 2 : ℝ) =
        ((k : ℝ) + 2 * (M : ℝ) - (j : ℝ)) / (n + 2 : ℝ) by ring]
    exact (div_le_one hn2_pos).mpr hbud_real

/-- Exact rescaling identity `(n + 2) * Φ_r(M / (n + 2), k / (n + 2)) = M * h_r(k / M)`. -/
theorem variationalFunctional_mul_of_fiberTerm (r : ℝ) (j eMinus ePlus k n : ℕ) :
    (n + 2 : ℝ) *
        variationalFunctional r
          (((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) / (n + 2 : ℝ),
            (k : ℝ) / (n + 2 : ℝ)) =
      ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) *
        lampEntropy r ((k : ℝ) / (j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ)) := by
  set M := j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus
  have hM_pos : 1 ≤ M := one_le_interiorSiteCount j eMinus ePlus
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hn2_ne : (n + 2 : ℝ) ≠ 0 := by positivity
  have hdiv_ne : (M : ℝ) / (n + 2 : ℝ) ≠ 0 := div_ne_zero hM_ne hn2_ne
  rw [variationalFunctional_of_ne_zero hdiv_ne]
  have harg : ((k : ℝ) / (n + 2 : ℝ)) / ((M : ℝ) / (n + 2 : ℝ)) = (k : ℝ) / (M : ℝ) := by
    field_simp [hn2_ne]
  rw [harg]
  field_simp [hn2_ne]

/-- Variational-functional upper bound on a single counting term:
`r^f * C(M, k) * r^k ≤ r^2 * exp((n + 2) * Φ_r(M / (n + 2), k / (n + 2)))`. -/
theorem variationalFunctional_of_fiberTerm_le {r j eMinus ePlus k n : ℕ} (hr : 1 ≤ r)
    (hk : k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus) :
    (r : ℝ) ^ forcedEndCount eMinus ePlus *
        ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k : ℝ) * (r : ℝ) ^ k ≤
      (r : ℝ) ^ 2 *
        Real.exp ((n + 2 : ℝ) *
          variationalFunctional (r : ℝ)
            (((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) / (n + 2 : ℝ),
              (k : ℝ) / (n + 2 : ℝ))) := by
  set M := j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus
  have hM_pos : 0 < M := one_le_interiorSiteCount j eMinus ePlus
  have h1 : (r : ℝ) ^ forcedEndCount eMinus ePlus ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_right₀ (by exact_mod_cast hr) (forcedEndCount_le_two eMinus ePlus)
  have h2 := choose_mul_pow_le_exp_lampEntropy hr hM_pos hk
  rw [variationalFunctional_mul_of_fiberTerm (r : ℝ) j eMinus ePlus k n]
  calc
    (r : ℝ) ^ forcedEndCount eMinus ePlus * (M.choose k : ℝ) * (r : ℝ) ^ k
        = (r : ℝ) ^ forcedEndCount eMinus ePlus * ((M.choose k : ℝ) * (r : ℝ) ^ k) := by ring
    _ ≤ (r : ℝ) ^ 2 * Real.exp ((M : ℝ) * lampEntropy (r : ℝ) ((k : ℝ) / M)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Spectrum upper bound on a single feasible counting term:
`r^f * C(M, k) * r^k ≤ r^2 * exp((n + 2) * I_r(j / (n + 2)))`. -/
theorem spectrum_of_fiberTerm_le {r j eMinus ePlus k n : ℕ} (hr : 1 ≤ r)
    (hk : k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus)
    (hbudget : 2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus + k ≤ n + j) :
    (r : ℝ) ^ forcedEndCount eMinus ePlus *
        ((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus).choose k : ℝ) * (r : ℝ) ^ k ≤
      (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * spectrum (r : ℝ) ((j : ℝ) / (n + 2 : ℝ))) := by
  have hj_le : j ≤ n := by
    have := forcedEndCount_le_add eMinus ePlus
    omega
  have hβ_mem : (j : ℝ) / (n + 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : j ≤ n + 2)
  have hmem := mem_variationalPolytope_of_fiberTerm hk hbudget
  have hle_spec := variationalFunctional_le_spectrum (by exact_mod_cast hr : (0 : ℝ) < r)
    hβ_mem hmem
  have hexp :
      Real.exp ((n + 2 : ℝ) * variationalFunctional (r : ℝ)
          (((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) / (n + 2 : ℝ),
            (k : ℝ) / (n + 2 : ℝ))) ≤
        Real.exp ((n + 2 : ℝ) * spectrum (r : ℝ) ((j : ℝ) / (n + 2 : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_spec (by positivity))
  exact (variationalFunctional_of_fiberTerm_le hr hk).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Upper bound for any filtered double sum of `fiberTermFilterCount` when the variational
functional is bounded by `B` on every feasible filtered triple. -/
theorem fiberTermFilterCount_cast_le_of_forall {r j n : ℕ} (hr : 1 ≤ r)
    (P : ℕ × ℕ → Prop) [DecidablePred P] {B : ℝ}
    (hB : ∀ eMinus ePlus k : ℕ,
      2 * (j + eMinus + ePlus) + forcedEndCount eMinus ePlus + k ≤ n + j →
      k ≤ j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus →
      P (j + eMinus + ePlus, k + forcedEndCount eMinus ePlus) →
      variationalFunctional (r : ℝ)
          (((j + eMinus + ePlus + 1 - forcedEndCount eMinus ePlus : ℕ) : ℝ) / (n + 2 : ℝ),
            (k : ℝ) / (n + 2 : ℝ)) ≤ B) :
    ((∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
        fiberTermFilterCount r j eMinus ePlus n P : ℕ) : ℝ) ≤
      (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B) := by
  push_cast
  have hterm : ∀ eMinus ∈ Finset.range (n + 1), ∀ ePlus ∈ Finset.range (n + 1),
      (fiberTermFilterCount r j eMinus ePlus n P : ℝ) ≤
        (n + 1 : ℝ) * (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B) := by
    intro eMinus _ ePlus _
    rw [fiberTermFilterCount_apply]
    set L := j + eMinus + ePlus
    set f := forcedEndCount eMinus ePlus
    set M := L + 1 - f
    split_ifs with hc
    · push_cast
      rw [Finset.mul_sum]
      have hcard :
          ((Finset.range (min M (n + j - 2 * L - f) + 1)).filter
              (fun k ↦ P (L, k + f))).card ≤ n + 1 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_range]
        omega
      have hsum_le :
          ∑ k ∈ (Finset.range (min M (n + j - 2 * L - f) + 1)).filter (fun k ↦ P (L, k + f)),
              (r : ℝ) ^ f * ((M.choose k : ℝ) * (r : ℝ) ^ k) ≤
            ∑ _k ∈ (Finset.range (min M (n + j - 2 * L - f) + 1)).filter (fun k ↦ P (L, k + f)),
              (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have hkM : k ≤ M := by omega
        have hkbud : 2 * L + f + k ≤ n + j := by omega
        have hval := variationalFunctional_of_fiberTerm_le (r := r) (j := j) (eMinus := eMinus)
          (ePlus := ePlus) (k := k) (n := n) hr hkM
        have hBk := hB eMinus ePlus k hkbud hkM hk.2
        have hexp :
            Real.exp ((n + 2 : ℝ) * variationalFunctional (r : ℝ)
                ((M : ℝ) / (n + 2 : ℝ), (k : ℝ) / (n + 2 : ℝ))) ≤
              Real.exp ((n + 2 : ℝ) * B) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBk (by positivity))
        calc
          (r : ℝ) ^ f * ((M.choose k : ℝ) * (r : ℝ) ^ k)
              = (r : ℝ) ^ f * (M.choose k : ℝ) * (r : ℝ) ^ k := by ring
          _ ≤ (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * variationalFunctional (r : ℝ)
                ((M : ℝ) / (n + 2 : ℝ), (k : ℝ) / (n + 2 : ℝ))) := hval
          _ ≤ (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      refine hsum_le.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_real :
          (((Finset.range (min M (n + j - 2 * L - f) + 1)).filter
              (fun k ↦ P (L, k + f))).card : ℝ) ≤ (n + 1 : ℝ) := by
        exact_mod_cast hcard
      calc
        (((Finset.range (min M (n + j - 2 * L - f) + 1)).filter
              (fun k ↦ P (L, k + f))).card : ℝ) * ((r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B))
            ≤ (n + 1 : ℝ) * ((r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B)) :=
              mul_le_mul_of_nonneg_right hcard_real (by positivity)
        _ = (n + 1 : ℝ) * (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B) := by ring
    · simp only [Nat.cast_zero]
      positivity
  calc
    ∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
        (fiberTermFilterCount r j eMinus ePlus n P : ℝ)
        ≤ ∑ _eMinus ∈ Finset.range (n + 1), ∑ _ePlus ∈ Finset.range (n + 1),
            (n + 1 : ℝ) * (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B) :=
          Finset.sum_le_sum fun eMinus he1 ↦ Finset.sum_le_sum fun ePlus he2 ↦
            hterm eMinus he1 ePlus he2
    _ = (n + 1 : ℝ) ^ 3 * (r : ℝ) ^ 2 * Real.exp ((n + 2 : ℝ) * B) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- Polynomial-times-exponential upper bound on the directional fiber count `N_j(n)` in terms of
`spectrum r (j / (n + 2))`. -/
theorem fiberCount_cast_le_exp_spectrum {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    (j n : ℕ) :
    (fiberCount (stdGenFinset F) cursorHom (j : ℤ) n : ℝ) ≤
      (n + 1 : ℝ) ^ 3 * ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 *
        Real.exp ((n + 2 : ℝ) *
          spectrum ((Fintype.card F - 1 : ℕ) : ℝ) ((j : ℝ) / (n + 2 : ℝ))) := by
  by_cases hj : j ≤ n
  · rw [fiberCount_lamplighter_eq]
    simp_rw [← fiberTermFilterCount_true]
    refine fiberTermFilterCount_cast_le_of_forall (one_le_card_sub_one (F := F)) (fun _ ↦ True)
      fun eMinus ePlus k hbud hk _ ↦ ?_
    have hβ : (j : ℝ) / (n + 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      exact_mod_cast (by omega : j ≤ n + 2)
    exact variationalFunctional_le_spectrum
      (by exact_mod_cast one_le_card_sub_one (F := F) : (0 : ℝ) < (Fintype.card F - 1 : ℕ))
      hβ (mem_variationalPolytope_of_fiberTerm hk hbud)
  · have h0 : fiberCount (stdGenFinset F) cursorHom (j : ℤ) n = 0 := by
      refine fiberCount_eq_zero_of_lt_abs
        (fun s hs ↦ by rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs) ?_
      have : (n : ℤ) < (j : ℤ) := by omega
      rwa [abs_of_nonneg (Int.natCast_nonneg j)]
    rw [h0, Nat.cast_zero]
    positivity

end EntropyAndPolytope

end Papers.arxiv_2607_21658
