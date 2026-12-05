module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Trí Minh Lê,
   "A note on absolutely minimal extensions in finite metric spaces", arXiv:2601.09840,
   https://arxiv.org/abs/2601.09840. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09840.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

/-!
# Five-Point Counterexample to Existence of Discrete AMLEs

Formalization of Theorem 1.3 (, Table `\ref{tab:metric-example2}`, Subsection 2.2)
and Remark 1.4(i)–(iii) of Alberto Domínguez Corella and Trí Minh Lê,
*"A note on absolutely minimal extensions in finite metric spaces"*
(`CL_2026_Discrete_AMLE.tex`, arXiv:2601.09840v1):

* `FivePointSpace` realized on `{0, 2, 3, 5, 6} ⊂ ℝ` (`fivePointSpace_dist_table`), boundary
  `fivePointBoundary` (`x₂ ↦ 0`, `x₄ ↦ 1`) of seminorm `1 / 3`, and exact McShane–Whitney bounds
  `h x₁ ∈ [-2 / 3, 2 / 3]`, `h x₃ = 1 / 3`, `h x₅ ∈ [2 / 3, 4 / 3]`
  (`IsMinimalLipschitzExt.fivePoint_bounds`).
* Nonexistence of an AMLE relative to `𝒫 fivePointDomainᶜ` (`not_exists_isRelativeAMLE_fivePoint`,
  `exists_five_point_no_relative_amle`) via competitors on `{x₁, x₅}` (`h x₁ ≠ h x₅`) and
  `{x₁, x₃}` (`h x₁ = h x₅`).
* Remark 1.4(i)–(iii): isometric embedding into `EuclideanSpace ℝ (Fin d)` for `d ≥ 1`
  (`exists_isometry_fivePointSpace_euclideanSpace`,
  `exists_five_point_subset_euclideanSpace_no_relative_amle`), `n`-point extensions for `n ≥ 5`
  (`exists_n_point_no_relative_amle`), and nonexistence relative to `Set.univ`
  (`not_exists_isRelativeAMLE_univ_fivePoint`).

All results are proved under standard Lean axioms.

## Main declarations

* `fivePointCoord`, `FivePointSpace`, `fivePointSpace_dist_table`, `fivePointDomain`,
  `fivePointBoundary`, `lipschitzSeminorm_fivePointBoundary`.
* `mcShaneExt_fivePointBoundary_x₁`, `mcShaneExt_fivePointBoundary_x₃`,
  `mcShaneExt_fivePointBoundary_x₅`, `whitneyExt_fivePointBoundary_x₁`,
  `whitneyExt_fivePointBoundary_x₃`, `whitneyExt_fivePointBoundary_x₅`,
  `IsMinimalLipschitzExt.fivePoint_bounds`.
* `not_exists_isRelativeAMLE_fivePoint`, `exists_five_point_no_relative_amle`: Theorem 1.3.
* `exists_isometry_fivePointSpace_euclideanSpace`,
  `exists_five_point_subset_euclideanSpace_no_relative_amle`, `NPointSpace`,
  `exists_n_point_no_relative_amle`, `not_exists_isRelativeAMLE_univ_fivePoint`: Remark 1.4.

## Source correspondence

* , Table `\ref{tab:metric-example2}`, Subsection 2.2:
  `FivePointSpace`, `fivePointSpace_dist_table`, `fivePointDomain`, `fivePointBoundary`,
  `lipschitzSeminorm_fivePointBoundary`, `IsMinimalLipschitzExt.fivePoint_bounds`,
  `not_exists_isRelativeAMLE_fivePoint`, `exists_five_point_no_relative_amle`.
* Remark 1.4(i): `exists_isometry_fivePointSpace_euclideanSpace`,
  `exists_five_point_subset_euclideanSpace_no_relative_amle`.
* Remark 1.4(ii): `NPointSpace`, `exists_n_point_no_relative_amle`.
* Remark 1.4(iii): `not_exists_isRelativeAMLE_univ_fivePoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_09840

open Set Metric
open scoped NNReal

section FivePointMetricSpace

/-- Real coordinates `(0, 2, 3, 5, 6)` realizing the five-point counterexample metric space. -/
def fivePointCoord : Fin 5 → ℝ := ![0, 2, 3, 5, 6]

lemma fivePointCoord_def : fivePointCoord = ![0, 2, 3, 5, 6] := rfl

@[simp, grind =]
lemma fivePointCoord_apply (i : Fin 5) : fivePointCoord i = (![0, 2, 3, 5, 6] : Fin 5 → ℝ) i :=
  rfl

/-- The coordinate map `fivePointCoord` is injective. -/
theorem fivePointCoord_injective : Function.Injective fivePointCoord := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [fivePointCoord_apply] at hij <;>
    first | rfl | norm_num at hij

/-- Five-point metric space `{x₁, x₂, x₃, x₄, x₅}` with distances induced from `fivePointCoord`. -/
@[ext]
structure FivePointSpace where
  /-- Index in `Fin 5` corresponding to `x₁, x₂, x₃, x₄, x₅`. -/
  val : Fin 5
  deriving DecidableEq, Fintype

/-- The cardinality of `FivePointSpace` is `5`. -/
@[simp]
theorem card_fivePointSpace : Fintype.card FivePointSpace = 5 :=
  (Fintype.card_congr
    (Equiv.mk FivePointSpace.val FivePointSpace.mk (fun _ ↦ rfl) fun _ ↦ rfl)).trans
    (Fintype.card_fin 5)

/-- First point of `FivePointSpace` (coordinate `0`). -/
def x₁ : FivePointSpace := ⟨0⟩
/-- Second point of `FivePointSpace` (coordinate `2`). -/
def x₂ : FivePointSpace := ⟨1⟩
/-- Third point of `FivePointSpace` (coordinate `3`). -/
def x₃ : FivePointSpace := ⟨2⟩
/-- Fourth point of `FivePointSpace` (coordinate `5`). -/
def x₄ : FivePointSpace := ⟨3⟩
/-- Fifth point of `FivePointSpace` (coordinate `6`). -/
def x₅ : FivePointSpace := ⟨4⟩

private lemma x₁_def : x₁ = ⟨0⟩ := rfl
private lemma x₂_def : x₂ = ⟨1⟩ := rfl
private lemma x₃_def : x₃ = ⟨2⟩ := rfl
private lemma x₄_def : x₄ = ⟨3⟩ := rfl
private lemma x₅_def : x₅ = ⟨4⟩ := rfl

/-- Exhaustion of `FivePointSpace` by its five explicit points. -/
theorem eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ (p : FivePointSpace) :
    p = x₁ ∨ p = x₂ ∨ p = x₃ ∨ p = x₄ ∨ p = x₅ := by
  rcases p with ⟨i⟩; fin_cases i <;> simp [x₁_def, x₂_def, x₃_def, x₄_def, x₅_def]

noncomputable instance : MetricSpace FivePointSpace :=
  MetricSpace.induced (fun p : FivePointSpace ↦ fivePointCoord p.val)
    (fivePointCoord_injective.comp fun _ _ h ↦ FivePointSpace.ext h) inferInstance

/-- Explicit formula for the metric on `FivePointSpace`. -/
@[simp]
theorem dist_fivePointSpace (p q : FivePointSpace) :
    dist p q = |fivePointCoord p.val - fivePointCoord q.val| := Real.dist_eq _ _

/-- Complete verification of the `5 × 5` distance matrix of `FivePointSpace`. -/
theorem fivePointSpace_dist_table :
    (dist x₁ x₁ = 0 ∧ dist x₁ x₂ = 2 ∧ dist x₁ x₃ = 3 ∧ dist x₁ x₄ = 5 ∧ dist x₁ x₅ = 6) ∧
    (dist x₂ x₁ = 2 ∧ dist x₂ x₂ = 0 ∧ dist x₂ x₃ = 1 ∧ dist x₂ x₄ = 3 ∧ dist x₂ x₅ = 4) ∧
    (dist x₃ x₁ = 3 ∧ dist x₃ x₂ = 1 ∧ dist x₃ x₃ = 0 ∧ dist x₃ x₄ = 2 ∧ dist x₃ x₅ = 3) ∧
    (dist x₄ x₁ = 5 ∧ dist x₄ x₂ = 3 ∧ dist x₄ x₃ = 2 ∧ dist x₄ x₄ = 0 ∧ dist x₄ x₅ = 1) ∧
    (dist x₅ x₁ = 6 ∧ dist x₅ x₂ = 4 ∧ dist x₅ x₃ = 3 ∧ dist x₅ x₄ = 1 ∧ dist x₅ x₅ = 0) := by
  simp [x₁_def, x₂_def, x₃_def, x₄_def, x₅_def]; norm_num

end FivePointMetricSpace

section BoundaryAndMcShaneWhitney

/-- Two-point prescribed boundary subset `{x₂, x₄} ⊆ FivePointSpace`. -/
def fivePointDomain : Set FivePointSpace := {x₂, x₄}

lemma fivePointDomain_def : fivePointDomain = {x₂, x₄} := rfl

/-- `fivePointDomain` is nonempty. -/
theorem fivePointDomain_nonempty : fivePointDomain.Nonempty := ⟨x₂, by simp [fivePointDomain_def]⟩

/-- `fivePointDomain` has cardinality `2`. -/
@[simp]
theorem ncard_fivePointDomain : fivePointDomain.ncard = 2 := by
  rw [fivePointDomain_def, Set.ncard_pair]; decide

lemma mem_fivePointDomain_x₂ : x₂ ∈ fivePointDomain := by simp [fivePointDomain_def]
lemma mem_fivePointDomain_x₄ : x₄ ∈ fivePointDomain := by simp [fivePointDomain_def]

private lemma fivePointDomain_exhaust (z : fivePointDomain) :
    z = ⟨x₂, mem_fivePointDomain_x₂⟩ ∨ z = ⟨x₄, mem_fivePointDomain_x₄⟩ := by
  rcases z with ⟨p, hp⟩
  rw [fivePointDomain_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Boundary datum on `fivePointDomain` assigning `0` at `x₂` and `1` at `x₄`. -/
noncomputable def fivePointBoundary (p : fivePointDomain) : ℝ := if p.val = x₂ then 0 else 1

lemma fivePointBoundary_def :
    fivePointBoundary = fun p : fivePointDomain ↦ if p.val = x₂ then 0 else 1 := rfl

@[simp, grind =]
lemma fivePointBoundary_apply (p : fivePointDomain) :
    fivePointBoundary p = if p.val = x₂ then 0 else 1 := rfl

theorem fivePointBoundary_x₂ : fivePointBoundary ⟨x₂, mem_fivePointDomain_x₂⟩ = 0 := by simp

theorem fivePointBoundary_x₄ : fivePointBoundary ⟨x₄, mem_fivePointDomain_x₄⟩ = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

/-- `fivePointBoundary` is Lipschitz on `fivePointDomain`. -/
theorem isLipschitz_fivePointBoundary : IsLipschitz fivePointBoundary :=
  isLipschitz_of_finite fivePointBoundary

/-- The optimal Lipschitz seminorm of `fivePointBoundary` is `1 / 3`. -/
@[simp]
theorem lipschitzSeminorm_fivePointBoundary : lipschitzSeminorm fivePointBoundary = 1 / 3 := by
  have hne : (⟨x₂, mem_fivePointDomain_x₂⟩ : fivePointDomain) ≠ ⟨x₄, mem_fivePointDomain_x₄⟩ :=
    fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  rw [lipschitzSeminorm_pair hne fivePointDomain_exhaust fivePointBoundary,
    fivePointBoundary_x₂, fivePointBoundary_x₄, fivePointSpace_dist_table.2.1.2.2.2.1]; norm_num

private lemma range_fivePointDomain (g : fivePointDomain → ℝ) :
    Set.range g = {g ⟨x₂, mem_fivePointDomain_x₂⟩, g ⟨x₄, mem_fivePointDomain_x₄⟩} := by
  ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h ↦ ⟨_, h.symm⟩) (fun h ↦ ⟨_, h.symm⟩)⟩
  rintro ⟨y, rfl⟩
  rcases fivePointDomain_exhaust y with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Closed-form two-term maximum representation of `mcShaneExt fivePointBoundary`. -/
theorem mcShaneExt_fivePointBoundary_eq (p : FivePointSpace) :
    mcShaneExt fivePointBoundary p = max (-(1 / 3) * dist x₂ p) (1 - (1 / 3) * dist x₄ p) := by
  rw [mcShaneExt_apply, lipschitzSeminorm_fivePointBoundary, range_fivePointDomain,
    fivePointBoundary_x₂, fivePointBoundary_x₄, zero_sub, neg_mul, csSup_pair]

/-- Closed-form two-term minimum representation of `whitneyExt fivePointBoundary`. -/
theorem whitneyExt_fivePointBoundary_eq (p : FivePointSpace) :
    whitneyExt fivePointBoundary p = min ((1 / 3) * dist x₂ p) (1 + (1 / 3) * dist x₄ p) := by
  rw [whitneyExt_apply, lipschitzSeminorm_fivePointBoundary, range_fivePointDomain,
    fivePointBoundary_x₂, fivePointBoundary_x₄, zero_add, csInf_pair]

/-- McShane extension value at `x₁` is `-2 / 3`. -/
theorem mcShaneExt_fivePointBoundary_x₁ : mcShaneExt fivePointBoundary x₁ = -2 / 3 := by
  rw [mcShaneExt_fivePointBoundary_eq, fivePointSpace_dist_table.2.1.1,
    fivePointSpace_dist_table.2.2.2.1.1]; norm_num

/-- McShane extension value at `x₃` is `1 / 3`. -/
theorem mcShaneExt_fivePointBoundary_x₃ : mcShaneExt fivePointBoundary x₃ = 1 / 3 := by
  rw [mcShaneExt_fivePointBoundary_eq, fivePointSpace_dist_table.2.1.2.2.1,
    fivePointSpace_dist_table.2.2.2.1.2.2.1]; norm_num

/-- McShane extension value at `x₅` is `2 / 3`. -/
theorem mcShaneExt_fivePointBoundary_x₅ : mcShaneExt fivePointBoundary x₅ = 2 / 3 := by
  rw [mcShaneExt_fivePointBoundary_eq, fivePointSpace_dist_table.2.1.2.2.2.2,
    fivePointSpace_dist_table.2.2.2.1.2.2.2.2]; norm_num

/-- Whitney extension value at `x₁` is `2 / 3`. -/
theorem whitneyExt_fivePointBoundary_x₁ : whitneyExt fivePointBoundary x₁ = 2 / 3 := by
  rw [whitneyExt_fivePointBoundary_eq, fivePointSpace_dist_table.2.1.1,
    fivePointSpace_dist_table.2.2.2.1.1]; norm_num

/-- Whitney extension value at `x₃` is `1 / 3`. -/
theorem whitneyExt_fivePointBoundary_x₃ : whitneyExt fivePointBoundary x₃ = 1 / 3 := by
  rw [whitneyExt_fivePointBoundary_eq, fivePointSpace_dist_table.2.1.2.2.1,
    fivePointSpace_dist_table.2.2.2.1.2.2.1]; norm_num

/-- Whitney extension value at `x₅` is `4 / 3`. -/
theorem whitneyExt_fivePointBoundary_x₅ : whitneyExt fivePointBoundary x₅ = 4 / 3 := by
  rw [whitneyExt_fivePointBoundary_eq, fivePointSpace_dist_table.2.1.2.2.2.2,
    fivePointSpace_dist_table.2.2.2.1.2.2.2.2]; norm_num

/-- Every minimal Lipschitz extension `h` of `fivePointBoundary` satisfies
`h x₁ ∈ [-2 / 3, 2 / 3]`, `h x₃ = 1 / 3`, and `h x₅ ∈ [2 / 3, 4 / 3]`. -/
theorem IsMinimalLipschitzExt.fivePoint_bounds {h : FivePointSpace → ℝ}
    (hh : IsMinimalLipschitzExt fivePointBoundary h) :
    h x₁ ∈ Set.Icc (-2 / 3 : ℝ) (2 / 3) ∧ h x₃ = 1 / 3 ∧
      h x₅ ∈ Set.Icc (2 / 3 : ℝ) (4 / 3) := by
  have hlo := fun p ↦ hh.mcShaneExt_le fivePointDomain_nonempty p
  have hhi := fun p ↦ hh.le_whitneyExt fivePointDomain_nonempty p
  refine ⟨⟨mcShaneExt_fivePointBoundary_x₁ ▸ hlo x₁, whitneyExt_fivePointBoundary_x₁ ▸ hhi x₁⟩,
    le_antisymm (whitneyExt_fivePointBoundary_x₃ ▸ hhi x₃)
      (mcShaneExt_fivePointBoundary_x₃ ▸ hlo x₃),
    ⟨mcShaneExt_fivePointBoundary_x₅ ▸ hlo x₅, whitneyExt_fivePointBoundary_x₅ ▸ hhi x₅⟩⟩

end BoundaryAndMcShaneWhitney

section NonExistenceFivePoint

private noncomputable def caseOneCompetitor (h : FivePointSpace → ℝ) (p : FivePointSpace) : ℝ :=
  if p = x₁ ∨ p = x₅ then 2 / 3 else h p

private lemma caseOneCompetitor_eqOn_compl (h : FivePointSpace → ℝ) :
    Set.EqOn (caseOneCompetitor h) h ({x₁, x₅} : Set FivePointSpace)ᶜ :=
  fun _ hp ↦ ite_eq_right_iff.mpr fun h15 ↦ absurd h15 hp

private lemma caseOneCompetitor_isMinimalLipschitzExt {h : FivePointSpace → ℝ}
    (hh : IsMinimalLipschitzExt fivePointBoundary h) :
    IsMinimalLipschitzExt fivePointBoundary (caseOneCompetitor h) := by
  have hx₂ : h ⟨1⟩ = 0 := hh.apply_mem mem_fivePointDomain_x₂
  have hx₄ : h ⟨3⟩ = 1 := hh.apply_mem mem_fivePointDomain_x₄
  have hx₃ : h ⟨2⟩ = 1 / 3 := hh.fivePoint_bounds.2.1
  rw [isMinimalLipschitzExt_iff_dist_le, lipschitzSeminorm_fivePointBoundary]
  refine ⟨funext fun z ↦ ?_, fun p q ↦ ?_⟩
  · rcases fivePointDomain_exhaust z with rfl | rfl <;>
      simp [caseOneCompetitor, x₁_def, x₂_def, x₄_def, x₅_def, hx₂, hx₄]
  · rcases eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ p with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ q with rfl | rfl | rfl | rfl | rfl <;>
      simp [caseOneCompetitor, x₁_def, x₂_def, x₃_def, x₄_def, x₅_def, hx₂, hx₃, hx₄] <;> norm_num

private lemma caseOneCompetitor_strict_lt {h : FivePointSpace → ℝ} (hne : h x₁ ≠ h x₅) :
    lipschitzSeminorm (({x₁, x₅} : Set FivePointSpace).domRestrict (caseOneCompetitor h)) <
      lipschitzSeminorm (({x₁, x₅} : Set FivePointSpace).domRestrict h) := by
  have h15 : (x₁ : FivePointSpace) ≠ x₅ := by decide
  rw [lipschitzSeminorm_pair_domRestrict h15, lipschitzSeminorm_pair_domRestrict h15,
    fivePointSpace_dist_table.1.2.2.2.2,
    show caseOneCompetitor h x₁ = 2 / 3 from ite_eq_left_iff.mpr fun h1 ↦ absurd (Or.inl rfl) h1,
    show caseOneCompetitor h x₅ = 2 / 3 from ite_eq_left_iff.mpr fun h1 ↦ absurd (Or.inr rfl) h1,
    sub_self, abs_zero, zero_div]
  exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num : (0 : ℝ) < 6)

private noncomputable def caseTwoCompetitor (h : FivePointSpace → ℝ) (p : FivePointSpace) : ℝ :=
  if p = x₁ then 1 / 2 else if p = x₃ then 1 / 3 else h p

private lemma caseTwoCompetitor_eqOn_compl (h : FivePointSpace → ℝ) :
    Set.EqOn (caseTwoCompetitor h) h ({x₁, x₃} : Set FivePointSpace)ᶜ := fun _ hp ↦ by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
  simp [caseTwoCompetitor, hp.1, hp.2]

private lemma caseTwoCompetitor_isMinimalLipschitzExt {h : FivePointSpace → ℝ}
    (hh : IsMinimalLipschitzExt fivePointBoundary h) (heq : h x₁ = h x₅) :
    IsMinimalLipschitzExt fivePointBoundary (caseTwoCompetitor h) := by
  have hx₂ : h ⟨1⟩ = 0 := hh.apply_mem mem_fivePointDomain_x₂
  have hx₄ : h ⟨3⟩ = 1 := hh.apply_mem mem_fivePointDomain_x₄
  obtain ⟨hb1, _, hb5⟩ := hh.fivePoint_bounds
  have hx₅ : h ⟨4⟩ = 2 / 3 := by change h x₅ = 2 / 3; linarith [hb1.2, hb5.1]
  rw [isMinimalLipschitzExt_iff_dist_le, lipschitzSeminorm_fivePointBoundary]
  refine ⟨funext fun z ↦ ?_, fun p q ↦ ?_⟩
  · rcases fivePointDomain_exhaust z with rfl | rfl <;>
      simp [caseTwoCompetitor, x₁_def, x₂_def, x₃_def, x₄_def, hx₂, hx₄]
  · rcases eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ p with rfl | rfl | rfl | rfl | rfl <;>
      rcases eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ q with rfl | rfl | rfl | rfl | rfl <;>
      simp [caseTwoCompetitor, x₁_def, x₂_def, x₃_def, x₄_def, x₅_def, hx₂, hx₄, hx₅] <;> norm_num

private lemma caseTwoCompetitor_strict_lt {h : FivePointSpace → ℝ}
    (hh : IsMinimalLipschitzExt fivePointBoundary h) (heq : h x₁ = h x₅) :
    lipschitzSeminorm (({x₁, x₃} : Set FivePointSpace).domRestrict (caseTwoCompetitor h)) <
      lipschitzSeminorm (({x₁, x₃} : Set FivePointSpace).domRestrict h) := by
  have h13 : (x₁ : FivePointSpace) ≠ x₃ := by decide
  rw [lipschitzSeminorm_pair_domRestrict h13, lipschitzSeminorm_pair_domRestrict h13,
    fivePointSpace_dist_table.1.2.2.1]
  obtain ⟨hb1, hx₃, hb5⟩ := hh.fivePoint_bounds
  have hx₁ : h x₁ = 2 / 3 := by linarith [hb1.2, hb5.1]
  have hg1 : caseTwoCompetitor h x₁ = 1 / 2 := ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1
  have hg3 : caseTwoCompetitor h x₃ = 1 / 3 := by simp [caseTwoCompetitor, x₃_def, x₁_def]
  rw [hx₁, hx₃, hg1, hg3]; norm_num

/-- `fivePointBoundary` admits no AMLE on `FivePointSpace` relative to `𝒫 fivePointDomainᶜ`. -/
theorem not_exists_isRelativeAMLE_fivePoint :
    ¬ ∃ h : FivePointSpace → ℝ, IsRelativeAMLE (𝒫 fivePointDomainᶜ) fivePointBoundary h := by
  rintro ⟨h, hh⟩
  by_cases hne : h x₁ ≠ h x₅
  · have hU : ({x₁, x₅} : Set FivePointSpace) ∈ 𝒫 fivePointDomainᶜ := by
      rintro p (rfl | rfl) <;> simp [fivePointDomain_def, x₁_def, x₂_def, x₄_def, x₅_def]
    exact not_le_of_gt (caseOneCompetitor_strict_lt hne)
      (hh.lipschitzSeminorm_le hU (caseOneCompetitor_isMinimalLipschitzExt hh.isMinimalLipschitzExt)
        (caseOneCompetitor_eqOn_compl h))
  · push Not at hne
    have hU : ({x₁, x₃} : Set FivePointSpace) ∈ 𝒫 fivePointDomainᶜ := by
      rintro p (rfl | rfl) <;> simp [fivePointDomain_def, x₁_def, x₂_def, x₃_def, x₄_def]
    exact not_le_of_gt (caseTwoCompetitor_strict_lt hh.isMinimalLipschitzExt hne)
      (hh.lipschitzSeminorm_le hU
        (caseTwoCompetitor_isMinimalLipschitzExt hh.isMinimalLipschitzExt hne)
        (caseTwoCompetitor_eqOn_compl h))

/-- There exists a five-point metric space `X`, a two-point subset `A ⊆ X`, and a function
`f : A → ℝ` admitting no AMLE relative to `𝒫 Aᶜ`. -/
theorem exists_five_point_no_relative_amle :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (A : Set X) (f : A → ℝ),
      Fintype.card X = 5 ∧ A.ncard = 2 ∧ ¬ ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h :=
  ⟨FivePointSpace, inferInstance, inferInstance, fivePointDomain, fivePointBoundary,
    card_fivePointSpace, ncard_fivePointDomain, not_exists_isRelativeAMLE_fivePoint⟩

end NonExistenceFivePoint

section Remarks

/-- For every `d ≥ 1`, `FivePointSpace` embeds isometrically into `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_isometry_fivePointSpace_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    ∃ ι : FivePointSpace → EuclideanSpace ℝ (Fin d), Isometry ι := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨fun p ↦ EuclideanSpace.single i₀ (fivePointCoord p.val),
    isometry_iff_dist_eq.mpr fun p q ↦ ?_⟩
  rw [EuclideanSpace.single, EuclideanSpace.single, dist_eq_norm, ← WithLp.toLp_sub,
    PiLp.ofLp_single, PiLp.ofLp_single, ← Pi.single_sub]
  change ‖PiLp.single (β := fun _ : Fin d ↦ ℝ) 2 i₀ (fivePointCoord p.val - fivePointCoord q.val)‖ =
    dist p q
  rw [PiLp.norm_single, Real.norm_eq_abs, dist_fivePointSpace]

private lemma lipschitzSeminorm_comp_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (g : Y → ℝ) :
    lipschitzSeminorm (g ∘ e) = lipschitzSeminorm g := by
  have he : IsLipschitz e :=
    isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun _ _ ↦ by rw [e.dist_eq, one_mul]⟩
  have hes : IsLipschitz e.symm :=
    isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun _ _ ↦ by rw [e.symm.dist_eq, one_mul]⟩
  by_cases hg : IsLipschitz g
  · refine le_antisymm
      (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg g) fun x₁ x₂ ↦ by
        simpa only [Function.comp_apply, e.dist_eq] using
          dist_le_lipschitzSeminorm_mul_dist hg (e x₁) (e x₂))
      (lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg (g ∘ e)) fun y₁ y₂ ↦ by
        simpa only [Function.comp_apply, e.apply_symm_apply, e.symm.dist_eq] using
          dist_le_lipschitzSeminorm_mul_dist (hg.comp he) (e.symm y₁) (e.symm y₂))
  · rw [lipschitzSeminorm_eq_zero_of_not_isLipschitz hg,
      lipschitzSeminorm_eq_zero_of_not_isLipschitz fun hge ↦
        hg ((funext fun y ↦ by simp : (g ∘ e) ∘ e.symm = g) ▸ hge.comp hes)]

private def imageIsometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (S : Set X) : S ≃ᵢ (e '' S) where
  toFun z := ⟨e z.1, ⟨z.1, z.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨p, hp, hpy⟩; simpa only [← hpy, IsometryEquiv.symm_apply_apply] using hp⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  isometry_toFun z₁ z₂ := e.isometry.edist_eq z₁.1 z₂.1

private lemma not_exists_isRelativeAMLE_of_isometryEquiv {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) {A : Set X} {f : A → ℝ}
    (hno : ¬ ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h) :
    ¬ ∃ h : Y → ℝ, IsRelativeAMLE (𝒫 (e '' A)ᶜ) (f ∘ (imageIsometryEquiv e A).symm) h := by
  let eA := imageIsometryEquiv e A
  have hsemi := lipschitzSeminorm_comp_isometryEquiv eA.symm f
  rintro ⟨h, hh⟩
  refine hno ⟨h ∘ e, ?_, ?_⟩
  · rw [isMinimalLipschitzExt_iff_dist_le]
    refine ⟨funext fun z ↦ ?_, fun p q ↦ ?_⟩
    · have h1 := hh.isMinimalLipschitzExt.apply_mem (eA z).2
      change h (e z.1) = f (eA.symm ⟨(eA z).1, (eA z).2⟩) at h1
      rwa [Subtype.coe_eta, eA.symm_apply_apply] at h1
    · have hdist := (isMinimalLipschitzExt_iff_dist_le.mp hh.isMinimalLipschitzExt).2 (e p) (e q)
      change |h (e p) - h (e q)| ≤ lipschitzSeminorm (f ∘ eA.symm) * dist (e p) (e q) at hdist
      rwa [e.dist_eq, hsemi] at hdist
  · intro U hU g hg hEq
    have hV : e '' U ∈ 𝒫 (e '' A)ᶜ := by
      rintro _ ⟨p, hpU, rfl⟩ ⟨q, hqA, hqp⟩; exact hU hpU ((e.injective hqp) ▸ hqA)
    have hg' : IsMinimalLipschitzExt (f ∘ eA.symm) (g ∘ e.symm) := by
      rw [isMinimalLipschitzExt_iff_dist_le]
      refine ⟨funext fun y ↦ hg.apply_mem (eA.symm y).2, fun y₁ y₂ ↦ ?_⟩
      have hdist := (isMinimalLipschitzExt_iff_dist_le.mp hg).2 (e.symm y₁) (e.symm y₂)
      change |g (e.symm y₁) - g (e.symm y₂)| ≤ lipschitzSeminorm (f ∘ eA.symm) * dist y₁ y₂
      rwa [hsemi, ← e.symm.dist_eq]
    let eU := imageIsometryEquiv e U
    have gU_eq : U.domRestrict g = ((e '' U).domRestrict (g ∘ e.symm)) ∘ eU :=
      funext fun z ↦ congrArg g (e.symm_apply_apply z.1).symm
    rw [show U.domRestrict (h ∘ e) = ((e '' U).domRestrict h) ∘ eU from rfl, gU_eq,
      lipschitzSeminorm_comp_isometryEquiv eU, lipschitzSeminorm_comp_isometryEquiv eU]
    exact hh.lipschitzSeminorm_le hV hg' fun y hyV ↦ by
      simpa only [Function.comp_apply, e.apply_symm_apply] using
        hEq fun hpU ↦ hyV ⟨e.symm y, hpU, e.apply_symm_apply y⟩

/-- For every `d ≥ 1`, there exist a 5-point subset `X ⊆ EuclideanSpace ℝ (Fin d)`, a 2-point
subset `A ⊆ X`, and `f : A → ℝ` admitting no AMLE on `X` relative to `𝒫 Aᶜ`. -/
theorem exists_five_point_subset_euclideanSpace_no_relative_amle {d : ℕ} (hd : 1 ≤ d) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (A : Set X) (f : A → ℝ),
      X.ncard = 5 ∧ A.ncard = 2 ∧ ¬ ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h := by
  obtain ⟨ι, hι⟩ := exists_isometry_fivePointSpace_euclideanSpace hd
  let e : FivePointSpace ≃ᵢ Set.range ι :=
    { toEquiv := Equiv.ofInjective ι hι.injective, isometry_toFun := fun p q ↦ hι.edist_eq p q }
  refine ⟨Set.range ι, e '' fivePointDomain,
    fivePointBoundary ∘ (imageIsometryEquiv e fivePointDomain).symm, ?_, ?_,
    not_exists_isRelativeAMLE_of_isometryEquiv e not_exists_isRelativeAMLE_fivePoint⟩
  · rw [Set.ncard_range_of_injective hι.injective, Nat.card_eq_fintype_card, card_fivePointSpace]
  · rw [Set.ncard_image_of_injective _ e.injective, ncard_fivePointDomain]

/-- Real coordinates realizing an `n`-point extension of `fivePointCoord` (`n ≥ 5`) by placing
extra points at `2 + 1 / k ∈ (2, 3)` for `k ≥ 5`. -/
noncomputable def nPointCoord (n : ℕ) (i : Fin n) : ℝ :=
  if h : i.val < 5 then fivePointCoord ⟨i.val, h⟩ else 2 + 1 / (i.val : ℝ)

lemma nPointCoord_def (n : ℕ) :
    nPointCoord n = fun i : Fin n ↦
      if h : i.val < 5 then fivePointCoord ⟨i.val, h⟩ else 2 + 1 / (i.val : ℝ) := rfl

@[simp, grind =]
lemma nPointCoord_apply (n : ℕ) (i : Fin n) :
    nPointCoord n i =
      if h : i.val < 5 then fivePointCoord ⟨i.val, h⟩ else 2 + 1 / (i.val : ℝ) := rfl

private lemma fivePointCoord_not_mem_Ioo_two_three (i : Fin 5) :
    fivePointCoord i ∉ Set.Ioo (2 : ℝ) 3 := by
  fin_cases i <;> simp [Set.mem_Ioo] <;> norm_num

private lemma nPointCoord_mem_Ioo_of_not_lt {n : ℕ} (i : Fin n) (hi : ¬ i.val < 5) :
    nPointCoord n i ∈ Set.Ioo (2 : ℝ) 3 := by
  simp only [nPointCoord_apply, hi, ↓reduceDIte]
  have hi5 : (5 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.not_lt.mp hi
  exact ⟨by linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < i.val)],
    by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hi5]⟩

/-- `nPointCoord n` is injective for every `n : ℕ`. -/
theorem nPointCoord_injective (n : ℕ) : Function.Injective (nPointCoord n) := by
  intro i j hij
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
  · simp only [nPointCoord_apply, hi, hj, ↓reduceDIte] at hij
    exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (fivePointCoord_injective hij))
  · have hmem := hij ▸ nPointCoord_mem_Ioo_of_not_lt j hj
    simp only [nPointCoord_apply, hi, ↓reduceDIte] at hmem
    exact False.elim (fivePointCoord_not_mem_Ioo_two_three ⟨i.val, hi⟩ hmem)
  · have hmem := hij.symm ▸ nPointCoord_mem_Ioo_of_not_lt i hi
    simp only [nPointCoord_apply, hj, ↓reduceDIte] at hmem
    exact False.elim (fivePointCoord_not_mem_Ioo_two_three ⟨j.val, hj⟩ hmem)
  · simp only [nPointCoord_apply, hi, hj, ↓reduceDIte] at hij
    have h1 : (1 : ℝ) / (i.val : ℝ) = 1 / (j.val : ℝ) := by linarith
    rw [one_div, one_div] at h1; exact Fin.ext (Nat.cast_injective (inv_injective h1))

/-- `n`-point metric space extending `FivePointSpace`. -/
@[ext]
structure NPointSpace (n : ℕ) where
  /-- Index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq, Fintype

/-- The cardinality of `NPointSpace n` is `n`. -/
@[simp]
theorem card_nPointSpace (n : ℕ) : Fintype.card (NPointSpace n) = n :=
  (Fintype.card_congr (Equiv.mk NPointSpace.val NPointSpace.mk (fun _ ↦ rfl) fun _ ↦ rfl)).trans
    (Fintype.card_fin n)

noncomputable instance (n : ℕ) : MetricSpace (NPointSpace n) :=
  MetricSpace.induced (fun p : NPointSpace n ↦ nPointCoord n p.val)
    ((nPointCoord_injective n).comp fun _ _ h ↦ NPointSpace.ext h) inferInstance

/-- Explicit formula for the metric on `NPointSpace n`. -/
@[simp]
theorem dist_nPointSpace {n : ℕ} (p q : NPointSpace n) :
    dist p q = |nPointCoord n p.val - nPointCoord n q.val| := Real.dist_eq _ _

private def embedFive {n : ℕ} (hn : 5 ≤ n) (p : FivePointSpace) : NPointSpace n :=
  ⟨⟨p.val.val, by omega⟩⟩

private lemma nPointCoord_embedFive {n : ℕ} (hn : 5 ≤ n) (p : FivePointSpace) :
    nPointCoord n (embedFive hn p).val = fivePointCoord p.val := by
  simp [embedFive, nPointCoord_apply, p.val.isLt]

private lemma isometry_embedFive {n : ℕ} (hn : 5 ≤ n) : Isometry (embedFive hn) :=
  isometry_iff_dist_eq.mpr fun p q ↦ by
    rw [dist_nPointSpace, nPointCoord_embedFive, nPointCoord_embedFive, dist_fivePointSpace]

private def nFiveDomain {n : ℕ} (hn : 5 ≤ n) : Set (NPointSpace n) :=
  {embedFive hn x₂, embedFive hn x₄}

private noncomputable def nFiveBoundary {n : ℕ} (hn : 5 ≤ n) (z : nFiveDomain hn) : ℝ :=
  if z.1 = embedFive hn x₂ then 0 else 1

private lemma lipschitzSeminorm_nFiveBoundary {n : ℕ} (hn : 5 ≤ n) :
    lipschitzSeminorm (nFiveBoundary hn) = 1 / 3 := by
  have h24 : embedFive hn x₂ ≠ embedFive hn x₄ :=
    fun h ↦ absurd ((isometry_embedFive hn).injective h) (by decide)
  have hA₂ : embedFive hn x₂ ∈ nFiveDomain hn := by simp [nFiveDomain]
  have hA₄ : embedFive hn x₄ ∈ nFiveDomain hn := by simp [nFiveDomain]
  have hne : (⟨embedFive hn x₂, hA₂⟩ : nFiveDomain hn) ≠ ⟨embedFive hn x₄, hA₄⟩ :=
    fun h ↦ h24 (congrArg Subtype.val h)
  have hexh : ∀ z : nFiveDomain hn, z = ⟨embedFive hn x₂, hA₂⟩ ∨ z = ⟨embedFive hn x₄, hA₄⟩ := by
    rintro ⟨p, hp⟩; simp only [nFiveDomain, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  rw [lipschitzSeminorm_pair hne hexh (nFiveBoundary hn),
    show nFiveBoundary hn ⟨embedFive hn x₂, hA₂⟩ = 0 from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    show nFiveBoundary hn ⟨embedFive hn x₄, hA₄⟩ = 1 from
      ite_eq_right_iff.mpr fun h ↦ absurd h h24.symm,
    (isometry_embedFive hn).dist_eq, fivePointSpace_dist_table.2.1.2.2.2.1]; norm_num

private lemma nExtension_isMinimalLipschitzExt {n : ℕ} (hn : 5 ≤ n) {h G : NPointSpace n → ℝ}
    {g : FivePointSpace → ℝ} (hh : IsMinimalLipschitzExt (nFiveBoundary hn) h)
    (hh0 : IsMinimalLipschitzExt fivePointBoundary (h ∘ embedFive hn))
    (hg : IsMinimalLipschitzExt fivePointBoundary g)
    (hG5 : ∀ p : FivePointSpace, G (embedFive hn p) = g p)
    (hG_extra : ∀ z : NPointSpace n, ¬ z.val.val < 5 → G z = h z)
    (hb1 : g x₁ ∈ Set.Icc (-2 / 3 : ℝ) (2 / 3))
    (hg2 : g x₂ = h (embedFive hn x₂)) (hg3 : g x₃ = h (embedFive hn x₃))
    (hg4 : g x₄ = h (embedFive hn x₄))
    (hb5 : g x₅ ∈ Set.Icc (2 / 3 : ℝ) (4 / 3)) :
    IsMinimalLipschitzExt (nFiveBoundary hn) G := by
  have hh_dist := (isMinimalLipschitzExt_iff_dist_le.mp hh).2
  rw [lipschitzSeminorm_nFiveBoundary hn] at hh_dist
  have hg_dist := (isMinimalLipschitzExt_iff_dist_le.mp hg).2
  rw [lipschitzSeminorm_fivePointBoundary] at hg_dist
  have hx₂ : h (embedFive hn x₂) = 0 := hh0.apply_mem mem_fivePointDomain_x₂
  have hx₃ : h (embedFive hn x₃) = 1 / 3 := hh0.fivePoint_bounds.2.1
  have hcross : ∀ (p : FivePointSpace) (w : NPointSpace n), ¬ w.val.val < 5 →
      |G (embedFive hn p) - h w| ≤ (1 / 3) * dist (embedFive hn p) w := by
    intro p w hw
    obtain ⟨ht2, ht3⟩ := nPointCoord_mem_Ioo_of_not_lt w.val hw
    have h2 := hh_dist (embedFive hn x₂) w
    have h3 := hh_dist (embedFive hn x₃) w
    have hd2 : dist (embedFive hn x₂) w = nPointCoord n w.val - 2 := by
      rw [dist_nPointSpace, nPointCoord_embedFive, show fivePointCoord x₂.val = 2 from rfl,
        abs_of_nonpos (by linarith)]; ring
    have hd3 : dist (embedFive hn x₃) w = 3 - nPointCoord n w.val := by
      rw [dist_nPointSpace, nPointCoord_embedFive, show fivePointCoord x₃.val = 3 from rfl,
        abs_of_nonneg (by linarith)]
    rw [hx₂, hd2, abs_le] at h2; rw [hx₃, hd3, abs_le] at h3; rw [hG5]
    rcases eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ p with rfl | rfl | rfl | rfl | rfl
    · have hd : dist (embedFive hn x₁) w = nPointCoord n w.val := by
        rw [dist_nPointSpace, nPointCoord_embedFive, show fivePointCoord x₁.val = 0 from rfl,
          abs_of_nonpos (by linarith)]; ring
      rw [hd, abs_le]; constructor <;> linarith [hb1.1, hb1.2]
    · rw [hg2]; exact hh_dist _ _
    · rw [hg3]; exact hh_dist _ _
    · rw [hg4]; exact hh_dist _ _
    · have hd : dist (embedFive hn x₅) w = 6 - nPointCoord n w.val := by
        rw [dist_nPointSpace, nPointCoord_embedFive, show fivePointCoord x₅.val = 6 from rfl,
          abs_of_nonneg (by linarith)]
      rw [hd, abs_le]; constructor <;> linarith [hb5.1, hb5.2]
  rw [isMinimalLipschitzExt_iff_dist_le, lipschitzSeminorm_nFiveBoundary hn]
  refine ⟨funext fun w ↦ ?_, fun y z ↦ ?_⟩
  · rcases w with ⟨p, hp⟩; simp only [nFiveDomain, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact (hG5 x₂).trans (hg2.trans (hh.apply_mem (by simp [nFiveDomain])))
    · exact (hG5 x₄).trans (hg4.trans (hh.apply_mem (by simp [nFiveDomain])))
  · by_cases hy : y.val.val < 5 <;> by_cases hz : z.val.val < 5
    · rw [show y = embedFive hn ⟨⟨y.val.val, hy⟩⟩ from rfl,
        show z = embedFive hn ⟨⟨z.val.val, hz⟩⟩ from rfl, (isometry_embedFive hn).dist_eq,
        hG5, hG5]
      exact hg_dist _ _
    · rw [show y = embedFive hn ⟨⟨y.val.val, hy⟩⟩ from rfl, hG_extra z hz]; exact hcross _ z hz
    · rw [show z = embedFive hn ⟨⟨z.val.val, hz⟩⟩ from rfl, hG_extra y hy, abs_sub_comm, dist_comm]
      exact hcross _ y hy
    · rw [hG_extra y hy, hG_extra z hz]; exact hh_dist y z

/-- For every `n ≥ 5`, there exist an `n`-point metric space `X`, a two-point subset `A ⊆ X`, and
`f : A → ℝ` admitting no AMLE relative to `𝒫 Aᶜ`. -/
theorem exists_n_point_no_relative_amle {n : ℕ} (hn : 5 ≤ n) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (A : Set X) (f : A → ℝ),
      Fintype.card X = n ∧ A.ncard = 2 ∧ ¬ ∃ h : X → ℝ, IsRelativeAMLE (𝒫 Aᶜ) f h := by
  have hι := isometry_embedFive hn
  have h24 : embedFive hn x₂ ≠ embedFive hn x₄ := fun h ↦ absurd (hι.injective h) (by decide)
  refine ⟨NPointSpace n, inferInstance, inferInstance, nFiveDomain hn, nFiveBoundary hn,
    card_nPointSpace n, Set.ncard_pair h24, ?_⟩
  rintro ⟨h, hh⟩
  have hh0 : IsMinimalLipschitzExt fivePointBoundary (h ∘ embedFive hn) := by
    rw [isMinimalLipschitzExt_iff_dist_le, lipschitzSeminorm_fivePointBoundary]
    refine ⟨funext fun z ↦ ?_, fun p q ↦ ?_⟩
    · rcases fivePointDomain_exhaust z with rfl | rfl
      · exact (hh.isMinimalLipschitzExt.apply_mem (by simp [nFiveDomain])).trans
          ((ite_eq_left_iff.mpr fun h ↦ absurd rfl h).trans fivePointBoundary_x₂.symm)
      · exact (hh.isMinimalLipschitzExt.apply_mem (by simp [nFiveDomain])).trans
          ((ite_eq_right_iff.mpr fun h ↦ absurd h h24.symm).trans fivePointBoundary_x₄.symm)
    · have hdist := (isMinimalLipschitzExt_iff_dist_le.mp hh.isMinimalLipschitzExt).2
        (embedFive hn p) (embedFive hn q)
      rw [lipschitzSeminorm_nFiveBoundary hn, hι.dist_eq] at hdist; exact hdist
  have hU_pair : ∀ {a b : FivePointSpace}, a ≠ x₂ → a ≠ x₄ → b ≠ x₂ → b ≠ x₄ →
      ({embedFive hn a, embedFive hn b} : Set (NPointSpace n)) ∈ 𝒫 (nFiveDomain hn)ᶜ := by
    rintro a b ha2 ha4 hb2 hb4 p (rfl | rfl) <;>
      simp only [nFiveDomain, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    · exact ⟨fun h1 ↦ ha2 (hι.injective h1), fun h1 ↦ ha4 (hι.injective h1)⟩
    · exact ⟨fun h1 ↦ hb2 (hι.injective h1), fun h1 ↦ hb4 (hι.injective h1)⟩
  by_cases hne : (h ∘ embedFive hn) x₁ ≠ (h ∘ embedFive hn) x₅
  · let G : NPointSpace n → ℝ :=
      fun y ↦ if y = embedFive hn x₁ ∨ y = embedFive hn x₅ then 2 / 3 else h y
    have hG_min := nExtension_isMinimalLipschitzExt hn hh.isMinimalLipschitzExt hh0
      (caseOneCompetitor_isMinimalLipschitzExt hh0) (G := G)
      (fun p ↦ by rcases eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ p with rfl | rfl | rfl | rfl | rfl <;>
        simp [G, caseOneCompetitor, embedFive, x₁_def, x₂_def, x₃_def, x₄_def, x₅_def])
      (fun z hz ↦ ite_eq_right_iff.mpr fun h15 ↦ by
        rcases h15 with rfl | rfl <;> simp [embedFive, x₁_def, x₅_def] at hz)
      ⟨by norm_num [caseOneCompetitor], by norm_num [caseOneCompetitor]⟩
      (by simp [caseOneCompetitor, x₂_def, x₁_def, x₅_def])
      (by simp [caseOneCompetitor, x₃_def, x₁_def, x₅_def])
      (by simp [caseOneCompetitor, x₄_def, x₁_def, x₅_def])
      ⟨by norm_num [caseOneCompetitor], by norm_num [caseOneCompetitor]⟩
    have h15 : embedFive hn x₁ ≠ embedFive hn x₅ := fun h1 ↦ absurd (hι.injective h1) (by decide)
    have hlt : lipschitzSeminorm (({embedFive hn x₁, embedFive hn x₅} :
        Set (NPointSpace n)).domRestrict G) <
        lipschitzSeminorm (({embedFive hn x₁, embedFive hn x₅} :
          Set (NPointSpace n)).domRestrict h) := by
      rw [lipschitzSeminorm_pair_domRestrict h15, lipschitzSeminorm_pair_domRestrict h15,
        hι.dist_eq, fivePointSpace_dist_table.1.2.2.2.2,
        show G (embedFive hn x₁) = 2 / 3 from ite_eq_left_iff.mpr fun h1 ↦ absurd (Or.inl rfl) h1,
        show G (embedFive hn x₅) = 2 / 3 from ite_eq_left_iff.mpr fun h1 ↦ absurd (Or.inr rfl) h1,
        sub_self, abs_zero, zero_div]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num : (0 : ℝ) < 6)
    exact not_le_of_gt hlt
      (hh.lipschitzSeminorm_le (hU_pair (by decide) (by decide) (by decide) (by decide)) hG_min
        fun _ hy ↦ ite_eq_right_iff.mpr fun h15 ↦ absurd h15 hy)
  · push Not at hne
    let G : NPointSpace n → ℝ :=
      fun y ↦ if y = embedFive hn x₁ then 1 / 2 else if y = embedFive hn x₃ then 1 / 3 else h y
    have hG_min := nExtension_isMinimalLipschitzExt hn hh.isMinimalLipschitzExt hh0
      (caseTwoCompetitor_isMinimalLipschitzExt hh0 hne) (G := G)
      (fun p ↦ by rcases eq_x₁_or_x₂_or_x₃_or_x₄_or_x₅ p with rfl | rfl | rfl | rfl | rfl <;>
        simp [G, caseTwoCompetitor, embedFive, x₁_def, x₂_def, x₃_def, x₄_def, x₅_def])
      (fun z hz ↦ by
        change (if z = embedFive hn x₁ then 1 / 2
          else if z = embedFive hn x₃ then 1 / 3 else h z) = h z
        split_ifs with h1 h3
        · rw [h1] at hz; exact absurd (by simp [embedFive, x₁_def]) hz
        · rw [h3] at hz; exact absurd (by simp [embedFive, x₃_def]) hz
        · rfl)
      ⟨by norm_num [caseTwoCompetitor], by norm_num [caseTwoCompetitor]⟩
      (by simp [caseTwoCompetitor, x₂_def, x₁_def, x₃_def])
      (by simpa [caseTwoCompetitor, x₃_def, x₁_def] using hh0.fivePoint_bounds.2.1.symm)
      (by simp [caseTwoCompetitor, x₄_def, x₁_def, x₃_def])
      (by simpa [caseTwoCompetitor, x₅_def, x₁_def, x₃_def] using hh0.fivePoint_bounds.2.2)
    have h13 : embedFive hn x₁ ≠ embedFive hn x₃ := fun h1 ↦ absurd (hι.injective h1) (by decide)
    have hlt : lipschitzSeminorm (({embedFive hn x₁, embedFive hn x₃} :
        Set (NPointSpace n)).domRestrict G) <
        lipschitzSeminorm (({embedFive hn x₁, embedFive hn x₃} :
          Set (NPointSpace n)).domRestrict h) := by
      rw [lipschitzSeminorm_pair_domRestrict h13, lipschitzSeminorm_pair_domRestrict h13,
        hι.dist_eq, fivePointSpace_dist_table.1.2.2.1]
      obtain ⟨hb1, hx₃, hb5⟩ := hh0.fivePoint_bounds
      dsimp only [Function.comp_apply] at hb1 hx₃ hb5 hne
      have hx₁ : h (embedFive hn x₁) = 2 / 3 := by linarith [hb1.2, hb5.1]
      rw [hx₁, hx₃,
        show G (embedFive hn x₁) = 1 / 2 from ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1,
        show G (embedFive hn x₃) = 1 / 3 by simp [G, embedFive, x₃_def, x₁_def]]; norm_num
    exact not_le_of_gt hlt
      (hh.lipschitzSeminorm_le (hU_pair (by decide) (by decide) (by decide) (by decide)) hG_min
        fun y hy ↦ by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
          simp [G, hy.1, hy.2])

/-- `fivePointBoundary` admits no AMLE on `FivePointSpace` relative to `Set.univ`. -/
theorem not_exists_isRelativeAMLE_univ_fivePoint :
    ¬ ∃ h : FivePointSpace → ℝ, IsRelativeAMLE Set.univ fivePointBoundary h :=
  fun ⟨h, hh⟩ ↦ not_exists_isRelativeAMLE_fivePoint ⟨h, hh.of_univ⟩

end Remarks

end Papers.arxiv_2601_09840
