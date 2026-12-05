module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. J. Font, S. Macario, M. Sanchis, "A
   general framework for level continuous fuzzy-valued functions", arXiv:2603.26854 (v1),
   https://arxiv.org/abs/2603.26854, DOI: https://doi.org/10.22111/ijfs.2026.52126.9197.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fuzzy Numbers and Goetschel–Voxman Parametric Characterization

This module formalizes the one-dimensional fuzzy number space $\mathbb{E}^1$, its $\lambda$-level
sets $[u]^\lambda = [u^-(\lambda), u^+(\lambda)]$, the crisp real embedding $r \mapsto \tilde{r}$,
the Goetschel–Voxman parametric characterization of fuzzy numbers, continuous fuzzy numbers
$\mathbb{E}^1_c$, and the interval cone operations of addition and scalar multiplication.

## Main declarations

- `Papers.arxiv_2603_26854.FuzzyNumber`: the space $\mathbb{E}^1$ of normal, fuzzy-convex,
  upper-semicontinuous, compactly supported membership functions `ℝ → unitInterval`.
- `Papers.arxiv_2603_26854.FuzzyNumber.levelSet`, `FuzzyNumber.lower`, `FuzzyNumber.upper`:
  the $\lambda$-level set $[u]^\lambda$ and its lower and upper endpoints $u^-(\lambda)$ and
  $u^+(\lambda)$, with `levelSet_eq_Icc : u.levelSet lam = Set.Icc (u.lower lam) (u.upper lam)`.
- `Papers.arxiv_2603_26854.FuzzyNumber.crisp`: the crisp fuzzy number $\tilde{r}$ associated to
  `r : ℝ`.
- `Papers.arxiv_2603_26854.IsGoetschelVoxmanPair`,
  `Papers.arxiv_2603_26854.FuzzyNumber.isGoetschelVoxmanPair_lower_upper`,
  `Papers.arxiv_2603_26854.existsUnique_of_isGoetschelVoxmanPair`,
  `Papers.arxiv_2603_26854.ofGoetschelVoxmanPair`: both directions of the Goetschel–Voxman
  characterization of $\mathbb{E}^1$.
- `Papers.arxiv_2603_26854.FuzzyNumber.IsContinuousFuzzyNumber`: the subset $\mathbb{E}^1_c$ of
  continuous fuzzy numbers.
- `Papers.arxiv_2603_26854.FuzzyNumber.instAdd`, `FuzzyNumber.instSMulReal`,
  `FuzzyNumber.exists_not_neg`: interval addition, scalar multiplication, and failure of additive
  inverses in $\mathbb{E}^1$.

## Source correspondence

All references are to `IJFS_postprint.tex` (`arXiv:2603.26854v1`):

- Section 2: `FuzzyNumber`, `FuzzyNumber.levelSet`, `FuzzyNumber.lower`,
  `FuzzyNumber.upper`, `FuzzyNumber.crisp`, `IsGoetschelVoxmanPair`,
  `FuzzyNumber.isGoetschelVoxmanPair_lower_upper`, `existsUnique_of_isGoetschelVoxmanPair`,
  `FuzzyNumber.IsContinuousFuzzyNumber`, `FuzzyNumber.instAdd`, `FuzzyNumber.instSMulReal`,
  `FuzzyNumber.exists_not_neg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_26854

open scoped unitInterval

/-- A one-dimensional fuzzy number `u ∈ 𝔼¹` is a membership function `ℝ → [0, 1]` that is normal,
fuzzy-convex, upper-semicontinuous, and has compact support `closure {x | 0 < u x}`. -/
@[ext]
structure FuzzyNumber where
  /-- Membership grade function `ℝ → [0, 1]`. -/
  membership : ℝ → I
  /-- Normality: the core `{x | u x = 1}` is nonempty. -/
  normal : ∃ x₀ : ℝ, membership x₀ = 1
  /-- Fuzzy convexity: `min (u x) (u y) ≤ u (λ x + (1 - λ) y)` for `x, y ∈ ℝ` and `λ ∈ [0, 1]`. -/
  fuzzyConvex : ∀ (x y : ℝ) (lam : I),
    min (membership x) (membership y) ≤ membership ((lam : ℝ) * x + (1 - (lam : ℝ)) * y)
  /-- Upper semicontinuity of the membership function. -/
  upperSemicontinuous : UpperSemicontinuous membership
  /-- Compactness of the support `closure {x | 0 < u x}`. -/
  compactSupport : IsCompact (closure {x : ℝ | (0 : I) < membership x})

namespace FuzzyNumber

/-- Coercion of a fuzzy number to its membership function `ℝ → [0, 1]`. -/
instance instCoeFun : CoeFun FuzzyNumber (fun _ ↦ ℝ → I) where
  coe := membership

/-- Evaluating `FuzzyNumber.mk` at `x` returns the underlying membership grade. -/
@[simp]
lemma mk_apply (m : ℝ → I) (h₁ h₂ h₃ h₄) (x : ℝ) :
    (FuzzyNumber.mk m h₁ h₂ h₃ h₄ : FuzzyNumber) x = m x := rfl

/-- The `λ`-level set `[u]^λ` of a fuzzy number `u` for `λ ∈ [0, 1]`, defined as `{x | λ ≤ u x}`
for `λ > 0` and as `closure {x | 0 < u x}` for `λ = 0`. -/
noncomputable def levelSet (u : FuzzyNumber) (lam : I) : Set ℝ :=
  if (0 : ℝ) < (lam : ℝ) then {x : ℝ | lam ≤ u x}
  else closure {x : ℝ | (0 : I) < u x}

/-- For `λ > 0`, `u.levelSet lam` is `{x | lam ≤ u x}`. -/
lemma levelSet_pos (u : FuzzyNumber) {lam : I} (h : (0 : ℝ) < (lam : ℝ)) :
    u.levelSet lam = {x : ℝ | lam ≤ u x} :=
  ite_eq_left h

/-- At `λ = 0`, `u.levelSet 0` is `closure {x | 0 < u x}`. -/
@[simp]
lemma levelSet_zero (u : FuzzyNumber) :
    u.levelSet 0 = closure {x : ℝ | (0 : I) < u x} :=
  ite_eq_right (lt_irrefl 0)

/-- The level sets of a fuzzy number are antitone in `λ ∈ [0, 1]`. -/
theorem levelSet_antitone (u : FuzzyNumber) : Antitone u.levelSet := by
  intro lam₁ lam₂ hle
  by_cases h₁ : (0 : ℝ) < (lam₁ : ℝ)
  · have h₂ : (0 : ℝ) < (lam₂ : ℝ) := lt_of_lt_of_le h₁ hle
    rw [u.levelSet_pos h₁, u.levelSet_pos h₂]
    exact fun x hx ↦ le_trans hle hx
  · have h₁0 : lam₁ = 0 := Subtype.ext (le_antisymm (not_lt.mp h₁) lam₁.2.1)
    subst h₁0
    rw [u.levelSet_zero]
    by_cases h₂ : (0 : ℝ) < (lam₂ : ℝ)
    · rw [u.levelSet_pos h₂]
      refine Set.Subset.trans (fun x (hx : lam₂ ≤ u x) ↦ ?_) subset_closure
      exact lt_of_lt_of_le h₂ hx
    · have h₂0 : lam₂ = 0 := Subtype.ext (le_antisymm (not_lt.mp h₂) lam₂.2.1)
      subst h₂0
      rw [u.levelSet_zero]

/-- Every level set `u.levelSet lam` is nonempty. -/
theorem nonempty_levelSet (u : FuzzyNumber) (lam : I) : (u.levelSet lam).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := u.normal
  refine ⟨x₀, u.levelSet_antitone (show lam ≤ 1 from unitInterval.le_one lam) ?_⟩
  rw [u.levelSet_pos zero_lt_one]
  exact hx₀.ge

/-- Every level set `u.levelSet lam` is compact in `ℝ`. -/
theorem isCompact_levelSet (u : FuzzyNumber) (lam : I) : IsCompact (u.levelSet lam) := by
  by_cases h : (0 : ℝ) < (lam : ℝ)
  · rw [u.levelSet_pos h]
    have hclosed : IsClosed {x : ℝ | lam ≤ u x} := by
      have hopen : IsOpen {x : ℝ | u x < lam} := u.upperSemicontinuous.isOpen_preimage lam
      have heq : {x : ℝ | lam ≤ u x} = {x : ℝ | u x < lam}ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      rw [heq]
      exact hopen.isClosed_compl
    refine u.compactSupport.of_isClosed_subset hclosed ?_
    have hsub : {x : ℝ | lam ≤ u x} ⊆ {x : ℝ | (0 : I) < u x} :=
      fun x (hx : lam ≤ u x) ↦ lt_of_lt_of_le h hx
    exact hsub.trans subset_closure
  · have h0 : lam = 0 := Subtype.ext (le_antisymm (not_lt.mp h) lam.2.1)
    subst h0
    rw [u.levelSet_zero]
    exact u.compactSupport

/-- Every level set `u.levelSet lam` is convex in `ℝ`. -/
theorem convex_levelSet (u : FuzzyNumber) (lam : I) : Convex ℝ (u.levelSet lam) := by
  have hpos_conv : ∀ c : I, Convex ℝ {x : ℝ | c ≤ u x} := by
    intro c x hx y hy a b ha hb hab
    have ha1 : a ≤ 1 := by linarith
    let t : I := ⟨a, ha, ha1⟩
    have hb_eq : b = 1 - (t : ℝ) := by simp [t]; linarith
    have hcv := u.fuzzyConvex x y t
    rw [hb_eq]
    exact le_trans (le_min hx hy) hcv
  by_cases h : (0 : ℝ) < (lam : ℝ)
  · rw [u.levelSet_pos h]
    exact hpos_conv lam
  · have h0 : lam = 0 := Subtype.ext (le_antisymm (not_lt.mp h) lam.2.1)
    subst h0
    rw [u.levelSet_zero]
    have hstrict : Convex ℝ {x : ℝ | (0 : I) < u x} := by
      intro x hx y hy a b ha hb hab
      let c : I := min (u x) (u y)
      have hc : (0 : I) < c := lt_min hx hy
      have hx' : c ≤ u x := min_le_left _ _
      have hy' : c ≤ u y := min_le_right _ _
      exact lt_of_lt_of_le hc (hpos_conv c hx' hy' ha hb hab)
    exact hstrict.closure

/-- The lower endpoint `u^-(λ) = inf [u]^λ` of the `λ`-level set of `u`. -/
noncomputable def lower (u : FuzzyNumber) (lam : I) : ℝ :=
  sInf (u.levelSet lam)

/-- The upper endpoint `u^+(λ) = sup [u]^λ` of the `λ`-level set of `u`. -/
noncomputable def upper (u : FuzzyNumber) (lam : I) : ℝ :=
  sSup (u.levelSet lam)

/-- Definitional unfolding of `FuzzyNumber.lower`. -/
lemma lower_def (u : FuzzyNumber) (lam : I) : u.lower lam = sInf (u.levelSet lam) := rfl

/-- Definitional unfolding of `FuzzyNumber.upper`. -/
lemma upper_def (u : FuzzyNumber) (lam : I) : u.upper lam = sSup (u.levelSet lam) := rfl

/-- Every level set `[u]^λ` equals the closed interval `[u^-(λ), u^+(λ)]`. -/
theorem levelSet_eq_Icc (u : FuzzyNumber) (lam : I) :
    u.levelSet lam = Set.Icc (u.lower lam) (u.upper lam) := by
  have hne := u.nonempty_levelSet lam
  have hcomp := u.isCompact_levelSet lam
  have hconv := u.convex_levelSet lam
  have hbddB : BddBelow (u.levelSet lam) := hcomp.bddBelow
  have hbddA : BddAbove (u.levelSet lam) := hcomp.bddAbove
  ext x
  refine ⟨fun hx ↦ ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hlo with rfl | hlo'
  · exact hcomp.isClosed.csInf_mem hne hbddB
  rcases eq_or_lt_of_le hhi with rfl | hhi'
  · exact hcomp.isClosed.csSup_mem hne hbddA
  obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt hne hlo'
  obtain ⟨z, hz, hzgt⟩ := exists_lt_of_lt_csSup hne hhi'
  have hyz : y ≤ z := le_of_lt (lt_trans hylt hzgt)
  have hmem_seg : x ∈ segment ℝ y z := by
    rw [segment_eq_Icc hyz]
    exact ⟨le_of_lt hylt, le_of_lt hzgt⟩
  exact hconv.segment_subset hy hz hmem_seg

/-- For every `λ ∈ [0, 1]`, `u^-(λ) ≤ u^+(λ)`. -/
theorem lower_le_upper (u : FuzzyNumber) (lam : I) : u.lower lam ≤ u.upper lam := by
  obtain ⟨x, hx⟩ := u.nonempty_levelSet lam
  rw [u.levelSet_eq_Icc lam] at hx
  exact le_trans hx.1 hx.2

/-- Membership characterization for `u.levelSet lam`. -/
@[simp, grind =]
lemma mem_levelSet_iff (u : FuzzyNumber) (lam : I) (x : ℝ) :
    x ∈ u.levelSet lam ↔ u.lower lam ≤ x ∧ x ≤ u.upper lam := by
  rw [u.levelSet_eq_Icc lam, Set.mem_Icc]

/-- The lower endpoint `u^- : [0, 1] → ℝ` is monotone nondecreasing. -/
theorem monotone_lower (u : FuzzyNumber) : Monotone u.lower := by
  intro lam₁ lam₂ hle
  have hsub := u.levelSet_antitone hle
  have hne := u.nonempty_levelSet lam₂
  have hbdd := (u.isCompact_levelSet lam₁).bddBelow
  exact csInf_le_csInf hbdd hne hsub

/-- The upper endpoint `u^+ : [0, 1] → ℝ` is antitone (monotone nonincreasing). -/
theorem antitone_upper (u : FuzzyNumber) : Antitone u.upper := by
  intro lam₁ lam₂ hle
  have hsub := u.levelSet_antitone hle
  have hne := u.nonempty_levelSet lam₂
  have hbdd := (u.isCompact_levelSet lam₁).bddAbove
  exact csSup_le_csSup hbdd hne hsub

/-- `u^-(λ)` lies in `[u^-(0), u^+(0)]` for all `λ ∈ [0, 1]`. -/
theorem lower_mem_Icc_zero (u : FuzzyNumber) (lam : I) :
    u.lower lam ∈ Set.Icc (u.lower 0) (u.upper 0) :=
  ⟨u.monotone_lower (unitInterval.nonneg lam),
   le_trans (u.lower_le_upper lam) (u.antitone_upper (unitInterval.nonneg lam))⟩

/-- `u^+(λ)` lies in `[u^-(0), u^+(0)]` for all `λ ∈ [0, 1]`. -/
theorem upper_mem_Icc_zero (u : FuzzyNumber) (lam : I) :
    u.upper lam ∈ Set.Icc (u.lower 0) (u.upper 0) :=
  ⟨le_trans (u.monotone_lower (unitInterval.nonneg lam)) (u.lower_le_upper lam),
   u.antitone_upper (unitInterval.nonneg lam)⟩

/-- `u^-` is left-continuous at every `lam₀ ∈ (0, 1]`. -/
theorem continuousWithinAt_lower_Iic (u : FuzzyNumber) {lam₀ : I} (hlam₀ : (0 : ℝ) < (lam₀ : ℝ)) :
    ContinuousWithinAt u.lower (Set.Iic lam₀) lam₀ := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hnotmem : u.lower lam₀ - ε / 2 ∉ u.levelSet lam₀ := by
    rw [u.mem_levelSet_iff]
    rintro ⟨hlo, _⟩
    linarith
  rw [u.levelSet_pos hlam₀] at hnotmem
  have hlt : u (u.lower lam₀ - ε / 2) < lam₀ := not_le.mp hnotmem
  let δ : ℝ := (lam₀ : ℝ) - (u (u.lower lam₀ - ε / 2) : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hlt
  refine ⟨δ, hδ, fun lam hlam hdist ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  have hle : (lam : ℝ) ≤ (lam₀ : ℝ) := hlam
  have hgt_u : (u (u.lower lam₀ - ε / 2) : ℝ) < (lam : ℝ) := by
    have := abs_sub_lt_iff.mp hdist
    linarith
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := lt_of_le_of_lt (u _).2.1 hgt_u
  have hnotmem' : u.lower lam₀ - ε / 2 ∉ u.levelSet lam := by
    rw [u.levelSet_pos hlam_pos]
    exact not_le.mpr hgt_u
  have hge_lo : u.lower lam₀ - ε / 2 ≤ u.lower lam := by
    by_contra hcontra
    push Not at hcontra
    have hlt_lo : u.lower lam ≤ u.lower lam₀ - ε / 2 := le_of_lt hcontra
    have hhi_lo : u.lower lam₀ - ε / 2 ≤ u.upper lam := by
      linarith [u.lower_le_upper lam₀, u.antitone_upper hle]
    exact hnotmem' ((u.mem_levelSet_iff lam _).mpr ⟨hlt_lo, hhi_lo⟩)
  have hle_lo : u.lower lam ≤ u.lower lam₀ := u.monotone_lower hle
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `u^+` is left-continuous at every `lam₀ ∈ (0, 1]`. -/
theorem continuousWithinAt_upper_Iic (u : FuzzyNumber) {lam₀ : I} (hlam₀ : (0 : ℝ) < (lam₀ : ℝ)) :
    ContinuousWithinAt u.upper (Set.Iic lam₀) lam₀ := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hnotmem : u.upper lam₀ + ε / 2 ∉ u.levelSet lam₀ := by
    rw [u.mem_levelSet_iff]
    rintro ⟨_, hhi⟩
    linarith
  rw [u.levelSet_pos hlam₀] at hnotmem
  have hlt : u (u.upper lam₀ + ε / 2) < lam₀ := not_le.mp hnotmem
  let δ : ℝ := (lam₀ : ℝ) - (u (u.upper lam₀ + ε / 2) : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hlt
  refine ⟨δ, hδ, fun lam hlam hdist ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  have hle : (lam : ℝ) ≤ (lam₀ : ℝ) := hlam
  have hgt_u : (u (u.upper lam₀ + ε / 2) : ℝ) < (lam : ℝ) := by
    have := abs_sub_lt_iff.mp hdist
    linarith
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := lt_of_le_of_lt (u _).2.1 hgt_u
  have hnotmem' : u.upper lam₀ + ε / 2 ∉ u.levelSet lam := by
    rw [u.levelSet_pos hlam_pos]
    exact not_le.mpr hgt_u
  have hle_hi : u.upper lam ≤ u.upper lam₀ + ε / 2 := by
    by_contra hcontra
    push Not at hcontra
    have hgt_hi : u.upper lam₀ + ε / 2 ≤ u.upper lam := le_of_lt hcontra
    have hlo_hi : u.lower lam ≤ u.upper lam₀ + ε / 2 := by
      linarith [u.lower_le_upper lam₀, u.monotone_lower hle]
    exact hnotmem' ((u.mem_levelSet_iff lam _).mpr ⟨hlo_hi, hgt_hi⟩)
  have hge_hi : u.upper lam₀ ≤ u.upper lam := u.antitone_upper hle
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `u^-` is right-continuous at `0`. -/
theorem continuousAt_lower_zero (u : FuzzyNumber) : ContinuousAt u.lower 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmem0 : u.lower 0 ∈ closure {x : ℝ | (0 : I) < u x} := by
    rw [← u.levelSet_zero, u.mem_levelSet_iff]
    exact ⟨le_rfl, u.lower_le_upper 0⟩
  rw [Metric.mem_closure_iff] at hmem0
  obtain ⟨x, hxpos, hxd⟩ := hmem0 (ε / 2) (half_pos hε)
  let δ : ℝ := (u x : ℝ)
  have hδ : 0 < δ := hxpos
  refine ⟨δ, hδ, fun lam hdist ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  have hlam_eq : ((0 : I) : ℝ) = 0 := rfl
  rw [hlam_eq, sub_zero, abs_of_nonneg lam.2.1] at hdist
  have hle_ux : lam ≤ u x := le_of_lt hdist
  have hx_mem : x ∈ u.levelSet lam := by
    by_cases hpos : (0 : ℝ) < (lam : ℝ)
    · rw [u.levelSet_pos hpos]; exact hle_ux
    · have h0 : lam = 0 := Subtype.ext (le_antisymm (not_lt.mp hpos) lam.2.1)
      subst h0
      rw [u.levelSet_zero]
      exact subset_closure hxpos
  have hlo_le : u.lower 0 ≤ u.lower lam := u.monotone_lower (unitInterval.nonneg lam)
  have hhi_le : u.lower lam ≤ x := ((u.mem_levelSet_iff lam x).mp hx_mem).1
  rw [Real.dist_eq] at hxd
  have hx_lt : x < u.lower 0 + ε / 2 := by linarith [(abs_sub_lt_iff.mp hxd).2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `u^+` is right-continuous at `0`. -/
theorem continuousAt_upper_zero (u : FuzzyNumber) : ContinuousAt u.upper 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmem0 : u.upper 0 ∈ closure {x : ℝ | (0 : I) < u x} := by
    rw [← u.levelSet_zero, u.mem_levelSet_iff]
    exact ⟨u.lower_le_upper 0, le_rfl⟩
  rw [Metric.mem_closure_iff] at hmem0
  obtain ⟨x, hxpos, hxd⟩ := hmem0 (ε / 2) (half_pos hε)
  let δ : ℝ := (u x : ℝ)
  have hδ : 0 < δ := hxpos
  refine ⟨δ, hδ, fun lam hdist ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  have hlam_eq : ((0 : I) : ℝ) = 0 := rfl
  rw [hlam_eq, sub_zero, abs_of_nonneg lam.2.1] at hdist
  have hle_ux : lam ≤ u x := le_of_lt hdist
  have hx_mem : x ∈ u.levelSet lam := by
    by_cases hpos : (0 : ℝ) < (lam : ℝ)
    · rw [u.levelSet_pos hpos]; exact hle_ux
    · have h0 : lam = 0 := Subtype.ext (le_antisymm (not_lt.mp hpos) lam.2.1)
      subst h0
      rw [u.levelSet_zero]
      exact subset_closure hxpos
  have hhi_le : u.upper lam ≤ u.upper 0 := u.antitone_upper (unitInterval.nonneg lam)
  have hlo_le : x ≤ u.upper lam := ((u.mem_levelSet_iff lam x).mp hx_mem).2
  rw [Real.dist_eq] at hxd
  have hx_gt : u.upper 0 - ε / 2 < x := by linarith [(abs_sub_lt_iff.mp hxd).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Two fuzzy numbers with the same `lower` and `upper` endpoint functions are equal. -/
theorem ext_lower_upper {u v : FuzzyNumber} (hlo : u.lower = v.lower) (hhi : u.upper = v.upper) :
    u = v := by
  ext x
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hpos : (0 : ℝ) < (u x : ℝ) := lt_of_le_of_lt (v x).2.1 hlt
    have hself : u x ≤ u x := le_rfl
    have hx_mem : x ∈ u.levelSet (u x) := by
      rw [u.levelSet_pos hpos]; exact hself
    rw [u.levelSet_eq_Icc, hlo, hhi, ← v.levelSet_eq_Icc, v.levelSet_pos hpos] at hx_mem
    exact not_le.mpr hlt hx_mem
  · by_contra hlt
    push Not at hlt
    have hpos : (0 : ℝ) < (v x : ℝ) := lt_of_le_of_lt (u x).2.1 hlt
    have hself : v x ≤ v x := le_rfl
    have hx_mem : x ∈ v.levelSet (v x) := by
      rw [v.levelSet_pos hpos]; exact hself
    rw [v.levelSet_eq_Icc, ← hlo, ← hhi, ← u.levelSet_eq_Icc, u.levelSet_pos hpos] at hx_mem
    exact not_le.mpr hlt hx_mem

/-- The crisp fuzzy number `r̃` associated to a real number `r : ℝ`, taking value `1` at `r` and
`0` elsewhere. -/
noncomputable def crisp (r : ℝ) : FuzzyNumber where
  membership t := by
    classical
    exact if t = r then 1 else 0
  normal := by
    classical
    exact ⟨r, ite_eq_left rfl⟩
  fuzzyConvex x y lam := by
    classical
    by_cases hx : x = r
    · by_cases hy : y = r
      · subst hx hy
        have hcomb : (lam : ℝ) * y + (1 - (lam : ℝ)) * y = y := by ring
        simp [hcomb]
      · simp [hy]
    · simp [hx]
  upperSemicontinuous := by
    classical
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc0 : c = 0
    · subst hc0
      have heq : (fun t : ℝ ↦ if t = r then (1 : I) else 0) ⁻¹' Set.Ici 0 = Set.univ := by
        ext x; simp
      rw [heq]
      exact isClosed_univ
    · have hcpos : (0 : I) < c := lt_of_le_of_ne c.2.1 (Ne.symm hc0)
      have heq : (fun t : ℝ ↦ if t = r then (1 : I) else 0) ⁻¹' Set.Ici c = {r} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_singleton_iff]
        split_ifs with hxr
        · exact ⟨fun _ ↦ hxr, fun _ ↦ Subtype.coe_le_coe.mp (unitInterval.le_one c)⟩
        · exact ⟨fun h ↦ absurd (lt_of_lt_of_le hcpos h) (lt_irrefl 0), fun h ↦ absurd h hxr⟩
      rw [heq]
      exact isClosed_singleton
  compactSupport := by
    classical
    have heq : {x : ℝ | (0 : I) < if x = r then (1 : I) else 0} = {r} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      split_ifs with hxr
      · simp [hxr]
      · simp [hxr]
    rw [heq, isClosed_singleton.closure_eq]
    exact isCompact_singleton

/-- Every level set of the crisp fuzzy number `crisp r` is `{r}`. -/
@[simp]
lemma levelSet_crisp (r : ℝ) (lam : I) : (crisp r).levelSet lam = {r} := by
  classical
  by_cases hpos : (0 : ℝ) < (lam : ℝ)
  · rw [(crisp r).levelSet_pos hpos]
    ext x
    simp only [crisp, mk_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    split_ifs with hxr
    · exact ⟨fun _ ↦ hxr, fun _ ↦ Subtype.coe_le_coe.mp (unitInterval.le_one lam)⟩
    · exact ⟨fun h ↦ absurd (lt_of_lt_of_le hpos h) (lt_irrefl 0), fun h ↦ absurd h hxr⟩
  · have h0 : lam = 0 := Subtype.ext (le_antisymm (not_lt.mp hpos) lam.2.1)
    subst h0
    rw [(crisp r).levelSet_zero]
    have heq : {x : ℝ | (0 : I) < crisp r x} = {r} := by
      ext x
      simp only [crisp, mk_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      split_ifs with hxr
      · simp [hxr]
      · simp [hxr]
    rw [heq, isClosed_singleton.closure_eq]

/-- The lower endpoint of `crisp r` is constantly `r`. -/
@[simp]
lemma crisp_lower (r : ℝ) (lam : I) : (crisp r).lower lam = r := by
  rw [lower_def, levelSet_crisp, csInf_singleton]

/-- The upper endpoint of `crisp r` is constantly `r`. -/
@[simp]
lemma crisp_upper (r : ℝ) (lam : I) : (crisp r).upper lam = r := by
  rw [upper_def, levelSet_crisp, csSup_singleton]

end FuzzyNumber

/-- Goetschel–Voxman parametric conditions on a pair of endpoint functions `α, β : [0, 1] → ℝ`:
(i) `α` is bounded, nondecreasing, and left-continuous on `(0, 1]`;
(ii) `β` is bounded, nonincreasing, and left-continuous on `(0, 1]`;
(iii) both `α` and `β` are right-continuous at `0`;
(iv) `α(1) ≤ β(1)`. -/
structure IsGoetschelVoxmanPair (α β : I → ℝ) : Prop where
  /-- `α` is nondecreasing on `[0, 1]`. -/
  monotone_lower : Monotone α
  /-- `β` is nonincreasing on `[0, 1]`. -/
  antitone_upper : Antitone β
  /-- `α` is left-continuous at every `lam ∈ (0, 1]`. -/
  leftCont_lower : ∀ {lam : I}, (0 : ℝ) < (lam : ℝ) → ContinuousWithinAt α (Set.Iic lam) lam
  /-- `β` is left-continuous at every `lam ∈ (0, 1]`. -/
  leftCont_upper : ∀ {lam : I}, (0 : ℝ) < (lam : ℝ) → ContinuousWithinAt β (Set.Iic lam) lam
  /-- `α` is right-continuous at `0`. -/
  rightCont_lower_zero : ContinuousAt α 0
  /-- `β` is right-continuous at `0`. -/
  rightCont_upper_zero : ContinuousAt β 0
  /-- Ordering at `λ = 1`: `α(1) ≤ β(1)`. -/
  lower_one_le_upper_one : α 1 ≤ β 1

namespace FuzzyNumber

/-- Forward direction of the Goetschel–Voxman theorem (Theorem 2.1): for every `u ∈ 𝔼¹`, the
pair `(u^-, u^+)` satisfies `IsGoetschelVoxmanPair`. -/
theorem isGoetschelVoxmanPair_lower_upper (u : FuzzyNumber) :
    IsGoetschelVoxmanPair u.lower u.upper where
  monotone_lower := u.monotone_lower
  antitone_upper := u.antitone_upper
  leftCont_lower := u.continuousWithinAt_lower_Iic
  leftCont_upper := u.continuousWithinAt_upper_Iic
  rightCont_lower_zero := u.continuousAt_lower_zero
  rightCont_upper_zero := u.continuousAt_upper_zero
  lower_one_le_upper_one := u.lower_le_upper 1

end FuzzyNumber

section GoetschelVoxmanConverse

/-- Auxiliary supremum defining the membership value at `x : ℝ` induced by a Goetschel–Voxman
endpoint pair `(α, β)`. -/
noncomputable def gvMembershipVal (α β : I → ℝ) (x : ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ lam : I, (lam : ℝ) = r ∧ α lam ≤ x ∧ x ≤ β lam})

private lemma gvSet_bddAbove (α β : I → ℝ) (x : ℝ) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ lam : I, (lam : ℝ) = r ∧ α lam ≤ x ∧ x ≤ β lam}) := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨lam, rfl, _, _⟩)
  · exact zero_le_one
  · exact lam.2.2

lemma gvMembershipVal_nonneg (α β : I → ℝ) (x : ℝ) : 0 ≤ gvMembershipVal α β x :=
  le_csSup (gvSet_bddAbove α β x) (Set.mem_insert 0 _)

lemma gvMembershipVal_le_one (α β : I → ℝ) (x : ℝ) : gvMembershipVal α β x ≤ 1 := by
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro r (rfl | ⟨lam, rfl, _, _⟩)
  · exact zero_le_one
  · exact lam.2.2

private lemma le_gvMembershipVal_iff {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) {lam : I}
    (hlam : (0 : ℝ) < (lam : ℝ)) (x : ℝ) :
    (lam : ℝ) ≤ gvMembershipVal α β x ↔ α lam ≤ x ∧ x ≤ β lam := by
  refine ⟨fun hle ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · constructor
    · by_contra hnot
      push Not at hnot
      let ε : ℝ := (α lam - x) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hnot)
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (h.leftCont_lower hlam) ε hε
      let r : ℝ := max ((lam : ℝ) / 2) ((lam : ℝ) - δ / 2)
      have hr_lt : r < (lam : ℝ) := max_lt (half_lt_self hlam) (by linarith)
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hlam) (le_max_left _ _)
      obtain ⟨s, hs_mem, hrs⟩ := exists_lt_of_lt_csSup ⟨0, Set.mem_insert 0 _⟩
        (lt_of_lt_of_le hr_lt hle)
      rcases hs_mem with rfl | ⟨mu, rfl, hmu_lo, _⟩
      · exact absurd hr_pos (not_lt.mpr hrs.le)
      have hmu_le_lam : mu ≤ lam := by
        by_contra hgt
        push Not at hgt
        exact not_lt.mpr (le_trans (h.monotone_lower (le_of_lt hgt)) hmu_lo) hnot
      have hdist : dist mu lam < δ := by
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hmu_le_lam))]
        have : (lam : ℝ) - δ / 2 ≤ (mu : ℝ) := le_trans (le_max_right _ _) hrs.le
        linarith
      have hα_dist := hcont hmu_le_lam hdist
      rw [Real.dist_eq, abs_lt] at hα_dist
      dsimp only [ε] at hα_dist
      linarith [hα_dist.1, hα_dist.2]
    · by_contra hnot
      push Not at hnot
      let ε : ℝ := (x - β lam) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hnot)
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (h.leftCont_upper hlam) ε hε
      let r : ℝ := max ((lam : ℝ) / 2) ((lam : ℝ) - δ / 2)
      have hr_lt : r < (lam : ℝ) := max_lt (half_lt_self hlam) (by linarith)
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hlam) (le_max_left _ _)
      obtain ⟨s, hs_mem, hrs⟩ := exists_lt_of_lt_csSup ⟨0, Set.mem_insert 0 _⟩
        (lt_of_lt_of_le hr_lt hle)
      rcases hs_mem with rfl | ⟨mu, rfl, _, hmu_hi⟩
      · exact absurd hr_pos (not_lt.mpr hrs.le)
      have hmu_le_lam : mu ≤ lam := by
        by_contra hgt
        push Not at hgt
        exact not_lt.mpr (le_trans hmu_hi (h.antitone_upper (le_of_lt hgt))) hnot
      have hdist : dist mu lam < δ := by
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hmu_le_lam))]
        have : (lam : ℝ) - δ / 2 ≤ (mu : ℝ) := le_trans (le_max_right _ _) hrs.le
        linarith
      have hβ_dist := hcont hmu_le_lam hdist
      rw [Real.dist_eq, abs_lt] at hβ_dist
      dsimp only [ε] at hβ_dist
      linarith [hβ_dist.1, hβ_dist.2]
  · exact le_csSup (gvSet_bddAbove α β x) (Set.mem_insert_of_mem _ ⟨lam, rfl, hlo, hhi⟩)

private lemma pos_gvMembershipVal_iff {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) (x : ℝ) :
    0 < gvMembershipVal α β x ↔ ∃ lam : I, (0 : ℝ) < (lam : ℝ) ∧ α lam ≤ x ∧ x ≤ β lam := by
  refine ⟨fun hpos ↦ ?_, fun ⟨lam, hlam, hlo, hhi⟩ ↦ ?_⟩
  · obtain ⟨r, hr_mem, hr_pos⟩ := exists_lt_of_lt_csSup ⟨0, Set.mem_insert 0 _⟩ hpos
    rcases hr_mem with rfl | ⟨lam, rfl, hlo, hhi⟩
    · exact absurd hr_pos (lt_irrefl 0)
    · exact ⟨lam, hr_pos, hlo, hhi⟩
  · exact lt_of_lt_of_le hlam ((le_gvMembershipVal_iff h hlam x).mpr ⟨hlo, hhi⟩)

private lemma closure_pos_gvMembershipVal_eq {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) :
    closure {x : ℝ | 0 < gvMembershipVal α β x} = Set.Icc (α 0) (β 0) := by
  have hsub : {x : ℝ | 0 < gvMembershipVal α β x} ⊆ Set.Icc (α 0) (β 0) := by
    intro x hx
    obtain ⟨lam, _, hlo, hhi⟩ := (pos_gvMembershipVal_iff h x).mp hx
    exact ⟨le_trans (h.monotone_lower (unitInterval.nonneg lam)) hlo,
      le_trans hhi (h.antitone_upper (unitInterval.nonneg lam))⟩
  refine Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr hsub) ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousAt_iff.mp h.rightCont_lower_zero (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousAt_iff.mp h.rightCont_upper_zero (ε / 2) (half_pos hε)
  let t : ℝ := min (1 / 2) (min (δ₁ / 2) (δ₂ / 2))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let lam : I := ⟨t, le_of_lt ht_pos, ht_le1⟩
  have hzero_eq : ((0 : I) : ℝ) = 0 := rfl
  have hd₁ : dist lam 0 < δ₁ := by
    rw [Subtype.dist_eq, Real.dist_eq, hzero_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₁)
  have hd₂ : dist lam 0 < δ₂ := by
    rw [Subtype.dist_eq, Real.dist_eq, hzero_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hδ₂)
  have hα_close : α lam < α 0 + ε / 2 := by
    have := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hc₁ hd₁)
    linarith
  have hβ_close : β 0 - ε / 2 < β lam := by
    have := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hc₂ hd₂)
    linarith
  have hα_le_β : α lam ≤ β lam :=
    le_trans (h.monotone_lower (Subtype.coe_le_coe.mp (unitInterval.le_one lam)))
      (le_trans h.lower_one_le_upper_one
        (h.antitone_upper (Subtype.coe_le_coe.mp (unitInterval.le_one lam))))
  let y : ℝ := max (α lam) (min x (β lam))
  have hy_mem : y ∈ Set.Icc (α lam) (β lam) :=
    ⟨le_max_left _ _, max_le hα_le_β (min_le_right _ _)⟩
  have hy_pos : 0 < gvMembershipVal α β y :=
    (pos_gvMembershipVal_iff h y).mpr ⟨lam, ht_pos, hy_mem.1, hy_mem.2⟩
  refine ⟨y, hy_pos, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hy_lo_bound : x - ε / 2 < y := by
    by_cases hxb : x ≤ β lam
    · have : min x (β lam) = x := min_eq_left hxb
      have : x ≤ y := by simp only [y, this]; exact le_max_right _ _
      linarith
    · push Not at hxb
      have : min x (β lam) = β lam := min_eq_right (le_of_lt hxb)
      have hby : β lam ≤ y := by simp only [y, this]; exact le_max_right _ _
      linarith [hx.2]
  have hy_hi_bound : y < x + ε / 2 := by
    refine max_lt ?_ ?_
    · linarith [hx.1]
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  constructor <;> linarith

/-- Construct a `FuzzyNumber` from a Goetschel–Voxman endpoint pair `(α, β)`. -/
noncomputable def ofGoetschelVoxmanPair {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) :
    FuzzyNumber where
  membership x :=
    ⟨gvMembershipVal α β x, gvMembershipVal_nonneg α β x, gvMembershipVal_le_one α β x⟩
  normal := by
    refine ⟨α 1, Subtype.ext (le_antisymm (gvMembershipVal_le_one α β (α 1)) ?_)⟩
    exact (le_gvMembershipVal_iff h zero_lt_one (α 1)).mpr ⟨le_rfl, h.lower_one_le_upper_one⟩
  fuzzyConvex x y lam := by
    change min (gvMembershipVal α β x) (gvMembershipVal α β y) ≤
      gvMembershipVal α β ((lam : ℝ) * x + (1 - (lam : ℝ)) * y)
    by_cases hm : min (gvMembershipVal α β x) (gvMembershipVal α β y) = 0
    · rw [hm]; exact gvMembershipVal_nonneg α β _
    · have hm_pos : 0 < min (gvMembershipVal α β x) (gvMembershipVal α β y) :=
        lt_of_le_of_ne (le_min (gvMembershipVal_nonneg α β x) (gvMembershipVal_nonneg α β y))
          (Ne.symm hm)
      let c : I := ⟨min (gvMembershipVal α β x) (gvMembershipVal α β y), le_of_lt hm_pos,
        le_trans (min_le_left _ _) (gvMembershipVal_le_one α β x)⟩
      have hc_val : (c : ℝ) = min (gvMembershipVal α β x) (gvMembershipVal α β y) := rfl
      have hx_c := (le_gvMembershipVal_iff h hm_pos x).mp (hc_val ▸ min_le_left _ _)
      have hy_c := (le_gvMembershipVal_iff h hm_pos y).mp (hc_val ▸ min_le_right _ _)
      have hconv_c : Convex ℝ (Set.Icc (α c) (β c)) := convex_Icc (α c) (β c)
      have hz_c := hconv_c hx_c hy_c lam.2.1 (sub_nonneg.mpr lam.2.2) (by ring)
      exact (le_gvMembershipVal_iff h hm_pos _).mpr hz_c
  upperSemicontinuous := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc : (0 : ℝ) < (c : ℝ)
    · have heq : (fun x : ℝ ↦ (⟨gvMembershipVal α β x,
          gvMembershipVal_nonneg α β x, gvMembershipVal_le_one α β x⟩ : I)) ⁻¹' Set.Ici c =
          Set.Icc (α c) (β c) := by
        ext x
        exact le_gvMembershipVal_iff h hc x
      rw [heq]
      exact isClosed_Icc
    · have hc0 : c = 0 := Subtype.ext (le_antisymm (not_lt.mp hc) c.2.1)
      subst hc0
      have heq : (fun x : ℝ ↦ (⟨gvMembershipVal α β x,
          gvMembershipVal_nonneg α β x, gvMembershipVal_le_one α β x⟩ : I)) ⁻¹' Set.Ici 0 =
          Set.univ := by
        ext x; exact iff_of_true (gvMembershipVal_nonneg α β x) trivial
      rw [heq]
      exact isClosed_univ
  compactSupport := by
    have heq : {x : ℝ | (0 : I) < ⟨gvMembershipVal α β x,
        gvMembershipVal_nonneg α β x, gvMembershipVal_le_one α β x⟩} =
        {x : ℝ | 0 < gvMembershipVal α β x} := rfl
    rw [heq, closure_pos_gvMembershipVal_eq h]
    exact isCompact_Icc

/-- Every `λ`-level set of `ofGoetschelVoxmanPair h` equals `Set.Icc (α lam) (β lam)`. -/
theorem levelSet_ofGoetschelVoxmanPair {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) (lam : I) :
    (ofGoetschelVoxmanPair h).levelSet lam = Set.Icc (α lam) (β lam) := by
  by_cases hpos : (0 : ℝ) < (lam : ℝ)
  · rw [(ofGoetschelVoxmanPair h).levelSet_pos hpos]
    ext x
    exact le_gvMembershipVal_iff h hpos x
  · have h0 : lam = 0 := Subtype.ext (le_antisymm (not_lt.mp hpos) lam.2.1)
    subst h0
    rw [(ofGoetschelVoxmanPair h).levelSet_zero]
    exact closure_pos_gvMembershipVal_eq h

/-- The lower endpoint of `ofGoetschelVoxmanPair h` equals `α`. -/
@[simp]
theorem ofGoetschelVoxmanPair_lower {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) :
    (ofGoetschelVoxmanPair h).lower = α := by
  ext lam
  have hle : α lam ≤ β lam :=
    le_trans (h.monotone_lower (Subtype.coe_le_coe.mp (unitInterval.le_one lam)))
      (le_trans h.lower_one_le_upper_one
        (h.antitone_upper (Subtype.coe_le_coe.mp (unitInterval.le_one lam))))
  rw [FuzzyNumber.lower_def, levelSet_ofGoetschelVoxmanPair h, csInf_Icc hle]

/-- The upper endpoint of `ofGoetschelVoxmanPair h` equals `β`. -/
@[simp]
theorem ofGoetschelVoxmanPair_upper {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) :
    (ofGoetschelVoxmanPair h).upper = β := by
  ext lam
  have hle : α lam ≤ β lam :=
    le_trans (h.monotone_lower (Subtype.coe_le_coe.mp (unitInterval.le_one lam)))
      (le_trans h.lower_one_le_upper_one
        (h.antitone_upper (Subtype.coe_le_coe.mp (unitInterval.le_one lam))))
  rw [FuzzyNumber.upper_def, levelSet_ofGoetschelVoxmanPair h, csSup_Icc hle]

/-- Converse of the Goetschel–Voxman characterization (Theorem 2.1): for any pair `(α, β)`
satisfying `IsGoetschelVoxmanPair α β`, there exists a unique fuzzy number `u ∈ 𝔼¹` with
`[u]^λ = [α(λ), β(λ)]` for all `λ ∈ [0, 1]`. -/
theorem existsUnique_of_isGoetschelVoxmanPair {α β : I → ℝ} (h : IsGoetschelVoxmanPair α β) :
    ∃! u : FuzzyNumber, ∀ lam : I, u.levelSet lam = Set.Icc (α lam) (β lam) := by
  refine ⟨ofGoetschelVoxmanPair h, levelSet_ofGoetschelVoxmanPair h, fun v hv ↦ ?_⟩
  apply FuzzyNumber.ext_lower_upper
  · ext lam
    have hle : α lam ≤ β lam :=
      le_trans (h.monotone_lower (Subtype.coe_le_coe.mp (unitInterval.le_one lam)))
        (le_trans h.lower_one_le_upper_one
          (h.antitone_upper (Subtype.coe_le_coe.mp (unitInterval.le_one lam))))
    rw [FuzzyNumber.lower_def, hv lam, csInf_Icc hle, ofGoetschelVoxmanPair_lower]
  · ext lam
    have hle : α lam ≤ β lam :=
      le_trans (h.monotone_lower (Subtype.coe_le_coe.mp (unitInterval.le_one lam)))
        (le_trans h.lower_one_le_upper_one
          (h.antitone_upper (Subtype.coe_le_coe.mp (unitInterval.le_one lam))))
    rw [FuzzyNumber.upper_def, hv lam, csSup_Icc hle, ofGoetschelVoxmanPair_upper]

end GoetschelVoxmanConverse

namespace FuzzyNumber

/-- A fuzzy number `u ∈ 𝔼¹` is continuous (`u ∈ 𝔼¹_c`) if both endpoint functions `u^-` and `u^+`
are continuous on `[0, 1]`. -/
def IsContinuousFuzzyNumber (u : FuzzyNumber) : Prop :=
  Continuous u.lower ∧ Continuous u.upper

/-- Definitional unfolding of `IsContinuousFuzzyNumber`. -/
@[simp, grind =]
lemma isContinuousFuzzyNumber_iff (u : FuzzyNumber) :
    u.IsContinuousFuzzyNumber ↔ Continuous u.lower ∧ Continuous u.upper := Iff.rfl

/-- Every crisp fuzzy number `crisp r` is continuous. -/
theorem isContinuousFuzzyNumber_crisp (r : ℝ) : (crisp r).IsContinuousFuzzyNumber := by
  refine ⟨?_, ?_⟩
  · have : (crisp r).lower = fun _ ↦ r := funext (crisp_lower r)
    rw [this]; exact continuous_const
  · have : (crisp r).upper = fun _ ↦ r := funext (crisp_upper r)
    rw [this]; exact continuous_const

/-- Witness that pointwise addition of endpoint functions preserves Goetschel–Voxman conditions. -/
lemma isGoetschelVoxmanPair_add (u v : FuzzyNumber) :
    IsGoetschelVoxmanPair (fun lam ↦ u.lower lam + v.lower lam)
      (fun lam ↦ u.upper lam + v.upper lam) where
  monotone_lower := u.monotone_lower.add v.monotone_lower
  antitone_upper := u.antitone_upper.add v.antitone_upper
  leftCont_lower hlam :=
    (u.continuousWithinAt_lower_Iic hlam).add (v.continuousWithinAt_lower_Iic hlam)
  leftCont_upper hlam :=
    (u.continuousWithinAt_upper_Iic hlam).add (v.continuousWithinAt_upper_Iic hlam)
  rightCont_lower_zero := u.continuousAt_lower_zero.add v.continuousAt_lower_zero
  rightCont_upper_zero := u.continuousAt_upper_zero.add v.continuousAt_upper_zero
  lower_one_le_upper_one := add_le_add (u.lower_le_upper 1) (v.lower_le_upper 1)

/-- Interval addition `u + v` on `𝔼¹`, characterized by `[u + v]^λ = [u^-(λ) + v^-(λ),
u^+(λ) + v^+(λ)]`. -/
noncomputable instance instAdd : Add FuzzyNumber where
  add u v := ofGoetschelVoxmanPair (isGoetschelVoxmanPair_add u v)

/-- The zero fuzzy number `0̃ = crisp 0`. -/
noncomputable instance instZero : Zero FuzzyNumber where
  zero := crisp 0

@[simp]
lemma add_lower (u v : FuzzyNumber) (lam : I) : (u + v).lower lam = u.lower lam + v.lower lam :=
  congr_fun (ofGoetschelVoxmanPair_lower (isGoetschelVoxmanPair_add u v)) lam

@[simp]
lemma add_upper (u v : FuzzyNumber) (lam : I) : (u + v).upper lam = u.upper lam + v.upper lam :=
  congr_fun (ofGoetschelVoxmanPair_upper (isGoetschelVoxmanPair_add u v)) lam

@[simp]
lemma zero_lower (lam : I) : (0 : FuzzyNumber).lower lam = 0 := crisp_lower 0 lam

@[simp]
lemma zero_upper (lam : I) : (0 : FuzzyNumber).upper lam = 0 := crisp_upper 0 lam

/-- `𝔼¹` forms a commutative additive monoid under interval addition. -/
noncomputable instance instAddCommMonoid : AddCommMonoid FuzzyNumber where
  add_assoc u v w := by
    apply ext_lower_upper <;> ext lam <;> simp [add_assoc]
  zero_add u := by
    apply ext_lower_upper <;> ext lam <;> simp
  add_zero u := by
    apply ext_lower_upper <;> ext lam <;> simp
  add_comm u v := by
    apply ext_lower_upper <;> ext lam <;> simp [add_comm]
  nsmul := nsmulRec

/-- Witness that interval scalar multiplication preserves Goetschel–Voxman conditions. -/
lemma isGoetschelVoxmanPair_smul (k : ℝ) (u : FuzzyNumber) :
    IsGoetschelVoxmanPair
      (fun lam ↦ if 0 ≤ k then k * u.lower lam else k * u.upper lam)
      (fun lam ↦ if 0 ≤ k then k * u.upper lam else k * u.lower lam) := by
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    exact
      { monotone_lower := fun a b hab ↦ mul_le_mul_of_nonneg_left (u.monotone_lower hab) hk
        antitone_upper := fun a b hab ↦ mul_le_mul_of_nonneg_left (u.antitone_upper hab) hk
        leftCont_lower := fun hlam ↦
          continuousWithinAt_const.mul (u.continuousWithinAt_lower_Iic hlam)
        leftCont_upper := fun hlam ↦
          continuousWithinAt_const.mul (u.continuousWithinAt_upper_Iic hlam)
        rightCont_lower_zero := continuousAt_const.mul u.continuousAt_lower_zero
        rightCont_upper_zero := continuousAt_const.mul u.continuousAt_upper_zero
        lower_one_le_upper_one := mul_le_mul_of_nonneg_left (u.lower_le_upper 1) hk }
  · simp only [hk, ↓reduceIte]
    have hneg : k ≤ 0 := le_of_not_ge hk
    exact
      { monotone_lower := fun a b hab ↦ mul_le_mul_of_nonpos_left (u.antitone_upper hab) hneg
        antitone_upper := fun a b hab ↦ mul_le_mul_of_nonpos_left (u.monotone_lower hab) hneg
        leftCont_lower := fun hlam ↦
          continuousWithinAt_const.mul (u.continuousWithinAt_upper_Iic hlam)
        leftCont_upper := fun hlam ↦
          continuousWithinAt_const.mul (u.continuousWithinAt_lower_Iic hlam)
        rightCont_lower_zero := continuousAt_const.mul u.continuousAt_upper_zero
        rightCont_upper_zero := continuousAt_const.mul u.continuousAt_lower_zero
        lower_one_le_upper_one := mul_le_mul_of_nonpos_left (u.lower_le_upper 1) hneg }

/-- Interval scalar multiplication `k • u` for `k : ℝ` and `u ∈ 𝔼¹`. -/
noncomputable instance instSMulReal : SMul ℝ FuzzyNumber where
  smul k u := ofGoetschelVoxmanPair (isGoetschelVoxmanPair_smul k u)

/-- For `0 ≤ k`, `(k • u)^-(λ) = k * u^-(λ)`. -/
@[simp]
lemma smul_lower_of_nonneg {k : ℝ} (hk : 0 ≤ k) (u : FuzzyNumber) (lam : I) :
    (k • u).lower lam = k * u.lower lam := by
  have h := congr_fun (ofGoetschelVoxmanPair_lower (isGoetschelVoxmanPair_smul k u)) lam
  exact h.trans (ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot)

/-- For `0 ≤ k`, `(k • u)^+(λ) = k * u^+(λ)`. -/
@[simp]
lemma smul_upper_of_nonneg {k : ℝ} (hk : 0 ≤ k) (u : FuzzyNumber) (lam : I) :
    (k • u).upper lam = k * u.upper lam := by
  have h := congr_fun (ofGoetschelVoxmanPair_upper (isGoetschelVoxmanPair_smul k u)) lam
  exact h.trans (ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot)

/-- For `k ≤ 0`, `(k • u)^-(λ) = k * u^+(λ)`. -/
lemma smul_lower_of_nonpos {k : ℝ} (hk : k ≤ 0) (u : FuzzyNumber) (lam : I) :
    (k • u).lower lam = k * u.upper lam := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · have h := congr_fun (ofGoetschelVoxmanPair_lower (isGoetschelVoxmanPair_smul k u)) lam
    exact h.trans (ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt))

/-- For `k ≤ 0`, `(k • u)^+(λ) = k * u^-(λ)`. -/
lemma smul_upper_of_nonpos {k : ℝ} (hk : k ≤ 0) (u : FuzzyNumber) (lam : I) :
    (k • u).upper lam = k * u.lower lam := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · have h := congr_fun (ofGoetschelVoxmanPair_upper (isGoetschelVoxmanPair_smul k u)) lam
    exact h.trans (ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt))

/-- Nonnegative scalar multiplication distributes over fuzzy addition. -/
theorem smul_add_of_nonneg {k : ℝ} (hk : 0 ≤ k) (u v : FuzzyNumber) :
    k • (u + v) = k • u + k • v := by
  apply ext_lower_upper <;> ext lam <;> simp [hk, mul_add]

/-- Nonnegative scalars distribute over fuzzy numbers. -/
theorem add_smul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : FuzzyNumber) :
    (a + b) • u = a • u + b • u := by
  apply ext_lower_upper <;> ext lam <;> simp [ha, hb, add_nonneg ha hb, add_mul]

/-- `(𝔼¹, +, •)` is not a vector space: any fuzzy number `u` with `u^-(0) < u^+(0)` has no
additive inverse `v` with `u + v = 0`. -/
theorem exists_not_neg : ∃ u : FuzzyNumber, ∀ v : FuzzyNumber, u + v ≠ 0 := by
  have hp : IsGoetschelVoxmanPair (fun _ : I ↦ (0 : ℝ)) (fun _ : I ↦ (1 : ℝ)) :=
    { monotone_lower := monotone_const
      antitone_upper := antitone_const
      leftCont_lower := fun _ ↦ continuousWithinAt_const
      leftCont_upper := fun _ ↦ continuousWithinAt_const
      rightCont_lower_zero := continuousAt_const
      rightCont_upper_zero := continuousAt_const
      lower_one_le_upper_one := zero_le_one }
  refine ⟨ofGoetschelVoxmanPair hp, fun v hv ↦ ?_⟩
  have hlo := congr_arg (fun w : FuzzyNumber ↦ w.lower 0) hv
  have hhi := congr_arg (fun w : FuzzyNumber ↦ w.upper 0) hv
  simp only [add_lower, add_upper, ofGoetschelVoxmanPair_lower, ofGoetschelVoxmanPair_upper,
    zero_lower, zero_upper] at hlo hhi
  have hv_le : v.lower 0 ≤ v.upper 0 := v.lower_le_upper 0
  linarith

end FuzzyNumber

end Papers.arxiv_2603_26854
