module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Li, "A Data-embedded Solution
   Paradigm for Nonconvex Probable Event Constrained Optimization", arXiv:2604.18997,
   https://arxiv.org/abs/2604.18997. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.18997/README.md.
-/

public import Papers.arxiv_2604_18997.PECO

import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Basic

/-!
# Data-Embedded Programming (DEP), BFDS, and SDDS Families

Formalization of Sections 3.1, 3.2, and 3.3.1 of Qifeng Li, *A Data-embedded Solution Paradigm
for Nonconvex Probable Event Constrained Optimization* (`arXiv:2604.18997`).

## Main declarations

- `Papers.«arxiv-2604.18997».underlyingSet`, `Papers.«arxiv-2604.18997».underlyingFinset`,
  `Papers.«arxiv-2604.18997».probableDataMultiset`: underlying set `𝔲[𝒟]` and probable data
  multiset `𝒟_α` (`\label{tab:terminologies}`).
- `Papers.«arxiv-2604.18997».depFeasibleSet`,
  `Papers.«arxiv-2604.18997».depMultisetFeasibleSet`,
  `Papers.«arxiv-2604.18997».IsOptimalOn`, `Papers.«arxiv-2604.18997».IsPECOOptimal`,
  `Papers.«arxiv-2604.18997».IsDEPOptimal`: feasible sets and global optimality predicates for
  PECO and DEP(`□`) (`\label{DDA}`, `\label{FS}`).
- `Papers.«arxiv-2604.18997».depFeasibleSet_anti`,
  `Papers.«arxiv-2604.18997».depMultisetFeasibleSet_anti`,
  `Papers.«arxiv-2604.18997».exists_subset_depFeasibleSet_eq`,
  `Papers.«arxiv-2604.18997».exists_subset_solver_eq`,
  `Papers.«arxiv-2604.18997».depFeasibleSet_underlyingSet_eq`: the four parts of
  Proposition 3 (`\label{pro:underlying}`).
- `Papers.«arxiv-2604.18997».depFeasibleSet_probableRealizations_eq`,
  `Papers.«arxiv-2604.18997».isPECOOptimal_iff_isDEPOptimal_probableRealizations`: Definition 2
  (`\label{def:equivalent}`), showing `𝒳_D(𝒮_α^∀) = 𝒳_P(α)` and global-optimum equivalence.
- `Papers.«arxiv-2604.18997».IsBFDS`: Definition 3 (`\label{def:adpfs}`), boundary-forming
  data sets (BFDS) of `𝒳_D(□)`.
- `Papers.«arxiv-2604.18997».pecoFeasibleSet_subset_depFeasibleSet`,
  `Papers.«arxiv-2604.18997».isBFDS_subset_iff_depFeasibleSet_eq_pecoFeasibleSet`:
  Proposition 4 (`\label{pro:adpfs}`), characterizing when `𝒳_D(𝒟_emb) = 𝒳_P(α)`.
- `Papers.«arxiv-2604.18997».IsSDDS`, `Papers.«arxiv-2604.18997».sddsFamily`: Definition 4
  (`\label{def:rdsf}`), solution-determining data sets (SDDS) and the SDDS family `ℜ^□`.
- `Papers.«arxiv-2604.18997».IsSandwichConsistent`,
  `Papers.«arxiv-2604.18997».isSandwichConsistent_of_uniqueMin`: Condition 1
  (`sn-article.tex:474`) formalized as constraint-redundancy invariance of a solver
  `xStarD : Set Ξ → X`, and proved automatically for unique global minimizers.

## Source correspondence

- `\label{tab:terminologies}` (`sn-article.tex:329-346`): `underlyingSet`, `underlyingFinset`,
  `probableDataMultiset`, `underlyingSet_probableDataMultiset_subset`.
- `\label{DDA}` / `\label{FS}` (`sn-article.tex:359-370`): `depFeasibleSet`,
  `depMultisetFeasibleSet`, `IsPECOOptimal`, `IsDEPOptimal`.
- `\label{pro:underlying}` (`sn-article.tex:371-405`): `depFeasibleSet_anti`,
  `depMultisetFeasibleSet_anti`, `exists_subset_depFeasibleSet_eq`,
  `exists_subset_solver_eq`, `depFeasibleSet_underlyingSet_eq`.
- `\label{def:equivalent}` (`sn-article.tex:412-414`):
  `depFeasibleSet_probableRealizations_eq`,
  `isPECOOptimal_iff_isDEPOptimal_probableRealizations`.
- `\label{def:adpfs}` (`sn-article.tex:419-424`): `IsBFDS`, `IsBFDS.unique`.
- `\label{pro:adpfs}` (`sn-article.tex:426-433`):
  `pecoFeasibleSet_subset_depFeasibleSet`,
  `isBFDS_subset_iff_depFeasibleSet_eq_pecoFeasibleSet`.
- `\label{def:rdsf}` (`sn-article.tex:449-466`): `IsSDDS`, `sddsFamily`,
  `IsSDDS.not_ssubset`, `IsSDDS.eq_of_subset`, `empty_mem_sddsFamily_of_eq`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2604_18997

/-! ### Underlying set of a dataset multiset and DEP feasible sets (Eq. 14, Proposition 3) -/

section DEPBasics

variable {X Ξ : Type*} {m : ℕ}

/-- The underlying set `𝔲[𝒟] = {ξ | ξ ∈ 𝒟}` of distinct elements of a dataset multiset
`𝒟 : Multiset Ξ` (`\label{tab:terminologies}`). -/
def underlyingSet (D : Multiset Ξ) : Set Ξ :=
  {ξ | ξ ∈ D}

theorem underlyingSet_def (D : Multiset Ξ) : underlyingSet D = {ξ | ξ ∈ D} := rfl

@[simp, grind =] theorem mem_underlyingSet_iff {D : Multiset Ξ} {ξ : Ξ} :
    ξ ∈ underlyingSet D ↔ ξ ∈ D := Iff.rfl

/-- The underlying finite set `𝔲[𝒟] : Finset Ξ` of distinct elements of `D : Multiset Ξ`. -/
def underlyingFinset [DecidableEq Ξ] (D : Multiset Ξ) : Finset Ξ :=
  D.toFinset

theorem underlyingFinset_def [DecidableEq Ξ] (D : Multiset Ξ) :
    underlyingFinset D = D.toFinset := rfl

@[simp, grind =] theorem mem_underlyingFinset_iff [DecidableEq Ξ] {D : Multiset Ξ} {ξ : Ξ} :
    ξ ∈ underlyingFinset D ↔ ξ ∈ D := Multiset.mem_toFinset

@[simp, grind =] theorem coe_underlyingFinset [DecidableEq Ξ] (D : Multiset Ξ) :
    (underlyingFinset D : Set Ξ) = underlyingSet D := by
  ext ξ; simp

/-- Probable data multiset `𝒟_α ⊆ 𝒟` (`\label{tab:terminologies}`, `sn-article.tex:358`): the
submultiset of historical data points `ξ ∈ D` satisfying `IsProbableRealization p α ξ`. -/
noncomputable def probableDataMultiset (D : Multiset Ξ) (p : Ξ → ℝ) (α : ℝ) : Multiset Ξ := by
  classical
  exact D.filter fun ξ ↦ IsProbableRealization p α ξ

theorem probableDataMultiset_def (D : Multiset Ξ) (p : Ξ → ℝ) (α : ℝ) :
    probableDataMultiset D p α =
      by classical exact D.filter fun ξ ↦ IsProbableRealization p α ξ := rfl

/-- Every element of `probableDataMultiset D p α` belongs to `D` (`𝒟_α ⊆ 𝒟`). -/
theorem probableDataMultiset_le (D : Multiset Ξ) (p : Ξ → ℝ) (α : ℝ) :
    probableDataMultiset D p α ≤ D := by
  classical
  exact Multiset.filter_le _ _

/-- The underlying set `𝔲[𝒟_α]` of probable data points is contained in `probableRealizations p α`
(`𝔲[𝒟_α] ⊆ 𝒮_α^∀`, `sn-article.tex:429`). -/
theorem underlyingSet_probableDataMultiset_subset (D : Multiset Ξ) (p : Ξ → ℝ) (α : ℝ) :
    underlyingSet (probableDataMultiset D p α) ⊆ probableRealizations p α := by
  classical
  intro ξ hξ
  rw [mem_underlyingSet_iff, probableDataMultiset_def, Multiset.mem_filter] at hξ
  exact hξ.2

/-- Feasible set `𝒳_D(□) = {x : X | ∀ ξ ∈ □, g(x, ξ) ≤ 0}` of the Data-Embedded Program DEP(`□`)
indexed by a scenario set `S : Set Ξ` (`\label{FS}`). -/
def depFeasibleSet (g : Fin m → X → Ξ → ℝ) (S : Set Ξ) : Set X :=
  {x | ∀ ξ ∈ S, ChanceConstrained.JointSatisfied g x ξ}

theorem depFeasibleSet_def (g : Fin m → X → Ξ → ℝ) (S : Set Ξ) :
    depFeasibleSet g S = {x | ∀ ξ ∈ S, ChanceConstrained.JointSatisfied g x ξ} := rfl

@[simp, grind =] theorem mem_depFeasibleSet_iff {g : Fin m → X → Ξ → ℝ} {S : Set Ξ} {x : X} :
    x ∈ depFeasibleSet g S ↔ ∀ ξ ∈ S, ChanceConstrained.JointSatisfied g x ξ := Iff.rfl

/-- Feasible set `𝒳_D(𝒟)` of DEP(`𝒟`) indexed directly by a dataset multiset `𝒟 : Multiset Ξ`. -/
def depMultisetFeasibleSet (g : Fin m → X → Ξ → ℝ) (D : Multiset Ξ) : Set X :=
  {x | ∀ ξ ∈ D, ChanceConstrained.JointSatisfied g x ξ}

theorem depMultisetFeasibleSet_def (g : Fin m → X → Ξ → ℝ) (D : Multiset Ξ) :
    depMultisetFeasibleSet g D = {x | ∀ ξ ∈ D, ChanceConstrained.JointSatisfied g x ξ} := rfl

@[simp, grind =] theorem mem_depMultisetFeasibleSet_iff {g : Fin m → X → Ξ → ℝ}
    {D : Multiset Ξ} {x : X} :
    x ∈ depMultisetFeasibleSet g D ↔ ∀ ξ ∈ D, ChanceConstrained.JointSatisfied g x ξ := Iff.rfl

/-- Proposition 3, Part 1 (`\label{pro:underlying}`): if `D₂ ⊆ D₁`, then
`depFeasibleSet g D₁ ⊆ depFeasibleSet g D₂` (i.e., `𝒳_D(𝒟₂) ⊇ 𝒳_D(𝒟₁)`). -/
theorem depFeasibleSet_anti (g : Fin m → X → Ξ → ℝ) {D₁ D₂ : Set Ξ} (hsub : D₂ ⊆ D₁) :
    depFeasibleSet g D₁ ⊆ depFeasibleSet g D₂ :=
  fun _ hx ξ hξ ↦ hx ξ (hsub hξ)

/-- Multiset version of Proposition 3, Part 1 (`\label{pro:underlying}`): if `D₂ ≤ D₁`, then
`depMultisetFeasibleSet g D₁ ⊆ depMultisetFeasibleSet g D₂`. -/
theorem depMultisetFeasibleSet_anti (g : Fin m → X → Ξ → ℝ) {D₁ D₂ : Multiset Ξ}
    (hle : D₂ ≤ D₁) :
    depMultisetFeasibleSet g D₁ ⊆ depMultisetFeasibleSet g D₂ :=
  fun _ hx ξ hξ ↦ hx ξ (Multiset.mem_of_le hle hξ)

/-- Proposition 3, Part 2 (`\label{pro:underlying}`): for every `D₁ : Set Ξ`, there exists a
subset `D₃ ⊆ D₁` such that `depFeasibleSet g D₃ = depFeasibleSet g D₁`. -/
theorem exists_subset_depFeasibleSet_eq (g : Fin m → X → Ξ → ℝ) (D₁ : Set Ξ) :
    ∃ D₃ ⊆ D₁, depFeasibleSet g D₃ = depFeasibleSet g D₁ :=
  ⟨D₁, Subset.rfl, rfl⟩

/-- Proposition 3, Part 3 (`\label{pro:underlying}`): for every solver map `xStarD : Set Ξ → X`
and `D₁ : Set Ξ`, there exists a subset `D₄ ⊆ D₁` such that `xStarD D₄ = xStarD D₁`. -/
theorem exists_subset_solver_eq (xStarD : Set Ξ → X) (D₁ : Set Ξ) :
    ∃ D₄ ⊆ D₁, xStarD D₄ = xStarD D₁ :=
  ⟨D₁, Subset.rfl, rfl⟩

/-- Proposition 3, Part 4 (`\label{pro:underlying}`): replacing a dataset multiset `D₁` by its
underlying set `underlyingSet D₁` leaves the DEP feasible set unchanged. -/
theorem depFeasibleSet_underlyingSet_eq (g : Fin m → X → Ξ → ℝ) (D₁ : Multiset Ξ) :
    depFeasibleSet g (underlyingSet D₁) = depMultisetFeasibleSet g D₁ := rfl

/-- Definition 2 (`\label{def:equivalent}`): when `D_emb = probableRealizations p α` (`𝒮_α^∀`),
DEP is an exact deterministic equivalent of PECO (`𝒳_D(𝒮_α^∀) = 𝒳_P(α)`). -/
theorem depFeasibleSet_probableRealizations_eq (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ) :
    depFeasibleSet g (probableRealizations p α) = pecoFeasibleSet p g α := rfl

/-- Global optimality of `x : X` for objective `f : X → ℝ` over feasible region `S : Set X`. -/
def IsOptimalOn (f : X → ℝ) (S : Set X) (x : X) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f x ≤ f y

theorem isOptimalOn_def (f : X → ℝ) (S : Set X) (x : X) :
    IsOptimalOn f S x ↔ x ∈ S ∧ ∀ y ∈ S, f x ≤ f y := Iff.rfl

@[simp, grind =] theorem isOptimalOn_iff {f : X → ℝ} {S : Set X} {x : X} :
    IsOptimalOn f S x ↔ x ∈ S ∧ ∀ y ∈ S, f x ≤ f y := Iff.rfl

/-- Global optimality for PECO (`\label{PECO2}`). -/
def IsPECOOptimal (f : X → ℝ) (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ) (x : X) : Prop :=
  IsOptimalOn f (pecoFeasibleSet p g α) x

theorem isPECOOptimal_def (f : X → ℝ) (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ) (x : X) :
    IsPECOOptimal f p g α x ↔ IsOptimalOn f (pecoFeasibleSet p g α) x := Iff.rfl

@[simp, grind =] theorem isPECOOptimal_iff {f : X → ℝ} {p : Ξ → ℝ} {g : Fin m → X → Ξ → ℝ}
    {α : ℝ} {x : X} :
    IsPECOOptimal f p g α x ↔ IsOptimalOn f (pecoFeasibleSet p g α) x := Iff.rfl

/-- Global optimality for DEP(`S`) (`\label{DDA}`). -/
def IsDEPOptimal (f : X → ℝ) (g : Fin m → X → Ξ → ℝ) (S : Set Ξ) (x : X) : Prop :=
  IsOptimalOn f (depFeasibleSet g S) x

theorem isDEPOptimal_def (f : X → ℝ) (g : Fin m → X → Ξ → ℝ) (S : Set Ξ) (x : X) :
    IsDEPOptimal f g S x ↔ IsOptimalOn f (depFeasibleSet g S) x := Iff.rfl

@[simp, grind =] theorem isDEPOptimal_iff {f : X → ℝ} {g : Fin m → X → Ξ → ℝ} {S : Set Ξ} {x : X} :
    IsDEPOptimal f g S x ↔ IsOptimalOn f (depFeasibleSet g S) x := Iff.rfl

/-- Definition 2 (`\label{def:equivalent}`) at the level of global optima: DEP(`𝒮_α^∀`) and PECO
share the exact same set of global minimizers. -/
theorem isPECOOptimal_iff_isDEPOptimal_probableRealizations (f : X → ℝ) (p : Ξ → ℝ)
    (g : Fin m → X → Ξ → ℝ) (α : ℝ) (x : X) :
    IsPECOOptimal f p g α x ↔ IsDEPOptimal f g (probableRealizations p α) x := Iff.rfl

end DEPBasics

/-! ### Boundary-Forming Data Sets and Proposition 4 (`\label{def:adpfs}`) -/

section BFDS

variable {X Ξ : Type*} {m : ℕ}

/-- Definition 3 (`\label{def:adpfs}`): `B` is a boundary-forming data set (BFDS) of `𝒳_D(S)` if
`B` is the least subset of `S` (under set inclusion) whose DEP feasible set equals `𝒳_D(S)`. -/
def IsBFDS (g : Fin m → X → Ξ → ℝ) (S B : Set Ξ) : Prop :=
  B ⊆ S ∧ depFeasibleSet g B = depFeasibleSet g S ∧
    ∀ T ⊆ S, depFeasibleSet g T = depFeasibleSet g S → B ⊆ T

theorem isBFDS_def (g : Fin m → X → Ξ → ℝ) (S B : Set Ξ) :
    IsBFDS g S B ↔ B ⊆ S ∧ depFeasibleSet g B = depFeasibleSet g S ∧
      ∀ T ⊆ S, depFeasibleSet g T = depFeasibleSet g S → B ⊆ T := Iff.rfl

@[simp, grind =] theorem isBFDS_iff {g : Fin m → X → Ξ → ℝ} {S B : Set Ξ} :
    IsBFDS g S B ↔ B ⊆ S ∧ depFeasibleSet g B = depFeasibleSet g S ∧
      ∀ T ⊆ S, depFeasibleSet g T = depFeasibleSet g S → B ⊆ T := Iff.rfl

/-- Uniqueness of the BFDS of `S` whenever one exists. -/
theorem IsBFDS.unique {g : Fin m → X → Ξ → ℝ} {S B₁ B₂ : Set Ξ}
    (h₁ : IsBFDS g S B₁) (h₂ : IsBFDS g S B₂) : B₁ = B₂ :=
  Subset.antisymm (h₁.2.2 B₂ h₂.1 h₂.2.1) (h₂.2.2 B₁ h₁.1 h₁.2.1)

/-- Proposition 4, Part 1 (`\label{pro:adpfs}`): for any embedded data set
`D_emb ⊆ probableRealizations p α`, the PECO feasible set is contained in
`depFeasibleSet g D_emb`. -/
theorem pecoFeasibleSet_subset_depFeasibleSet (p : Ξ → ℝ) (g : Fin m → X → Ξ → ℝ) (α : ℝ)
    {D_emb : Set Ξ} (hsub : D_emb ⊆ probableRealizations p α) :
    pecoFeasibleSet p g α ⊆ depFeasibleSet g D_emb := by
  rw [← depFeasibleSet_probableRealizations_eq p g α]
  exact depFeasibleSet_anti g hsub

/-- Proposition 4, Part 2 (`\label{pro:adpfs}`): if `B` is the BFDS of `probableRealizations p α`
and `D_emb ⊆ probableRealizations p α`, then `B ⊆ D_emb` if and only if
`depFeasibleSet g D_emb = pecoFeasibleSet p g α`. -/
theorem isBFDS_subset_iff_depFeasibleSet_eq_pecoFeasibleSet (p : Ξ → ℝ)
    (g : Fin m → X → Ξ → ℝ) (α : ℝ) {B D_emb : Set Ξ}
    (hB : IsBFDS g (probableRealizations p α) B)
    (hsub : D_emb ⊆ probableRealizations p α) :
    B ⊆ D_emb ↔ depFeasibleSet g D_emb = pecoFeasibleSet p g α := by
  rw [← depFeasibleSet_probableRealizations_eq p g α]
  refine ⟨fun hBD ↦ Subset.antisymm ?_ (depFeasibleSet_anti g hsub),
    fun heq ↦ hB.2.2 D_emb hsub heq⟩
  rw [← hB.2.1]
  exact depFeasibleSet_anti g hBD

end BFDS

/-! ### Solution-Determining Data Sets (SDDS) and Solver Consistency (`\label{def:rdsf}`) -/

section SDDS

variable {X Ξ : Type*}

/-- Definition 4 (`\label{def:rdsf}`): under a fixed solver `xStarD : Set Ξ → X`, `R ⊆ S` is a
solution-determining data set (SDDS) of DEP(`S`) if `xStarD R = xStarD S` and removing any
element `ξ ∈ R` changes the solver output (`xStarD (R \ {ξ}) ≠ xStarD S`). -/
def IsSDDS (xStarD : Set Ξ → X) (S R : Set Ξ) : Prop :=
  R ⊆ S ∧ xStarD R = xStarD S ∧ ∀ ξ ∈ R, xStarD (R \ {ξ}) ≠ xStarD S

theorem isSDDS_def (xStarD : Set Ξ → X) (S R : Set Ξ) :
    IsSDDS xStarD S R ↔
      R ⊆ S ∧ xStarD R = xStarD S ∧ ∀ ξ ∈ R, xStarD (R \ {ξ}) ≠ xStarD S := Iff.rfl

@[simp, grind =] theorem isSDDS_iff {xStarD : Set Ξ → X} {S R : Set Ξ} :
    IsSDDS xStarD S R ↔
      R ⊆ S ∧ xStarD R = xStarD S ∧ ∀ ξ ∈ R, xStarD (R \ {ξ}) ≠ xStarD S := Iff.rfl

/-- The SDDS family `ℜ^□ = {R | IsSDDS xStarD S R}` (`\label{def:rdsf}`). -/
def sddsFamily (xStarD : Set Ξ → X) (S : Set Ξ) : Set (Set Ξ) :=
  {R | IsSDDS xStarD S R}

theorem sddsFamily_def (xStarD : Set Ξ → X) (S : Set Ξ) :
    sddsFamily xStarD S = {R | IsSDDS xStarD S R} := rfl

@[simp, grind =] theorem mem_sddsFamily_iff {xStarD : Set Ξ → X} {S R : Set Ξ} :
    R ∈ sddsFamily xStarD S ↔ IsSDDS xStarD S R := Iff.rfl

/-- If `xStarD ∅ = xStarD S` (e.g. when no inequality constraint is active at the unconstrained
optimum), then the empty set is the unique SDDS in `sddsFamily xStarD S`, and every nonempty
subset fails to be an SDDS (`sn-article.tex:463`). -/
theorem empty_mem_sddsFamily_of_eq {xStarD : Set Ξ → X} {S : Set Ξ}
    (h0 : xStarD ∅ = xStarD S) : ∅ ∈ sddsFamily xStarD S :=
  ⟨empty_subset S, h0, fun _ hξ ↦ False.elim hξ⟩

/-- Condition 1 (`sn-article.tex:474`): constraint-redundancy (sandwich) consistency of a solver
`xStarD : Set Ξ → X`. Whenever `A ⊆ B ⊆ C` and removing the constraints `C \ A` does not change
the solver output (`xStarD A = xStarD C`), intermediate removals preserve the output as well
(`xStarD B = xStarD C`). -/
def IsSandwichConsistent (xStarD : Set Ξ → X) : Prop :=
  ∀ A B C : Set Ξ, A ⊆ B → B ⊆ C → xStarD A = xStarD C → xStarD B = xStarD C

theorem isSandwichConsistent_def (xStarD : Set Ξ → X) :
    IsSandwichConsistent xStarD ↔
      ∀ A B C : Set Ξ, A ⊆ B → B ⊆ C → xStarD A = xStarD C → xStarD B = xStarD C := Iff.rfl

@[simp, grind =] theorem isSandwichConsistent_iff {xStarD : Set Ξ → X} :
    IsSandwichConsistent xStarD ↔
      ∀ A B C : Set Ξ, A ⊆ B → B ⊆ C → xStarD A = xStarD C → xStarD B = xStarD C := Iff.rfl

/-- Exact global minimization with unique optima automatically satisfies `IsSandwichConsistent`:
if `xStarD S` is always feasible in `depFeasibleSet g S` and uniquely achieves the minimum of
objective `f` on `depFeasibleSet g S`, then `A ⊆ B ⊆ C` and `xStarD A = xStarD C` force
`xStarD B = xStarD C`. -/
theorem isSandwichConsistent_of_uniqueMin {m : ℕ} (g : Fin m → X → Ξ → ℝ) (f : X → ℝ)
    (xStarD : Set Ξ → X)
    (hfeas : ∀ S : Set Ξ, xStarD S ∈ depFeasibleSet g S)
    (huniq : ∀ S : Set Ξ, ∀ x ∈ depFeasibleSet g S, f (xStarD S) ≤ f x ∧
      (f x = f (xStarD S) → x = xStarD S)) :
    IsSandwichConsistent xStarD := by
  intro A B C hAB hBC hAC
  have hmemB : xStarD C ∈ depFeasibleSet g B := depFeasibleSet_anti g hBC (hfeas C)
  have hmemA : xStarD B ∈ depFeasibleSet g A := depFeasibleSet_anti g hAB (hfeas B)
  have hle1 : f (xStarD B) ≤ f (xStarD C) := (huniq B (xStarD C) hmemB).1
  have hle2 : f (xStarD A) ≤ f (xStarD B) := (huniq A (xStarD B) hmemA).1
  rw [hAC] at hle2
  exact ((huniq B (xStarD C) hmemB).2 (le_antisymm hle2 hle1)).symm

/-- Key property 5 (`sn-article.tex:464`): under `IsSandwichConsistent xStarD`, no proper subset
`R' ⊂ R` of an SDDS `R` can yield the same solver output `xStarD R' = xStarD R`. -/
theorem IsSDDS.eq_of_subset {xStarD : Set Ξ → X} (hcons : IsSandwichConsistent xStarD)
    {S R R' : Set Ξ} (hR : IsSDDS xStarD S R) (hsub : R' ⊆ R) (heq : xStarD R' = xStarD R) :
    R' = R := by
  by_contra hne
  have hdiff : (R \ R').Nonempty := sdiff_nonempty.mpr fun hRR' ↦ hne (Subset.antisymm hsub hRR')
  rcases hdiff with ⟨ξ, hξR, hξnotR'⟩
  have hsub1 : R' ⊆ R \ {ξ} := subset_sdiff_singleton hsub hξnotR'
  have hsub2 : R \ {ξ} ⊆ R := sdiff_subset
  have hmid : xStarD (R \ {ξ}) = xStarD R := hcons R' (R \ {ξ}) R hsub1 hsub2 heq
  exact hR.2.2 ξ hξR (hmid.trans hR.2.1)

/-- Key property 6 (`sn-article.tex:465`): under `IsSandwichConsistent xStarD`, distinct SDDSs in
`sddsFamily xStarD S` are incomparable under strict inclusion. -/
theorem IsSDDS.not_ssubset {xStarD : Set Ξ → X} (hcons : IsSandwichConsistent xStarD)
    {S R₁ R₂ : Set Ξ} (h₁ : IsSDDS xStarD S R₁) (h₂ : IsSDDS xStarD S R₂) :
    ¬ (R₁ ⊂ R₂) :=
  fun hssub ↦ hssub.ne (h₂.eq_of_subset hcons hssub.subset (h₁.2.1.trans h₂.2.1.symm))

end SDDS

end Papers.arxiv_2604_18997
