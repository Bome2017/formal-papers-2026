module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Random partition
   for Tokushige's $r$-wise intersecting conjecture", arXiv:2606.31075 (v1),
   https://arxiv.org/abs/2606.31075v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold
public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Non-Uniform $\mathbf{p}$-Biased $r$-Wise Intersecting Families

Core definitions and canonical library bridges for Wu and Feng's resolution of Tokushige's
$r$-wise intersecting conjecture (`arXiv:2606.31075v1`, Sections 1 and 2) on finite set families
`Finset (Finset α)`, proved under standard Lean axioms:

1. **Non-uniform $\mathbf{p}$-biased product measure**: atom weights `vecBiasedWeight`,
   set-family measure `vecBiasedMeasure`, total-mass normalization over `Finset.univ`,
   strict subset monotonicity on $(0, 1)^\alpha$, restriction to coordinate-deleted subtypes, and
   compatibility with `BooleanFunction.pBiasedMeasure`.
2. **Multiply intersecting families and stars**: $r$-wise $t$-intersecting families
   (`IsRWiseTIntersecting`), $r$-wise intersecting families (`IsRWiseIntersecting`),
   $r$-cross-intersecting tuples (`IsRCrossIntersecting`), principal stars (`starSet`), and bridges
   to `Set.Intersecting`, `Set.CrossIntersecting`, `Set.IsTIntersecting`, `Set.IsStarFamily`, and
   `BooleanFunction.principalUpper`.
3. **Upsets and upper-closure bridges**: finite upsets (`upset`) with bridges to
   `BooleanFunction.upperClosureFamily` and Mathlib's `upperClosure`.

## Main declarations

- `Papers.arxiv_2606_31075.vecBiasedWeight`, `Papers.arxiv_2606_31075.vecBiasedMeasure`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_const_eq_pBiasedMeasure`
- `Papers.arxiv_2606_31075.IsRWiseTIntersecting`,
  `Papers.arxiv_2606_31075.IsRWiseIntersecting`,
  `Papers.arxiv_2606_31075.IsRCrossIntersecting`, `Papers.arxiv_2606_31075.starSet`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_starSet`,
  `Papers.arxiv_2606_31075.isStarFamily_coe_iff_exists_subset_starSet`
- `Papers.arxiv_2606_31075.upset`,
  `Papers.arxiv_2606_31075.coe_upset_eq_upperClosureFamily`,
  `Papers.arxiv_2606_31075.coe_upset_eq_upperClosure`

## Source correspondence

`Tokushige_srwise.tex` (`arXiv:2606.31075v1`):
- Section 1 (lines 80–95): `vecBiasedWeight`, `vecBiasedMeasure`,
  `vecBiasedMeasure_const_eq_pBiasedMeasure`, `IsRWiseTIntersecting`, `IsRWiseIntersecting`,
  `starSet`, `isRWiseIntersecting_starSet`, `vecBiasedMeasure_starSet`.
- Section 2 (`\label{se2}`, lines 135–138 and line 176): `upset`, `IsRCrossIntersecting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31075

open scoped Finset

noncomputable section

/-! ### 1. Non-uniform $\mathbf{p}$-biased product measure -/

section VecBiasedMeasure

/-- Non-uniform $\mathbf{p}$-biased atom weight
$\prod_{i \in A} p_i \prod_{j \notin A} (1 - p_j)$ of a finite set $A \subseteq \alpha$. -/
def vecBiasedWeight {α : Type*} [Fintype α] (p : α → ℝ) (A : Finset α) : ℝ :=
  by classical exact (∏ i ∈ A, p i) * (∏ j ∈ Finset.univ \ A, (1 - p j))

/-- Definitional unfolding of `vecBiasedWeight` for any `[DecidableEq α]` instance. -/
theorem vecBiasedWeight_def {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (A : Finset α) :
    vecBiasedWeight p A = (∏ i ∈ A, p i) * (∏ j ∈ Finset.univ \ A, (1 - p j)) := by
  simp only [vecBiasedWeight]
  convert rfl

/-- Coordinatewise product representation
`vecBiasedWeight p A = ∏ i : α, if i ∈ A then p i else 1 - p i`. -/
theorem vecBiasedWeight_eq_prod_ite {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (A : Finset α) :
    vecBiasedWeight p A = ∏ i : α, if i ∈ A then p i else 1 - p i := by
  rw [vecBiasedWeight_def, Finset.prod_ite,
    show (Finset.univ.filter (· ∈ A)) = A by ext x; simp,
    show (Finset.univ.filter (· ∉ A)) = Finset.univ \ A by ext x; simp]

@[simp, grind =]
theorem vecBiasedWeight_empty {α : Type*} [Fintype α] (p : α → ℝ) :
    vecBiasedWeight p (∅ : Finset α) = ∏ j : α, (1 - p j) := by
  classical
  simp [vecBiasedWeight_eq_prod_ite]

@[simp, grind =]
theorem vecBiasedWeight_univ {α : Type*} [Fintype α] (p : α → ℝ) :
    vecBiasedWeight p (Finset.univ : Finset α) = ∏ i : α, p i := by
  classical
  simp [vecBiasedWeight_eq_prod_ite]

/-- Every $\mathbf{p}$-biased atom weight is nonnegative when $p_i \in [0, 1]$ for all $i$. -/
theorem vecBiasedWeight_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (A : Finset α) :
    0 ≤ vecBiasedWeight p A := by
  classical
  rw [vecBiasedWeight_eq_prod_ite]
  exact Finset.prod_nonneg fun i _ ↦ by split_ifs; exacts [(hp i).1, sub_nonneg.mpr (hp i).2]

/-- Every $\mathbf{p}$-biased atom weight is strictly positive when $p_i \in (0, 1)$ for all $i$. -/
theorem vecBiasedWeight_pos {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) (A : Finset α) :
    0 < vecBiasedWeight p A := by
  classical
  rw [vecBiasedWeight_eq_prod_ite]
  exact Finset.prod_pos fun i _ ↦ by split_ifs; exacts [(hp i).1, sub_pos.mpr (hp i).2]

/-- Polynomial normalization identity $\sum_{A \subseteq \alpha} w_{\mathbf{p}}(A) = 1$ valid for
every real vector $p : \alpha \to \mathbb{R}$. -/
theorem sum_vecBiasedWeight_univ {α : Type*} [Fintype α] (p : α → ℝ) :
    ∑ A : Finset α, vecBiasedWeight p A = 1 := by
  classical
  have h := Finset.prod_add p (fun j ↦ 1 - p j) (Finset.univ : Finset α)
  rw [show (∏ x ∈ (Finset.univ : Finset α), (p x + (1 - p x))) = 1 by simp,
    Finset.powerset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun A _ ↦ vecBiasedWeight_def p A

/-- Non-uniform $\mathbf{p}$-biased product measure
$\mu_{\mathbf{p}}(\mathcal{A}) := \sum_{A \in \mathcal{A}} w_{\mathbf{p}}(A)$ of a finite set
family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$. -/
def vecBiasedMeasure {α : Type*} [Fintype α] (p : α → ℝ) (𝒜 : Finset (Finset α)) : ℝ :=
  ∑ A ∈ 𝒜, vecBiasedWeight p A

/-- Sum-of-weights unfolding of `vecBiasedMeasure`. -/
theorem vecBiasedMeasure_eq_sum {α : Type*} [Fintype α] (p : α → ℝ) (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure p 𝒜 = ∑ A ∈ 𝒜, vecBiasedWeight p A := by
  rfl

/-- Explicit product-sum formula
$\mu_{\mathbf{p}}(\mathcal{A}) = \sum_{A \in \mathcal{A}} \prod_{i \in A} p_i
\prod_{j \notin A} (1 - p_j)$ for `vecBiasedMeasure`. -/
theorem vecBiasedMeasure_def {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure p 𝒜 =
      ∑ A ∈ 𝒜, (∏ i ∈ A, p i) * (∏ j ∈ Finset.univ \ A, (1 - p j)) := by
  simp only [vecBiasedMeasure_eq_sum, vecBiasedWeight_def]

@[simp, grind =]
theorem vecBiasedMeasure_empty {α : Type*} [Fintype α] (p : α → ℝ) :
    vecBiasedMeasure p (∅ : Finset (Finset α)) = 0 := by
  simp [vecBiasedMeasure_eq_sum]

@[simp, grind =]
theorem vecBiasedMeasure_univ {α : Type*} [Fintype α] (p : α → ℝ) :
    vecBiasedMeasure p (Finset.univ : Finset (Finset α)) = 1 := by
  rw [vecBiasedMeasure_eq_sum, sum_vecBiasedWeight_univ]

@[simp, grind =]
theorem vecBiasedMeasure_singleton {α : Type*} [Fintype α] (p : α → ℝ) (A : Finset α) :
    vecBiasedMeasure p {A} = vecBiasedWeight p A := by
  simp [vecBiasedMeasure_eq_sum]

/-- Finite additivity of `vecBiasedMeasure` on disjoint set families. -/
theorem vecBiasedMeasure_disjoint_union {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    {𝒜 ℬ : Finset (Finset α)} (h : Disjoint 𝒜 ℬ) :
    vecBiasedMeasure p (𝒜 ∪ ℬ) = vecBiasedMeasure p 𝒜 + vecBiasedMeasure p ℬ := by
  simp only [vecBiasedMeasure_eq_sum]
  exact Finset.sum_union h

/-- Set-difference identity for `vecBiasedMeasure` when $\mathcal{B} \subseteq \mathcal{A}$. -/
theorem vecBiasedMeasure_sdiff {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    {𝒜 ℬ : Finset (Finset α)} (h : ℬ ⊆ 𝒜) :
    vecBiasedMeasure p (𝒜 \ ℬ) = vecBiasedMeasure p 𝒜 - vecBiasedMeasure p ℬ := by
  rw [eq_sub_iff_add_eq, ← vecBiasedMeasure_disjoint_union p disjoint_sdiff_self_left,
    Finset.sdiff_union_of_subset h]

/-- Nonnegativity of `vecBiasedMeasure` when $p_i \in [0, 1]$ for all $i$. -/
theorem vecBiasedMeasure_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (𝒜 : Finset (Finset α)) :
    0 ≤ vecBiasedMeasure p 𝒜 := by
  rw [vecBiasedMeasure_eq_sum]
  exact Finset.sum_nonneg fun A _ ↦ vecBiasedWeight_nonneg hp A

/-- Set-inclusion monotonicity of `vecBiasedMeasure` when $p_i \in [0, 1]$ for all $i$. -/
theorem vecBiasedMeasure_mono {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure p ℬ := by
  rw [vecBiasedMeasure_eq_sum, vecBiasedMeasure_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun A _ _ ↦ vecBiasedWeight_nonneg hp A

/-- Upper bound $\mu_{\mathbf{p}}(\mathcal{A}) \le 1$ when $p_i \in [0, 1]$ for all $i$. -/
theorem vecBiasedMeasure_le_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure p 𝒜 ≤ 1 := by
  simpa only [vecBiasedMeasure_univ] using vecBiasedMeasure_mono hp (Finset.subset_univ 𝒜)

/-- Strict subset monotonicity of `vecBiasedMeasure` when $p_i \in (0, 1)$ for all $i$. -/
theorem vecBiasedMeasure_lt_of_ssubset {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊂ ℬ) :
    vecBiasedMeasure p 𝒜 < vecBiasedMeasure p ℬ := by
  obtain ⟨B, hBℬ, hB𝒜⟩ := Finset.exists_of_ssubset h
  rw [vecBiasedMeasure_eq_sum, vecBiasedMeasure_eq_sum]
  exact Finset.sum_lt_sum_of_subset h.subset hBℬ hB𝒜 (vecBiasedWeight_pos hp B)
    fun A _ _ ↦ (vecBiasedWeight_pos hp A).le

/-- When $p_i \in (0, 1)$ for all $i$, every subset $\mathcal{A} \subseteq \mathcal{B}$ of equal
$\mathbf{p}$-biased measure coincides with $\mathcal{B}$. -/
theorem eq_of_subset_of_vecBiasedMeasure_eq {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ)
    (hμ : vecBiasedMeasure p 𝒜 = vecBiasedMeasure p ℬ) :
    𝒜 = ℬ := by
  by_contra hNe
  exact (vecBiasedMeasure_lt_of_ssubset hp (h.ssubset_of_ne hNe)).ne hμ

/-- For a constant probability vector $i \mapsto p$, `vecBiasedWeight` agrees with
`BooleanFunction.pBiasedWeight`. -/
theorem vecBiasedWeight_const_eq_pBiasedWeight {α : Type*} [Fintype α] (p : ℝ) (A : Finset α) :
    vecBiasedWeight (fun _ ↦ p) A = BooleanFunction.pBiasedWeight p A := by
  classical
  rw [vecBiasedWeight_def, BooleanFunction.pBiasedWeight_def, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A), Finset.card_univ]

/-- For a constant probability vector $i \mapsto p$, `vecBiasedMeasure` agrees with the uniform
$p$-biased measure `BooleanFunction.pBiasedMeasure`. -/
theorem vecBiasedMeasure_const_eq_pBiasedMeasure {α : Type*} [Fintype α] (p : ℝ)
    (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure (fun _ ↦ p) 𝒜 = BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset α)) := by
  classical
  rw [BooleanFunction.pBiasedMeasure_def, vecBiasedMeasure_eq_sum]
  simp_rw [Finset.mem_coe, ← vecBiasedWeight_const_eq_pBiasedWeight]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Atom weight of a subset avoiding coordinate $j$ factors off $(1 - p_j)$ over
`{x : α // x ≠ j}`. -/
theorem vecBiasedWeight_map_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (j : α) (A : Finset {x : α // x ≠ j}) :
    vecBiasedWeight p (A.map (Function.Embedding.subtype _)) =
      (1 - p j) * vecBiasedWeight (fun x : {x : α // x ≠ j} ↦ p x.1) A := by
  rw [vecBiasedWeight_eq_prod_ite, vecBiasedWeight_eq_prod_ite,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : j ∉ A.map (Function.Embedding.subtype _) := by simp
  simp only [hj, ↓reduceIte]
  congr 1
  symm
  refine Finset.prod_bij (fun (x : {x : α // x ≠ j}) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
    fun x _ ↦ by simp [x.2]

/-- Atom weight of a subset containing coordinate $j$ factors off $p_j$ over
`{x : α // x ≠ j}`. -/
theorem vecBiasedWeight_insert_map_subtype_ne {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (j : α) (A : Finset {x : α // x ≠ j}) :
    vecBiasedWeight p (insert j (A.map (Function.Embedding.subtype _))) =
      p j * vecBiasedWeight (fun x : {x : α // x ≠ j} ↦ p x.1) A := by
  rw [vecBiasedWeight_eq_prod_ite, vecBiasedWeight_eq_prod_ite,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  symm
  refine Finset.prod_bij (fun (x : {x : α // x ≠ j}) _ ↦ x.1)
    (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
    fun x _ ↦ by simp [x.2]

end VecBiasedMeasure

/-! ### 2. Multiply intersecting families, cross-intersecting tuples, and stars -/

section IntersectingAndStars

/-- A finite set family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is *$r$-wise $t$-intersecting*
if every $r$-tuple $A_1, \ldots, A_r \in \mathcal{A}$ shares a subset of cardinality at least $t$
(equivalently, $|\bigcap_{k=1}^r A_k| \ge t$ when $\alpha$ is finite). -/
def IsRWiseTIntersecting {α : Type*} (r t : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  ∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → ∃ S : Finset α, t ≤ #S ∧ ∀ k, S ⊆ A k

/-- Definitional unfolding of `IsRWiseTIntersecting`. -/
theorem isRWiseTIntersecting_def {α : Type*} (r t : ℕ) (𝒜 : Finset (Finset α)) :
    IsRWiseTIntersecting r t 𝒜 =
      (∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → ∃ S : Finset α, t ≤ #S ∧ ∀ k, S ⊆ A k) := by
  rfl

@[grind =]
theorem isRWiseTIntersecting_iff {α : Type*} {r t : ℕ} {𝒜 : Finset (Finset α)} :
    IsRWiseTIntersecting r t 𝒜 ↔
      ∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → ∃ S : Finset α, t ≤ #S ∧ ∀ k, S ⊆ A k := by
  exact Iff.rfl

/-- Lattice-infimum characterization of `IsRWiseTIntersecting` on a finite ground type. -/
theorem isRWiseTIntersecting_iff_inf_card {α : Type*} [Fintype α] [DecidableEq α] {r t : ℕ}
    {𝒜 : Finset (Finset α)} :
    IsRWiseTIntersecting r t 𝒜 ↔
      ∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → t ≤ #(Finset.univ.inf A) := by
  rw [isRWiseTIntersecting_iff]
  refine forall₂_congr fun A _ ↦ ⟨?_, fun h ↦
    ⟨Finset.univ.inf A, h, fun k ↦ Finset.inf_le (Finset.mem_univ k)⟩⟩
  rintro ⟨S, hS, hSub⟩
  exact hS.trans (Finset.card_le_card (Finset.le_inf fun k _ ↦ hSub k))

/-- Downward monotonicity of `IsRWiseTIntersecting` in the set family. -/
theorem IsRWiseTIntersecting.mono {α : Type*} {r t : ℕ} {𝒜 ℬ : Finset (Finset α)}
    (hsub : 𝒜 ⊆ ℬ) (hℬ : IsRWiseTIntersecting r t ℬ) :
    IsRWiseTIntersecting r t 𝒜 := by
  rw [isRWiseTIntersecting_iff] at hℬ ⊢
  exact fun A hA ↦ hℬ A fun k ↦ hsub (hA k)

/-- For $r = 2$, `IsRWiseTIntersecting 2 t 𝒜` coincides with `Set.IsTIntersecting t` on
`(𝒜 : Set (Finset α))`. -/
theorem isRWiseTIntersecting_two_iff {α : Type*} [DecidableEq α] {t : ℕ}
    {𝒜 : Finset (Finset α)} :
    IsRWiseTIntersecting 2 t 𝒜 ↔ (𝒜 : Set (Finset α)).IsTIntersecting t := by
  rw [isRWiseTIntersecting_iff, Set.isTIntersecting_iff]
  constructor
  · intro h A hA B hB
    rw [Finset.mem_coe] at hA hB
    obtain ⟨S, htS, hSub⟩ := h ![A, B] fun k ↦ by fin_cases k <;> assumption
    exact htS.trans (Finset.card_le_card (Finset.subset_inter (hSub 0) (hSub 1)))
  · intro h F hF
    refine ⟨F 0 ∩ F 1, h (Finset.mem_coe.mpr (hF 0)) (Finset.mem_coe.mpr (hF 1)), fun k ↦ ?_⟩
    fin_cases k
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right

/-- A finite set family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is *$r$-wise intersecting* if
every $r$ members $A_1, \ldots, A_r \in \mathcal{A}$ share a common element of $\alpha$. -/
def IsRWiseIntersecting {α : Type*} (r : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  ∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → ∃ x : α, ∀ k, x ∈ A k

/-- Definitional unfolding of `IsRWiseIntersecting`. -/
theorem isRWiseIntersecting_def {α : Type*} (r : ℕ) (𝒜 : Finset (Finset α)) :
    IsRWiseIntersecting r 𝒜 =
      (∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → ∃ x : α, ∀ k, x ∈ A k) := by
  rfl

@[grind =]
theorem isRWiseIntersecting_iff {α : Type*} {r : ℕ} {𝒜 : Finset (Finset α)} :
    IsRWiseIntersecting r 𝒜 ↔
      ∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → ∃ x : α, ∀ k, x ∈ A k := by
  exact Iff.rfl

/-- A tuple $\mathcal{F}_1, \ldots, \mathcal{F}_r$ of finite set families on $\alpha$ is
*$r$-cross-intersecting* if every transversal choice $F_i \in \mathcal{F}_i$ has nonempty common
intersection. -/
def IsRCrossIntersecting {α : Type*} {r : ℕ} (ℱ : Fin r → Finset (Finset α)) : Prop :=
  ∀ F : Fin r → Finset α, (∀ i, F i ∈ ℱ i) → ∃ x : α, ∀ i, x ∈ F i

/-- Definitional unfolding of `IsRCrossIntersecting`. -/
theorem isRCrossIntersecting_def {α : Type*} {r : ℕ} (ℱ : Fin r → Finset (Finset α)) :
    IsRCrossIntersecting ℱ =
      (∀ F : Fin r → Finset α, (∀ i, F i ∈ ℱ i) → ∃ x : α, ∀ i, x ∈ F i) := by
  rfl

@[grind =]
theorem isRCrossIntersecting_iff {α : Type*} {r : ℕ} {ℱ : Fin r → Finset (Finset α)} :
    IsRCrossIntersecting ℱ ↔
      ∀ F : Fin r → Finset α, (∀ i, F i ∈ ℱ i) → ∃ x : α, ∀ i, x ∈ F i := by
  exact Iff.rfl

/-- Downward monotonicity of `IsRWiseIntersecting` in the set family. -/
theorem IsRWiseIntersecting.mono {α : Type*} {r : ℕ} {𝒜 ℬ : Finset (Finset α)}
    (hsub : 𝒜 ⊆ ℬ) (hℬ : IsRWiseIntersecting r ℬ) :
    IsRWiseIntersecting r 𝒜 := by
  rw [isRWiseIntersecting_iff] at hℬ ⊢
  exact fun A hA ↦ hℬ A fun k ↦ hsub (hA k)

/-- An $r$-wise intersecting family is $r'$-wise intersecting whenever $1 \le r' \le r$. -/
theorem IsRWiseIntersecting.anti_left {α : Type*} {r' r : ℕ} (hr' : 1 ≤ r') (hrr : r' ≤ r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    IsRWiseIntersecting r' 𝒜 := by
  rw [isRWiseIntersecting_iff] at h𝒜 ⊢
  intro A hA
  let B : Fin r → Finset α := fun k ↦ if hk : k.1 < r' then A ⟨k.1, hk⟩ else A ⟨0, hr'⟩
  obtain ⟨x, hx⟩ := h𝒜 B fun k ↦ by
    dsimp only [B]
    split_ifs with hk <;> exact hA _
  exact ⟨x, fun j ↦ by simpa [B, j.2] using hx ⟨j.1, j.2.trans_le hrr⟩⟩

/-- Downward monotonicity of `IsRCrossIntersecting` in each coordinate family. -/
theorem IsRCrossIntersecting.mono {α : Type*} {r : ℕ} {ℱ 𝒢 : Fin r → Finset (Finset α)}
    (hsub : ∀ i, ℱ i ⊆ 𝒢 i) (h𝒢 : IsRCrossIntersecting 𝒢) :
    IsRCrossIntersecting ℱ := by
  rw [isRCrossIntersecting_iff] at h𝒢 ⊢
  exact fun F hF ↦ h𝒢 F fun i ↦ hsub i (hF i)

/-- For $r \ge 1$, the empty set cannot belong to an $r$-wise intersecting family. -/
theorem empty_notMem_of_isRWiseIntersecting {α : Type*} {r : ℕ} (hr : 1 ≤ r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    ∅ ∉ 𝒜 := by
  intro hEmpty
  obtain ⟨x, hx⟩ := (isRWiseIntersecting_iff.mp h𝒜) (fun _ ↦ ∅) fun _ ↦ hEmpty
  exact Finset.notMem_empty x (hx ⟨0, hr⟩)

/-- Lattice-infimum characterization of `IsRWiseIntersecting` on a finite ground type. -/
theorem isRWiseIntersecting_iff_inf_nonempty {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {𝒜 : Finset (Finset α)} :
    IsRWiseIntersecting r 𝒜 ↔
      ∀ A : Fin r → Finset α, (∀ k, A k ∈ 𝒜) → (Finset.univ.inf A).Nonempty := by
  rw [isRWiseIntersecting_iff]
  refine forall₂_congr fun A _ ↦ ?_
  simp only [Finset.Nonempty, Finset.mem_inf, Finset.mem_univ, forall_true_left]

/-- At threshold $t = 1$, $r$-wise $1$-intersecting coincides with $r$-wise intersecting. -/
@[simp, grind =]
theorem isRWiseTIntersecting_one_iff {α : Type*} {r : ℕ} {𝒜 : Finset (Finset α)} :
    IsRWiseTIntersecting r 1 𝒜 ↔ IsRWiseIntersecting r 𝒜 := by
  rw [isRWiseTIntersecting_iff, isRWiseIntersecting_iff]
  refine forall₂_congr fun A _ ↦ ⟨?_, fun ⟨x, hx⟩ ↦ ⟨{x}, by simp, fun k ↦ by simpa using hx k⟩⟩
  rintro ⟨S, hS, hSub⟩
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp hS
  exact ⟨x, fun k ↦ hSub k hxS⟩

/-- A finite set family is $2$-wise intersecting if and only if its coercion to `Set (Finset α)` is
pairwise intersecting (`Set.Intersecting`). -/
theorem isRWiseIntersecting_two_iff {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} :
    IsRWiseIntersecting 2 𝒜 ↔ (𝒜 : Set (Finset α)).Intersecting := by
  rw [isRWiseIntersecting_iff]
  constructor
  · intro h A hA B hB
    rw [Finset.mem_coe] at hA hB
    obtain ⟨x, hx⟩ := h (fun k ↦ if k = 0 then A else B) fun k ↦ by split_ifs <;> assumption
    exact Finset.not_disjoint_iff.mpr ⟨x, hx 0, hx 1⟩
  · intro h F hF
    have hND := h (Finset.mem_coe.mpr (hF 0)) (Finset.mem_coe.mpr (hF 1))
    obtain ⟨x, hx0, hx1⟩ := Finset.not_disjoint_iff.mp hND
    exact ⟨x, Fin.forall_fin_two.mpr ⟨hx0, hx1⟩⟩

/-- A finite set family is $2$-wise intersecting if and only if it is self-cross-intersecting
(`Set.CrossIntersecting`). -/
theorem isRWiseIntersecting_two_iff_crossIntersecting {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} :
    IsRWiseIntersecting 2 𝒜 ↔
      Set.CrossIntersecting (𝒜 : Set (Finset α)) (𝒜 : Set (Finset α)) :=
  isRWiseIntersecting_two_iff.trans Set.crossIntersecting_self_iff.symm

/-- For $r = 2$, `IsRCrossIntersecting ![ℱ₀, ℱ₁]` coincides with `Set.CrossIntersecting` on the
coerced families. -/
theorem isRCrossIntersecting_two_iff {α : Type*} [DecidableEq α]
    {ℱ₀ ℱ₁ : Finset (Finset α)} :
    IsRCrossIntersecting ![ℱ₀, ℱ₁] ↔
      Set.CrossIntersecting (ℱ₀ : Set (Finset α)) (ℱ₁ : Set (Finset α)) := by
  rw [isRCrossIntersecting_iff, Set.crossIntersecting_iff]
  constructor
  · intro h A hA B hB
    rw [Finset.mem_coe] at hA hB
    obtain ⟨x, hx⟩ := h ![A, B] fun i ↦ by fin_cases i <;> assumption
    exact Finset.not_disjoint_iff.mpr ⟨x, hx 0, hx 1⟩
  · intro h F hF
    have hND := h (Finset.mem_coe.mpr (hF 0)) (Finset.mem_coe.mpr (hF 1))
    obtain ⟨x, hx0, hx1⟩ := Finset.not_disjoint_iff.mp hND
    exact ⟨x, Fin.forall_fin_two.mpr ⟨hx0, hx1⟩⟩

/-- A single family $\mathcal{A}$ is $r$-wise intersecting if and only if the constant $r$-tuple
$(\mathcal{A}, \ldots, \mathcal{A})$ is $r$-cross-intersecting. -/
theorem isRWiseIntersecting_iff_isRCrossIntersecting_const {α : Type*} {r : ℕ}
    {𝒜 : Finset (Finset α)} :
    IsRWiseIntersecting r 𝒜 ↔ IsRCrossIntersecting (fun _ : Fin r ↦ 𝒜) := by
  rw [isRWiseIntersecting_iff, isRCrossIntersecting_iff]

/-- The principal star $\mathcal{S}_i := \{A \subseteq \alpha \mid i \in A\}$ centred at
$i \in \alpha$. -/
def starSet {α : Type*} [Fintype α] [DecidableEq α] (i : α) : Finset (Finset α) :=
  Finset.univ.filter (i ∈ ·)

/-- Definitional unfolding of `starSet`. -/
theorem starSet_def {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    starSet i = Finset.univ.filter (i ∈ ·) := by
  rfl

@[simp, grind =]
theorem mem_starSet {α : Type*} [Fintype α] [DecidableEq α] {i : α} {A : Finset α} :
    A ∈ starSet i ↔ i ∈ A := by
  simp [starSet_def]

/-- A family $\mathcal{A}$ is contained in the star $\mathcal{S}_i$ if and only if every member of
$\mathcal{A}$ contains $i$. -/
@[grind =]
theorem subset_starSet_iff {α : Type*} [Fintype α] [DecidableEq α] {i : α}
    {𝒜 : Finset (Finset α)} :
    𝒜 ⊆ starSet i ↔ ∀ A ∈ 𝒜, i ∈ A := by
  simp [Finset.subset_iff]

/-- Coercion of `starSet i` to `Set (Finset α)` agrees with the singleton principal upper set
`BooleanFunction.principalUpper {i}`. -/
theorem coe_starSet_eq_principalUpper {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    (starSet i : Set (Finset α)) = BooleanFunction.principalUpper {i} := by
  ext A
  simp

/-- Every star $\mathcal{S}_i$ is upward closed. -/
theorem isUpperSet_starSet {α : Type*} [Fintype α] [DecidableEq α] (i : α) :
    IsUpperSet (starSet i : Set (Finset α)) := by
  rw [coe_starSet_eq_principalUpper]
  exact BooleanFunction.isUpperSet_principalUpper {i}

/-- Every star $\mathcal{S}_i$ is $r$-wise intersecting for every $r \in \mathbb{N}$. -/
theorem isRWiseIntersecting_starSet {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) (i : α) :
    IsRWiseIntersecting r (starSet i) := by
  rw [isRWiseIntersecting_iff]
  exact fun _ hA ↦ ⟨i, fun k ↦ mem_starSet.mp (hA k)⟩

/-- A finite family $\mathcal{A}$ is a star family (`Set.IsStarFamily`) if and only if it is
contained in `starSet i` for some coordinate $i \in \alpha$. -/
theorem isStarFamily_coe_iff_exists_subset_starSet {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} :
    Set.IsStarFamily (𝒜 : Set (Finset α)) ↔ ∃ i : α, 𝒜 ⊆ starSet i := by
  rw [Set.isStarFamily_iff]
  exact exists_congr fun i ↦ (subset_starSet_iff (i := i) (𝒜 := 𝒜)).symm

private lemma map_subtype_ne_eq_erase {α : Type*} [DecidableEq α] (j : α) (B : Finset α) :
    (B.subtype (· ≠ j)).map (Function.Embedding.subtype _) = B.erase j := by
  ext x
  by_cases hxj : x = j <;> simp [hxj]

private lemma subtype_ne_insert_map_subtype {α : Type*} [DecidableEq α] (j : α)
    (A : Finset {x : α // x ≠ j}) :
    (insert j (A.map (Function.Embedding.subtype _))).subtype (· ≠ j) = A := by
  ext ⟨x, hxj⟩
  simp [hxj]

/-- Exact $\mathbf{p}$-biased measure of the star centred at $i$:
$\mu_{\mathbf{p}}(\mathcal{S}_i) = p_i$. -/
@[simp, grind =]
theorem vecBiasedMeasure_starSet {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (i : α) :
    vecBiasedMeasure p (starSet i) = p i := by
  rw [vecBiasedMeasure_eq_sum]
  have hBij : ∑ A ∈ starSet i, vecBiasedWeight p A =
      ∑ B : Finset {x : α // x ≠ i},
        vecBiasedWeight p (insert i (B.map (Function.Embedding.subtype _))) := by
    refine Finset.sum_nbij' (fun A ↦ A.subtype (· ≠ i))
      (fun B ↦ insert i (B.map (Function.Embedding.subtype _)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun B _ ↦ mem_starSet.mpr (Finset.mem_insert_self i _))
      (fun A hA ↦ by rw [map_subtype_ne_eq_erase, Finset.insert_erase (mem_starSet.mp hA)])
      (fun B _ ↦ subtype_ne_insert_map_subtype i B)
      fun A hA ↦ by rw [map_subtype_ne_eq_erase, Finset.insert_erase (mem_starSet.mp hA)]
  rw [hBij]
  simp_rw [vecBiasedWeight_insert_map_subtype_ne]
  rw [← Finset.mul_sum, sum_vecBiasedWeight_univ, mul_one]

/-- Distinct coordinates determine distinct stars. -/
theorem starSet_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (starSet (α := α)) := by
  intro i j hij
  have hi : ({i} : Finset α) ∈ starSet i := by simp
  rw [hij, mem_starSet, Finset.mem_singleton] at hi
  exact hi.symm

end IntersectingAndStars

/-! ### 3. Upsets and canonical upper-closure bridges -/

section Upset

/-- The upset (upward closure)
$\mathcal{A}^\uparrow := \{B \subseteq \alpha \mid \exists A \in \mathcal{A},\, A \subseteq B\}$
of a finite set family $\mathcal{A}$. -/
def upset {α : Type*} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    Finset (Finset α) :=
  Finset.univ.filter fun B ↦ ∃ A ∈ 𝒜, A ⊆ B

/-- Definitional unfolding of `upset`. -/
theorem upset_def {α : Type*} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    upset 𝒜 = Finset.univ.filter fun B ↦ ∃ A ∈ 𝒜, A ⊆ B := by
  rfl

@[simp, grind =]
theorem mem_upset {α : Type*} [Fintype α] [DecidableEq α] {𝒜 : Finset (Finset α)}
    {B : Finset α} :
    B ∈ upset 𝒜 ↔ ∃ A ∈ 𝒜, A ⊆ B := by
  simp [upset_def]

@[simp, grind =]
theorem upset_empty {α : Type*} [Fintype α] [DecidableEq α] :
    upset (∅ : Finset (Finset α)) = ∅ := by
  ext B
  simp

/-- Every family is contained in its upset: $\mathcal{A} \subseteq \mathcal{A}^\uparrow$. -/
theorem subset_upset {α : Type*} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    𝒜 ⊆ upset 𝒜 :=
  fun A hA ↦ mem_upset.mpr ⟨A, hA, Finset.Subset.rfl⟩

/-- Monotonicity of `upset` with respect to family inclusion. -/
theorem upset_mono {α : Type*} [Fintype α] [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h : 𝒜 ⊆ ℬ) :
    upset 𝒜 ⊆ upset ℬ := by
  intro B hB
  obtain ⟨A, hA, hAB⟩ := mem_upset.mp hB
  exact mem_upset.mpr ⟨A, h hA, hAB⟩

/-- The upset $\mathcal{A}^\uparrow$ is upward closed as a subset of $\mathcal{P}(\alpha)$. -/
theorem isUpperSet_coe_upset {α : Type*} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    IsUpperSet (upset 𝒜 : Set (Finset α)) := by
  intro B C hBC hB
  obtain ⟨A, hA, hAB⟩ := mem_upset.mp hB
  exact mem_upset.mpr ⟨A, hA, hAB.trans hBC⟩

/-- A finite set family equals its upset if and only if it is upward closed. -/
theorem upset_eq_self_iff_isUpperSet {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} :
    upset 𝒜 = 𝒜 ↔ IsUpperSet (𝒜 : Set (Finset α)) := by
  refine ⟨fun h ↦ h ▸ isUpperSet_coe_upset 𝒜, fun h ↦ Finset.Subset.antisymm (fun B hB ↦ ?_)
    (subset_upset 𝒜)⟩
  obtain ⟨A, hA, hAB⟩ := mem_upset.mp hB
  exact h hAB hA

@[simp, grind =]
theorem upset_idem {α : Type*} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α)) :
    upset (upset 𝒜) = upset 𝒜 :=
  upset_eq_self_iff_isUpperSet.mpr (isUpperSet_coe_upset 𝒜)

/-- Coercion of `upset 𝒜` agrees with `BooleanFunction.upperClosureFamily 𝒜`. -/
theorem coe_upset_eq_upperClosureFamily {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    (upset 𝒜 : Set (Finset α)) = BooleanFunction.upperClosureFamily 𝒜 := by
  ext B
  simp [BooleanFunction.mem_upperClosureFamily_iff]

/-- Coercion of `upset 𝒜` agrees with Mathlib's `upperClosure (𝒜 : Set (Finset α))`. -/
theorem coe_upset_eq_upperClosure {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    (upset 𝒜 : Set (Finset α)) = (upperClosure (𝒜 : Set (Finset α)) : Set (Finset α)) := by
  ext B
  simp [mem_upperClosure]

end Upset

end

end Papers.arxiv_2606_31075
