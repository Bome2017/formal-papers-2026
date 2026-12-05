module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Random partition
   for Tokushige's $r$-wise intersecting conjecture", arXiv:2606.31075 (v1),
   https://arxiv.org/abs/2606.31075v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2606_31075.AdditiveBound

import PaperLib.Combinatorics.Enumerative.PitmanPartition

/-!
# High-Coordinate Tail Slicing, Cross-Intersecting Slices, and the Random Partition Law

Formalization of the Section 3 setup (`\eqref{eq:slice-measure}`), Lemma 3.1,
and Lemma 3.2 of Wu and Feng's resolution of Tokushige's $r$-wise
intersecting conjecture (`arXiv:2606.31075v1`), proved under standard Lean axioms:

1. **High-coordinate and tail slicing**: for a subset $H \subseteq \alpha$ of high coordinates and
   complementary tail $T = \alpha \setminus H$ (modeled as `{x : α // x ∉ H}`), we define the tail
   sections $\mathcal{A}_B := \{C \subseteq T \mid B \cup C \in \mathcal{A}\}$ (`tailSection`),
   their tail product weights $w_B := \mu_T(\mathcal{A}_B)$ (`tailWeight`), the sliced coordinate
   probability vector `sliceProbVec` assigning a common probability `pHigh` on $H$ and `pTail` on
   $T$, and the conditioning expansion
   $\mu(\mathcal{A}) = \sum_{B \subseteq H} p^{|B|}(1 - p)^{|H| - |B|} w_B$
   (`vecBiasedMeasure_sliceProbVec`).
2. **Cross-intersecting tail sections**: whenever $B_1, \ldots, B_r \subseteq H$ have empty common
   intersection and $\mathcal{A}$ is $r$-wise intersecting, the tail sections
   $\mathcal{A}_{B_1}, \ldots, \mathcal{A}_{B_r}$ are $r$-cross-intersecting on $T$
   (`isRCrossIntersecting_tailSection`), yielding $\sum_{k=1}^r w_{B_k} \le r - 1$ when all
   tail probabilities lie in $[0, (r - 1) / r]$
   (`sum_tailWeight_le_sub_one_of_not_exists_mem`,
   `sum_tailWeight_le_sub_one_of_inf_eq_empty`, `tailWeight_empty_le_div`).
3. **Random partition law**: existence of a probability distribution on set partitions
   `Finpartition S` (realized by `Finpartition.pitmanWeight`) with block-inclusion marginal
   $t^{|D| - 1}(1 - t)^{|S| - |D|}$ for every nonempty $D \subseteq S$ whenever $1 \le |S| \le s$
   and $0 < t \le 1 / s$ (`exists_finpartition_prob_eq`).

## Main declarations

- `Papers.arxiv_2606_31075.tailSection`, `Papers.arxiv_2606_31075.tailSection_def`,
  `Papers.arxiv_2606_31075.mem_tailSection`, `Papers.arxiv_2606_31075.empty_mem_tailSection`,
  `Papers.arxiv_2606_31075.mem_of_tailSection_eq_univ`,
  `Papers.arxiv_2606_31075.subtype_notMem_mem_tailSection`,
  `Papers.arxiv_2606_31075.tailSection_mono`,
  `Papers.arxiv_2606_31075.tailSection_mono_of_isUpperSet`
- `Papers.arxiv_2606_31075.tailWeight`, `Papers.arxiv_2606_31075.tailWeight_def`,
  `Papers.arxiv_2606_31075.tailWeight_nonneg`, `Papers.arxiv_2606_31075.tailWeight_le_one`,
  `Papers.arxiv_2606_31075.tailWeight_mono`,
  `Papers.arxiv_2606_31075.tailWeight_eq_zero_of_tailSection_eq_empty`,
  `Papers.arxiv_2606_31075.tailWeight_eq_one_iff_tailSection_eq_univ`
- `Papers.arxiv_2606_31075.sliceProbVec`, `Papers.arxiv_2606_31075.sliceProbVec_def`,
  `Papers.arxiv_2606_31075.sliceProbVec_of_mem`,
  `Papers.arxiv_2606_31075.sliceProbVec_of_notMem`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_sliceProbVec`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_le_sliceProbVec_of_isUpperSet`
- `Papers.arxiv_2606_31075.isRCrossIntersecting_tailSection`,
  `Papers.arxiv_2606_31075.sum_tailWeight_le_sub_one_of_not_exists_mem`,
  `Papers.arxiv_2606_31075.sum_tailWeight_le_sub_one_of_inf_eq_empty`,
  `Papers.arxiv_2606_31075.tailWeight_empty_le_div`
- `Papers.arxiv_2606_31075.exists_finpartition_prob_eq`,
  `Papers.arxiv_2606_31075.sum_powerset_pow_mul_pow`

## Source correspondence

`Tokushige_srwise.tex` (`arXiv:2606.31075v1`, Section 3):
- Section 3 setup and `\eqref{eq:slice-measure}` (lines 242–258): `tailSection`, `tailWeight`,
  `sliceProbVec`, `vecBiasedMeasure_sliceProbVec`.
- Section 3, Lemma 3.1 (`\label{lem:slice}`, lines 260–275):
  `isRCrossIntersecting_tailSection`, `sum_tailWeight_le_sub_one_of_not_exists_mem`,
  `sum_tailWeight_le_sub_one_of_inf_eq_empty`, `tailWeight_empty_le_div`.
- Section 3, Lemma 3.2 (`\label{lem:partition}`, lines 280–335):
  `exists_finpartition_prob_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31075

open scoped Finset

noncomputable section

/-! ### 1. High/tail slicing and the slice measure decomposition -/

section TailSlicing

/-- The tail section $\mathcal{A}_B := \{C \subseteq \alpha \setminus H \mid B \cup C \in
\mathcal{A}\}$ of a finite set family $\mathcal{A}$ at $B \subseteq \alpha$, realized on the
complement subtype `{x : α // x ∉ H}`. -/
def tailSection {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α)
    (𝒜 : Finset (Finset α)) (B : Finset α) : Finset (Finset {x : α // x ∉ H}) :=
  Finset.univ.filter fun C ↦ B ∪ C.map (Function.Embedding.subtype _) ∈ 𝒜

/-- Definitional unfolding of `tailSection`. -/
theorem tailSection_def {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α)
    (𝒜 : Finset (Finset α)) (B : Finset α) :
    tailSection H 𝒜 B =
      Finset.univ.filter fun C ↦ B ∪ C.map (Function.Embedding.subtype _) ∈ 𝒜 := by
  rfl

@[simp, grind =]
theorem mem_tailSection {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} {B : Finset α} {C : Finset {x : α // x ∉ H}} :
    C ∈ tailSection H 𝒜 B ↔ B ∪ C.map (Function.Embedding.subtype _) ∈ 𝒜 := by
  simp [tailSection_def]

/-- The empty tail subset belongs to `tailSection H 𝒜 B` if and only if `B ∈ 𝒜`. -/
@[grind =]
theorem empty_mem_tailSection {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} {B : Finset α} :
    ∅ ∈ tailSection H 𝒜 B ↔ B ∈ 𝒜 := by
  simp

@[simp, grind =]
theorem tailSection_empty {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) (B : Finset α) :
    tailSection H (∅ : Finset (Finset α)) B = ∅ := by
  ext C
  simp

@[simp, grind =]
theorem tailSection_univ {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) (B : Finset α) :
    tailSection H (Finset.univ : Finset (Finset α)) B = Finset.univ := by
  ext C
  simp

/-- If the tail section $\mathcal{A}_B$ is the full tail cube, then $B$ itself belongs to
$\mathcal{A}$. -/
theorem mem_of_tailSection_eq_univ {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} {B : Finset α} (h : tailSection H 𝒜 B = Finset.univ) :
    B ∈ 𝒜 := by
  rw [← empty_mem_tailSection (H := H), h]
  exact Finset.mem_univ _

private lemma inter_union_map_subtype_notMem {α : Type*} [DecidableEq α] (H A : Finset α) :
    (A ∩ H) ∪ (A.subtype (· ∉ H)).map (Function.Embedding.subtype _) = A := by
  ext x
  by_cases hx : x ∈ H <;> simp [hx]

private lemma union_map_subtype_notMem_inter {α : Type*} [DecidableEq α] {H B : Finset α}
    (hBH : B ⊆ H) (C : Finset {x : α // x ∉ H}) :
    (B ∪ C.map (Function.Embedding.subtype _)) ∩ H = B := by
  ext x
  by_cases hx : x ∈ H
  · simp [hx]
  · simp [hx, show x ∉ B from fun hB ↦ hx (hBH hB)]

private lemma subtype_notMem_union_map_subtype {α : Type*} [DecidableEq α] {H B : Finset α}
    (hBH : B ⊆ H) (C : Finset {x : α // x ∉ H}) :
    (B ∪ C.map (Function.Embedding.subtype _)).subtype (· ∉ H) = C := by
  ext ⟨x, hx⟩
  simp [hx, show x ∉ B from fun hB ↦ hx (hBH hB)]

/-- Every set $A \in \mathcal{A}$ decomposes into its high part $A \cap H$ and its tail restriction
$A \setminus H \in \mathcal{A}_{A \cap H}$. -/
theorem subtype_notMem_mem_tailSection {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} {A : Finset α} (hA : A ∈ 𝒜) :
    A.subtype (· ∉ H) ∈ tailSection H 𝒜 (A ∩ H) := by
  rw [mem_tailSection, inter_union_map_subtype_notMem]
  exact hA

/-- Monotonicity of `tailSection` in the ambient set family $\mathcal{A}$. -/
theorem tailSection_mono {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) (B : Finset α) :
    tailSection H 𝒜 B ⊆ tailSection H ℬ B :=
  fun _ hC ↦ mem_tailSection.mpr (h (mem_tailSection.mp hC))

/-- For an upward-closed family $\mathcal{A}$, the tail sections $\mathcal{A}_B$ are monotone in
$B$. -/
theorem tailSection_mono_of_isUpperSet {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α}
    {𝒜 : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) {B₁ B₂ : Finset α}
    (hB : B₁ ⊆ B₂) :
    tailSection H 𝒜 B₁ ⊆ tailSection H 𝒜 B₂ :=
  fun _ hC ↦ mem_tailSection.mpr
    (h𝒜 (Finset.union_subset_union_left hB) (mem_tailSection.mp hC))

/-- The tail product measure $w_B := \mu_T(\mathcal{A}_B)$ of the tail section $\mathcal{A}_B$
with respect to coordinate probabilities `pTail` on $\alpha \setminus H$. -/
def tailWeight {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) (pTail : α → ℝ)
    (𝒜 : Finset (Finset α)) (B : Finset α) : ℝ :=
  vecBiasedMeasure (fun x : {x : α // x ∉ H} ↦ pTail x.1) (tailSection H 𝒜 B)

/-- Definitional unfolding of `tailWeight`. -/
theorem tailWeight_def {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) (pTail : α → ℝ)
    (𝒜 : Finset (Finset α)) (B : Finset α) :
    tailWeight H pTail 𝒜 B =
      vecBiasedMeasure (fun x : {x : α // x ∉ H} ↦ pTail x.1) (tailSection H 𝒜 B) := by
  rfl

@[simp, grind =]
theorem tailWeight_empty {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) (pTail : α → ℝ)
    (B : Finset α) :
    tailWeight H pTail (∅ : Finset (Finset α)) B = 0 := by
  simp [tailWeight_def]

@[simp, grind =]
theorem tailWeight_univ {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α) (pTail : α → ℝ)
    (B : Finset α) :
    tailWeight H pTail (Finset.univ : Finset (Finset α)) B = 1 := by
  simp [tailWeight_def]

/-- Nonnegativity of `tailWeight` when all tail probabilities lie in $[0, 1]$. -/
theorem tailWeight_nonneg {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α} {pTail : α → ℝ}
    (hp : ∀ i ∉ H, pTail i ∈ Set.Icc 0 1) (𝒜 : Finset (Finset α)) (B : Finset α) :
    0 ≤ tailWeight H pTail 𝒜 B := by
  rw [tailWeight_def]
  exact vecBiasedMeasure_nonneg (fun x ↦ hp x.1 x.2) (tailSection H 𝒜 B)

/-- Upper bound $w_B \le 1$ on `tailWeight` when all tail probabilities lie in $[0, 1]$. -/
theorem tailWeight_le_one {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α} {pTail : α → ℝ}
    (hp : ∀ i ∉ H, pTail i ∈ Set.Icc 0 1) (𝒜 : Finset (Finset α)) (B : Finset α) :
    tailWeight H pTail 𝒜 B ≤ 1 := by
  rw [tailWeight_def]
  exact vecBiasedMeasure_le_one (fun x ↦ hp x.1 x.2) (tailSection H 𝒜 B)

/-- Family-inclusion monotonicity of `tailWeight` when all tail probabilities lie in $[0, 1]$. -/
theorem tailWeight_mono {α : Type*} [Fintype α] [DecidableEq α] {H : Finset α} {pTail : α → ℝ}
    (hp : ∀ i ∉ H, pTail i ∈ Set.Icc 0 1) {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ)
    (B : Finset α) :
    tailWeight H pTail 𝒜 B ≤ tailWeight H pTail ℬ B := by
  rw [tailWeight_def, tailWeight_def]
  exact vecBiasedMeasure_mono (fun x ↦ hp x.1 x.2) (tailSection_mono h B)

/-- An empty tail section $\mathcal{A}_B = \emptyset$ has zero tail weight $w_B = 0$. -/
theorem tailWeight_eq_zero_of_tailSection_eq_empty {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset α} (pTail : α → ℝ) {𝒜 : Finset (Finset α)} {B : Finset α}
    (h : tailSection H 𝒜 B = ∅) :
    tailWeight H pTail 𝒜 B = 0 := by
  rw [tailWeight_def, h, vecBiasedMeasure_empty]

/-- When all tail probabilities lie strictly in $(0, 1)$, the tail weight satisfies $w_B = 1$ if
and only if the tail section $\mathcal{A}_B$ equals the full tail cube. -/
theorem tailWeight_eq_one_iff_tailSection_eq_univ {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset α} {pTail : α → ℝ} (hp : ∀ i ∉ H, pTail i ∈ Set.Ioo 0 1)
    {𝒜 : Finset (Finset α)} {B : Finset α} :
    tailWeight H pTail 𝒜 B = 1 ↔ tailSection H 𝒜 B = Finset.univ := by
  rw [tailWeight_def]
  refine ⟨fun h ↦ eq_of_subset_of_vecBiasedMeasure_eq (fun x ↦ hp x.1 x.2)
    (Finset.subset_univ _) (h.trans (vecBiasedMeasure_univ _).symm), fun h ↦ ?_⟩
  rw [h, vecBiasedMeasure_univ]

/-- Sliced coordinate probability vector assigning `pHigh` to coordinates in $H$ and `pTail i` to
coordinates $i \notin H$. -/
def sliceProbVec {α : Type*} [DecidableEq α] (H : Finset α) (pHigh : ℝ) (pTail : α → ℝ)
    (i : α) : ℝ :=
  if i ∈ H then pHigh else pTail i

/-- Definitional unfolding of `sliceProbVec`. -/
theorem sliceProbVec_def {α : Type*} [DecidableEq α] (H : Finset α) (pHigh : ℝ) (pTail : α → ℝ)
    (i : α) :
    sliceProbVec H pHigh pTail i = if i ∈ H then pHigh else pTail i := by
  rfl

@[simp, grind =]
theorem sliceProbVec_of_mem {α : Type*} [DecidableEq α] {H : Finset α} (pHigh : ℝ) (pTail : α → ℝ)
    {i : α} (hi : i ∈ H) :
    sliceProbVec H pHigh pTail i = pHigh := by
  simp [sliceProbVec_def, hi]

@[simp, grind =]
theorem sliceProbVec_of_notMem {α : Type*} [DecidableEq α] {H : Finset α} (pHigh : ℝ)
    (pTail : α → ℝ) {i : α} (hi : i ∉ H) :
    sliceProbVec H pHigh pTail i = pTail i := by
  simp [sliceProbVec_def, hi]

@[simp, grind =]
theorem sliceProbVec_empty {α : Type*} [DecidableEq α] (pHigh : ℝ) (pTail : α → ℝ) :
    sliceProbVec (∅ : Finset α) pHigh pTail = pTail := by
  ext i
  simp

private lemma vecBiasedWeight_sliceProbVec_union_map_subtype {α : Type*} [Fintype α]
    [DecidableEq α] (H : Finset α) (pHigh : ℝ) (pTail : α → ℝ) {B : Finset α} (hBH : B ⊆ H)
    (C : Finset {x : α // x ∉ H}) :
    vecBiasedWeight (sliceProbVec H pHigh pTail)
        (B ∪ C.map (Function.Embedding.subtype _)) =
      pHigh ^ #B * (1 - pHigh) ^ (#H - #B) *
        vecBiasedWeight (fun x : {x : α // x ∉ H} ↦ pTail x.1) C := by
  rw [vecBiasedWeight_eq_prod_ite, vecBiasedWeight_eq_prod_ite,
    ← Finset.prod_sdiff (Finset.subset_univ H), mul_comm]
  congr 1
  · have hHigh :
        (∏ i ∈ H,
          if i ∈ B ∪ C.map (Function.Embedding.subtype _) then sliceProbVec H pHigh pTail i
          else 1 - sliceProbVec H pHigh pTail i) =
          ∏ i ∈ H, if i ∈ B then pHigh else 1 - pHigh := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiC : i ∉ C.map (Function.Embedding.subtype _) := by simp [hi]
      simp [hi, hiC]
    rw [hHigh, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show H.filter (· ∈ B) = B by ext x; simpa using @hBH x,
      show H.filter (· ∉ B) = H \ B by ext x; simp [Finset.mem_sdiff],
      Finset.card_sdiff_of_subset hBH]
  · symm
    refine Finset.prod_bij (fun (x : {x : α // x ∉ H}) _ ↦ x.1)
      (fun x _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_sdiff.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      fun x _ ↦ ?_
    have hxB : x.1 ∉ B := fun hB ↦ x.2 (hBH hB)
    simp [x.2, hxB]

/-- Conditioning decomposition of `vecBiasedMeasure` over high-coordinate slices $B \subseteq H$:
$\mu(\mathcal{A}) = \sum_{B \subseteq H} p^{|B|} (1 - p)^{|H| - |B|} w_B$. -/
theorem vecBiasedMeasure_sliceProbVec {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α)
    (pHigh : ℝ) (pTail : α → ℝ) (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure (sliceProbVec H pHigh pTail) 𝒜 =
      ∑ B ∈ H.powerset, pHigh ^ #B * (1 - pHigh) ^ (#H - #B) * tailWeight H pTail 𝒜 B := by
  simp_rw [tailWeight_def, vecBiasedMeasure_eq_sum, Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun A ↦ (⟨A ∩ H, A.subtype (· ∉ H)⟩ : Σ _ : Finset α, Finset {x : α // x ∉ H}))
    (fun p ↦ p.1 ∪ p.2.map (Function.Embedding.subtype _))
    (fun A hA ↦ Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      mem_tailSection.mpr (by rwa [inter_union_map_subtype_notMem])⟩)
    (fun p hp ↦ mem_tailSection.mp (Finset.mem_sigma.mp hp).2)
    (fun A _ ↦ inter_union_map_subtype_notMem H A)
    (fun ⟨B, C⟩ hp ↦ by
      have hBH : B ⊆ H := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).1
      exact Sigma.ext (union_map_subtype_notMem_inter hBH C)
        (heq_of_eq (subtype_notMem_union_map_subtype hBH C)))
    fun A _ ↦ by
      have hSub : A ∩ H ⊆ H := Finset.inter_subset_right
      rw [← vecBiasedWeight_sliceProbVec_union_map_subtype H pHigh pTail hSub,
        inter_union_map_subtype_notMem]

/-- Raising all coordinates in $H$ to `pHigh` via `sliceProbVec` cannot decrease
$\mu_{\mathbf{p}}(\mathcal{A})$ when $\mathcal{A}$ is upward closed and all probabilities lie in
$[0, 1]$. -/
theorem vecBiasedMeasure_le_sliceProbVec_of_isUpperSet {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset α} {pHigh : ℝ} {p : α → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hpHigh : pHigh ∈ Set.Icc 0 1) (hle : ∀ i ∈ H, p i ≤ pHigh) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure (sliceProbVec H pHigh p) 𝒜 := by
  refine vecBiasedMeasure_mono_prob_of_isUpperSet hp (fun i ↦ ?_) (fun i ↦ ?_) h𝒜
  · by_cases hi : i ∈ H <;> simp [hi, hpHigh, hp i]
  · by_cases hi : i ∈ H
    · simp [hi, hle i hi]
    · simp [hi]

end TailSlicing

/-! ### 2. Cross-intersecting tail sections and additive tail-weight bounds -/

section TailCrossIntersecting

/-- If $\mathcal{A}$ is $r$-wise intersecting and $B_1, \ldots, B_r \subseteq H$ have empty common
intersection, then the tail sections $\mathcal{A}_{B_1}, \ldots, \mathcal{A}_{B_r}$ are
$r$-cross-intersecting on $\alpha \setminus H$. -/
theorem isRCrossIntersecting_tailSection {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {H : Finset α} {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜)
    {B : Fin r → Finset α} (hBH : ∀ k, B k ⊆ H) (hdisj : ¬ ∃ x : α, ∀ k, x ∈ B k) :
    IsRCrossIntersecting (fun k ↦ tailSection H 𝒜 (B k)) := by
  rw [isRCrossIntersecting_iff]
  intro C hC
  obtain ⟨x, hx⟩ := (isRWiseIntersecting_iff.mp h𝒜)
    (fun k ↦ B k ∪ (C k).map (Function.Embedding.subtype _))
    fun k ↦ mem_tailSection.mp (hC k)
  have hNotAllB : ¬ ∀ k, x ∈ B k := fun hAll ↦ hdisj ⟨x, hAll⟩
  push Not at hNotAllB
  obtain ⟨k₀, hk₀⟩ := hNotAllB
  have hxMap₀ : x ∈ (C k₀).map (Function.Embedding.subtype _) :=
    (Finset.mem_union.mp (hx k₀)).resolve_left hk₀
  obtain ⟨⟨y, hyH⟩, _, rfl⟩ := Finset.mem_map.mp hxMap₀
  refine ⟨⟨y, hyH⟩, fun k ↦ ?_⟩
  have hyNotB : y ∉ B k := fun hyB ↦ hyH (hBH k hyB)
  have hyMap : y ∈ (C k).map (Function.Embedding.subtype _) :=
    (Finset.mem_union.mp (hx k)).resolve_left hyNotB
  obtain ⟨z, hzC, hzy⟩ := Finset.mem_map.mp hyMap
  have hzy' : z = ⟨y, hyH⟩ := Subtype.ext hzy
  exact hzy' ▸ hzC

/-- **Tail slice additive bound**: if $r \ge 2$, every tail coordinate $i \notin H$ satisfies
$0 \le p_i \le (r - 1) / r$, $\mathcal{A}$ is $r$-wise intersecting, and
$B_1, \ldots, B_r \subseteq H$ share no common element, then
$\sum_{k=1}^r w_{B_k} \le r - 1$. -/
theorem sum_tailWeight_le_sub_one_of_not_exists_mem {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {H : Finset α} {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) {B : Fin r → Finset α} (hBH : ∀ k, B k ⊆ H)
    (hdisj : ¬ ∃ x : α, ∀ k, x ∈ B k) :
    ∑ k : Fin r, tailWeight H pTail 𝒜 (B k) ≤ (r : ℝ) - 1 := by
  simp_rw [tailWeight_def]
  exact sum_vecBiasedMeasure_le_sub_one_of_isRCrossIntersecting hr
    (p := fun x : {x : α // x ∉ H} ↦ pTail x.1)
    (fun x ↦ hp0 x.1 x.2) (fun x ↦ hpr x.1 x.2)
    (isRCrossIntersecting_tailSection h𝒜 hBH hdisj)

/-- Lattice-infimum formulation of the tail slice additive bound: if $r \ge 2$, every tail
coordinate $i \notin H$ satisfies $0 \le p_i \le (r - 1) / r$, $\mathcal{A}$ is $r$-wise
intersecting, $B_1, \ldots, B_r \subseteq H$, and $\bigcap_{k=1}^r B_k = \emptyset$, then
$\sum_{k=1}^r w_{B_k} \le r - 1$. -/
theorem sum_tailWeight_le_sub_one_of_inf_eq_empty {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {H : Finset α} {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) {B : Fin r → Finset α} (hBH : ∀ k, B k ⊆ H)
    (hdisj : Finset.univ.inf B = ∅) :
    ∑ k : Fin r, tailWeight H pTail 𝒜 (B k) ≤ (r : ℝ) - 1 := by
  refine sum_tailWeight_le_sub_one_of_not_exists_mem hr hp0 hpr h𝒜 hBH ?_
  rintro ⟨x, hx⟩
  have hxMem : x ∈ Finset.univ.inf B := Finset.mem_inf.mpr fun k _ ↦ hx k
  rw [hdisj] at hxMem
  exact Finset.notMem_empty x hxMem

/-- Upper bound $w_\emptyset \le (r - 1) / r$ on the empty-slice tail weight when $r \ge 2$, all
tail probabilities lie in $[0, (r - 1) / r]$, and $\mathcal{A}$ is $r$-wise intersecting. -/
theorem tailWeight_empty_le_div {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset α} {pTail : α → ℝ} (hp0 : ∀ i ∉ H, 0 ≤ pTail i)
    (hpr : ∀ i ∉ H, pTail i ≤ (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    tailWeight H pTail 𝒜 ∅ ≤ (r - 1 : ℝ) / r := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hSum := sum_tailWeight_le_sub_one_of_not_exists_mem hr hp0 hpr h𝒜
    (B := fun _ : Fin r ↦ ∅) (fun _ ↦ Finset.empty_subset H)
    (by rintro ⟨x, hx⟩; exact Finset.notMem_empty x (hx ⟨0, by omega⟩))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  exact (le_div_iff₀ hr0).mpr (by linarith)

end TailCrossIntersecting

/-! ### 3. Random partition law and powerset binomial identity -/

section PartitionLaw

/-- **Partition law**: for every finite set $S$ with $1 \le |S| \le s$ and real parameter
$0 < t \le 1 / s$, there exists a probability distribution $P$ on `Finpartition S` such that for
every nonempty subset $D \subseteq S$, the probability that $D$ appears as a block of the random
partition equals $t^{|D| - 1} (1 - t)^{|S| - |D|}$. -/
theorem exists_finpartition_prob_eq {α : Type*} [DecidableEq α] {S : Finset α} {s : ℕ} {t : ℝ}
    (hS1 : 1 ≤ #S) (hSs : #S ≤ s) (ht0 : 0 < t) (hts : t ≤ 1 / (s : ℝ)) :
    ∃ P : Finpartition S → ℝ,
      (∀ π, 0 ≤ P π) ∧
      (∑ π : Finpartition S, P π = 1) ∧
      ∀ D ⊆ S, D.Nonempty →
        ∑ π ∈ Finset.univ.filter (fun π : Finpartition S ↦ D ∈ π.parts), P π =
          t ^ (#D - 1) * (1 - t) ^ (#S - #D) :=
  ⟨Finpartition.pitmanWeight t,
    Finpartition.pitmanWeight_nonneg (hS1.trans hSs) hSs ht0.le hts,
    Finpartition.sum_pitmanWeight_eq_one (Finset.card_pos.mp hS1) t,
    fun _ hDS hD ↦ Finpartition.sum_pitmanWeight_filter_mem_parts hDS hD t⟩

/-- Binomial powersum identity $\sum_{B \subseteq S} a^{|B|} b^{|S| - |B|} = (a + b)^{|S|}$ over
subsets of a finite set $S$. -/
theorem sum_powerset_pow_mul_pow {α : Type*} (S : Finset α) (a b : ℝ) :
    ∑ B ∈ S.powerset, a ^ #B * b ^ (#S - #B) = (a + b) ^ #S := by
  classical
  have h := Finset.prod_add (fun _ : α ↦ a) (fun _ : α ↦ b) S
  rw [Finset.prod_const] at h
  rw [h]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB)]

end PartitionLaw

end

end Papers.arxiv_2606_31075
