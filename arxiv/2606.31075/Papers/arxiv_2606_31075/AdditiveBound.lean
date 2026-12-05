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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2606_31075.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

/-!
# Coordinate Slices, Probability Monotonicity, and the Critical Additive Bound

Formalization of Section 2 of Wu and Feng's resolution of Tokushige's $r$-wise
intersecting conjecture (`arXiv:2606.31075v1`), proved under standard Lean axioms:

1. **Upset preservation and coordinate slices**: upsets preserve the $r$-wise intersecting
   property (`IsRWiseIntersecting.upset`) without decreasing $\mathbf{p}$-biased measure
   (`vecBiasedMeasure_le_upset`). Conditioning on coordinate $j$ via `coordSliceZero` and
   `coordSliceOne` yields
   $\mu_{\mathbf{p}}(\mathcal{A}) = (1 - p_j)\mu_{\mathbf{p}_{-j}}(\mathcal{A}_0)
   + p_j \mu_{\mathbf{p}_{-j}}(\mathcal{A}_1)$ (`vecBiasedMeasure_eq_coordSlice`).
2. **Derivative and coordinate monotonicity for upper sets**: for upward-closed $\mathcal{A}$,
   $\mathcal{A}_0 \subseteq \mathcal{A}_1$ (`coordSliceZero_subset_coordSliceOne`), the partial
   derivative of $\mu_{\mathbf{p}}(\mathcal{A})$ with respect to $p_j$ equals
   $\mu_{\mathbf{p}_{-j}}(\mathcal{A}_1 \setminus \mathcal{A}_0) \ge 0$
   (`hasDerivAt_vecBiasedMeasure_update_of_isUpperSet`), vanishing if and only if
   $\mathcal{A}_0 = \mathcal{A}_1$ when all other coordinates lie in $(0, 1)$, yielding both
   multi-coordinate monotonicity (`vecBiasedMeasure_mono_prob_of_isUpperSet`) and the strict
   coordinate-increase criterion (`vecBiasedMeasure_lt_update_iff_coordSlice_ne`).
3. **Critical additive bound**: the $(r + 1)$-point product coupling establishing
   $\sum_{i=1}^r \mu_{\mathbf{p}}(\mathcal{F}_i) \le r - 1$ for every $r$-cross-intersecting
   tuple whenever $r \ge 2$ and $0 \le p_j \le (r - 1) / r$ for every coordinate $j$
   (`sum_vecBiasedMeasure_le_sub_one_of_isRCrossIntersecting`), together with the single-family
   bound $\mu_{\mathbf{p}}(\mathcal{A}) \le (r - 1) / r$
   (`vecBiasedMeasure_le_div_of_isRWiseIntersecting`).

## Main declarations

- `Papers.arxiv_2606_31075.IsRWiseIntersecting.upset`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_le_upset`
- `Papers.arxiv_2606_31075.coordSliceZero`, `Papers.arxiv_2606_31075.coordSliceOne`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_eq_coordSlice`,
  `Papers.arxiv_2606_31075.coordSliceZero_subset_coordSliceOne`,
  `Papers.arxiv_2606_31075.hasDerivAt_vecBiasedMeasure_update`,
  `Papers.arxiv_2606_31075.hasDerivAt_vecBiasedMeasure_update_of_isUpperSet`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_update_sub`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_le_update_of_isUpperSet`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_mono_prob_of_isUpperSet`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_lt_update_iff_coordSlice_ne`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_update_eq_iff_coordSlice_eq`,
  `Papers.arxiv_2606_31075.coordSliceZero_eq_coordSliceOne_iff`
- `Papers.arxiv_2606_31075.sum_vecBiasedMeasure_le_sub_one_of_isRCrossIntersecting`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_le_div_of_isRWiseIntersecting`

## Source correspondence

`Tokushige_srwise.tex` (`arXiv:2606.31075v1`, Section 2):
- Lemma 2.1 (`\label{lem:monotone}`, lines 141–173): `IsRWiseIntersecting.upset`,
  `vecBiasedMeasure_le_upset`, `coordSliceZero`, `coordSliceOne`,
  `vecBiasedMeasure_eq_coordSlice`, `coordSliceZero_subset_coordSliceOne`,
  `hasDerivAt_vecBiasedMeasure_update_of_isUpperSet`, `vecBiasedMeasure_update_sub`,
  `vecBiasedMeasure_le_update_of_isUpperSet`, `vecBiasedMeasure_mono_prob_of_isUpperSet`,
  `vecBiasedMeasure_lt_update_iff_coordSlice_ne`,
  `vecBiasedMeasure_update_eq_iff_coordSlice_eq`.
- Lemma 2.2 (`\label{lem:additive}`, lines 180–231):
  `sum_vecBiasedMeasure_le_sub_one_of_isRCrossIntersecting`,
  `vecBiasedMeasure_le_div_of_isRWiseIntersecting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31075

open scoped Finset

noncomputable section

/-! ### 1. Coordinate slices, partial derivatives, and monotonicity -/

section CoordinateSlices

private lemma map_subtype_ne_eq_erase {α : Type*} [DecidableEq α] (j : α) (B : Finset α) :
    (B.subtype (· ≠ j)).map (Function.Embedding.subtype _) = B.erase j := by
  ext x
  by_cases hxj : x = j <;> simp [hxj]

private lemma subtype_ne_map_subtype {α : Type*} [DecidableEq α] (j : α)
    (A : Finset {x : α // x ≠ j}) :
    (A.map (Function.Embedding.subtype _)).subtype (· ≠ j) = A := by
  ext ⟨x, hxj⟩
  simp [hxj]

private lemma subtype_ne_insert_map_subtype {α : Type*} [DecidableEq α] (j : α)
    (A : Finset {x : α // x ≠ j}) :
    (insert j (A.map (Function.Embedding.subtype _))).subtype (· ≠ j) = A := by
  ext ⟨x, hxj⟩
  simp [hxj]

/-- If $\mathcal{A}$ is $r$-wise intersecting, then its upset $\mathcal{A}^\uparrow$ is also
$r$-wise intersecting. -/
theorem IsRWiseIntersecting.upset {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {𝒜 : Finset (Finset α)} (h : IsRWiseIntersecting r 𝒜) :
    IsRWiseIntersecting r (upset 𝒜) := by
  rw [isRWiseIntersecting_iff] at h ⊢
  intro B hB
  choose A hA𝒜 hAB using fun k ↦ mem_upset.mp (hB k)
  obtain ⟨x, hx⟩ := h A hA𝒜
  exact ⟨x, fun k ↦ hAB k (hx k)⟩

/-- Passing from $\mathcal{A}$ to its upset $\mathcal{A}^\uparrow$ does not decrease
$\mu_{\mathbf{p}}$ whenever $p_i \in [0, 1]$ for all $i$. -/
theorem vecBiasedMeasure_le_upset {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure p (upset 𝒜) :=
  vecBiasedMeasure_mono hp (subset_upset 𝒜)

/-- Lower $j$-coordinate slice
$\mathcal{A}_0 := \{A \subseteq \alpha \setminus \{j\} \mid A \in \mathcal{A}\}$ realized on the
complement subtype `{x : α // x ≠ j}`. -/
def coordSliceZero {α : Type*} [Fintype α] [DecidableEq α] (j : α) (𝒜 : Finset (Finset α)) :
    Finset (Finset {x : α // x ≠ j}) :=
  Finset.univ.filter fun A ↦ A.map (Function.Embedding.subtype _) ∈ 𝒜

/-- Definitional unfolding of `coordSliceZero`. -/
theorem coordSliceZero_def {α : Type*} [Fintype α] [DecidableEq α] (j : α)
    (𝒜 : Finset (Finset α)) :
    coordSliceZero j 𝒜 =
      Finset.univ.filter fun A ↦ A.map (Function.Embedding.subtype _) ∈ 𝒜 := by
  rfl

@[simp, grind =]
theorem mem_coordSliceZero {α : Type*} [Fintype α] [DecidableEq α] {j : α}
    {𝒜 : Finset (Finset α)} {A : Finset {x : α // x ≠ j}} :
    A ∈ coordSliceZero j 𝒜 ↔ A.map (Function.Embedding.subtype _) ∈ 𝒜 := by
  simp [coordSliceZero_def]

/-- Upper $j$-coordinate slice
$\mathcal{A}_1 := \{A \subseteq \alpha \setminus \{j\} \mid A \cup \{j\} \in \mathcal{A}\}$
realized on the complement subtype `{x : α // x ≠ j}`. -/
def coordSliceOne {α : Type*} [Fintype α] [DecidableEq α] (j : α) (𝒜 : Finset (Finset α)) :
    Finset (Finset {x : α // x ≠ j}) :=
  Finset.univ.filter fun A ↦ insert j (A.map (Function.Embedding.subtype _)) ∈ 𝒜

/-- Definitional unfolding of `coordSliceOne`. -/
theorem coordSliceOne_def {α : Type*} [Fintype α] [DecidableEq α] (j : α)
    (𝒜 : Finset (Finset α)) :
    coordSliceOne j 𝒜 =
      Finset.univ.filter fun A ↦ insert j (A.map (Function.Embedding.subtype _)) ∈ 𝒜 := by
  rfl

@[simp, grind =]
theorem mem_coordSliceOne {α : Type*} [Fintype α] [DecidableEq α] {j : α}
    {𝒜 : Finset (Finset α)} {A : Finset {x : α // x ≠ j}} :
    A ∈ coordSliceOne j 𝒜 ↔ insert j (A.map (Function.Embedding.subtype _)) ∈ 𝒜 := by
  simp [coordSliceOne_def]

/-- Conditioning decomposition of `vecBiasedMeasure` along coordinate $j$:
$\mu_{\mathbf{p}}(\mathcal{A}) = (1 - p_j)\mu_{\mathbf{p}_{-j}}(\mathcal{A}_0)
+ p_j \mu_{\mathbf{p}_{-j}}(\mathcal{A}_1)$. -/
theorem vecBiasedMeasure_eq_coordSlice {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (j : α) (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure p 𝒜 =
      (1 - p j) * vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceZero j 𝒜) +
        p j * vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceOne j 𝒜) := by
  rw [vecBiasedMeasure_eq_sum, ← Finset.sum_filter_add_sum_filter_not 𝒜 (j ∈ ·), add_comm]
  congr 1
  · rw [vecBiasedMeasure_eq_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (fun B ↦ B.subtype (· ≠ j))
      (fun A ↦ A.map (Function.Embedding.subtype _))
      (fun B hB ↦ ?_)
      (fun A hA ↦ Finset.mem_filter.mpr ⟨mem_coordSliceZero.mp hA, by simp⟩)
      (fun B hB ↦ by
        rw [map_subtype_ne_eq_erase, Finset.erase_eq_of_notMem (Finset.mem_filter.mp hB).2])
      (fun A _ ↦ subtype_ne_map_subtype j A)
      fun B hB ↦ ?_
    · rw [Finset.mem_filter] at hB
      rw [mem_coordSliceZero, map_subtype_ne_eq_erase, Finset.erase_eq_of_notMem hB.2]
      exact hB.1
    · rw [Finset.mem_filter] at hB
      rw [← vecBiasedWeight_map_subtype_ne, map_subtype_ne_eq_erase,
        Finset.erase_eq_of_notMem hB.2]
  · rw [vecBiasedMeasure_eq_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (fun B ↦ B.subtype (· ≠ j))
      (fun A ↦ insert j (A.map (Function.Embedding.subtype _)))
      (fun B hB ↦ ?_)
      (fun A hA ↦ Finset.mem_filter.mpr ⟨mem_coordSliceOne.mp hA, Finset.mem_insert_self j _⟩)
      (fun B hB ↦ by
        rw [map_subtype_ne_eq_erase, Finset.insert_erase (Finset.mem_filter.mp hB).2])
      (fun A _ ↦ subtype_ne_insert_map_subtype j A)
      fun B hB ↦ ?_
    · rw [Finset.mem_filter] at hB
      rw [mem_coordSliceOne, map_subtype_ne_eq_erase, Finset.insert_erase hB.2]
      exact hB.1
    · rw [Finset.mem_filter] at hB
      rw [← vecBiasedWeight_insert_map_subtype_ne, map_subtype_ne_eq_erase,
        Finset.insert_erase hB.2]

/-- For an upward-closed family $\mathcal{A}$, the $j$-coordinate slices satisfy
$\mathcal{A}_0 \subseteq \mathcal{A}_1$. -/
theorem coordSliceZero_subset_coordSliceOne {α : Type*} [Fintype α] [DecidableEq α] (j : α)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    coordSliceZero j 𝒜 ⊆ coordSliceOne j 𝒜 :=
  fun _ hA ↦ mem_coordSliceOne.mpr (h𝒜 (Finset.subset_insert j _) (mem_coordSliceZero.mp hA))

/-- Partial derivative of $\mu_{\mathbf{p}}(\mathcal{A})$ with respect to coordinate probability
$p_j$: $\frac{\partial}{\partial p_j} \mu_{\mathbf{p}}(\mathcal{A}) =
\mu_{\mathbf{p}_{-j}}(\mathcal{A}_1) - \mu_{\mathbf{p}_{-j}}(\mathcal{A}_0)$. -/
theorem hasDerivAt_vecBiasedMeasure_update {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (j : α) (𝒜 : Finset (Finset α)) (t : ℝ) :
    HasDerivAt (fun x ↦ vecBiasedMeasure (Function.update p j x) 𝒜)
      (vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceOne j 𝒜) -
        vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceZero j 𝒜)) t := by
  let c₀ : ℝ :=
    vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceZero j 𝒜)
  let c₁ : ℝ :=
    vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceOne j 𝒜)
  have hFun : (fun x ↦ vecBiasedMeasure (Function.update p j x) 𝒜) =
      fun x ↦ c₀ + (c₁ - c₀) * x := by
    ext x
    have hRest : (fun y : {y : α // y ≠ j} ↦ Function.update p j x y.1) =
        fun y : {y : α // y ≠ j} ↦ p y.1 :=
      funext fun y ↦ Function.update_of_ne y.2 x p
    rw [vecBiasedMeasure_eq_coordSlice (Function.update p j x) j 𝒜, Function.update_self, hRest]
    change (1 - x) * c₀ + x * c₁ = c₀ + (c₁ - c₀) * x
    ring
  rw [hFun]
  have hDeriv : HasDerivAt (fun x ↦ c₀ + (c₁ - c₀) * x) (0 + (c₁ - c₀) * 1) t :=
    (hasDerivAt_const t c₀).add ((hasDerivAt_id t).const_mul (c₁ - c₀))
  simpa using hDeriv

/-- For an upward-closed family $\mathcal{A}$, the partial derivative of
$\mu_{\mathbf{p}}(\mathcal{A})$ with respect to coordinate $p_j$ equals
$\mu_{\mathbf{p}_{-j}}(\mathcal{A}_1 \setminus \mathcal{A}_0)$. -/
theorem hasDerivAt_vecBiasedMeasure_update_of_isUpperSet {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (j : α) {𝒜 : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) (t : ℝ) :
    HasDerivAt (fun x ↦ vecBiasedMeasure (Function.update p j x) 𝒜)
      (vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1)
        (coordSliceOne j 𝒜 \ coordSliceZero j 𝒜)) t := by
  rw [vecBiasedMeasure_sdiff _ (coordSliceZero_subset_coordSliceOne j h𝒜)]
  exact hasDerivAt_vecBiasedMeasure_update p j 𝒜 t

/-- For an upward-closed family $\mathcal{A}$ with $p_i \in (0, 1)$ for all $i \ne j$, the
derivative slice measure $\mu_{\mathbf{p}_{-j}}(\mathcal{A}_1 \setminus \mathcal{A}_0)$ is zero
if and only if $\mathcal{A}_0 = \mathcal{A}_1$. -/
theorem vecBiasedMeasure_sdiff_coordSlice_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} {j : α} (hp : ∀ i ≠ j, p i ∈ Set.Ioo 0 1) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1)
        (coordSliceOne j 𝒜 \ coordSliceZero j 𝒜) = 0 ↔
      coordSliceZero j 𝒜 = coordSliceOne j 𝒜 := by
  rw [vecBiasedMeasure_sdiff _ (coordSliceZero_subset_coordSliceOne j h𝒜), sub_eq_zero, eq_comm]
  exact ⟨fun hEq ↦ eq_of_subset_of_vecBiasedMeasure_eq (fun x ↦ hp x.1 x.2)
    (coordSliceZero_subset_coordSliceOne j h𝒜) hEq, fun hEq ↦ hEq ▸ rfl⟩

/-- Exact difference of `vecBiasedMeasure` under updating coordinate $j$ from $p_j$ to $q$. -/
theorem vecBiasedMeasure_update_sub {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (j : α)
    (q : ℝ) (𝒜 : Finset (Finset α)) :
    vecBiasedMeasure (Function.update p j q) 𝒜 - vecBiasedMeasure p 𝒜 =
      (q - p j) *
        (vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceOne j 𝒜) -
          vecBiasedMeasure (fun x : {x : α // x ≠ j} ↦ p x.1) (coordSliceZero j 𝒜)) := by
  have hRest : (fun x : {x : α // x ≠ j} ↦ Function.update p j q x.1) =
      fun x : {x : α // x ≠ j} ↦ p x.1 :=
    funext fun x ↦ Function.update_of_ne x.2 q p
  rw [vecBiasedMeasure_eq_coordSlice (Function.update p j q) j 𝒜,
    vecBiasedMeasure_eq_coordSlice p j 𝒜, Function.update_self, hRest]
  ring

/-- Increasing coordinate probability $p_j$ to $q \ge p_j$ cannot decrease
$\mu_{\mathbf{p}}(\mathcal{A})$ when $\mathcal{A}$ is upward closed and all other coordinates lie
in $[0, 1]$. -/
theorem vecBiasedMeasure_le_update_of_isUpperSet {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} {j : α} {q : ℝ} (hp : ∀ i ≠ j, p i ∈ Set.Icc 0 1) (hpq : p j ≤ q)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure (Function.update p j q) 𝒜 := by
  rw [← sub_nonneg, vecBiasedMeasure_update_sub]
  refine mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr ?_)
  exact vecBiasedMeasure_mono (fun x ↦ hp x.1 x.2) (coordSliceZero_subset_coordSliceOne j h𝒜)

/-- Coordinatewise monotonicity of `vecBiasedMeasure` in the probability vector on $[0, 1]^\alpha$
for every upward-closed family $\mathcal{A}$. -/
theorem vecBiasedMeasure_mono_prob_of_isUpperSet {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1) (hpq : ∀ i, p i ≤ q i)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure q 𝒜 := by
  classical
  suffices hStep : ∀ S : Finset α,
      vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure (fun i ↦ if i ∈ S then q i else p i) 𝒜 by
    simpa using hStep Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hUpd : (fun i ↦ if i ∈ insert j s then q i else p i) =
        Function.update (fun i ↦ if i ∈ s then q i else p i) j (q j) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hUpd]
    refine ih.trans (vecBiasedMeasure_le_update_of_isUpperSet (fun i _ ↦ ?_) ?_ h𝒜)
    · split_ifs; exacts [hq i, hp i]
    · simp [hj, hpq j]

/-- For an upward-closed family $\mathcal{A}$ with $p_i \in (0, 1)$ for all $i \ne j$ and
$p_j < q$, raising $p_j$ to $q$ strictly increases $\mu_{\mathbf{p}}(\mathcal{A})$ if and only if
$\mathcal{A}_0 \ne \mathcal{A}_1$. -/
theorem vecBiasedMeasure_lt_update_iff_coordSlice_ne {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} {j : α} {q : ℝ} (hp : ∀ i ≠ j, p i ∈ Set.Ioo 0 1) (hpq : p j < q)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    vecBiasedMeasure p 𝒜 < vecBiasedMeasure (Function.update p j q) 𝒜 ↔
      coordSliceZero j 𝒜 ≠ coordSliceOne j 𝒜 := by
  rw [← sub_pos, vecBiasedMeasure_update_sub, mul_pos_iff_of_pos_left (sub_pos.mpr hpq), sub_pos]
  have hSub := coordSliceZero_subset_coordSliceOne j h𝒜
  refine ⟨fun hLt hEq ↦ (hEq ▸ hLt).false, fun hNe ↦ ?_⟩
  exact vecBiasedMeasure_lt_of_ssubset (fun x ↦ hp x.1 x.2) (hSub.ssubset_of_ne hNe)

/-- For an upward-closed family $\mathcal{A}$ with $p_i \in (0, 1)$ for all $i \ne j$ and
$p_j \ne q$, updating $p_j$ to $q$ leaves $\mu_{\mathbf{p}}(\mathcal{A})$ unchanged if and only if
$\mathcal{A}_0 = \mathcal{A}_1$. -/
theorem vecBiasedMeasure_update_eq_iff_coordSlice_eq {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} {j : α} {q : ℝ} (hp : ∀ i ≠ j, p i ∈ Set.Ioo 0 1) (hpq : p j ≠ q)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    vecBiasedMeasure (Function.update p j q) 𝒜 = vecBiasedMeasure p 𝒜 ↔
      coordSliceZero j 𝒜 = coordSliceOne j 𝒜 := by
  rw [← sub_eq_zero, vecBiasedMeasure_update_sub, mul_eq_zero,
    sub_eq_zero, or_iff_right hpq.symm, sub_eq_zero, eq_comm]
  exact ⟨fun hEq ↦ eq_of_subset_of_vecBiasedMeasure_eq (fun x ↦ hp x.1 x.2)
    (coordSliceZero_subset_coordSliceOne j h𝒜) hEq, fun hEq ↦ hEq ▸ rfl⟩

/-- Equality of the $j$-coordinate slices $\mathcal{A}_0 = \mathcal{A}_1$ is equivalent to
independence of membership in $\mathcal{A}$ from coordinate $j$. -/
theorem coordSliceZero_eq_coordSliceOne_iff {α : Type*} [Fintype α] [DecidableEq α] {j : α}
    {𝒜 : Finset (Finset α)} :
    coordSliceZero j 𝒜 = coordSliceOne j 𝒜 ↔
      ∀ A : Finset α, A.erase j ∈ 𝒜 ↔ insert j A ∈ 𝒜 := by
  constructor
  · intro hEq A
    have hIns : insert j (A.erase j) = insert j A := by
      ext x; by_cases hxj : x = j <;> simp [hxj]
    have hSlice := Finset.ext_iff.mp hEq (A.subtype (· ≠ j))
    rwa [mem_coordSliceZero, mem_coordSliceOne, map_subtype_ne_eq_erase, hIns] at hSlice
  · intro hInd
    ext B
    have hErase : (B.map (Function.Embedding.subtype _)).erase j =
        B.map (Function.Embedding.subtype _) :=
      Finset.erase_eq_of_notMem (by simp)
    simpa only [mem_coordSliceZero, mem_coordSliceOne, hErase] using
      hInd (B.map (Function.Embedding.subtype _))

end CoordinateSlices

/-! ### 2. Critical additive bound -/

section CriticalAdditiveBound

private def coordCouplingWeight (r : ℕ) (q : ℝ) : Option (Fin r) → ℝ
  | none => 1 - (r : ℝ) / ((r : ℝ) - 1) * q
  | some _ => q / ((r : ℝ) - 1)

private def memCouplingAtom {r : ℕ} (i : Fin r) : Option (Fin r) → Bool
  | none => false
  | some u => decide (i ≠ u)

private lemma coordCouplingWeight_nonneg {r : ℕ} (hr : 2 ≤ r) {q : ℝ} (hq0 : 0 ≤ q)
    (hqr : q ≤ (r - 1 : ℝ) / r) (o : Option (Fin r)) :
    0 ≤ coordCouplingWeight r q o := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  cases o with
  | none =>
    simp only [coordCouplingWeight, sub_nonneg]
    calc (r : ℝ) / ((r : ℝ) - 1) * q
        ≤ (r : ℝ) / ((r : ℝ) - 1) * (((r : ℝ) - 1) / r) :=
          mul_le_mul_of_nonneg_left hqr (by positivity)
      _ = 1 := by field_simp
  | some _ =>
    exact div_nonneg hq0 hr1.le

private lemma sum_coordCouplingWeight {r : ℕ} (hr : 2 ≤ r) (q : ℝ) :
    ∑ o : Option (Fin r), coordCouplingWeight r q o = 1 := by
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  rw [Fintype.sum_option]
  simp only [coordCouplingWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

private lemma sum_coordCouplingWeight_true {r : ℕ} (hr : 2 ≤ r) (q : ℝ) (i : Fin r) :
    (∑ o : Option (Fin r),
      if memCouplingAtom i o = true then coordCouplingWeight r q o else 0) = q := by
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  rw [Fintype.sum_option]
  simp only [memCouplingAtom, Bool.false_eq_true, ↓reduceIte, zero_add, coordCouplingWeight,
    decide_eq_true_eq, ← Finset.sum_filter]
  have hFilt : (Finset.univ.filter fun u : Fin r ↦ i ≠ u) = Finset.univ.erase i := by
    ext u; simp [eq_comm]
  rw [hFilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  field_simp

private lemma sum_coordCouplingWeight_false {r : ℕ} (hr : 2 ≤ r) (q : ℝ) (i : Fin r) :
    (∑ o : Option (Fin r),
      if memCouplingAtom i o = false then coordCouplingWeight r q o else 0) = 1 - q := by
  have hTot := sum_coordCouplingWeight hr q
  have hTrue := sum_coordCouplingWeight_true hr q i
  have hSplit : (∑ o : Option (Fin r),
        if memCouplingAtom i o = true then coordCouplingWeight r q o else 0) +
      (∑ o : Option (Fin r),
        if memCouplingAtom i o = false then coordCouplingWeight r q o else 0) =
      ∑ o : Option (Fin r), coordCouplingWeight r q o := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    cases memCouplingAtom i o <;> simp
  linarith

private lemma sum_prodCoupling_eq_vecBiasedWeight {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) (p : α → ℝ) (i : Fin r) (A : Finset α) :
    (∑ ω : α → Option (Fin r),
      if (Finset.univ.filter fun j ↦ memCouplingAtom i (ω j) = true) = A then
        ∏ j : α, coordCouplingWeight r (p j) (ω j)
      else 0) = vecBiasedWeight p A := by
  let g : α → Option (Fin r) → ℝ := fun j o ↦
    if memCouplingAtom i o = decide (j ∈ A) then coordCouplingWeight r (p j) o else 0
  have hProd : ∀ ω : α → Option (Fin r),
      (∏ j : α, g j (ω j)) =
        if (Finset.univ.filter fun j ↦ memCouplingAtom i (ω j) = true) = A then
          ∏ j : α, coordCouplingWeight r (p j) (ω j)
        else 0 := by
    intro ω
    have hIff : ((Finset.univ.filter fun j ↦ memCouplingAtom i (ω j) = true) = A) ↔
        ∀ j : α, memCouplingAtom i (ω j) = decide (j ∈ A) := by
      rw [Finset.ext_iff]
      refine forall_congr' fun j ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ A <;> cases memCouplingAtom i (ω j) <;> simp [hj]
    by_cases hA : (Finset.univ.filter fun j ↦ memCouplingAtom i (ω j) = true) = A
    · simp only [hA, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [g, hIff.mp hA j, ↓reduceIte]
    · simp only [hA, ↓reduceIte]
      have hNot := hIff.not.mp hA
      push Not at hNot
      obtain ⟨j₀, hj₀⟩ := hNot
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [g, hj₀, ↓reduceIte])
  simp_rw [← hProd]
  rw [← Fintype.prod_sum g, vecBiasedWeight_eq_prod_ite]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ A
  · simpa only [g, hj, decide_true, ↓reduceIte] using sum_coordCouplingWeight_true hr (p j) i
  · simpa only [g, hj, decide_false, ↓reduceIte] using sum_coordCouplingWeight_false hr (p j) i

/-- **Critical additive bound**: if $r \ge 2$, every coordinate probability satisfies
$0 \le p_j \le (r - 1) / r$, and $\mathcal{F}_1, \ldots, \mathcal{F}_r \subseteq
\mathcal{P}(\alpha)$ are $r$-cross-intersecting, then
$\sum_{i=1}^r \mu_{\mathbf{p}}(\mathcal{F}_i) \le r - 1$. -/
theorem sum_vecBiasedMeasure_le_sub_one_of_isRCrossIntersecting {α : Type*} [Fintype α] {r : ℕ}
    (hr : 2 ≤ r) {p : α → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpr : ∀ j, p j ≤ (r - 1 : ℝ) / r)
    {ℱ : Fin r → Finset (Finset α)} (hℱ : IsRCrossIntersecting ℱ) :
    ∑ i : Fin r, vecBiasedMeasure p (ℱ i) ≤ (r : ℝ) - 1 := by
  classical
  let W : (α → Option (Fin r)) → ℝ := fun ω ↦ ∏ j : α, coordCouplingWeight r (p j) (ω j)
  let X : Fin r → (α → Option (Fin r)) → Finset α :=
    fun i ω ↦ Finset.univ.filter fun j ↦ memCouplingAtom i (ω j) = true
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω ↦
    Finset.prod_nonneg fun j _ ↦ coordCouplingWeight_nonneg hr (hp0 j) (hpr j) (ω j)
  have hW_sum : ∑ ω : α → Option (Fin r), W ω = 1 := by
    rw [← Fintype.prod_sum (fun j o ↦ coordCouplingWeight r (p j) o)]
    simp [sum_coordCouplingWeight hr]
  have hMarg : ∀ i : Fin r,
      vecBiasedMeasure p (ℱ i) = ∑ ω, (if X i ω ∈ ℱ i then (1 : ℝ) else 0) * W ω := by
    intro i
    rw [vecBiasedMeasure_eq_sum]
    simp_rw [← sum_prodCoupling_eq_vecBiasedWeight hr p i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [X, W]
  have hPointwise : ∀ ω, (∑ i : Fin r, if X i ω ∈ ℱ i then (1 : ℝ) else 0) ≤ (r : ℝ) - 1 := by
    intro ω
    have hMiss : ∃ i₀ : Fin r, X i₀ ω ∉ ℱ i₀ := by
      by_contra hAll
      push Not at hAll
      obtain ⟨j, hj⟩ := (isRCrossIntersecting_iff.mp hℱ) (fun i ↦ X i ω) hAll
      cases hω : ω j with
      | none =>
        have h0 := hj ⟨0, by omega⟩
        simp [X, hω, memCouplingAtom] at h0
      | some u =>
        have hu := hj u
        simp [X, hω, memCouplingAtom] at hu
    obtain ⟨i₀, hi₀⟩ := hMiss
    have hCard : #(Finset.univ.filter fun i : Fin r ↦ X i ω ∈ ℱ i) ≤ r - 1 := by
      calc #(Finset.univ.filter fun i : Fin r ↦ X i ω ∈ ℱ i)
          ≤ #(Finset.univ.erase i₀) := Finset.card_le_card fun i hi ↦ by
            rw [Finset.mem_filter] at hi
            exact Finset.mem_erase.mpr ⟨fun hEq ↦ hi₀ (hEq ▸ hi.2), Finset.mem_univ _⟩
        _ = r - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hCast : ((#(Finset.univ.filter fun i : Fin r ↦ X i ω ∈ ℱ i) : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ r)]
      exact Nat.cast_le.mpr hCard
    simpa [← Finset.sum_filter] using hCast
  simp_rw [hMarg]
  rw [Finset.sum_comm]
  calc ∑ ω, ∑ i : Fin r, (if X i ω ∈ ℱ i then (1 : ℝ) else 0) * W ω
      = ∑ ω, (∑ i : Fin r, if X i ω ∈ ℱ i then (1 : ℝ) else 0) * W ω := by
        refine Finset.sum_congr rfl fun ω _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ ω, ((r : ℝ) - 1) * W ω :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_right (hPointwise ω) (hW_nonneg ω)
    _ = ((r : ℝ) - 1) * ∑ ω, W ω := (Finset.mul_sum _ _ _).symm
    _ = (r : ℝ) - 1 := by rw [hW_sum, mul_one]

/-- Specialization of the critical additive bound to a single $r$-wise intersecting family:
if $r \ge 2$ and $0 \le p_j \le (r - 1) / r$ for every coordinate $j$, then
$\mu_{\mathbf{p}}(\mathcal{A}) \le (r - 1) / r$. -/
theorem vecBiasedMeasure_le_div_of_isRWiseIntersecting {α : Type*} [Fintype α] {r : ℕ}
    (hr : 2 ≤ r) {p : α → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpr : ∀ j, p j ≤ (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 ≤ (r - 1 : ℝ) / r := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hSum := sum_vecBiasedMeasure_le_sub_one_of_isRCrossIntersecting hr hp0 hpr
    (isRWiseIntersecting_iff_isRCrossIntersecting_const.mp h𝒜)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  exact (le_div_iff₀ hr0).mpr (by linarith)

end CriticalAdditiveBound

end

end Papers.arxiv_2606_31075
