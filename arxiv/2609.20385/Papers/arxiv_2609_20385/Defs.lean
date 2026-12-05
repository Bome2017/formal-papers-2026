module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, Xiao-Hui Yan,
   "A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385,
   https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan,
"A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385 (v1),
https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 Shuang-Shuang Li, Ya-Ting Xu,
and Xiao-Hui Yan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2609_20385/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Weighted Representation Functions, Sign Recurrences, and Boundary Reductions

Core definitions, counting sets, sign identities, and boundary-sign bijections for
Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan, *A problem of Yang and Chen on weighted
representation functions* (`arXiv:2609.20385v1`, `BAMS_preview.tex`,
Section 1 and Section 2 up to Lemma 2.2).

## Main declarations

- `NumberTheory.weightedAddRep`: the weighted representation function $R_{k_1, k_2}(A, n)$ counting
  pairs $(a_1, a_2) \in A \times A$ with $k_1 a_1 + k_2 a_2 = n$, together with finiteness
  (`NumberTheory.finite_weightedAddRepSet`), symmetry (`NumberTheory.weightedAddRep_comm`), and the
  indicator-sum formula for $R_{1, k}(A, n)$
  (`NumberTheory.weightedAddRep_one_left_eq_sum_indicator`).
- `NumberTheory.memSign`, `NumberTheory.weightedRepDiff`: the $\pm 1$ membership sign
  $\varepsilon_j = \mathbf{1}_A(j) - \mathbf{1}_{A^{\mathrm{c}}}(j)$ and the signed representation
  difference $D_A(n) = R_{1, k}(A, n) - R_{1, k}(A^{\mathrm{c}}, n)$.
- `NumberTheory.repDiffTailSet`, `NumberTheory.repDiffTailCount`: the family of subsets
  $A \subseteq \mathbb{N}$ satisfying $D_A(n) = c$ for all $n \ge T$, and its cardinality.
- `NumberTheory.yangChenSet`, `NumberTheory.yangChenCount`, `NumberTheory.yangChenProblem`: the
  Yang–Chen family, counting function $f_k(t)$, and Problem 1.1 asking whether $f_k(t) = f_l(t)$
  eventually for all $k, l > 1$.
- `NumberTheory.yanShanSet`, `NumberTheory.yanShanCount`: the Yan–Shan family and counting function
  $g_{k, m}(t)$ for $D_A(n) = m + 1$ on $n \ge m k + t$.
- `NumberTheory.two_mul_weightedRepDiff_eq_sum`, `NumberTheory.two_mul_weightedRepDiff_sub_eq`:
  the division-with-remainder sign-sum identity and step-$k$ recurrence for $2 D_A(n)$.
- `NumberTheory.forall_weightedRepDiff_eq_iff`: characterization of $D_A(n) = c$ for all $n \ge T$
  by the $k$ boundary equations on $[T, T + k - 1]$ and the tail sign rule
  $\varepsilon_n = -\varepsilon_{\lfloor n / k \rfloor}$ for $n \ge T + k$.
- `NumberTheory.boundarySignSet`, `NumberTheory.finite_boundarySignSet`,
  `NumberTheory.finite_repDiffTailSet`, `NumberTheory.repDiffTailCount_eq_ncard_boundarySignSet`:
  finiteness and exact cardinality bijection between `repDiffTailSet k c T` and valid $\pm 1$
  prefix sign vectors on $[0, T + k - 1]$.
- `NumberTheory.yangChenCount_two_one`: concrete base-case evaluation $f_2(1) = 2$.

## Source correspondence

- Section 1 (`lines 45–85, 116–121`):
  - Weighted representation function $R_{k_1, k_2}(A, n)$ (`lines 45–48`):
    `NumberTheory.weightedAddRep`, `NumberTheory.finite_weightedAddRepSet`,
    `NumberTheory.weightedAddRep_one_left_eq_sum_indicator`.
  - Yang–Chen counting function $f_k(t)$ (`\label{eq:equality}`, `lines 55–59`):
    `NumberTheory.yangChenSet`, `NumberTheory.yangChenCount`, `NumberTheory.finite_yangChenSet`,
    `NumberTheory.yangChenCount_two_one`.
  - Problem 1.1 (`\label{prob:YC}`, `lines 65–71`): `NumberTheory.yangChenProblem`.
  - General tail-difference family in Theorem 1.2 (`\label{thm:main}`, `lines 77–85`):
    `NumberTheory.repDiffTailSet`, `NumberTheory.repDiffTailCount`,
    `NumberTheory.finite_repDiffTailSet`.
  - Remark 1.5 on $g_{k, m}(t)$ (`\label{rem:g}`, `lines 116–121`):
    `NumberTheory.yanShanSet`, `NumberTheory.yanShanCount`, `NumberTheory.finite_yanShanSet`.
- Section 2 (`lines 137–252`):
  - Membership sign $\varepsilon_j$ and difference $D_A(n)$ (`lines 137–154`):
    `NumberTheory.memSign`, `NumberTheory.weightedRepDiff`.
  - Lemma 2.1 (`\label{lem:basic}`, `lines 156–206`):
    `NumberTheory.two_mul_weightedRepDiff_eq_sum`, `NumberTheory.two_mul_weightedRepDiff_sub_eq`.
  - Lemma 2.2 (`\label{lem:boundary}`, `lines 208–252`) and Section 3 prefix
    bijection (`lines 458–467, 549–570`): `NumberTheory.forall_weightedRepDiff_eq_iff`,
    `NumberTheory.boundarySignSet`, `NumberTheory.finite_boundarySignSet`,
    `NumberTheory.repDiffTailCount_eq_ncard_boundarySignSet`.

## Formalization Notes

None.
-/

namespace NumberTheory

@[expose] public section

/-! ### Weighted additive representation function -/

/-- For weights `k₁, k₂ : ℕ`, a subset `A ⊆ ℕ`, and `n : ℕ`, `weightedAddRep k₁ k₂ A n` is the
number of ordered pairs `(a₁, a₂) ∈ A × A` satisfying `k₁ * a₁ + k₂ * a₂ = n`. -/
noncomputable def weightedAddRep (k₁ k₂ : ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.ncard

/-- Unfolding equation for `NumberTheory.weightedAddRep`. -/
theorem weightedAddRep_def (k₁ k₂ : ℕ) (A : Set ℕ) (n : ℕ) :
    weightedAddRep k₁ k₂ A n =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.ncard :=
  rfl

/-- For positive weights `1 ≤ k₁` and `1 ≤ k₂`, the set of representations `(a₁, a₂) ∈ A × A` with
`k₁ * a₁ + k₂ * a₂ = n` is finite. -/
theorem finite_weightedAddRepSet {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (A : Set ℕ)
    (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.Finite := by
  refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_
  intro p hp
  have hsum : k₁ * p.1 + k₂ * p.2 = n := hp.2.2
  have hp₁ : p.1 ≤ k₁ * p.1 := Nat.le_mul_of_pos_left p.1 hk₁
  have hp₂ : p.2 ≤ k₂ * p.2 := Nat.le_mul_of_pos_left p.2 hk₂
  rw [Set.mem_prod, Set.mem_Iic, Set.mem_Iic]
  exact ⟨by omega, by omega⟩

@[simp, grind =]
theorem weightedAddRep_empty (k₁ k₂ n : ℕ) : weightedAddRep k₁ k₂ ∅ n = 0 := by
  simp [weightedAddRep_def]

/-- Swapping the weights `k₁` and `k₂` preserves the weighted representation count. -/
theorem weightedAddRep_comm (k₁ k₂ : ℕ) (A : Set ℕ) (n : ℕ) :
    weightedAddRep k₁ k₂ A n = weightedAddRep k₂ k₁ A n := by
  rw [weightedAddRep_def, weightedAddRep_def]
  have himg : Prod.swap '' {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n} =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₂ * p.1 + k₁ * p.2 = n} := by
    ext ⟨a₁, a₂⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨b₁, b₂, ⟨hb₁, hb₂, hsum⟩, rfl, rfl⟩
      exact ⟨hb₂, hb₁, by omega⟩
    · rintro ⟨ha₁, ha₂, hsum⟩
      exact ⟨a₂, a₁, ⟨ha₂, ha₁, by omega⟩, rfl, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Prod.swap_injective]

@[simp]
theorem weightedAddRep_univ_diff (k₁ k₂ : ℕ) (A : Set ℕ) (n : ℕ) :
    weightedAddRep k₁ k₂ (Set.univ \ A) n = weightedAddRep k₁ k₂ Aᶜ n := by
  rw [← Set.compl_eq_univ_sdiff]

/-- For `1 ≤ k`, the weighted representation count `weightedAddRep 1 k A n` (cast to `ℤ`) equals
the indicator sum `∑ j ∈ Finset.Icc 0 (n / k), 1_A(n - k * j) * 1_A(j)`. -/
theorem weightedAddRep_one_left_eq_sum_indicator {k : ℕ} (hk : 1 ≤ k) (A : Set ℕ) (n : ℕ) :
    (weightedAddRep 1 k A n : ℤ) =
      ∑ j ∈ Finset.Icc 0 (n / k), A.indicator 1 (n - k * j) * A.indicator 1 j := by
  classical
  let F : Finset ℕ := {j ∈ Finset.Icc 0 (n / k) | n - k * j ∈ A ∧ j ∈ A}
  have himg : (fun j : ℕ ↦ (n - k * j, j)) '' (F : Set ℕ) =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 1 * p.1 + k * p.2 = n} := by
    ext ⟨a₁, a₂⟩
    simp only [F, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, zero_le,
      true_and, Set.mem_ofPred_eq, Prod.mk.injEq, one_mul]
    constructor
    · rintro ⟨j, ⟨hjle, hsubA, hjA⟩, rfl, rfl⟩
      have hmul : j * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hjle
      rw [Nat.mul_comm] at hmul
      exact ⟨hsubA, hjA, by omega⟩
    · rintro ⟨ha₁, ha₂, hsum⟩
      have ha₂k : a₂ * k ≤ n := by
        rw [Nat.mul_comm]
        omega
      have ha₂le : a₂ ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr ha₂k
      have ha₁eq : n - k * a₂ = a₁ := by omega
      exact ⟨a₂, ⟨ha₂le, ha₁eq.symm ▸ ha₁, ha₂⟩, ha₁eq, rfl⟩
  have hinj : Function.Injective (fun j : ℕ ↦ (n - k * j, j)) := fun x y hxy ↦
    congrArg Prod.snd hxy
  have hcard : weightedAddRep 1 k A n = F.card := by
    rw [weightedAddRep_def, ← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have hcast : (F.card : ℤ) = ∑ _ ∈ F, (1 : ℤ) := by
    simp
  rw [hcard, hcast, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : n - k * j ∈ A <;> by_cases h2 : j ∈ A <;> simp [h1, h2]

/-! ### Membership sign and signed representation difference -/

/-- For `A ⊆ ℕ` and `j : ℕ`, `memSign A j` is `1` when `j ∈ A` and `-1` when `j ∉ A`, defined as
the indicator difference `1_A(j) - 1_{Aᶜ}(j)`. -/
noncomputable def memSign (A : Set ℕ) (j : ℕ) : ℤ :=
  A.indicator 1 j - Aᶜ.indicator 1 j

/-- Unfolding equation for `NumberTheory.memSign`. -/
theorem memSign_def (A : Set ℕ) (j : ℕ) :
    memSign A j = A.indicator 1 j - Aᶜ.indicator 1 j :=
  rfl

@[simp, grind =]
theorem memSign_of_mem {A : Set ℕ} {j : ℕ} (hj : j ∈ A) : memSign A j = 1 := by
  classical
  simp [memSign_def, hj]

@[simp, grind =]
theorem memSign_of_notMem {A : Set ℕ} {j : ℕ} (hj : j ∉ A) : memSign A j = -1 := by
  classical
  simp [memSign_def, hj]

@[simp, grind =]
theorem memSign_compl (A : Set ℕ) (j : ℕ) : memSign Aᶜ j = -memSign A j := by
  classical
  simp [memSign_def]

/-- Every membership sign takes values in `{1, -1}`. -/
theorem memSign_eq_one_or_neg_one (A : Set ℕ) (j : ℕ) :
    memSign A j = 1 ∨ memSign A j = -1 := by
  by_cases hj : j ∈ A <;> simp [hj]

@[simp]
theorem memSign_sq (A : Set ℕ) (j : ℕ) : memSign A j ^ 2 = 1 := by
  rcases memSign_eq_one_or_neg_one A j with h | h <;> simp [h]

/-- For weight `k : ℕ`, subset `A ⊆ ℕ`, and `n : ℕ`, `weightedRepDiff k A n` is the signed
representation difference `R_{1, k}(A, n) - R_{1, k}(Aᶜ, n)`. -/
noncomputable def weightedRepDiff (k : ℕ) (A : Set ℕ) (n : ℕ) : ℤ :=
  (weightedAddRep 1 k A n : ℤ) - (weightedAddRep 1 k Aᶜ n : ℤ)

/-- Unfolding equation for `NumberTheory.weightedRepDiff`. -/
theorem weightedRepDiff_def (k : ℕ) (A : Set ℕ) (n : ℕ) :
    weightedRepDiff k A n = (weightedAddRep 1 k A n : ℤ) - (weightedAddRep 1 k Aᶜ n : ℤ) :=
  rfl

@[simp, grind =]
theorem weightedRepDiff_compl (k : ℕ) (A : Set ℕ) (n : ℕ) :
    weightedRepDiff k Aᶜ n = -weightedRepDiff k A n := by
  simp [weightedRepDiff_def]

/-! ### Tail-difference counting sets and functions -/

/-- The family of subsets `A ⊆ ℕ` whose weighted representation difference `weightedRepDiff k A n`
equals `c` for all `n ≥ T`. -/
def repDiffTailSet (k : ℕ) (c : ℤ) (T : ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ n ≥ T, weightedRepDiff k A n = c}

/-- Unfolding equation for `NumberTheory.repDiffTailSet`. -/
theorem repDiffTailSet_def (k : ℕ) (c : ℤ) (T : ℕ) :
    repDiffTailSet k c T = {A : Set ℕ | ∀ n ≥ T, weightedRepDiff k A n = c} :=
  rfl

@[simp, grind =]
theorem mem_repDiffTailSet_iff {k : ℕ} {c : ℤ} {T : ℕ} {A : Set ℕ} :
    A ∈ repDiffTailSet k c T ↔ ∀ n ≥ T, weightedRepDiff k A n = c :=
  Iff.rfl

/-- The number of subsets `A ⊆ ℕ` satisfying `weightedRepDiff k A n = c` for all `n ≥ T`. -/
noncomputable def repDiffTailCount (k : ℕ) (c : ℤ) (T : ℕ) : ℕ :=
  (repDiffTailSet k c T).ncard

/-- Unfolding equation for `NumberTheory.repDiffTailCount`. -/
theorem repDiffTailCount_def (k : ℕ) (c : ℤ) (T : ℕ) :
    repDiffTailCount k c T = (repDiffTailSet k c T).ncard :=
  rfl

/-- The Yang–Chen family of subsets `A ⊆ ℕ` satisfying `R_{1, k}(A, n) = R_{1, k}(Aᶜ, n)` for all
`n ≥ t`. -/
def yangChenSet (k t : ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ n ≥ t, weightedAddRep 1 k A n = weightedAddRep 1 k Aᶜ n}

/-- Unfolding equation for `NumberTheory.yangChenSet`. -/
theorem yangChenSet_def (k t : ℕ) :
    yangChenSet k t = {A : Set ℕ | ∀ n ≥ t, weightedAddRep 1 k A n = weightedAddRep 1 k Aᶜ n} :=
  rfl

@[simp, grind =]
theorem mem_yangChenSet_iff {k t : ℕ} {A : Set ℕ} :
    A ∈ yangChenSet k t ↔ ∀ n ≥ t, weightedAddRep 1 k A n = weightedAddRep 1 k Aᶜ n :=
  Iff.rfl

/-- The Yang–Chen counting function `f_k(t)`, giving the number of subsets `A ⊆ ℕ` with
`R_{1, k}(A, n) = R_{1, k}(Aᶜ, n)` for all `n ≥ t`. -/
noncomputable def yangChenCount (k t : ℕ) : ℕ :=
  (yangChenSet k t).ncard

/-- Unfolding equation for `NumberTheory.yangChenCount`. -/
theorem yangChenCount_def (k t : ℕ) :
    yangChenCount k t = (yangChenSet k t).ncard :=
  rfl

/-- The Yang–Chen family `yangChenSet k t` coincides with `repDiffTailSet k 0 t`. -/
theorem yangChenSet_eq_repDiffTailSet_zero (k t : ℕ) :
    yangChenSet k t = repDiffTailSet k 0 t := by
  ext A
  simp [yangChenSet_def, repDiffTailSet_def, weightedRepDiff_def, sub_eq_zero, Nat.cast_inj]

@[simp]
theorem yangChenCount_eq_repDiffTailCount_zero (k t : ℕ) :
    yangChenCount k t = repDiffTailCount k 0 t := by
  rw [yangChenCount_def, repDiffTailCount_def, yangChenSet_eq_repDiffTailSet_zero]

/-- The problem of Yang and Chen (2012) asking whether for every pair of integers `k, l > 1` there
exists `t₀ ≥ 1` such that `yangChenCount k t = yangChenCount l t` for all `t ≥ t₀`. -/
def yangChenProblem : Prop :=
  ∀ k > 1, ∀ l > 1, ∃ t₀ ≥ 1, ∀ t ≥ t₀, yangChenCount k t = yangChenCount l t

/-- Unfolding equation for `NumberTheory.yangChenProblem`. -/
theorem yangChenProblem_def :
    yangChenProblem =
      (∀ k > 1, ∀ l > 1, ∃ t₀ ≥ 1, ∀ t ≥ t₀, yangChenCount k t = yangChenCount l t) :=
  rfl

@[simp, grind =]
theorem yangChenProblem_iff :
    yangChenProblem ↔
      ∀ k > 1, ∀ l > 1, ∃ t₀ ≥ 1, ∀ t ≥ t₀, yangChenCount k t = yangChenCount l t :=
  Iff.rfl

/-- The Yan–Shan family of subsets `A ⊆ ℕ` satisfying `weightedRepDiff k A n = m + 1` for all
`n ≥ m * k + t`. -/
def yanShanSet (k m t : ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | ∀ n ≥ m * k + t, weightedRepDiff k A n = (m : ℤ) + 1}

/-- Unfolding equation for `NumberTheory.yanShanSet`. -/
theorem yanShanSet_def (k m t : ℕ) :
    yanShanSet k m t = {A : Set ℕ | ∀ n ≥ m * k + t, weightedRepDiff k A n = (m : ℤ) + 1} :=
  rfl

@[simp, grind =]
theorem mem_yanShanSet_iff {k m t : ℕ} {A : Set ℕ} :
    A ∈ yanShanSet k m t ↔ ∀ n ≥ m * k + t, weightedRepDiff k A n = (m : ℤ) + 1 :=
  Iff.rfl

/-- The Yan–Shan counting function `g_{k, m}(t)`, giving the number of subsets `A ⊆ ℕ` with
`weightedRepDiff k A n = m + 1` for all `n ≥ m * k + t`. -/
noncomputable def yanShanCount (k m t : ℕ) : ℕ :=
  (yanShanSet k m t).ncard

/-- Unfolding equation for `NumberTheory.yanShanCount`. -/
theorem yanShanCount_def (k m t : ℕ) :
    yanShanCount k m t = (yanShanSet k m t).ncard :=
  rfl

/-- The Yan–Shan family `yanShanSet k m t` coincides with `repDiffTailSet k (m + 1) (m * k + t)`. -/
theorem yanShanSet_eq_repDiffTailSet (k m t : ℕ) :
    yanShanSet k m t = repDiffTailSet k ((m : ℤ) + 1) (m * k + t) :=
  rfl

@[simp]
theorem yanShanCount_eq_repDiffTailCount (k m t : ℕ) :
    yanShanCount k m t = repDiffTailCount k ((m : ℤ) + 1) (m * k + t) :=
  rfl

/-! ### Sign-sum identity and step-`k` recurrence -/

private lemma two_mul_indicator_sub_eq_memSign_add (A : Set ℕ) (x y : ℕ) :
    2 * (A.indicator (1 : ℕ → ℤ) x * A.indicator 1 y -
      Aᶜ.indicator 1 x * Aᶜ.indicator 1 y) = memSign A x + memSign A y := by
  classical
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

/-- When `n = k * q + s` with `s < k`, twice the weighted representation difference `D_A(n)` equals
`(∑ j ∈ Finset.Icc 0 q, memSign A j) + ∑ j ∈ Finset.Icc 0 q, memSign A (k * j + s)`. -/
theorem two_mul_weightedRepDiff_eq_sum (A : Set ℕ) {k n q s : ℕ} (hs : s < k)
    (hn : n = k * q + s) :
    2 * weightedRepDiff k A n =
      (∑ j ∈ Finset.Icc 0 q, memSign A j) + ∑ j ∈ Finset.Icc 0 q, memSign A (k * j + s) := by
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hs
  have hdiv : n / k = q := by
    have hcomm : n = s + k * q := by omega
    rw [hcomm, Nat.add_mul_div_left s q hk_pos, Nat.div_eq_of_lt hs, zero_add]
  rw [weightedRepDiff_def, weightedAddRep_one_left_eq_sum_indicator hk_pos A n,
    weightedAddRep_one_left_eq_sum_indicator hk_pos Aᶜ n, hdiv, ← Finset.sum_sub_distrib,
    two_mul, ← Finset.sum_add_distrib]
  have hsum :
      ∑ j ∈ Finset.Icc 0 q,
          ((A.indicator (1 : ℕ → ℤ) (n - k * j) * A.indicator 1 j -
              Aᶜ.indicator 1 (n - k * j) * Aᶜ.indicator 1 j) +
            (A.indicator (1 : ℕ → ℤ) (n - k * j) * A.indicator 1 j -
              Aᶜ.indicator 1 (n - k * j) * Aᶜ.indicator 1 j)) =
        ∑ j ∈ Finset.Icc 0 q, (memSign A (n - k * j) + memSign A j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← two_mul]
    exact two_mul_indicator_sub_eq_memSign_add A (n - k * j) j
  rw [hsum, Finset.sum_add_distrib]
  have hrefl :
      ∑ j ∈ Finset.Icc 0 q, memSign A (n - k * j) =
        ∑ j ∈ Finset.Icc 0 q, memSign A (k * j + s) := by
    refine Finset.sum_nbij' (fun j ↦ q - j) (fun j ↦ q - j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, zero_le, true_and] at hj ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc, zero_le, true_and] at hj ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc, zero_le, true_and] at hj
      omega
    · intro j hj
      simp only [Finset.mem_Icc, zero_le, true_and] at hj
      omega
    · intro j hj
      simp only [Finset.mem_Icc, zero_le, true_and] at hj
      have hmul : k * (q - j) + k * j = k * q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hj]
      congr 1
      omega
  rw [hrefl, add_comm]

/-- For `1 < k` and `k ≤ n`, the step-`k` difference of `2 * weightedRepDiff k A` satisfies
`2 * D_A(n) - 2 * D_A(n - k) = memSign A (n / k) + memSign A n`. -/
theorem two_mul_weightedRepDiff_sub_eq (A : Set ℕ) {k n : ℕ} (hk : 1 < k) (hn : k ≤ n) :
    2 * weightedRepDiff k A n - 2 * weightedRepDiff k A (n - k) =
      memSign A (n / k) + memSign A n := by
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  set q := n / k
  set s := n % k
  have hs : s < k := Nat.mod_lt n hk_pos
  have hn_eq : n = k * q + s := (Nat.div_add_mod n k).symm
  have hq_pos : 1 ≤ q := Nat.div_pos hn hk_pos
  have hnk_eq : n - k = k * (q - 1) + s := by
    have hmul : k * (q - 1) + k = k * q := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
    omega
  rw [two_mul_weightedRepDiff_eq_sum A hs hn_eq,
    two_mul_weightedRepDiff_eq_sum A hs hnk_eq]
  have hIcc : Finset.Icc 0 q = insert q (Finset.Icc 0 (q - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, zero_le, true_and]
    omega
  have hnotMem : q ∉ Finset.Icc 0 (q - 1) := by
    simp only [Finset.mem_Icc, zero_le, true_and]
    omega
  rw [hIcc, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem, ← hn_eq]
  omega

/-! ### Boundary characterization and prefix-sign bijection -/

private lemma weightedRepDiff_eq_of_boundary_and_tail (A : Set ℕ) {k : ℕ} (hk : 1 < k) (c : ℤ)
    {T : ℕ} (hb : ∀ n, T ≤ n → n ≤ T + k - 1 → weightedRepDiff k A n = c)
    (htail : ∀ n ≥ T + k, memSign A n = -memSign A (n / k)) :
    ∀ n ≥ T, weightedRepDiff k A n = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnT
    by_cases hn_le : n ≤ T + k - 1
    · exact hb n hnT hn_le
    · have hn_ge : T + k ≤ n := by omega
      have hkn : k ≤ n := by omega
      have hrec := two_mul_weightedRepDiff_sub_eq A hk hkn
      have ht := htail n hn_ge
      have hprev := ih (n - k) (by omega) (by omega)
      omega

private lemma forall_weightedRepDiff_eq_iff_aux (A : Set ℕ) {k : ℕ} (hk : 1 < k) (c : ℤ)
    (T : ℕ) :
    (∀ n ≥ T, weightedRepDiff k A n = c) ↔
      (∀ n, T ≤ n → n ≤ T + k - 1 → weightedRepDiff k A n = c) ∧
        ∀ n ≥ T + k, memSign A n = -memSign A (n / k) := by
  constructor
  · intro h
    refine ⟨fun n hTn _ ↦ h n hTn, fun n hn ↦ ?_⟩
    have hkn : k ≤ n := by omega
    have hrec := two_mul_weightedRepDiff_sub_eq A hk hkn
    have h1 := h n (by omega)
    have h2 := h (n - k) (by omega)
    omega
  · exact fun ⟨hb, htail⟩ ↦ weightedRepDiff_eq_of_boundary_and_tail A hk c hb htail

/-- For `1 < k`, `c : ℤ`, and `1 ≤ T`, the representation difference `weightedRepDiff k A n` equals
`c` for all `n ≥ T` if and only if it equals `c` on the boundary interval `[T, T + k - 1]` and
satisfies the tail sign rule `memSign A n = -memSign A (n / k)` for all `n ≥ T + k`. -/
theorem forall_weightedRepDiff_eq_iff (A : Set ℕ) {k : ℕ} (hk : 1 < k) (c : ℤ) {T : ℕ}
    (hT : 1 ≤ T) :
    (∀ n ≥ T, weightedRepDiff k A n = c) ↔
      (∀ n, T ≤ n → n ≤ T + k - 1 → weightedRepDiff k A n = c) ∧
        ∀ n ≥ T + k, memSign A n = -memSign A (n / k) := by
  constructor
  · intro h
    refine ⟨fun n hTn _ ↦ h n hTn, fun n hn ↦ ?_⟩
    have hkn : k ≤ n := Nat.le_of_lt (lt_of_lt_of_le (Nat.lt_add_of_pos_left hT) hn)
    have hrec := two_mul_weightedRepDiff_sub_eq A hk hkn
    have h1 := h n (by omega)
    have h2 := h (n - k) (by omega)
    omega
  · exact fun ⟨hb, htail⟩ ↦ weightedRepDiff_eq_of_boundary_and_tail A hk c hb htail

/-- The set of valid boundary sign vectors on `Finset.Icc 0 (T + k - 1)` (extended by `0` from
`T + k` onward) satisfying the `k` boundary sign-sum equations for `D_A(n) = c` on
`[T, T + k - 1]`. -/
def boundarySignSet (k : ℕ) (c : ℤ) (T : ℕ) : Set (ℕ → ℤ) :=
  {ε : ℕ → ℤ | (∀ x ≤ T + k - 1, ε x = 1 ∨ ε x = -1) ∧
    (∀ x ≥ T + k, ε x = 0) ∧
    ∀ n, T ≤ n → n ≤ T + k - 1 →
      (∑ j ∈ Finset.Icc 0 (n / k), ε j) +
        (∑ j ∈ Finset.Icc 0 (n / k), ε (k * j + n % k)) = 2 * c}

/-- Unfolding equation for `NumberTheory.boundarySignSet`. -/
theorem boundarySignSet_def (k : ℕ) (c : ℤ) (T : ℕ) :
    boundarySignSet k c T =
      {ε : ℕ → ℤ | (∀ x ≤ T + k - 1, ε x = 1 ∨ ε x = -1) ∧
        (∀ x ≥ T + k, ε x = 0) ∧
        ∀ n, T ≤ n → n ≤ T + k - 1 →
          (∑ j ∈ Finset.Icc 0 (n / k), ε j) +
            (∑ j ∈ Finset.Icc 0 (n / k), ε (k * j + n % k)) = 2 * c} :=
  rfl

@[simp, grind =]
theorem mem_boundarySignSet_iff {k : ℕ} {c : ℤ} {T : ℕ} {ε : ℕ → ℤ} :
    ε ∈ boundarySignSet k c T ↔
      (∀ x ≤ T + k - 1, ε x = 1 ∨ ε x = -1) ∧
        (∀ x ≥ T + k, ε x = 0) ∧
        ∀ n, T ≤ n → n ≤ T + k - 1 →
          (∑ j ∈ Finset.Icc 0 (n / k), ε j) +
            (∑ j ∈ Finset.Icc 0 (n / k), ε (k * j + n % k)) = 2 * c :=
  Iff.rfl

/-- The set `boundarySignSet k c T` of valid boundary sign vectors is finite. -/
theorem finite_boundarySignSet (k : ℕ) (c : ℤ) (T : ℕ) : (boundarySignSet k c T).Finite := by
  let r : (ℕ → ℤ) → (Fin (T + k + 1) → ℤ) := fun ε i ↦ ε i.1
  have hinj : Set.InjOn r (boundarySignSet k c T) := by
    intro ε₁ hε₁ ε₂ hε₂ hreq
    ext x
    by_cases hx : x < T + k + 1
    · exact congrFun hreq ⟨x, hx⟩
    · have hge : x ≥ T + k := by omega
      rw [hε₁.2.1 x hge, hε₂.2.1 x hge]
  have hval : ({1, -1, 0} : Set ℤ).Finite := by simp
  have hpi : (Set.univ.pi fun _ : Fin (T + k + 1) ↦ ({1, -1, 0} : Set ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ hval
  refine Set.Finite.of_finite_image (hpi.subset ?_) hinj
  rintro f ⟨ε, hε, rfl⟩ i -
  simp only [r, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hi : (i : ℕ) ≥ T + k
  · right; right; exact hε.2.1 i hi
  · have hle : (i : ℕ) ≤ T + k - 1 := by omega
    rcases hε.1 i hle with h1 | hneg1
    · left; exact h1
    · right; left; exact hneg1

private noncomputable def toBoundarySign (k T : ℕ) (A : Set ℕ) (x : ℕ) : ℤ :=
  if x ≤ T + k - 1 then memSign A x else 0

private def extendSign (k T : ℕ) (ε : ℕ → ℤ) (n : ℕ) : ℤ :=
  if k ≤ 1 ∨ n ≤ T + k - 1 then ε n
  else -extendSign k T ε (n / k)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

private lemma extendSign_of_le (k T : ℕ) (ε : ℕ → ℤ) {n : ℕ}
    (hn : n ≤ T + k - 1) : extendSign k T ε n = ε n := by
  rw [extendSign]
  simp [hn]

private lemma extendSign_of_ge {k T : ℕ} (hk : 1 < k) (ε : ℕ → ℤ) {n : ℕ}
    (hn : T + k ≤ n) : extendSign k T ε n = -extendSign k T ε (n / k) := by
  have hk_not : ¬k ≤ 1 := by omega
  have hnot : ¬n ≤ T + k - 1 := by omega
  rw [extendSign]
  simp [hk_not, hnot]

private lemma extendSign_eq_one_or_neg_one {k T : ℕ} (hk : 1 < k) {ε : ℕ → ℤ}
    (hε : ∀ x ≤ T + k - 1, ε x = 1 ∨ ε x = -1) (n : ℕ) :
    extendSign k T ε n = 1 ∨ extendSign k T ε n = -1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ T + k - 1
    · rw [extendSign_of_le k T ε hn]
      exact hε n hn
    · have hge : T + k ≤ n := by omega
      rw [extendSign_of_ge hk ε hge]
      rcases ih (n / k) (Nat.div_lt_self (by omega) hk) with h1 | hneg1 <;> omega

private def ofBoundarySign (k T : ℕ) (ε : ℕ → ℤ) : Set ℕ :=
  {n : ℕ | extendSign k T ε n = 1}

private lemma memSign_ofBoundarySign {k T : ℕ} (hk : 1 < k) {ε : ℕ → ℤ}
    (hε : ∀ x ≤ T + k - 1, ε x = 1 ∨ ε x = -1) (n : ℕ) :
    memSign (ofBoundarySign k T ε) n = extendSign k T ε n := by
  rcases extendSign_eq_one_or_neg_one hk hε n with h | h
  · have hmem : n ∈ ofBoundarySign k T ε := h
    rw [memSign_of_mem hmem, h]
  · have hnotMem : n ∉ ofBoundarySign k T ε := by
      change extendSign k T ε n ≠ 1
      omega
    rw [memSign_of_notMem hnotMem, h]

private lemma bijOn_toBoundarySign {k : ℕ} (hk : 1 < k) (c : ℤ) (T : ℕ) :
    Set.BijOn (toBoundarySign k T) (repDiffTailSet k c T) (boundarySignSet k c T) := by
  have hk_pos : 0 < k := Nat.zero_lt_of_lt hk
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rw [mem_boundarySignSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [toBoundarySign, hx, ↓reduceIte]
      exact memSign_eq_one_or_neg_one A x
    · intro x hx
      have hnot : ¬x ≤ T + k - 1 := by omega
      simp [toBoundarySign, hnot]
    · intro n hTn hnle
      have hsum1 :
          ∑ j ∈ Finset.Icc 0 (n / k), toBoundarySign k T A j =
            ∑ j ∈ Finset.Icc 0 (n / k), memSign A j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc, zero_le, true_and] at hj
        have hjle : j ≤ T + k - 1 := le_trans hj (le_trans (Nat.div_le_self n k) hnle)
        simp [toBoundarySign, hjle]
      have hsum2 :
          ∑ j ∈ Finset.Icc 0 (n / k), toBoundarySign k T A (k * j + n % k) =
            ∑ j ∈ Finset.Icc 0 (n / k), memSign A (k * j + n % k) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc, zero_le, true_and] at hj
        have hmul : k * j ≤ k * (n / k) := Nat.mul_le_mul_left k hj
        have hdivmod : k * (n / k) + n % k = n := Nat.div_add_mod n k
        have hjle : k * j + n % k ≤ T + k - 1 := by omega
        simp [toBoundarySign, hjle]
      rw [hsum1, hsum2, ← two_mul_weightedRepDiff_eq_sum A (Nat.mod_lt n hk_pos)
        (Nat.div_add_mod n k).symm, hA n hTn]
  · intro A₁ hA₁ A₂ hA₂ heq
    have htail₁ := ((forall_weightedRepDiff_eq_iff_aux A₁ hk c T).mp hA₁).2
    have htail₂ := ((forall_weightedRepDiff_eq_iff_aux A₂ hk c T).mp hA₂).2
    have hsign : ∀ n, memSign A₁ n = memSign A₂ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn : n ≤ T + k - 1
        · have hfn := congrFun heq n
          simpa [toBoundarySign, hn] using hfn
        · have hge : T + k ≤ n := by omega
          rw [htail₁ n hge, htail₂ n hge, ih (n / k) (Nat.div_lt_self (by omega) hk)]
    ext n
    constructor <;> intro hn
    · by_contra hn₂
      have h1 : memSign A₁ n = 1 := memSign_of_mem hn
      have h2 : memSign A₂ n = -1 := memSign_of_notMem hn₂
      have heqn := hsign n
      omega
    · by_contra hn₁
      have h1 : memSign A₁ n = -1 := memSign_of_notMem hn₁
      have h2 : memSign A₂ n = 1 := memSign_of_mem hn
      have heqn := hsign n
      omega
  · intro ε hε
    rw [mem_boundarySignSet_iff] at hε
    rcases hε with ⟨hεpm, hεzero, hεsum⟩
    refine ⟨ofBoundarySign k T ε, ?_, ?_⟩
    · rw [mem_repDiffTailSet_iff, forall_weightedRepDiff_eq_iff_aux _ hk c T]
      refine ⟨?_, ?_⟩
      · intro n hTn hnle
        have htwo := two_mul_weightedRepDiff_eq_sum (ofBoundarySign k T ε)
          (Nat.mod_lt n hk_pos) (Nat.div_add_mod n k).symm
        have hsum1 :
            ∑ j ∈ Finset.Icc 0 (n / k), memSign (ofBoundarySign k T ε) j =
              ∑ j ∈ Finset.Icc 0 (n / k), ε j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Icc, zero_le, true_and] at hj
          have hjle : j ≤ T + k - 1 := le_trans hj (le_trans (Nat.div_le_self n k) hnle)
          rw [memSign_ofBoundarySign hk hεpm j, extendSign_of_le k T ε hjle]
        have hsum2 :
            ∑ j ∈ Finset.Icc 0 (n / k), memSign (ofBoundarySign k T ε) (k * j + n % k) =
              ∑ j ∈ Finset.Icc 0 (n / k), ε (k * j + n % k) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_Icc, zero_le, true_and] at hj
          have hmul : k * j ≤ k * (n / k) := Nat.mul_le_mul_left k hj
          have hdivmod : k * (n / k) + n % k = n := Nat.div_add_mod n k
          have hjle : k * j + n % k ≤ T + k - 1 := by omega
          rw [memSign_ofBoundarySign hk hεpm (k * j + n % k), extendSign_of_le k T ε hjle]
        have hbd := hεsum n hTn hnle
        omega
      · intro n hn
        rw [memSign_ofBoundarySign hk hεpm n, memSign_ofBoundarySign hk hεpm (n / k),
          extendSign_of_ge hk ε hn]
    · ext x
      by_cases hx : x ≤ T + k - 1
      · simp [toBoundarySign, hx, memSign_ofBoundarySign hk hεpm x, extendSign_of_le k T ε hx]
      · have hge : x ≥ T + k := by omega
        simp [toBoundarySign, hx, hεzero x hge]

/-- For every `1 < k`, `c : ℤ`, and `T : ℕ`, the family `repDiffTailSet k c T` is finite. -/
theorem finite_repDiffTailSet {k : ℕ} (hk : 1 < k) (c : ℤ) (T : ℕ) :
    (repDiffTailSet k c T).Finite := by
  have hbij := bijOn_toBoundarySign hk c T
  refine Set.Finite.of_finite_image ?_ hbij.injOn
  rw [hbij.image_eq]
  exact finite_boundarySignSet k c T

/-- For every `1 < k` and `t : ℕ`, the Yang–Chen family `yangChenSet k t` is finite. -/
theorem finite_yangChenSet {k : ℕ} (hk : 1 < k) (t : ℕ) : (yangChenSet k t).Finite := by
  rw [yangChenSet_eq_repDiffTailSet_zero]
  exact finite_repDiffTailSet hk 0 t

/-- For every `1 < k` and `m, t : ℕ`, the Yan–Shan family `yanShanSet k m t` is finite. -/
theorem finite_yanShanSet {k : ℕ} (hk : 1 < k) (m t : ℕ) : (yanShanSet k m t).Finite := by
  rw [yanShanSet_eq_repDiffTailSet]
  exact finite_repDiffTailSet hk ((m : ℤ) + 1) (m * k + t)

/-- For every `1 < k`, `c : ℤ`, and `T : ℕ`, the cardinality `repDiffTailCount k c T` equals the
cardinality of `boundarySignSet k c T`. -/
theorem repDiffTailCount_eq_ncard_boundarySignSet {k : ℕ} (hk : 1 < k) (c : ℤ) (T : ℕ) :
    repDiffTailCount k c T = (boundarySignSet k c T).ncard := by
  rw [repDiffTailCount_def]
  exact (bijOn_toBoundarySign hk c T).ncard_eq

/-- At `k = 2` and `t = 1`, there are exactly `2` subsets `A ⊆ ℕ` satisfying
`R_{1, 2}(A, n) = R_{1, 2}(Aᶜ, n)` for all `n ≥ 1`. -/
theorem yangChenCount_two_one : yangChenCount 2 1 = 2 := by
  rw [yangChenCount_eq_repDiffTailCount_zero,
    repDiffTailCount_eq_ncard_boundarySignSet (by decide : 1 < 2) 0 1]
  let εPos : ℕ → ℤ := fun x ↦ if x = 0 then 1 else if x ≤ 2 then -1 else 0
  let εNeg : ℕ → ℤ := fun x ↦ if x = 0 then -1 else if x ≤ 2 then 1 else 0
  have hset : boundarySignSet 2 0 1 = {εPos, εNeg} := by
    ext ε
    simp only [mem_boundarySignSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, mul_zero]
    constructor
    · rintro ⟨hpm, hzero, hsum⟩
      have hn1 := hsum 1 (by decide) (by decide)
      have hn2 := hsum 2 (by decide) (by decide)
      have hpair1 : Finset.Icc 0 (1 / 2) = {0} := by decide
      have hpair2 : Finset.Icc 0 (2 / 2) = {0, 1} := by decide
      rw [hpair1] at hn1
      rw [hpair2] at hn2
      simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hn1 hn2
      change ε 0 + ε 1 = 0 at hn1
      change (ε 0 + ε 1) + (ε 0 + ε 2) = 0 at hn2
      rcases hpm 0 (by decide) with h0 | h0
      · left
        ext x
        by_cases hx0 : x = 0
        · subst hx0; simp [εPos, h0]
        · by_cases hx1 : x = 1
          · subst hx1
            change ε 1 = -1
            omega
          · by_cases hx2 : x = 2
            · subst hx2
              change ε 2 = -1
              omega
            · have hx3 : x ≥ 3 := by omega
              have hnot2 : ¬x ≤ 2 := by omega
              simp [εPos, hx0, hnot2, hzero x hx3]
      · right
        ext x
        by_cases hx0 : x = 0
        · subst hx0; simp [εNeg, h0]
        · by_cases hx1 : x = 1
          · subst hx1
            change ε 1 = 1
            omega
          · by_cases hx2 : x = 2
            · subst hx2
              change ε 2 = 1
              omega
            · have hx3 : x ≥ 3 := by omega
              have hnot2 : ¬x ≤ 2 := by omega
              simp [εNeg, hx0, hnot2, hzero x hx3]
    · rintro (rfl | rfl)
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx
          by_cases hx0 : x = 0 <;> simp [εPos, hx0, hx]
        · intro x hx
          have hx0 : x ≠ 0 := by omega
          have hnot2 : ¬x ≤ 2 := by omega
          simp [εPos, hx0, hnot2]
        · intro n hn1 hn2
          have hcases : n = 1 ∨ n = 2 := by omega
          rcases hcases with rfl | rfl <;> decide
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx
          by_cases hx0 : x = 0 <;> simp [εNeg, hx0, hx]
        · intro x hx
          have hx0 : x ≠ 0 := by omega
          have hnot2 : ¬x ≤ 2 := by omega
          simp [εNeg, hx0, hnot2]
        · intro n hn1 hn2
          have hcases : n = 1 ∨ n = 2 := by omega
          rcases hcases with rfl | rfl <;> decide
  have hne : εPos ≠ εNeg := by
    intro h
    have h0 := congrFun h 0
    simp [εPos, εNeg] at h0
  rw [hset, Set.ncard_pair hne]

end

end NumberTheory
