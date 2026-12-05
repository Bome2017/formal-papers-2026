module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Narayanan, Tamon Stephen, "A note
   on the exact partition polytope of Frieze and Teng", arXiv:2605.26505,
   https://arxiv.org/abs/2605.26505. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26505.Polytope

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.NormNum

/-!
# The Frieze–Teng Exact Partition Polytope $P_R$

Formalization of the `Exact Partition` problem, Frieze and Teng's LP relaxation $P_R$ of
`ILP2`, its full-dimensionality and boundedness, coordinate support sets
$I_1(\mathbf{v}), I_0(\mathbf{v}), I_f(\mathbf{v}), I^*(\mathbf{v})$, and vertex classes
$V_0, V_1, V_2$.

## Main declarations

- `IsExactPartitionSet`, `HasExactPartition`: balanced $m$-element partition with equal
  complement sum.
- `instanceTotal`, `instanceMax`, `bigM`, `complementWeight`, `epsParam`: Frieze–Teng
  instance parameters $S$, $s_{\max}$, $M = S + 1$, $d_i = s_{\max} - s_i$, and
  $\epsilon = \frac{1}{2M}$.
- `FriezeTengFacet`, `instFintypeFriezeTengFacet`, `friezeTengPolytope`: the $4m + 2$
  constraints defining $P_R \subseteq \mathbb{R}^{2m}$.
- `half_mem_strictInterior_friezeTengPolytope`, `polytopeDim_friezeTengPolytope`,
  `isBounded_friezeTengPolytope`: nonemptiness of strict interior ($\frac{1}{2}\mathbf{1}$),
  full dimension $2m$, and boundedness.
- `oneSupport`, `zeroSupport`, `fracSupport`, `posSupport`, `sum_mul_eq_sum_posSupport`,
  `card_oneSupport_le_of_mem_friezeTengPolytope`, `card_activeFacets_friezeTengPolytope`:
  coordinate index sets, positive-support sums, the $|I_1(\mathbf{x})| \le m$ bound, and active
  facet counting.
- `vertexClass0`, `vertexClass1`, `vertexClass2`,
  `isDegenerateVertex_iff_mem_vertexClass1_and_both_knapsack`: partition of vertices of $P_R$
  into $V_0, V_1, V_2$ and characterization of degenerate vertices via $V_1$.

## Source correspondence

- `main_1_.tex` (`arXiv:2605.26505v1`): Section 2 and Section 2.1
  (lines 154--215).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_26505

section FriezeTengPolytope

/-- A subset `I` of `Fin (2 * m)` represents a valid `Exact Partition` solution for `s` if it
has cardinality `m` and its element sum equals the sum of its complement. -/
def IsExactPartitionSet {m : ℕ} (s : Fin (2 * m) → ℤ) (I : Finset (Fin (2 * m))) : Prop :=
  I.card = m ∧ ∑ i ∈ I, s i = ∑ i ∈ Finset.univ \ I, s i

lemma isExactPartitionSet_def {m : ℕ} (s : Fin (2 * m) → ℤ) (I : Finset (Fin (2 * m))) :
    IsExactPartitionSet s I = (I.card = m ∧ ∑ i ∈ I, s i = ∑ i ∈ Finset.univ \ I, s i) := by rfl

@[simp, grind =]
lemma isExactPartitionSet_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {I : Finset (Fin (2 * m))} :
    IsExactPartitionSet s I ↔ I.card = m ∧ ∑ i ∈ I, s i = ∑ i ∈ Finset.univ \ I, s i :=
  Iff.rfl

/-- An `Exact Partition` instance `s : Fin (2 * m) → ℤ` is a YES-instance if it admits a valid
`Exact Partition` subset. -/
def HasExactPartition {m : ℕ} (s : Fin (2 * m) → ℤ) : Prop :=
  ∃ I : Finset (Fin (2 * m)), IsExactPartitionSet s I

lemma hasExactPartition_def {m : ℕ} (s : Fin (2 * m) → ℤ) :
    HasExactPartition s = (∃ I : Finset (Fin (2 * m)), IsExactPartitionSet s I) := by rfl

@[simp, grind =]
lemma hasExactPartition_iff {m : ℕ} {s : Fin (2 * m) → ℤ} :
    HasExactPartition s ↔ ∃ I : Finset (Fin (2 * m)), IsExactPartitionSet s I := Iff.rfl

/-- Total sum `S = ∑ i, s i` of an `Exact Partition` instance. -/
def instanceTotal {m : ℕ} (s : Fin (2 * m) → ℤ) : ℤ :=
  ∑ i : Fin (2 * m), s i

lemma instanceTotal_def {m : ℕ} (s : Fin (2 * m) → ℤ) :
    instanceTotal s = ∑ i : Fin (2 * m), s i := by rfl

lemma sum_eq_complement_iff_two_mul_eq {m : ℕ} (s : Fin (2 * m) → ℤ)
    (I : Finset (Fin (2 * m))) :
    ∑ i ∈ I, s i = ∑ i ∈ Finset.univ \ I, s i ↔ 2 * ∑ i ∈ I, s i = instanceTotal s := by
  have hpart : ∑ i ∈ I, s i + ∑ i ∈ Finset.univ \ I, s i = instanceTotal s := by
    rw [instanceTotal_def, ← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
  omega

/-- Largest element `s_max` of a nonempty `Exact Partition` instance (defaulting to `0` when
`m = 0`). -/
@[expose]
def instanceMax {m : ℕ} (s : Fin (2 * m) → ℤ) : ℤ :=
  if h : 0 < m then Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ s else 0

lemma instanceMax_def {m : ℕ} (s : Fin (2 * m) → ℤ) :
    instanceMax s =
      if h : 0 < m then Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ s else 0 := by rfl

lemma le_instanceMax {m : ℕ} (hm : 0 < m) (s : Fin (2 * m) → ℤ) (i : Fin (2 * m)) :
    s i ≤ instanceMax s := by
  rw [instanceMax_def]
  split_ifs
  exact Finset.le_sup' s (Finset.mem_univ i)

lemma exists_eq_instanceMax {m : ℕ} (hm : 0 < m) (s : Fin (2 * m) → ℤ) :
    ∃ i : Fin (2 * m), s i = instanceMax s := by
  rw [instanceMax_def]
  split_ifs
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ s
  exact ⟨i, hi.symm⟩

lemma instanceMax_pos {m : ℕ} (hm : 0 < m) {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 < s i) :
    0 < instanceMax s :=
  lt_of_lt_of_le (hs ⟨0, by omega⟩) (le_instanceMax hm s ⟨0, by omega⟩)

lemma instanceMax_nonneg {m : ℕ} (hm : 0 < m) {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ instanceMax s :=
  le_trans (hs ⟨0, by omega⟩) (le_instanceMax hm s ⟨0, by omega⟩)

lemma instanceMax_le_instanceTotal {m : ℕ} (hm : 0 < m) {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) :
    instanceMax s ≤ instanceTotal s := by
  obtain ⟨i, hi⟩ := exists_eq_instanceMax hm s
  rw [← hi, instanceTotal_def]
  exact Finset.single_le_sum (fun j _ ↦ hs j) (Finset.mem_univ i)

/-- Parameter `M = S + 1` in Frieze and Teng's formulation `ILP2`. -/
@[expose]
def bigM {m : ℕ} (s : Fin (2 * m) → ℤ) : ℤ :=
  instanceTotal s + 1

lemma bigM_def {m : ℕ} (s : Fin (2 * m) → ℤ) : bigM s = instanceTotal s + 1 := by rfl

lemma instanceTotal_nonneg {m : ℕ} {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ instanceTotal s :=
  Finset.sum_nonneg fun i _ ↦ hs i

lemma bigM_pos {m : ℕ} {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) : 0 < bigM s := by
  have hS := instanceTotal_nonneg hs
  rw [bigM_def]
  omega

lemma two_le_bigM {m : ℕ} (hm : 0 < m) {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 < s i) :
    2 ≤ bigM s := by
  have h1 : (1 : ℤ) ≤ instanceTotal s :=
    le_trans (hs ⟨0, by omega⟩)
      (Finset.single_le_sum (fun j _ ↦ (hs j).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * m))))
  rw [bigM_def]
  omega

lemma three_le_bigM {m : ℕ} (hm : 0 < m) {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 < s i) :
    3 ≤ bigM s := by
  have h1lt : 1 < 2 * m := by omega
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let i1 : Fin (2 * m) := ⟨1, h1lt⟩
  have hne : i0 ≠ i1 := fun h ↦ by have := Fin.mk.inj h; omega
  have h0 : (1 : ℤ) ≤ s i0 := hs i0
  have h1 : (1 : ℤ) ≤ s i1 := hs i1
  have hsum : s i0 + s i1 ≤ instanceTotal s :=
    Finset.add_le_sum (fun j _ ↦ (hs j).le) (Finset.mem_univ i0) (Finset.mem_univ i1) hne
  rw [bigM_def]
  omega

/-- Complement weights `d_i = s_max - s_i` in constraint `(K2)` of `ILP2`. -/
@[expose]
def complementWeight {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m)) : ℤ :=
  instanceMax s - s i

lemma complementWeight_def {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m)) :
    complementWeight s i = instanceMax s - s i := by rfl

lemma complementWeight_nonneg {m : ℕ} (hm : 0 < m) (s : Fin (2 * m) → ℤ) (i : Fin (2 * m)) :
    0 ≤ complementWeight s i := by
  rw [complementWeight_def]
  linarith [le_instanceMax hm s i]

lemma sum_complementWeight (m : ℕ) (s : Fin (2 * m) → ℤ) :
    ∑ i : Fin (2 * m), complementWeight s i =
      2 * (m : ℤ) * instanceMax s - instanceTotal s := by
  simp only [complementWeight_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, instanceTotal_def]
  push_cast
  ring

lemma weight_add_complementWeight {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m)) :
    (bigM s + s i) + (bigM s + complementWeight s i) = 2 * bigM s + instanceMax s := by
  rw [complementWeight_def]
  ring

/-- Perturbation parameter `ε = 1 / (2M)` in constraints `(K1)` and `(K2)` of `ILP2`. -/
@[expose]
noncomputable def epsParam {m : ℕ} (s : Fin (2 * m) → ℤ) : ℝ :=
  1 / (2 * (bigM s : ℝ))

lemma epsParam_def {m : ℕ} (s : Fin (2 * m) → ℤ) :
    epsParam s = 1 / (2 * (bigM s : ℝ)) := by rfl

lemma epsParam_pos {m : ℕ} {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) : 0 < epsParam s := by
  have hM : (0 : ℝ) < bigM s := Int.cast_pos.mpr (bigM_pos hs)
  rw [epsParam_def]
  positivity

lemma epsParam_lt_half {m : ℕ} (hm : 0 < m) {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 < s i) :
    epsParam s < 1 / 2 := by
  have hM : (2 : ℝ) ≤ bigM s := by exact_mod_cast two_le_bigM hm hs
  rw [epsParam_def, one_div_lt_one_div (by positivity) (by positivity)]
  linarith

/-- Labels for the `4m + 2` defining halfspaces of the Frieze–Teng polytope `P_R`:
`2m` lower box constraints `x_i ≥ 0`, `2m` upper box constraints `x_i ≤ 1`, and the two
knapsack constraints `(K1)` and `(K2)`. -/
inductive FriezeTengFacet (m : ℕ) : Type
  | boxLower : Fin (2 * m) → FriezeTengFacet m
  | boxUpper : Fin (2 * m) → FriezeTengFacet m
  | knapsack1 : FriezeTengFacet m
  | knapsack2 : FriezeTengFacet m
  deriving DecidableEq

/-- Equivalence between `FriezeTengFacet m` and `Fin (2 * m) ⊕ Fin (2 * m) ⊕ Unit ⊕ Unit`. -/
@[expose]
def friezeTengFacetEquiv (m : ℕ) :
    FriezeTengFacet m ≃ Fin (2 * m) ⊕ Fin (2 * m) ⊕ Unit ⊕ Unit where
  toFun
    | .boxLower i => Sum.inl i
    | .boxUpper i => Sum.inr (Sum.inl i)
    | .knapsack1 => Sum.inr (Sum.inr (Sum.inl ()))
    | .knapsack2 => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl i => .boxLower i
    | Sum.inr (Sum.inl i) => .boxUpper i
    | Sum.inr (Sum.inr (Sum.inl ())) => .knapsack1
    | Sum.inr (Sum.inr (Sum.inr ())) => .knapsack2
  left_inv
    | .boxLower _ => rfl
    | .boxUpper _ => rfl
    | .knapsack1 => rfl
    | .knapsack2 => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr (Sum.inl ())) => rfl
    | Sum.inr (Sum.inr (Sum.inr ())) => rfl

/-- Finite type instance on the `4m + 2` defining halfspace labels `FriezeTengFacet m`. -/
instance instFintypeFriezeTengFacet (m : ℕ) : Fintype (FriezeTengFacet m) :=
  Fintype.ofEquiv _ (friezeTengFacetEquiv m).symm

@[simp]
lemma card_friezeTengFacet (m : ℕ) : Fintype.card (FriezeTengFacet m) = 4 * m + 2 := by
  rw [Fintype.card_congr (friezeTengFacetEquiv m)]
  simp
  omega

/-- The LP relaxation polytope `P_R` of Frieze and Teng's formulation `ILP2` for an integer
instance `s : Fin (2 * m) → ℤ`. -/
@[expose]
noncomputable def friezeTengPolytope {m : ℕ} (s : Fin (2 * m) → ℤ) :
    GeomHPolytope (FriezeTengFacet m) (2 * m) where
  normal
    | .boxLower i => fun j ↦ if j = i then -1 else 0
    | .boxUpper i => fun j ↦ if j = i then 1 else 0
    | .knapsack1 => fun j ↦ ((bigM s + s j : ℤ) : ℝ)
    | .knapsack2 => fun j ↦ ((bigM s + complementWeight s j : ℤ) : ℝ)
  bound
    | .boxLower _ => 0
    | .boxUpper _ => 1
    | .knapsack1 => (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s
    | .knapsack2 =>
        ((∑ i, complementWeight s i : ℤ) : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s

@[simp]
lemma friezeTengPolytope_normal_boxLower {m : ℕ} (s : Fin (2 * m) → ℤ) (i j : Fin (2 * m)) :
    (friezeTengPolytope s).normal (.boxLower i) j = if j = i then -1 else 0 := rfl

@[simp]
lemma friezeTengPolytope_normal_boxUpper {m : ℕ} (s : Fin (2 * m) → ℤ) (i j : Fin (2 * m)) :
    (friezeTengPolytope s).normal (.boxUpper i) j = if j = i then 1 else 0 := rfl

@[simp]
lemma friezeTengPolytope_normal_knapsack1 {m : ℕ} (s : Fin (2 * m) → ℤ) (j : Fin (2 * m)) :
    (friezeTengPolytope s).normal .knapsack1 j = ((bigM s + s j : ℤ) : ℝ) := rfl

@[simp]
lemma friezeTengPolytope_normal_knapsack2 {m : ℕ} (s : Fin (2 * m) → ℤ) (j : Fin (2 * m)) :
    (friezeTengPolytope s).normal .knapsack2 j =
      ((bigM s + complementWeight s j : ℤ) : ℝ) := rfl

@[simp]
lemma friezeTengPolytope_bound_boxLower {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m)) :
    (friezeTengPolytope s).bound (.boxLower i) = 0 := rfl

@[simp]
lemma friezeTengPolytope_bound_boxUpper {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m)) :
    (friezeTengPolytope s).bound (.boxUpper i) = 1 := rfl

@[simp]
lemma friezeTengPolytope_bound_knapsack1 {m : ℕ} (s : Fin (2 * m) → ℤ) :
    (friezeTengPolytope s).bound .knapsack1 =
      (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := rfl

@[simp]
lemma friezeTengPolytope_bound_knapsack2 {m : ℕ} (s : Fin (2 * m) → ℤ) :
    (friezeTengPolytope s).bound .knapsack2 =
      ((∑ i, complementWeight s i : ℤ) : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := rfl

private lemma dot_boxLower {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m))
    (x : Fin (2 * m) → ℝ) :
    (friezeTengPolytope s).normal (.boxLower i) ⬝ᵥ x = -x i := by
  simp [dotProduct]

private lemma dot_boxUpper {m : ℕ} (s : Fin (2 * m) → ℤ) (i : Fin (2 * m))
    (x : Fin (2 * m) → ℝ) :
    (friezeTengPolytope s).normal (.boxUpper i) ⬝ᵥ x = x i := by
  simp [dotProduct]

/-- Membership in `friezeTengPolytope s` unfolded into box constraints and `(K1)`, `(K2)`. -/
theorem mem_friezeTengPolytope_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {x : Fin (2 * m) → ℝ} :
    x ∈ (friezeTengPolytope s).carrier ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∑ i, ((bigM s + s i : ℤ) : ℝ) * x i ≤
        (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s ∧
      ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * x i ≤
        ((∑ i, complementWeight s i : ℤ) : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := by
  rw [GeomHPolytope.mem_carrier_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · have h0 := h (.boxLower i)
      rw [dot_boxLower, friezeTengPolytope_bound_boxLower] at h0
      linarith
    · have h1 := h (.boxUpper i)
      rw [dot_boxUpper, friezeTengPolytope_bound_boxUpper] at h1
      exact h1
    · simpa [dotProduct] using h .knapsack1
    · simpa [dotProduct] using h .knapsack2
  · rintro ⟨hbox, hk1, hk2⟩ f
    cases f with
    | boxLower i =>
        rw [dot_boxLower, friezeTengPolytope_bound_boxLower]
        linarith [(hbox i).1]
    | boxUpper i =>
        rw [dot_boxUpper, friezeTengPolytope_bound_boxUpper]
        exact (hbox i).2
    | knapsack1 => simpa [dotProduct] using hk1
    | knapsack2 => simpa [dotProduct] using hk2

@[grind =]
lemma boxLower_mem_activeFacets_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {x : Fin (2 * m) → ℝ}
    {i : Fin (2 * m)} :
    FriezeTengFacet.boxLower i ∈ (friezeTengPolytope s).activeFacets x ↔ x i = 0 := by
  rw [GeomHPolytope.mem_activeFacets_iff, dot_boxLower, friezeTengPolytope_bound_boxLower,
    neg_eq_zero]

@[grind =]
lemma boxUpper_mem_activeFacets_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {x : Fin (2 * m) → ℝ}
    {i : Fin (2 * m)} :
    FriezeTengFacet.boxUpper i ∈ (friezeTengPolytope s).activeFacets x ↔ x i = 1 := by
  rw [GeomHPolytope.mem_activeFacets_iff, dot_boxUpper, friezeTengPolytope_bound_boxUpper]

@[grind =]
lemma knapsack1_mem_activeFacets_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {x : Fin (2 * m) → ℝ} :
    FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets x ↔
      ∑ i, ((bigM s + s i : ℤ) : ℝ) * x i =
        (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := by
  rw [GeomHPolytope.mem_activeFacets_iff]
  simp [dotProduct]

@[grind =]
lemma knapsack2_mem_activeFacets_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {x : Fin (2 * m) → ℝ} :
    FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets x ↔
      ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * x i =
        ((∑ i, complementWeight s i : ℤ) : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) + epsParam s := by
  rw [GeomHPolytope.mem_activeFacets_iff]
  simp [dotProduct]

/-- The midpoint `(1 / 2, ..., 1 / 2)` lies in the strict interior of `friezeTengPolytope s`
whenever all input integers are nonnegative. -/
theorem half_mem_strictInterior_friezeTengPolytope {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) :
    (fun _ : Fin (2 * m) ↦ (1 / 2 : ℝ)) ∈ (friezeTengPolytope s).strictInterior := by
  have heps := epsParam_pos hs
  rw [GeomHPolytope.mem_strictInterior_iff]
  intro f
  cases f with
  | boxLower i =>
      rw [dot_boxLower, friezeTengPolytope_bound_boxLower]
      norm_num
  | boxUpper i =>
      rw [dot_boxUpper, friezeTengPolytope_bound_boxUpper]
      norm_num
  | knapsack1 =>
      simp only [dotProduct, friezeTengPolytope_normal_knapsack1,
        friezeTengPolytope_bound_knapsack1]
      have hsum : ∑ x : Fin (2 * m), ((bigM s + s x : ℤ) : ℝ) * (1 / 2 : ℝ) =
          (instanceTotal s : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) := by
        simp only [← Finset.sum_mul, Int.cast_add, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        rw [← Int.cast_sum, ← instanceTotal_def]
        ring
      linarith
  | knapsack2 =>
      simp only [dotProduct, friezeTengPolytope_normal_knapsack2,
        friezeTengPolytope_bound_knapsack2]
      have hsum : ∑ x : Fin (2 * m), ((bigM s + complementWeight s x : ℤ) : ℝ) * (1 / 2 : ℝ) =
          ((∑ i, complementWeight s i : ℤ) : ℝ) / 2 + (m : ℝ) * (bigM s : ℝ) := by
        simp only [← Finset.sum_mul, Int.cast_add, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        rw [← Int.cast_sum]
        ring
      linarith

/-- Whenever all input integers are nonnegative, `friezeTengPolytope s` is full-dimensional
with `polytopeDim (friezeTengPolytope s) = 2 * m`. -/
theorem polytopeDim_friezeTengPolytope {m : ℕ} {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) :
    polytopeDim (friezeTengPolytope s) = 2 * m :=
  polytopeDim_eq_of_strictInterior_nonempty (friezeTengPolytope s)
    ⟨_, half_mem_strictInterior_friezeTengPolytope hs⟩

/-- `friezeTengPolytope s` is bounded since it is contained in `[0, 1]^(2 * m)`. -/
theorem isBounded_friezeTengPolytope {m : ℕ} (s : Fin (2 * m) → ℤ) :
    Bornology.IsBounded (friezeTengPolytope s).carrier := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
  have hbox := (mem_friezeTengPolytope_iff.mp hx).1
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hbox i).1]
  exact (hbox i).2

/-- Index set `I₁(v) = {i | v_i = 1}` of coordinates equal to `1`. -/
@[expose]
noncomputable def oneSupport {m : ℕ} (v : Fin (2 * m) → ℝ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i ↦ v i = 1

/-- Index set `I₀(v) = {i | v_i = 0}` of coordinates equal to `0`. -/
@[expose]
noncomputable def zeroSupport {m : ℕ} (v : Fin (2 * m) → ℝ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i ↦ v i = 0

/-- Index set `I_f(v) = {i | 0 < v_i ∧ v_i < 1}` of strictly fractional coordinates. -/
@[expose]
noncomputable def fracSupport {m : ℕ} (v : Fin (2 * m) → ℝ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i ↦ 0 < v i ∧ v i < 1

/-- Support index set `I*(v) = I₁(v) ∪ I_f(v)` of strictly positive coordinates in `[0, 1]^(2m)`. -/
@[expose]
noncomputable def posSupport {m : ℕ} (v : Fin (2 * m) → ℝ) : Finset (Fin (2 * m)) :=
  oneSupport v ∪ fracSupport v

@[simp, grind =]
lemma mem_oneSupport_iff {m : ℕ} {v : Fin (2 * m) → ℝ} {i : Fin (2 * m)} :
    i ∈ oneSupport v ↔ v i = 1 := by
  simp [oneSupport]

@[simp, grind =]
lemma mem_zeroSupport_iff {m : ℕ} {v : Fin (2 * m) → ℝ} {i : Fin (2 * m)} :
    i ∈ zeroSupport v ↔ v i = 0 := by
  simp [zeroSupport]

@[simp, grind =]
lemma mem_fracSupport_iff {m : ℕ} {v : Fin (2 * m) → ℝ} {i : Fin (2 * m)} :
    i ∈ fracSupport v ↔ 0 < v i ∧ v i < 1 := by
  simp [fracSupport]

@[simp, grind =]
lemma mem_posSupport_iff {m : ℕ} {v : Fin (2 * m) → ℝ} {i : Fin (2 * m)} :
    i ∈ posSupport v ↔ v i = 1 ∨ (0 < v i ∧ v i < 1) := by
  simp [posSupport]

lemma disjoint_oneSupport_zeroSupport {m : ℕ} (v : Fin (2 * m) → ℝ) :
    Disjoint (oneSupport v) (zeroSupport v) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi0
  rw [mem_oneSupport_iff] at hi1
  rw [mem_zeroSupport_iff] at hi0
  linarith

lemma disjoint_oneSupport_fracSupport {m : ℕ} (v : Fin (2 * m) → ℝ) :
    Disjoint (oneSupport v) (fracSupport v) := by
  rw [Finset.disjoint_left]
  intro i hi1 hif
  rw [mem_oneSupport_iff] at hi1
  rw [mem_fracSupport_iff] at hif
  linarith

lemma disjoint_zeroSupport_fracSupport {m : ℕ} (v : Fin (2 * m) → ℝ) :
    Disjoint (zeroSupport v) (fracSupport v) := by
  rw [Finset.disjoint_left]
  intro i hi0 hif
  rw [mem_zeroSupport_iff] at hi0
  rw [mem_fracSupport_iff] at hif
  linarith

lemma union_oneSupport_zeroSupport_fracSupport {m : ℕ} {v : Fin (2 * m) → ℝ}
    (hbox : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    oneSupport v ∪ (zeroSupport v ∪ fracSupport v) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_oneSupport_iff, mem_zeroSupport_iff, mem_fracSupport_iff,
    Finset.mem_univ, iff_true]
  rcases eq_or_lt_of_le (hbox i).1 with h0 | h0
  · exact Or.inr (Or.inl h0.symm)
  · rcases eq_or_lt_of_le (hbox i).2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨h0, h1⟩)

lemma card_oneSupport_add_zeroSupport_add_fracSupport {m : ℕ} {v : Fin (2 * m) → ℝ}
    (hbox : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    (oneSupport v).card + (zeroSupport v).card + (fracSupport v).card = 2 * m := by
  have h1 : Disjoint (oneSupport v) (zeroSupport v ∪ fracSupport v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_oneSupport_zeroSupport v, disjoint_oneSupport_fracSupport v⟩
  have h2 : Disjoint (zeroSupport v) (fracSupport v) := disjoint_zeroSupport_fracSupport v
  have hcard : (oneSupport v ∪ (zeroSupport v ∪ fracSupport v)).card = 2 * m := by
    rw [union_oneSupport_zeroSupport_fracSupport hbox, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2, ← add_assoc] at hcard
  exact hcard

lemma sum_mul_eq_sum_oneSupport_add_fracSupport {m : ℕ} (w v : Fin (2 * m) → ℝ)
    (hbox : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    ∑ i, w i * v i = ∑ i ∈ oneSupport v, w i + ∑ i ∈ fracSupport v, w i * v i := by
  have huniv : ∑ i : Fin (2 * m), w i * v i =
      ∑ i ∈ oneSupport v ∪ (zeroSupport v ∪ fracSupport v), w i * v i := by
    rw [union_oneSupport_zeroSupport_fracSupport hbox]
  have h1 : Disjoint (oneSupport v) (zeroSupport v ∪ fracSupport v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_oneSupport_zeroSupport v, disjoint_oneSupport_fracSupport v⟩
  have h2 : Disjoint (zeroSupport v) (fracSupport v) := disjoint_zeroSupport_fracSupport v
  rw [huniv, Finset.sum_union h1, Finset.sum_union h2]
  have hone : ∑ i ∈ oneSupport v, w i * v i = ∑ i ∈ oneSupport v, w i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mem_oneSupport_iff.mp hi, mul_one]
  have hzero : ∑ i ∈ zeroSupport v, w i * v i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [mem_zeroSupport_iff.mp hi, mul_zero]
  rw [hone, hzero, zero_add]

lemma sum_eq_card_oneSupport_add_fracSupport {m : ℕ} {v : Fin (2 * m) → ℝ}
    (hbox : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    ∑ i, v i = ((oneSupport v).card : ℝ) + ∑ i ∈ fracSupport v, v i := by
  have h := sum_mul_eq_sum_oneSupport_add_fracSupport (fun _ ↦ 1) v hbox
  simpa using h

/-- For any point `v ∈ [0, 1]^(2m)`, summing `w i * v i` over `Fin (2 * m)` agrees with
summing over `posSupport v = I₁(v) ∪ I_f(v)`. -/
lemma sum_mul_eq_sum_posSupport {m : ℕ} (w v : Fin (2 * m) → ℝ)
    (hbox : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    ∑ i, w i * v i = ∑ i ∈ posSupport v, w i * v i := by
  rw [posSupport, Finset.sum_union (disjoint_oneSupport_fracSupport v),
    sum_mul_eq_sum_oneSupport_add_fracSupport w v hbox]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) rfl
  rw [mem_oneSupport_iff.mp hi, mul_one]

/-- At every point `x` of `friezeTengPolytope s` (with nonnegative input weights), at most
`m` coordinates equal `1` (`|I₁(x)| ≤ m`). -/
theorem card_oneSupport_le_of_mem_friezeTengPolytope {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hs : ∀ i, 0 ≤ s i) {x : Fin (2 * m) → ℝ}
    (hx : x ∈ (friezeTengPolytope s).carrier) :
    (oneSupport x).card ≤ m := by
  by_contra! hlt
  obtain ⟨hbox, hk1, _⟩ := mem_friezeTengPolytope_iff.mp hx
  have hS_nn : (0 : ℝ) ≤ instanceTotal s := by exact_mod_cast instanceTotal_nonneg hs
  have hM_eq : (bigM s : ℝ) = (instanceTotal s : ℝ) + 1 := by
    rw [bigM_def]; push_cast; ring
  have hM_ge : (1 : ℝ) ≤ bigM s := by linarith
  have heps_le : epsParam s ≤ 1 / 2 := by
    rw [epsParam_def]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hterm_nn : ∀ i : Fin (2 * m), 0 ≤ ((bigM s + s i : ℤ) : ℝ) * x i := fun i ↦ by
    have hsi : (0 : ℝ) ≤ s i := by exact_mod_cast hs i
    have hcoef : (0 : ℝ) ≤ ((bigM s + s i : ℤ) : ℝ) := by push_cast; linarith
    exact mul_nonneg hcoef (hbox i).1
  have hsub_le : ∑ i ∈ oneSupport x, ((bigM s + s i : ℤ) : ℝ) * x i ≤
      ∑ i, ((bigM s + s i : ℤ) : ℝ) * x i :=
    Finset.sum_le_univ_sum_of_nonneg hterm_nn
  have hone_ge : ((oneSupport x).card : ℝ) * (bigM s : ℝ) ≤
      ∑ i ∈ oneSupport x, ((bigM s + s i : ℤ) : ℝ) * x i := by
    have hconst : ((oneSupport x).card : ℝ) * (bigM s : ℝ) =
        ∑ _ ∈ oneSupport x, (bigM s : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [mem_oneSupport_iff.mp hi, mul_one]
    have hsi : (0 : ℝ) ≤ s i := by exact_mod_cast hs i
    push_cast; linarith
  have hcard_ge : ((m : ℝ) + 1) * (bigM s : ℝ) ≤ ((oneSupport x).card : ℝ) * (bigM s : ℝ) := by
    have hm1 : (m : ℝ) + 1 ≤ ((oneSupport x).card : ℝ) := by exact_mod_cast hlt
    exact mul_le_mul_of_nonneg_right hm1 (by linarith)
  linarith

private def boxUpperEmb (m : ℕ) : Fin (2 * m) ↪ FriezeTengFacet m :=
  ⟨FriezeTengFacet.boxUpper, fun _ _ h ↦ by injection h⟩

private def boxLowerEmb (m : ℕ) : Fin (2 * m) ↪ FriezeTengFacet m :=
  ⟨FriezeTengFacet.boxLower, fun _ _ h ↦ by injection h⟩

@[simp]
private lemma boxUpperEmb_apply (m : ℕ) (i : Fin (2 * m)) :
    boxUpperEmb m i = FriezeTengFacet.boxUpper i := rfl

@[simp]
private lemma boxLowerEmb_apply (m : ℕ) (i : Fin (2 * m)) :
    boxLowerEmb m i = FriezeTengFacet.boxLower i := rfl

private lemma card_map_boxUpper_union_boxLower {m : ℕ} (x : Fin (2 * m) → ℝ) :
    ((oneSupport x).map (boxUpperEmb m) ∪ (zeroSupport x).map (boxLowerEmb m)).card =
        (oneSupport x).card + (zeroSupport x).card := by
  have hd : Disjoint
      ((oneSupport x).map (boxUpperEmb m))
      ((zeroSupport x).map (boxLowerEmb m)) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [Finset.mem_map, boxUpperEmb_apply, boxLowerEmb_apply] at h1 h2
    rcases h1 with ⟨i, _, rfl⟩
    rcases h2 with ⟨j, _, hj⟩
    cases hj
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]

/-- Exact formula for the number of active constraints of `friezeTengPolytope s` at any
point `x` in terms of `oneSupport x`, `zeroSupport x`, and the two knapsack constraints. -/
theorem card_activeFacets_friezeTengPolytope {m : ℕ} (s : Fin (2 * m) → ℤ)
    (x : Fin (2 * m) → ℝ) :
    ((friezeTengPolytope s).activeFacets x).card =
      (oneSupport x).card + (zeroSupport x).card +
        (if FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets x then 1 else 0) +
        (if FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets x then 1 else 0) := by
  let boxSet : Finset (FriezeTengFacet m) :=
    (oneSupport x).map (boxUpperEmb m) ∪ (zeroSupport x).map (boxLowerEmb m)
  have hmem_boxU : ∀ i : Fin (2 * m), FriezeTengFacet.boxUpper i ∈ boxSet ↔ x i = 1 :=
    fun i ↦ by simp [boxSet]
  have hmem_boxL : ∀ i : Fin (2 * m), FriezeTengFacet.boxLower i ∈ boxSet ↔ x i = 0 :=
    fun i ↦ by simp [boxSet]
  have hk1_not : FriezeTengFacet.knapsack1 ∉ boxSet := by simp [boxSet]
  have hk2_not : FriezeTengFacet.knapsack2 ∉ boxSet := by simp [boxSet]
  have hbox_card : boxSet.card = (oneSupport x).card + (zeroSupport x).card :=
    card_map_boxUpper_union_boxLower x
  by_cases hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets x <;>
    by_cases hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets x
  · have heq : (friezeTengPolytope s).activeFacets x =
        insert FriezeTengFacet.knapsack1 (insert FriezeTengFacet.knapsack2 boxSet) := by
      ext f
      cases f
      · exact boxLower_mem_activeFacets_iff.trans ((hmem_boxL _).symm.trans (by simp))
      · exact boxUpper_mem_activeFacets_iff.trans ((hmem_boxU _).symm.trans (by simp))
      · exact iff_of_true hk1 (by simp)
      · exact iff_of_true hk2 (by simp)
    have hnot1 : FriezeTengFacet.knapsack1 ∉ insert FriezeTengFacet.knapsack2 boxSet := by
      simp [hk1_not]
    conv_lhs =>
      rw [heq, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hk2_not, hbox_card]
    simp only [hk1, hk2, ↓reduceIte]
  · have heq : (friezeTengPolytope s).activeFacets x =
        insert FriezeTengFacet.knapsack1 boxSet := by
      ext f
      cases f
      · exact boxLower_mem_activeFacets_iff.trans ((hmem_boxL _).symm.trans (by simp))
      · exact boxUpper_mem_activeFacets_iff.trans ((hmem_boxU _).symm.trans (by simp))
      · exact iff_of_true hk1 (by simp)
      · exact iff_of_false hk2 (by simp [hk2_not])
    conv_lhs => rw [heq, Finset.card_insert_of_notMem hk1_not, hbox_card]
    simp only [hk1, hk2, ↓reduceIte]
  · have heq : (friezeTengPolytope s).activeFacets x =
        insert FriezeTengFacet.knapsack2 boxSet := by
      ext f
      cases f
      · exact boxLower_mem_activeFacets_iff.trans ((hmem_boxL _).symm.trans (by simp))
      · exact boxUpper_mem_activeFacets_iff.trans ((hmem_boxU _).symm.trans (by simp))
      · exact iff_of_false hk1 (by simp [hk1_not])
      · exact iff_of_true hk2 (by simp)
    conv_lhs => rw [heq, Finset.card_insert_of_notMem hk2_not, hbox_card]
    simp only [hk1, hk2, ↓reduceIte]
  · have heq : (friezeTengPolytope s).activeFacets x = boxSet := by
      ext f
      cases f
      · exact boxLower_mem_activeFacets_iff.trans (hmem_boxL _).symm
      · exact boxUpper_mem_activeFacets_iff.trans (hmem_boxU _).symm
      · exact iff_of_false hk1 hk1_not
      · exact iff_of_false hk2 hk2_not
    conv_lhs => rw [heq, hbox_card]
    simp only [hk1, hk2, ↓reduceIte]
    rfl

/-- Vertex class `V₀`: vertices of `P_R` with `2m` active box constraints (all integer
coordinates). -/
@[expose]
def vertexClass0 {m : ℕ} (s : Fin (2 * m) → ℤ) : Set (Fin (2 * m) → ℝ) :=
  {v ∈ polytopeVertices (friezeTengPolytope s) | (oneSupport v).card + (zeroSupport v).card = 2 * m}

/-- Vertex class `V₁`: vertices of `P_R` with `2m - 1` active box constraints (one fractional
coordinate). -/
@[expose]
def vertexClass1 {m : ℕ} (s : Fin (2 * m) → ℤ) : Set (Fin (2 * m) → ℝ) :=
  {v ∈ polytopeVertices (friezeTengPolytope s) |
    (oneSupport v).card + (zeroSupport v).card = 2 * m - 1}

/-- Vertex class `V₂`: vertices of `P_R` with `2m - 2` active box constraints (two fractional
coordinates). -/
@[expose]
def vertexClass2 {m : ℕ} (s : Fin (2 * m) → ℤ) : Set (Fin (2 * m) → ℝ) :=
  {v ∈ polytopeVertices (friezeTengPolytope s) |
    (oneSupport v).card + (zeroSupport v).card = 2 * m - 2}

@[simp, grind =]
lemma mem_vertexClass0_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {v : Fin (2 * m) → ℝ} :
    v ∈ vertexClass0 s ↔
      v ∈ polytopeVertices (friezeTengPolytope s) ∧
      (oneSupport v).card + (zeroSupport v).card = 2 * m := Iff.rfl

@[simp, grind =]
lemma mem_vertexClass1_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {v : Fin (2 * m) → ℝ} :
    v ∈ vertexClass1 s ↔
      v ∈ polytopeVertices (friezeTengPolytope s) ∧
      (oneSupport v).card + (zeroSupport v).card = 2 * m - 1 := Iff.rfl

@[simp, grind =]
lemma mem_vertexClass2_iff {m : ℕ} {s : Fin (2 * m) → ℤ} {v : Fin (2 * m) → ℝ} :
    v ∈ vertexClass2 s ↔
      v ∈ polytopeVertices (friezeTengPolytope s) ∧
      (oneSupport v).card + (zeroSupport v).card = 2 * m - 2 := Iff.rfl

/-- Every vertex of `P_R` has at least `2m - 2` integral coordinates and at most `2` fractional
coordinates. -/
theorem card_fracSupport_le_two_of_mem_polytopeVertices {m : ℕ} {s : Fin (2 * m) → ℤ}
    {v : Fin (2 * m) → ℝ} (hv : v ∈ polytopeVertices (friezeTengPolytope s)) :
    (fracSupport v).card ≤ 2 ∧ 2 * m - 2 ≤ (oneSupport v).card + (zeroSupport v).card := by
  have hvP := (mem_polytopeVertices_iff.mp hv).1
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
  have hdim : 2 * m ≤ ((friezeTengPolytope s).activeFacets v).card :=
    dim_le_card_activeFacets_of_mem_polytopeVertices hv
  rw [card_activeFacets_friezeTengPolytope] at hdim
  split_ifs at hdim <;> omega

/-- Every vertex of `P_R` belongs to one of the three vertex classes `V₀`, `V₁`, `V₂`. -/
theorem mem_vertexClass0_or_vertexClass1_or_vertexClass2 {m : ℕ} {s : Fin (2 * m) → ℤ}
    {v : Fin (2 * m) → ℝ} (hv : v ∈ polytopeVertices (friezeTengPolytope s)) :
    v ∈ vertexClass0 s ∨ v ∈ vertexClass1 s ∨ v ∈ vertexClass2 s := by
  have hvP := (mem_polytopeVertices_iff.mp hv).1
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
  obtain ⟨_, hge⟩ := card_fracSupport_le_two_of_mem_polytopeVertices hv
  rcases (by omega :
      (oneSupport v).card + (zeroSupport v).card = 2 * m ∨
      (oneSupport v).card + (zeroSupport v).card = 2 * m - 1 ∨
      (oneSupport v).card + (zeroSupport v).card = 2 * m - 2) with h0 | h1 | h2
  · exact Or.inl ⟨hv, h0⟩
  · exact Or.inr (Or.inl ⟨hv, h1⟩)
  · exact Or.inr (Or.inr ⟨hv, h2⟩)

/-- At any vertex in `V₀` (all `0/1` coordinates) when `2 ≤ bigM s`, neither `(K1)` nor `(K2)`
is active. -/
theorem not_knapsack1_not_knapsack2_of_mem_vertexClass0 {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hM : 2 ≤ bigM s) {v : Fin (2 * m) → ℝ}
    (hvP : v ∈ (friezeTengPolytope s).carrier)
    (hv0 : (oneSupport v).card + (zeroSupport v).card = 2 * m) :
    FriezeTengFacet.knapsack1 ∉ (friezeTengPolytope s).activeFacets v ∧
      FriezeTengFacet.knapsack2 ∉ (friezeTengPolytope s).activeFacets v := by
  have hbox := (mem_friezeTengPolytope_iff.mp hvP).1
  have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
  have hfrac_empty : fracSupport v = ∅ := Finset.card_eq_zero.mp (by omega)
  have hM_ne : (bigM s : ℝ) ≠ 0 := by exact_mod_cast (by omega : bigM s ≠ 0)
  constructor
  · rw [knapsack1_mem_activeFacets_iff, epsParam_def]
    intro heq
    set S1 : ℤ := ∑ i ∈ oneSupport v, (bigM s + s i)
    have hsum : ∑ i, ((bigM s + s i : ℤ) : ℝ) * v i = (S1 : ℝ) := by
      rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac_empty, Finset.sum_empty,
        add_zero, Int.cast_sum]
    rw [hsum] at heq
    let k : ℤ := 2 * S1 - instanceTotal s - 2 * (m : ℤ) * bigM s
    have hk_real : ((bigM s * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      dsimp only [k]
      push_cast
      field_simp at heq
      linarith
    have hk_int : bigM s * k = 1 := by exact_mod_cast hk_real
    rcases (by omega : k ≤ 0 ∨ 1 ≤ k) with hk | hk <;> nlinarith
  · rw [knapsack2_mem_activeFacets_iff, epsParam_def]
    intro heq
    set S2 : ℤ := ∑ i ∈ oneSupport v, (bigM s + complementWeight s i)
    set D : ℤ := ∑ i, complementWeight s i
    have hsum : ∑ i, ((bigM s + complementWeight s i : ℤ) : ℝ) * v i = (S2 : ℝ) := by
      rw [sum_mul_eq_sum_oneSupport_add_fracSupport _ v hbox, hfrac_empty, Finset.sum_empty,
        add_zero, Int.cast_sum]
    rw [hsum] at heq
    let k : ℤ := 2 * S2 - D - 2 * (m : ℤ) * bigM s
    have hk_real : ((bigM s * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      dsimp only [k]
      push_cast
      field_simp at heq
      linarith
    have hk_int : bigM s * k = 1 := by exact_mod_cast hk_real
    rcases (by omega : k ≤ 0 ∨ 1 ≤ k) with hk | hk <;> nlinarith

/-- Every vertex in `V₀` (when `2 ≤ bigM s`) lies on exactly `2m` active constraints and is
not degenerate. -/
theorem not_isDegenerateVertex_of_mem_vertexClass0 {m : ℕ} {s : Fin (2 * m) → ℤ}
    (hM : 2 ≤ bigM s) (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv0 : v ∈ vertexClass0 s) :
    ((friezeTengPolytope s).activeFacets v).card = 2 * m ∧
      ¬ IsDegenerateVertex (friezeTengPolytope s) v := by
  have hvP := (mem_polytopeVertices_iff.mp hv0.1).1
  obtain ⟨hk1, hk2⟩ := not_knapsack1_not_knapsack2_of_mem_vertexClass0 hM hvP hv0.2
  have hcard : ((friezeTengPolytope s).activeFacets v).card = 2 * m := by
    rw [card_activeFacets_friezeTengPolytope, hv0.2]
    simp only [hk1, hk2, ↓reduceIte]
    rfl
  refine ⟨hcard, fun hdeg ↦ ?_⟩
  rw [isDegenerateVertex_iff, polytopeDim_friezeTengPolytope hs, hcard] at hdeg
  omega

/-- Every vertex in `V₂` lies on both `(K1)` and `(K2)` and has exactly `2m` active
constraints (when `0 < m`), so it is never degenerate. -/
theorem not_isDegenerateVertex_of_mem_vertexClass2 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 ≤ s i) {v : Fin (2 * m) → ℝ}
    (hv2 : v ∈ vertexClass2 s) :
    FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v ∧
      FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v ∧
      ((friezeTengPolytope s).activeFacets v).card = 2 * m ∧
      ¬ IsDegenerateVertex (friezeTengPolytope s) v := by
  have hm2 : 2 ≤ 2 * m := by omega
  have hge : 2 * m ≤ ((friezeTengPolytope s).activeFacets v).card :=
    dim_le_card_activeFacets_of_mem_polytopeVertices hv2.1
  rw [card_activeFacets_friezeTengPolytope, hv2.2] at hge
  have h1 : (if FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤
      1 := by split_ifs <;> omega
  have h2 : (if FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤
      1 := by split_ifs <;> omega
  have hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v := by
    by_contra hk1
    simp only [hk1, ↓reduceIte] at hge
    omega
  have hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v := by
    by_contra hk2
    simp only [hk2, ↓reduceIte] at hge
    omega
  have hcard : ((friezeTengPolytope s).activeFacets v).card = 2 * m := by
    rw [card_activeFacets_friezeTengPolytope, hv2.2]
    simp only [hk1, hk2, ↓reduceIte]
    omega
  refine ⟨hk1, hk2, hcard, fun hdeg ↦ ?_⟩
  rw [isDegenerateVertex_iff, polytopeDim_friezeTengPolytope hs, hcard] at hdeg
  omega

/-- A vertex `v` of `P_R` is degenerate if and only if `v ∈ V₁` and both `(K1)` and `(K2)`
are active at `v` (in which case `2m + 1` constraints are active at `v`). -/
theorem isDegenerateVertex_iff_mem_vertexClass1_and_both_knapsack {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} (hs : ∀ i, 0 < s i) {v : Fin (2 * m) → ℝ} :
    IsDegenerateVertex (friezeTengPolytope s) v ↔
      v ∈ vertexClass1 s ∧
      FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v ∧
      FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v := by
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ (hs i).le
  have hM : 2 ≤ bigM s := two_le_bigM hm hs
  constructor
  · intro hdeg
    obtain ⟨hv_vert, hcard⟩ := isDegenerateVertex_iff.mp hdeg
    rcases mem_vertexClass0_or_vertexClass1_or_vertexClass2 hv_vert with hv0 | hv1 | hv2
    · exact absurd hdeg (not_isDegenerateVertex_of_mem_vertexClass0 hM hs_nn hv0).2
    · rw [polytopeDim_friezeTengPolytope hs_nn, card_activeFacets_friezeTengPolytope, hv1.2]
        at hcard
      have h1 :
          (if FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤
            1 := by split_ifs <;> omega
      have h2 :
          (if FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v then 1 else 0) ≤
            1 := by split_ifs <;> omega
      have hk1 : FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v := by
        by_contra hk1
        simp only [hk1, ↓reduceIte] at hcard
        omega
      have hk2 : FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v := by
        by_contra hk2
        simp only [hk2, ↓reduceIte] at hcard
        omega
      exact ⟨hv1, hk1, hk2⟩
    · exact absurd hdeg (not_isDegenerateVertex_of_mem_vertexClass2 hm hs_nn hv2).2.2.2
  · rintro ⟨hv1, hk1, hk2⟩
    refine isDegenerateVertex_iff.mpr ⟨hv1.1, ?_⟩
    rw [polytopeDim_friezeTengPolytope hs_nn, card_activeFacets_friezeTengPolytope, hv1.2]
    simp only [hk1, hk2, ↓reduceIte]
    omega

lemma card_fracSupport_eq_zero_of_mem_vertexClass0 {m : ℕ} {s : Fin (2 * m) → ℤ}
    {v : Fin (2 * m) → ℝ} (hv0 : v ∈ vertexClass0 s) :
    (fracSupport v).card = 0 := by
  have hbox := (mem_friezeTengPolytope_iff.mp (mem_polytopeVertices_iff.mp hv0.1).1).1
  have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
  have h10 := hv0.2
  omega

lemma card_fracSupport_eq_one_of_mem_vertexClass1 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} {v : Fin (2 * m) → ℝ} (hv1 : v ∈ vertexClass1 s) :
    (fracSupport v).card = 1 := by
  have hbox := (mem_friezeTengPolytope_iff.mp (mem_polytopeVertices_iff.mp hv1.1).1).1
  have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
  have h10 := hv1.2
  omega

lemma exists_fracSupport_eq_singleton_of_mem_vertexClass1 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} {v : Fin (2 * m) → ℝ} (hv1 : v ∈ vertexClass1 s) :
    ∃ j : Fin (2 * m), fracSupport v = {j} :=
  Finset.card_eq_one.mp (card_fracSupport_eq_one_of_mem_vertexClass1 hm hv1)

lemma card_fracSupport_eq_two_of_mem_vertexClass2 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} {v : Fin (2 * m) → ℝ} (hv2 : v ∈ vertexClass2 s) :
    (fracSupport v).card = 2 := by
  have hbox := (mem_friezeTengPolytope_iff.mp (mem_polytopeVertices_iff.mp hv2.1).1).1
  have htotal := card_oneSupport_add_zeroSupport_add_fracSupport hbox
  have h10 := hv2.2
  omega

/-- Every vertex in `V₁` lies on at least one of `(K1)` or `(K2)` (and lies on both if and only
if it is degenerate). -/
theorem knapsack1_or_knapsack2_of_mem_vertexClass1 {m : ℕ} (hm : 0 < m)
    {s : Fin (2 * m) → ℤ} {v : Fin (2 * m) → ℝ} (hv1 : v ∈ vertexClass1 s) :
    FriezeTengFacet.knapsack1 ∈ (friezeTengPolytope s).activeFacets v ∨
      FriezeTengFacet.knapsack2 ∈ (friezeTengPolytope s).activeFacets v := by
  have hge : 2 * m ≤ ((friezeTengPolytope s).activeFacets v).card :=
    dim_le_card_activeFacets_of_mem_polytopeVertices hv1.1
  rw [card_activeFacets_friezeTengPolytope, hv1.2] at hge
  by_contra! hnot
  rcases hnot with ⟨hk1, hk2⟩
  simp only [hk1, hk2, ↓reduceIte] at hge
  omega

end FriezeTengPolytope

end Papers.arxiv_2605_26505
