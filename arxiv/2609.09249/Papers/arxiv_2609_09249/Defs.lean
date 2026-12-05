module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "$B_h$-sets and
   perturbations in normed vector spaces", arXiv:2609.09249, https://arxiv.org/abs/2609.09249.
   Original paper copyright (c) 2026 Melvyn B. Nathanson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.Combinatorics.Additive.ShapleyFolkman
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Set.Finite.Lattice

/-!
# $B_h$-Sets, Perturbations, and Pairwise Separation in Normed Vector Spaces

This module formalizes the foundational definitions and structural bridges for Melvyn B.
Nathanson's note *"B_h-sets and perturbations in normed vector spaces"* (`arXiv:2609.09249`),
under standard Lean axioms.

Given an index type `I` and an additive commutative monoid `X`, we represent nonnegative integer
multiplicity vectors of total weight `h` (`\mathcal{M}(h, I)`) as finitely supported functions
`m : I →₀ ℕ` with sum `h`, evaluate weighted linear combinations `∑ i, m i • a i`, and relate the
resulting indexed `h`-fold sumsets `hA`, representation functions `r_{A, h}(x)`, and indexed
`B_h`-families to the canonical iterated Minkowski sumsets `Set.sumsetNsmul` and higher-order
additive Sidon predicates `Set.IsAddSidonOfOrder` and `Set.IsAddSidon`. In seminormed and normed
additive commutative groups, we further formalize `\varepsilon`-perturbations, the minimum pairwise
distance `\Delta_A`, positivity of `\Delta_A` and `\Delta_{hA}` on finite nontrivial sets, and the
families of small `B_h`-sets and `B_h`-perturbations.

## Main declarations

* `Papers.arxiv_2609_09249.coeffMultisets`: multiplicity vectors `m : I →₀ ℕ` of total weight
  `h`, together with `coeffMultisets_zero`, `single_mem_coeffMultisets`,
  `apply_le_of_mem_coeffMultisets`, `card_support_le_of_mem_coeffMultisets`,
  `sum_support_eq_of_mem_coeffMultisets`, and `finite_coeffMultisets`.
* `Papers.arxiv_2609_09249.evalLinearComb`: weighted linear combination
  `m.sum (fun i k ↦ k • a i)` with additivity, scalar-vector factorization
  `evalLinearComb_smul_vec`, domain-mapping lemmas `evalLinearComb_mapDomain` and
  `evalLinearComb_comp_emb`, and seminorm bounds `norm_evalLinearComb_le` and
  `norm_evalLinearComb_lt_of_mem_coeffMultisets`.
* `Papers.arxiv_2609_09249.indexedSumset`, `Papers.arxiv_2609_09249.repCount`,
  `Papers.arxiv_2609_09249.IsIndexedBhFamily`: indexed `h`-fold sumsets `hA`, representation
  counts `r_{A, h}(x) : ℕ∞`, and the `B_h`-family property, together with canonical bridges
  `indexedSumset_eq_sumsetNsmul`, `isIndexedBhFamily_iff_repCount_le_one`,
  `isIndexedBhFamily_iff_eq_of_evalLinearComb_eq`, `isIndexedBhFamily_iff_isAddSidonOfOrder`, and
  `isAddSidonOfOrder_two_iff_isAddSidon`.
* `Papers.arxiv_2609_09249.IsPerturbation`, `Papers.arxiv_2609_09249.minPairDist`,
  `Papers.arxiv_2609_09249.smallBhSets`, `Papers.arxiv_2609_09249.bhPerturbations`:
  `\varepsilon`-perturbations, pairwise separation `\Delta_A` (with finiteness positivity
  `minPairDist_pos_of_finite` and sumset monotonicity `minPairDist_sumsetNsmul_le`), small
  `B_h`-sets, and `B_h`-perturbations.

## Source correspondence

Compiled lines 91–204 of `Perturbations_in_normed_vector_spaces.tex` (`arXiv:2609.09249`):
* Lines 107–115 (`\mathcal{M}(h, I)`): `coeffMultisets`, `coeffMultisets_zero`,
  `single_mem_coeffMultisets`, `apply_le_of_mem_coeffMultisets`,
  `card_support_le_of_mem_coeffMultisets`, `sum_support_eq_of_mem_coeffMultisets`,
  `finite_coeffMultisets`.
* Lines 117–123 (`hA` as weighted sums over `\mathcal{M}(h, I)`): `evalLinearComb`,
  `indexedSumset`, `indexedSumset_eq_sumsetNsmul`.
* Lines 125–132 (`r_{A, h}(x)`, `B_h`-sets, and `B_2` Sidon sets): `repCount`,
  `IsIndexedBhFamily`, `isIndexedBhFamily_iff_repCount_le_one`,
  `isIndexedBhFamily_iff_eq_of_evalLinearComb_eq`, `IsIndexedBhFamily.injective`,
  `isIndexedBhFamily_iff_isAddSidonOfOrder`, `isAddSidonOfOrder_two_iff_isAddSidon`.
* Lines 142–162 and 182–186 (`\varepsilon`-perturbations, small `B_h`-sets, and scalar-multiple
  `B_h`-families): `IsPerturbation`, `smallBhSets`, `IsIndexedBhFamily.comp_injective`,
  `IsIndexedBhFamily.smul_vec`.
* Lines 195–204 (`\Delta_A`, positivity on finite nontrivial sets, and `B_h`-perturbations):
  `minPairDist`, `minPairDist_pos_of_finite`, `minPairDist_sumsetNsmul_le`,
  `minPairDist_sumsetNsmul_pos_of_finite`, `bhPerturbations`.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2609_09249

/-! ### Multiplicity Vectors `\mathcal{M}(h, I)` -/

section CoeffMultisets

variable {I J : Type*}

/-- The set `\mathcal{M}(h, I)` of finitely supported multiplicity vectors `m : I →₀ ℕ` whose
coordinates sum to `h`. -/
def coeffMultisets (h : ℕ) (I : Type*) : Set (I →₀ ℕ) :=
  {m : I →₀ ℕ | m.sum (fun _ k ↦ k) = h}

/-- Definitional unfolding of `coeffMultisets`. -/
theorem coeffMultisets_def (h : ℕ) (I : Type*) :
    coeffMultisets h I = {m : I →₀ ℕ | m.sum (fun _ k ↦ k) = h} := by rfl

@[simp, grind =]
theorem mem_coeffMultisets_iff {h : ℕ} {m : I →₀ ℕ} :
    m ∈ coeffMultisets h I ↔ m.sum (fun _ k ↦ k) = h := Iff.rfl

/-- At weight `0`, the only multiplicity vector is the zero finitely supported function. -/
@[simp]
theorem coeffMultisets_zero (I : Type*) : coeffMultisets 0 I = {0} := by
  ext m
  simp only [mem_coeffMultisets_iff, Finsupp.sum, Finset.sum_eq_zero_iff, Finsupp.mem_support_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hm ↦ ?_, fun hm ↦ by subst hm; simp⟩
  ext i
  by_contra hne
  exact hne (hm i hne)

/-- Concentrating all weight `h` at a single index `i` yields an element of `coeffMultisets h I`. -/
theorem single_mem_coeffMultisets (i : I) (h : ℕ) :
    Finsupp.single i h ∈ coeffMultisets h I := by
  rw [mem_coeffMultisets_iff, Finsupp.sum_single_index rfl]

/-- Every coordinate of a multiplicity vector in `coeffMultisets h I` is at most `h`. -/
theorem apply_le_of_mem_coeffMultisets {h : ℕ} {m : I →₀ ℕ} (hm : m ∈ coeffMultisets h I)
    (i : I) : m i ≤ h := by
  by_cases hi : i ∈ m.support
  · rw [← hm, Finsupp.sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le h

/-- Explicit `Finset.sum` form of the total-weight condition `m ∈ coeffMultisets h I`. -/
theorem sum_support_eq_of_mem_coeffMultisets {h : ℕ} {m : I →₀ ℕ}
    (hm : m ∈ coeffMultisets h I) : ∑ i ∈ m.support, m i = h :=
  hm

/-- The support of any multiplicity vector of weight `h` has cardinality at most `h`. -/
theorem card_support_le_of_mem_coeffMultisets {h : ℕ} {m : I →₀ ℕ}
    (hm : m ∈ coeffMultisets h I) : m.support.card ≤ h := by
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ ∑ i ∈ m.support, m i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ = h := sum_support_eq_of_mem_coeffMultisets hm

/-- When `1 ≤ h`, every multiplicity vector in `coeffMultisets h I` has nonempty support. -/
theorem support_nonempty_of_mem_coeffMultisets {h : ℕ} {m : I →₀ ℕ} (hh : 1 ≤ h)
    (hm : m ∈ coeffMultisets h I) : m.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hsum := sum_support_eq_of_mem_coeffMultisets hm
  rw [hemp, Finset.sum_empty] at hsum
  omega

/-- Pointwise addition of multiplicity vectors adds their total weights. -/
theorem add_mem_coeffMultisets {h₁ h₂ : ℕ} {m₁ m₂ : I →₀ ℕ}
    (hm₁ : m₁ ∈ coeffMultisets h₁ I) (hm₂ : m₂ ∈ coeffMultisets h₂ I) :
    m₁ + m₂ ∈ coeffMultisets (h₁ + h₂) I := by
  rw [mem_coeffMultisets_iff] at hm₁ hm₂ ⊢
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hm₁, hm₂]

/-- Pushing forward a multiplicity vector along any map `f : J → I` preserves total weight `h`. -/
theorem mapDomain_mem_coeffMultisets (f : J → I) {h : ℕ} {m : J →₀ ℕ}
    (hm : m ∈ coeffMultisets h J) : m.mapDomain f ∈ coeffMultisets h I := by
  rw [mem_coeffMultisets_iff] at hm ⊢
  rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

/-- Recursive decomposition of `coeffMultisets (h + 1) I` by splitting off a unit weight. -/
theorem mem_coeffMultisets_succ_iff {h : ℕ} {m : I →₀ ℕ} :
    m ∈ coeffMultisets (h + 1) I ↔
      ∃ m' ∈ coeffMultisets h I, ∃ i : I, m = m' + Finsupp.single i 1 := by
  classical
  refine ⟨fun hm ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := support_nonempty_of_mem_coeffMultisets (Nat.succ_pos h) hm
    have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    let m' : I →₀ ℕ := m.update i (m i - 1)
    have hm_eq : m = m' + Finsupp.single i 1 := by
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp [m', Nat.sub_add_cancel hmi]
      · simp [m', hji]
    have hm' : m' ∈ coeffMultisets h I := by
      have hsum : m.sum (fun _ k ↦ k) = m'.sum (fun _ k ↦ k) + 1 := by
        rw [hm_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      rw [mem_coeffMultisets_iff] at hm ⊢
      omega
    exact ⟨m', hm', i, hm_eq⟩
  · rintro ⟨m', hm', i, rfl⟩
    exact add_mem_coeffMultisets hm' (single_mem_coeffMultisets i 1)

/-- Over a finite index type `I`, there are only finitely many multiplicity vectors of weight
`h`. -/
theorem finite_coeffMultisets [Finite I] (h : ℕ) : (coeffMultisets h I).Finite := by
  have := Fintype.ofFinite I
  let S : Set (I → ℕ) := Set.pi Set.univ fun _ : I ↦ Set.Iic h
  have hS : S.Finite := Set.Finite.pi fun _ ↦ Set.finite_Iic h
  refine (hS.preimage Finsupp.equivFunOnFinite.injective.injOn).subset fun m hm i _ ↦ ?_
  exact apply_le_of_mem_coeffMultisets hm i

end CoeffMultisets

/-! ### Linear Combinations, Indexed Sumsets `hA`, Representation Counts, and `B_h`-Families -/

/-- Every multiset supported in `Set.range a` lifts along `Multiset.map a` to a multiset on `I`. -/
private theorem exists_multiset_map_eq_of_subset_range {I X : Type*} {a : I → X} {M : Multiset X}
    (hM : ∀ x ∈ M, x ∈ Set.range a) : ∃ N : Multiset I, N.map a = M := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, Multiset.map_zero a⟩
  | cons x M' ih =>
    obtain ⟨i, rfl⟩ := hM x (Multiset.mem_cons_self x M')
    obtain ⟨N', rfl⟩ := ih fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
    exact ⟨i ::ₘ N', Multiset.map_cons a i N'⟩

section AddCommMonoid

variable {I J X : Type*} [AddCommMonoid X]

/-- Weighted natural-number linear combination `∑ i ∈ m.support, m i • a i` of an indexed family
`a : I → X` against a finitely supported multiplicity vector `m : I →₀ ℕ`. -/
def evalLinearComb (a : I → X) (m : I →₀ ℕ) : X :=
  m.sum fun i k ↦ k • a i

/-- Definitional unfolding of `evalLinearComb`. -/
theorem evalLinearComb_def (a : I → X) (m : I →₀ ℕ) :
    evalLinearComb a m = m.sum (fun i k ↦ k • a i) := by
  rfl

@[simp]
theorem evalLinearComb_zero (a : I → X) : evalLinearComb a 0 = 0 :=
  Finsupp.sum_zero_index

@[simp]
theorem evalLinearComb_single (a : I → X) (i : I) (k : ℕ) :
    evalLinearComb a (Finsupp.single i k) = k • a i :=
  Finsupp.sum_single_index (zero_nsmul _)

/-- Additivity of `evalLinearComb` in the indexed family `a`. -/
theorem evalLinearComb_add_family (a b : I → X) (m : I →₀ ℕ) :
    evalLinearComb (fun i ↦ a i + b i) m = evalLinearComb a m + evalLinearComb b m := by
  simp only [evalLinearComb, Finsupp.sum, nsmul_add, Finset.sum_add_distrib]

/-- Additivity of `evalLinearComb` in the multiplicity vector `m`. -/
theorem evalLinearComb_add_finsupp (a : I → X) (m₁ m₂ : I →₀ ℕ) :
    evalLinearComb a (m₁ + m₂) = evalLinearComb a m₁ + evalLinearComb a m₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ ↦ add_nsmul _)

/-- Evaluating `evalLinearComb` on the identically zero family yields `0`. -/
@[simp]
theorem evalLinearComb_zero_family (m : I →₀ ℕ) :
    evalLinearComb (fun _ : I ↦ (0 : X)) m = 0 := by
  simp [evalLinearComb, Finsupp.sum]

/-- Evaluating `evalLinearComb` along a scalar multiple family `i ↦ s i • v` factors out the
fixed vector `v`. -/
theorem evalLinearComb_smul_vec {R : Type*} [Semiring R] [Module R X] (s : I → R) (v : X)
    (m : I →₀ ℕ) :
    evalLinearComb (fun i ↦ s i • v) m = evalLinearComb s m • v := by
  simp only [evalLinearComb, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_assoc]

/-- Pushing forward the multiplicity vector along `f : J → I` evaluates against the pulled-back
family `a ∘ f`. -/
theorem evalLinearComb_mapDomain (a : I → X) (f : J → I) (m : J →₀ ℕ) :
    evalLinearComb a (m.mapDomain f) = evalLinearComb (a ∘ f) m :=
  Finsupp.sum_mapDomain_index (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)

/-- Embedding the index domain via `e : J ↪ I` commutes with `evalLinearComb`. -/
theorem evalLinearComb_comp_emb (a : I → X) (e : J ↪ I) (m : J →₀ ℕ) :
    evalLinearComb (a ∘ e) m = evalLinearComb a (m.embDomain e) := by
  rw [Finsupp.embDomain_eq_mapDomain, evalLinearComb_mapDomain]

/-- Additive monoid homomorphisms commute with `evalLinearComb`. -/
theorem map_evalLinearComb {Y : Type*} [AddCommMonoid Y] (g : X →+ Y) (a : I → X) (m : I →₀ ℕ) :
    g (evalLinearComb a m) = evalLinearComb (g ∘ a) m := by
  simp [evalLinearComb, Finsupp.sum]

/-- Multiset sum form of `evalLinearComb`: summing `(m.toMultiset.map a)` equals
`evalLinearComb a m`. -/
private theorem sum_map_toMultiset_eq_evalLinearComb (a : I → X) (m : I →₀ ℕ) :
    (m.toMultiset.map a).sum = evalLinearComb a m := by
  refine m.induction ?_ ?_
  · simp
  · intro i k m' _ _ ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih,
      Finsupp.toMultiset_single, evalLinearComb_add_finsupp, evalLinearComb_single]
    congr 1
    rw [← Multiset.coe_mapAddMonoidHom, (Multiset.mapAddMonoidHom a).map_nsmul,
      Multiset.coe_mapAddMonoidHom, Multiset.map_singleton, Multiset.sum_nsmul,
      Multiset.sum_singleton]

/-- The indexed `h`-fold sumset `hA = {∑ i, m i • a i | m ∈ \mathcal{M}(h, I)}` of a family
`a : I → X`. -/
def indexedSumset (a : I → X) (h : ℕ) : Set X :=
  evalLinearComb a '' coeffMultisets h I

/-- Definitional unfolding of `indexedSumset`. -/
theorem indexedSumset_def (a : I → X) (h : ℕ) :
    indexedSumset a h = evalLinearComb a '' coeffMultisets h I := by
  rfl

@[simp, grind =]
theorem mem_indexedSumset_iff {a : I → X} {h : ℕ} {x : X} :
    x ∈ indexedSumset a h ↔ ∃ m ∈ coeffMultisets h I, evalLinearComb a m = x :=
  Set.mem_image _ _ _

/-- Every linear combination with multiplicities in `coeffMultisets h I` belongs to
`indexedSumset a h`. -/
theorem evalLinearComb_mem_indexedSumset (a : I → X) {h : ℕ} {m : I →₀ ℕ}
    (hm : m ∈ coeffMultisets h I) : evalLinearComb a m ∈ indexedSumset a h :=
  ⟨m, hm, rfl⟩

/-- Canonical sumset bridge: for every index type `I`, family `a : I → X`, and order `h : ℕ`, the
indexed `h`-fold sumset `indexedSumset a h` coincides with the `h`-fold Minkowski sumset
`Set.sumsetNsmul h (Set.range a)`. -/
@[grind =]
theorem indexedSumset_eq_sumsetNsmul (a : I → X) (h : ℕ) :
    indexedSumset a h = Set.sumsetNsmul h (Set.range a) := by
  induction h with
  | zero =>
    ext x
    simp [indexedSumset]
  | succ k ih =>
    ext x
    rw [Set.sumsetNsmul_succ, ← ih, Set.mem_add, mem_indexedSumset_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨m', hm', i, rfl⟩ := mem_coeffMultisets_succ_iff.mp hm
      refine ⟨evalLinearComb a m', evalLinearComb_mem_indexedSumset a hm', a i, ⟨i, rfl⟩, ?_⟩
      simp [evalLinearComb_add_finsupp]
    · rintro ⟨y, hy, z, ⟨i, rfl⟩, rfl⟩
      obtain ⟨m', hm', rfl⟩ := mem_indexedSumset_iff.mp hy
      refine ⟨m' + Finsupp.single i 1, mem_coeffMultisets_succ_iff.mpr ⟨m', hm', i, rfl⟩, ?_⟩
      simp [evalLinearComb_add_finsupp]

/-- The representation function `r_{A, h}(x) : ℕ∞` counting multiplicity vectors in
`coeffMultisets h I` whose `a`-linear combination equals `x`. -/
noncomputable def repCount (a : I → X) (h : ℕ) (x : X) : ℕ∞ :=
  {m ∈ coeffMultisets h I | evalLinearComb a m = x}.encard

/-- Definitional unfolding of `repCount`. -/
theorem repCount_def (a : I → X) (h : ℕ) (x : X) :
    repCount a h x = {m ∈ coeffMultisets h I | evalLinearComb a m = x}.encard := by
  rfl

/-- An element `x : X` has representation count `0` if and only if `x` does not lie in the indexed
sumset `indexedSumset a h`. -/
theorem repCount_eq_zero_iff {a : I → X} {h : ℕ} {x : X} :
    repCount a h x = 0 ↔ x ∉ indexedSumset a h := by
  rw [repCount_def, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem, mem_indexedSumset_iff]
  simp

/-- An element `x : X` has representation count at least `1` if and only if `x` belongs to
`indexedSumset a h`. -/
theorem one_le_repCount_iff_mem_indexedSumset {a : I → X} {h : ℕ} {x : X} :
    1 ≤ repCount a h x ↔ x ∈ indexedSumset a h := by
  rw [repCount_def, Set.one_le_encard_iff_nonempty]
  rfl

/-- An indexed family `a : I → X` is a `B_h`-family if every element of its `h`-fold sumset
`indexedSumset a h` has representation count `repCount a h x = 1`. -/
def IsIndexedBhFamily (a : I → X) (h : ℕ) : Prop :=
  ∀ x ∈ indexedSumset a h, repCount a h x = 1

/-- Definitional unfolding of `IsIndexedBhFamily`. -/
theorem isIndexedBhFamily_def (a : I → X) (h : ℕ) :
    IsIndexedBhFamily a h = (∀ x ∈ indexedSumset a h, repCount a h x = 1) := by
  rfl

/-- Equivalence between `r_{A, h}(x) = 1` for all `x ∈ hA` and `r_{A, h}(x) ≤ 1` for all
`x : X`. -/
theorem isIndexedBhFamily_iff_repCount_le_one {a : I → X} {h : ℕ} :
    IsIndexedBhFamily a h ↔ ∀ x : X, repCount a h x ≤ 1 := by
  refine ⟨fun ha x ↦ ?_, fun hle x hx ↦ ?_⟩
  · by_cases hx : x ∈ indexedSumset a h
    · exact (ha x hx).le
    · rw [repCount_eq_zero_iff.mpr hx]
      exact zero_le (a := 1)
  · exact le_antisymm (hle x) (one_le_repCount_iff_mem_indexedSumset.mpr hx)

/-- Injectivity of `evalLinearComb a` on `coeffMultisets h I` characterizes `B_h`-families. -/
theorem isIndexedBhFamily_iff_eq_of_evalLinearComb_eq {a : I → X} {h : ℕ} :
    IsIndexedBhFamily a h ↔
      ∀ ⦃m₁⦄, m₁ ∈ coeffMultisets h I → ∀ ⦃m₂⦄, m₂ ∈ coeffMultisets h I →
        evalLinearComb a m₁ = evalLinearComb a m₂ → m₁ = m₂ := by
  rw [isIndexedBhFamily_iff_repCount_le_one]
  simp only [repCount_def, Set.encard_le_one_iff, Set.mem_sep_iff]
  refine ⟨fun H m₁ hm₁ m₂ hm₂ heq ↦ H (evalLinearComb a m₂) m₁ m₂ ⟨hm₁, heq⟩ ⟨hm₂, rfl⟩,
    fun H x m₁ m₂ ⟨hm₁, heq₁⟩ ⟨hm₂, heq₂⟩ ↦ H hm₁ hm₂ (heq₁.trans heq₂.symm)⟩

/-- Equal `h`-fold linear combinations of a `B_h`-family come from equal multiplicity vectors. -/
theorem IsIndexedBhFamily.eq_of_evalLinearComb_eq {a : I → X} {h : ℕ}
    (ha : IsIndexedBhFamily a h) {m₁ m₂ : I →₀ ℕ} (hm₁ : m₁ ∈ coeffMultisets h I)
    (hm₂ : m₂ ∈ coeffMultisets h I) (heq : evalLinearComb a m₁ = evalLinearComb a m₂) :
    m₁ = m₂ :=
  isIndexedBhFamily_iff_eq_of_evalLinearComb_eq.mp ha hm₁ hm₂ heq

/-- Every family is trivially a `B_0`-family. -/
@[simp]
theorem isIndexedBhFamily_zero (a : I → X) : IsIndexedBhFamily a 0 := by
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ _
  rw [coeffMultisets_zero, Set.mem_singleton_iff] at hm₁ hm₂
  exact hm₁.trans hm₂.symm

/-- Every `B_h`-family of order `h ≥ 1` is injective on its index type `I`. -/
theorem IsIndexedBhFamily.injective {a : I → X} {h : ℕ} (ha : IsIndexedBhFamily a h)
    (hh : 1 ≤ h) : Function.Injective a := by
  classical
  intro i j hij
  have hsingle : Finsupp.single i h = Finsupp.single j h := by
    refine ha.eq_of_evalLinearComb_eq (single_mem_coeffMultisets i h)
      (single_mem_coeffMultisets j h) ?_
    simp [hij]
  by_contra hne
  have hval : (Finsupp.single i h) i = (Finsupp.single j h) i := congrArg (fun m ↦ m i) hsingle
  simp [hne] at hval
  omega

/-- Pairwise injectivity characterization of `Set.IsAddSidonOfOrder S h 1`. -/
private theorem isAddSidonOfOrder_one_iff_eq_of_sum_eq {S : Set X} {h : ℕ} :
    Set.IsAddSidonOfOrder S h 1 ↔
      ∀ s₁ s₂ : Sym X h, (∀ x ∈ s₁, x ∈ S) → (∀ x ∈ s₂, x ∈ S) →
        (s₁ : Multiset X).sum = (s₂ : Multiset X).sum → s₁ = s₂ := by
  classical
  rw [Set.isAddSidonOfOrder_iff]
  refine ⟨fun hS s₁ s₂ hs₁ hs₂ hsum ↦ ?_, fun hEq p F hF ↦ ?_⟩
  · have hcard : ({s₁, s₂} : Finset (Sym X h)).card ≤ 1 := by
      refine hS (s₁ : Multiset X).sum {s₁, s₂} fun s hs ↦ ?_
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ⟨hs₁, rfl⟩
      · rw [Finset.mem_singleton.mp hs']
        exact ⟨hs₂, hsum.symm⟩
    by_contra hne
    have htwo : ({s₁, s₂} : Finset (Sym X h)).card = 2 := Finset.card_pair hne
    omega
  · refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
    exact hEq s₁ s₂ (hF s₁ hs₁).1 (hF s₂ hs₂).1 ((hF s₁ hs₁).2.trans (hF s₂ hs₂).2.symm)

/-- Canonical `B_h`-set bridge: for `1 ≤ h`, an indexed family `a : I → X` is an indexed
`B_h`-family if and only if `a` is injective and `Set.range a` satisfies the canonical higher
additive Sidon predicate `Set.IsAddSidonOfOrder (Set.range a) h 1`. -/
theorem isIndexedBhFamily_iff_isAddSidonOfOrder {a : I → X} {h : ℕ} (hh : 1 ≤ h) :
    IsIndexedBhFamily a h ↔
      Function.Injective a ∧ Set.IsAddSidonOfOrder (Set.range a) h 1 := by
  classical
  refine ⟨fun ha ↦ ⟨ha.injective hh, ?_⟩, fun ⟨ha_inj, hSidon⟩ ↦ ?_⟩
  · rw [isAddSidonOfOrder_one_iff_eq_of_sum_eq]
    intro s₁ s₂ hs₁ hs₂ hsum
    obtain ⟨N₁, hN₁⟩ := exists_multiset_map_eq_of_subset_range (M := (s₁ : Multiset X))
      fun x hx ↦ hs₁ x (Sym.mem_coe.mp hx)
    obtain ⟨N₂, hN₂⟩ := exists_multiset_map_eq_of_subset_range (M := (s₂ : Multiset X))
      fun x hx ↦ hs₂ x (Sym.mem_coe.mp hx)
    let m₁ : I →₀ ℕ := N₁.toFinsupp
    let m₂ : I →₀ ℕ := N₂.toFinsupp
    have hm₁ : m₁ ∈ coeffMultisets h I := by
      rw [mem_coeffMultisets_iff]
      change m₁.sum (fun _ ↦ id) = h
      rw [Multiset.toFinsupp_sum_eq, ← Multiset.card_map a N₁, hN₁, Sym.card_coe]
    have hm₂ : m₂ ∈ coeffMultisets h I := by
      rw [mem_coeffMultisets_iff]
      change m₂.sum (fun _ ↦ id) = h
      rw [Multiset.toFinsupp_sum_eq, ← Multiset.card_map a N₂, hN₂, Sym.card_coe]
    have heval : evalLinearComb a m₁ = evalLinearComb a m₂ := by
      rw [← sum_map_toMultiset_eq_evalLinearComb, ← sum_map_toMultiset_eq_evalLinearComb,
        Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset, hN₁, hN₂, hsum]
    have hmeq : m₁ = m₂ := ha.eq_of_evalLinearComb_eq hm₁ hm₂ heval
    have hNeq : N₁ = N₂ := by
      simpa [m₁, m₂] using congrArg Finsupp.toMultiset hmeq
    apply Sym.ext
    rw [← hN₁, ← hN₂, hNeq]
  · rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
    intro m₁ hm₁ m₂ hm₂ heval
    let s₁ : Sym X h := ⟨m₁.toMultiset.map a, by
      rw [Multiset.card_map, Finsupp.card_toMultiset]
      exact hm₁⟩
    let s₂ : Sym X h := ⟨m₂.toMultiset.map a, by
      rw [Multiset.card_map, Finsupp.card_toMultiset]
      exact hm₂⟩
    have hs₁ : ∀ x ∈ s₁, x ∈ Set.range a := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Sym.mem_coe.mpr hx)
      exact ⟨i, rfl⟩
    have hs₂ : ∀ x ∈ s₂, x ∈ Set.range a := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Sym.mem_coe.mpr hx)
      exact ⟨i, rfl⟩
    have hsum : (s₁ : Multiset X).sum = (s₂ : Multiset X).sum := by
      change (m₁.toMultiset.map a).sum = (m₂.toMultiset.map a).sum
      rw [sum_map_toMultiset_eq_evalLinearComb, sum_map_toMultiset_eq_evalLinearComb, heval]
    have hs_eq : s₁ = s₂ :=
      isAddSidonOfOrder_one_iff_eq_of_sum_eq.mp hSidon s₁ s₂ hs₁ hs₂ hsum
    have hmap_eq : m₁.toMultiset.map a = m₂.toMultiset.map a := congrArg Sym.toMultiset hs_eq
    have hmult_eq : m₁.toMultiset = m₂.toMultiset := Multiset.map_injective ha_inj hmap_eq
    simpa using congrArg Multiset.toFinsupp hmult_eq

/-- At order `1`, an indexed family is a `B_1`-family if and only if it is injective. -/
theorem isIndexedBhFamily_one_iff_injective {a : I → X} :
    IsIndexedBhFamily a 1 ↔ Function.Injective a := by
  rw [isIndexedBhFamily_iff_isAddSidonOfOrder le_rfl]
  exact and_iff_left (Set.isAddSidonOfOrder_one le_rfl)

/-- Monotonicity in the order `h`: for `1 ≤ h`, every `B_{h + 1}`-family is also a `B_h`-family. -/
theorem IsIndexedBhFamily.of_succ {a : I → X} {h : ℕ} (hh : 1 ≤ h)
    (ha : IsIndexedBhFamily a (h + 1)) : IsIndexedBhFamily a h := by
  obtain ⟨ha_inj, hSidon⟩ := (isIndexedBhFamily_iff_isAddSidonOfOrder (by omega)).mp ha
  exact (isIndexedBhFamily_iff_isAddSidonOfOrder hh).mpr ⟨ha_inj, hSidon.of_succ hh⟩

/-- Precomposing a `B_h`-family with an injective reindexing map `f : J → I` preserves the
`B_h`-family property. -/
theorem IsIndexedBhFamily.comp_injective {a : I → X} {h : ℕ} {f : J → I}
    (hf : Function.Injective f) (ha : IsIndexedBhFamily a h) :
    IsIndexedBhFamily (a ∘ f) h := by
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ heq
  have hmap : m₁.mapDomain f = m₂.mapDomain f := by
    refine ha.eq_of_evalLinearComb_eq (mapDomain_mem_coeffMultisets f hm₁)
      (mapDomain_mem_coeffMultisets f hm₂) ?_
    rwa [evalLinearComb_mapDomain, evalLinearComb_mapDomain]
  exact Finsupp.mapDomain_injective hf hmap

/-- Postcomposing a `B_h`-family with an injective additive monoid homomorphism preserves the
`B_h`-family property. -/
theorem IsIndexedBhFamily.comp_addMonoidHom {Y : Type*} [AddCommMonoid Y] {a : I → X} {h : ℕ}
    {g : X →+ Y} (hg : Function.Injective g) (ha : IsIndexedBhFamily a h) :
    IsIndexedBhFamily (g ∘ a) h := by
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ heq
  apply ha.eq_of_evalLinearComb_eq hm₁ hm₂
  apply hg
  rwa [map_evalLinearComb, map_evalLinearComb]

/-- Bridge between `B_2`-sets (`Set.IsAddSidonOfOrder A 2 1`) and additive Sidon sets
(`Set.IsAddSidon A`). -/
theorem isAddSidonOfOrder_two_iff_isAddSidon (A : Set X) :
    Set.IsAddSidonOfOrder A 2 1 ↔ Set.IsAddSidon A :=
  Set.isAddSidonOfOrder_two_one_iff_isAddSidon

/-- An indexed family `a : I → X` is a `B_2`-family if and only if `a` is injective and its range
is an additive Sidon set. -/
theorem isIndexedBhFamily_two_iff_isAddSidon {a : I → X} :
    IsIndexedBhFamily a 2 ↔ Function.Injective a ∧ Set.IsAddSidon (Set.range a) := by
  rw [isIndexedBhFamily_iff_isAddSidonOfOrder (by decide), isAddSidonOfOrder_two_iff_isAddSidon]

end AddCommMonoid

section ScalarSmul

/-- Scaling a `B_h`-family of scalars `s : I → 𝔽` over a division ring `𝔽` against any nonzero
vector `v ≠ 0` in a module `X` yields a `B_h`-family in `X`. -/
theorem IsIndexedBhFamily.smul_vec {𝔽 I X : Type*} [DivisionRing 𝔽] [AddCommGroup X]
    [Module 𝔽 X] {s : I → 𝔽} {v : X} {h : ℕ} (hs : IsIndexedBhFamily s h) (hv : v ≠ 0) :
    IsIndexedBhFamily (fun i ↦ s i • v) h := by
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ heq
  rw [evalLinearComb_smul_vec, evalLinearComb_smul_vec] at heq
  have hsub : (evalLinearComb s m₁ - evalLinearComb s m₂) • v = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact heq
  rcases smul_eq_zero.mp hsub with hscal | hv0
  · exact hs.eq_of_evalLinearComb_eq hm₁ hm₂ (sub_eq_zero.mp hscal)
  · exact absurd hv0 hv

end ScalarSmul

/-! ### Seminorm Bounds on Weighted Linear Combinations -/

section NormBounds

variable {I X : Type*} [SeminormedAddCommGroup X]

/-- Triangle-inequality bound on the norm of a weighted linear combination `evalLinearComb w m`. -/
theorem norm_evalLinearComb_le (w : I → X) (m : I →₀ ℕ) :
    ‖evalLinearComb w m‖ ≤ m.sum (fun i k ↦ (k : ℝ) * ‖w i‖) := by
  calc
    ‖evalLinearComb w m‖ = ‖∑ i ∈ m.support, m i • w i‖ := rfl
    _ ≤ ∑ i ∈ m.support, ‖m i • w i‖ := norm_sum_le m.support (fun i ↦ m i • w i)
    _ ≤ ∑ i ∈ m.support, (m i : ℝ) * ‖w i‖ :=
      Finset.sum_le_sum fun i _ ↦ norm_nsmul_le
    _ = m.sum (fun i k ↦ (k : ℝ) * ‖w i‖) := rfl

/-- Strict norm bound on `evalLinearComb w m` for `m ∈ coeffMultisets h I` (`1 ≤ h`) when every
vector in the support of `m` has norm strictly less than `δ`. -/
theorem norm_evalLinearComb_lt_of_mem_coeffMultisets {w : I → X} {m : I →₀ ℕ} {h : ℕ} {δ : ℝ}
    (hh : 1 ≤ h) (hm : m ∈ coeffMultisets h I) (hw : ∀ i ∈ m.support, ‖w i‖ < δ) :
    ‖evalLinearComb w m‖ < (h : ℝ) * δ := by
  have hne : m.support.Nonempty := support_nonempty_of_mem_coeffMultisets hh hm
  refine (norm_evalLinearComb_le w m).trans_lt ?_
  calc
    m.sum (fun i k ↦ (k : ℝ) * ‖w i‖)
        = ∑ i ∈ m.support, (m i : ℝ) * ‖w i‖ := rfl
    _ < ∑ i ∈ m.support, (m i : ℝ) * δ := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ ?_
      have hpos : (0 : ℝ) < (m i : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      exact mul_lt_mul_of_pos_left (hw i hi) hpos
    _ = (∑ i ∈ m.support, (m i : ℝ)) * δ := (Finset.sum_mul _ _ δ).symm
    _ = (h : ℝ) * δ := by
      rw [← Nat.cast_sum, sum_support_eq_of_mem_coeffMultisets hm]

/-- Uniform strict norm bound on `evalLinearComb w m` for `m ∈ coeffMultisets h I` (`1 ≤ h`) when
`‖w i‖ < δ` for every `i : I`. -/
theorem norm_evalLinearComb_lt_of_forall_lt {w : I → X} {m : I →₀ ℕ} {h : ℕ} {δ : ℝ}
    (hh : 1 ≤ h) (hm : m ∈ coeffMultisets h I) (hw : ∀ i : I, ‖w i‖ < δ) :
    ‖evalLinearComb w m‖ < (h : ℝ) * δ :=
  norm_evalLinearComb_lt_of_mem_coeffMultisets hh hm fun i _ ↦ hw i

end NormBounds

/-! ### `\varepsilon`-Perturbations, Pairwise Separation `\Delta_A`, and Target Set Families -/

section PerturbationsAndSeparation

variable {I X : Type*} [SeminormedAddCommGroup X]

/-- A subset `A' ⊆ X` is an `\varepsilon`-perturbation of an indexed family `a : I → X` if `A'` is
the range of an injective family `a' : I → X` satisfying `‖a' i - a i‖ < ε i` for all `i : I`. -/
def IsPerturbation (a : I → X) (ε : I → ℝ) (A' : Set X) : Prop :=
  ∃ a' : I → X, Function.Injective a' ∧ A' = Set.range a' ∧ ∀ i : I, ‖a' i - a i‖ < ε i

/-- Definitional unfolding of `IsPerturbation`. -/
theorem isPerturbation_def (a : I → X) (ε : I → ℝ) (A' : Set X) :
    IsPerturbation a ε A' =
      (∃ a' : I → X, Function.Injective a' ∧ A' = Set.range a' ∧ ∀ i : I, ‖a' i - a i‖ < ε i) := by
  rfl

@[simp, grind =]
theorem isPerturbation_iff {a : I → X} {ε : I → ℝ} {A' : Set X} :
    IsPerturbation a ε A' ↔
      ∃ a' : I → X, Function.Injective a' ∧ A' = Set.range a' ∧ ∀ i : I, ‖a' i - a i‖ < ε i :=
  Iff.rfl

/-- Enlarging the perturbation radii `ε` preserves `IsPerturbation`. -/
theorem IsPerturbation.mono {a : I → X} {ε₁ ε₂ : I → ℝ} {A' : Set X}
    (hε : ∀ i : I, ε₁ i ≤ ε₂ i) (h : IsPerturbation a ε₁ A') :
    IsPerturbation a ε₂ A' := by
  obtain ⟨a', ha'inj, rfl, hdist⟩ := h
  exact ⟨a', ha'inj, rfl, fun i ↦ (hdist i).trans_le (hε i)⟩

/-- The set of pairwise distances `{‖a - a'‖ | a, a' ∈ A ∧ a ≠ a'}` of a subset `A ⊆ X`. -/
private def pairDistSet (A : Set X) : Set ℝ :=
  {d : ℝ | ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ d = ‖a - a'‖}

private theorem bddBelow_pairDistSet (A : Set X) : BddBelow (pairDistSet A) := by
  refine ⟨0, fun _ ⟨a, _, a', _, _, hd⟩ ↦ hd ▸ norm_nonneg (a - a')⟩

private theorem nonempty_pairDistSet_iff {A : Set X} :
    (pairDistSet A).Nonempty ↔ A.Nontrivial := by
  refine ⟨fun ⟨_, a, ha, a', ha', hne, _⟩ ↦ ⟨a, ha, a', ha', hne⟩,
    fun ⟨a, ha, a', ha', hne⟩ ↦ ⟨‖a - a'‖, a, ha, a', ha', hne, rfl⟩⟩

/-- The minimum pairwise separation `\Delta_A = \inf \{‖a - a'‖ : a, a' ∈ A, a ≠ a'\}` of a subset
`A ⊆ X`, defaulting to `0` on subsingleton sets via `Real.sInf_empty`. -/
noncomputable def minPairDist (A : Set X) : ℝ :=
  sInf {d : ℝ | ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ d = ‖a - a'‖}

/-- Definitional unfolding of `minPairDist`. -/
theorem minPairDist_def (A : Set X) :
    minPairDist A = sInf {d : ℝ | ∃ a ∈ A, ∃ a' ∈ A, a ≠ a' ∧ d = ‖a - a'‖} := by rfl

/-- On a subsingleton subset `A`, the pairwise distance set is empty and `minPairDist A = 0`. -/
theorem minPairDist_of_subsingleton {A : Set X} (hA : A.Subsingleton) :
    minPairDist A = 0 := by
  have hemp : pairDistSet A = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro d ⟨a, ha, a', ha', hne, _⟩
    exact hne (hA ha ha')
  change sInf (pairDistSet A) = 0
  rw [hemp, Real.sInf_empty]

@[simp]
theorem minPairDist_empty : minPairDist (∅ : Set X) = 0 :=
  minPairDist_of_subsingleton Set.subsingleton_empty

@[simp]
theorem minPairDist_singleton (x : X) : minPairDist ({x} : Set X) = 0 :=
  minPairDist_of_subsingleton Set.subsingleton_singleton

/-- The pairwise separation `minPairDist A` is always nonnegative. -/
theorem minPairDist_nonneg (A : Set X) : 0 ≤ minPairDist A :=
  Real.sInf_nonneg fun _ ⟨a, _, a', _, _, hd⟩ ↦ hd ▸ norm_nonneg (a - a')

/-- Any two distinct elements `a, a' ∈ A` have distance at least `minPairDist A`. -/
theorem minPairDist_le_norm_sub {A : Set X} {a a' : X} (ha : a ∈ A) (ha' : a' ∈ A)
    (hne : a ≠ a') : minPairDist A ≤ ‖a - a'‖ :=
  csInf_le (bddBelow_pairDistSet A) ⟨a, ha, a', ha', hne, rfl⟩

/-- Greatest-lower-bound characterization of `minPairDist A` on any nontrivial set `A`. -/
theorem le_minPairDist_iff {A : Set X} (hnt : A.Nontrivial) {c : ℝ} :
    c ≤ minPairDist A ↔ ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → c ≤ ‖a - a'‖ := by
  change c ≤ sInf (pairDistSet A) ↔ _
  rw [le_csInf_iff (bddBelow_pairDistSet A) (nonempty_pairDistSet_iff.mpr hnt)]
  refine ⟨fun hc a ha a' ha' hne ↦ hc ‖a - a'‖ ⟨a, ha, a', ha', hne, rfl⟩, ?_⟩
  rintro hc d ⟨a, ha, a', ha', hne, rfl⟩
  exact hc a ha a' ha' hne

/-- Any subset `A` with strictly positive pairwise separation `0 < minPairDist A` is nontrivial. -/
theorem nontrivial_of_minPairDist_pos {A : Set X} (hpos : 0 < minPairDist A) :
    A.Nontrivial := by
  rw [← Set.not_subsingleton_iff]
  intro hsub
  rw [minPairDist_of_subsingleton hsub] at hpos
  exact lt_irrefl 0 hpos

/-- Enlarging a nontrivial set `A ⊆ B` can only decrease its minimum pairwise separation. -/
theorem minPairDist_anti {A B : Set X} (hAB : A ⊆ B) (hnt : A.Nontrivial) :
    minPairDist B ≤ minPairDist A := by
  rw [le_minPairDist_iff hnt]
  intro a ha a' ha' hne
  exact minPairDist_le_norm_sub (hAB ha) (hAB ha') hne

end PerturbationsAndSeparation

/-- The family of subsets `W ⊆ X` that are `B_h`-sets indexed injectively by `I` with coordinatewise
norm bounds `‖w i‖ < ε i`. -/
def smallBhSets (I X : Type*) [SeminormedAddCommGroup X] (h : ℕ) (ε : I → ℝ) : Set (Set X) :=
  {W : Set X | Set.IsAddSidonOfOrder W h 1 ∧
    ∃ w : I → X, Function.Injective w ∧ W = Set.range w ∧ ∀ i : I, ‖w i‖ < ε i}

/-- Definitional unfolding of `smallBhSets`. -/
theorem smallBhSets_def (I X : Type*) [SeminormedAddCommGroup X] (h : ℕ) (ε : I → ℝ) :
    smallBhSets I X h ε =
      {W : Set X | Set.IsAddSidonOfOrder W h 1 ∧
        ∃ w : I → X, Function.Injective w ∧ W = Set.range w ∧ ∀ i : I, ‖w i‖ < ε i} := by rfl

section TargetFamilies

variable {I X : Type*} [SeminormedAddCommGroup X]

@[simp, grind =]
theorem mem_smallBhSets_iff {h : ℕ} {ε : I → ℝ} {W : Set X} :
    W ∈ smallBhSets I X h ε ↔
      Set.IsAddSidonOfOrder W h 1 ∧
        ∃ w : I → X, Function.Injective w ∧ W = Set.range w ∧ ∀ i : I, ‖w i‖ < ε i := Iff.rfl

/-- For `1 ≤ h`, the range of any indexed `B_h`-family `w : I → X` satisfying `‖w i‖ < ε i`
belongs to `smallBhSets I X h ε`. -/
theorem range_mem_smallBhSets {w : I → X} {h : ℕ} {ε : I → ℝ} (hw : IsIndexedBhFamily w h)
    (hh : 1 ≤ h) (hε : ∀ i : I, ‖w i‖ < ε i) :
    Set.range w ∈ smallBhSets I X h ε := by
  obtain ⟨hwinj, hwSidon⟩ := (isIndexedBhFamily_iff_isAddSidonOfOrder hh).mp hw
  exact ⟨hwSidon, w, hwinj, rfl, hε⟩

/-- Characterization of `smallBhSets I X h ε` (`1 ≤ h`) directly in terms of `IsIndexedBhFamily`
witnesses. -/
theorem mem_smallBhSets_iff_exists_isIndexedBhFamily {h : ℕ} (hh : 1 ≤ h) {ε : I → ℝ}
    {W : Set X} :
    W ∈ smallBhSets I X h ε ↔
      ∃ w : I → X, IsIndexedBhFamily w h ∧ W = Set.range w ∧ ∀ i : I, ‖w i‖ < ε i := by
  refine ⟨fun ⟨hSidon, w, hwinj, hW, hε⟩ ↦
    ⟨w, (isIndexedBhFamily_iff_isAddSidonOfOrder hh).mpr ⟨hwinj, hW ▸ hSidon⟩, hW, hε⟩,
    fun ⟨w, hw, hW, hε⟩ ↦ hW ▸ range_mem_smallBhSets hw hh hε⟩

/-- The family of subsets `A' ⊆ X` that are both `B_h`-sets and `\varepsilon`-perturbations of the
indexed family `a : I → X`. -/
def bhPerturbations (a : I → X) (h : ℕ) (ε : I → ℝ) : Set (Set X) :=
  {A' : Set X | Set.IsAddSidonOfOrder A' h 1 ∧ IsPerturbation a ε A'}

/-- Definitional unfolding of `bhPerturbations`. -/
theorem bhPerturbations_def (a : I → X) (h : ℕ) (ε : I → ℝ) :
    bhPerturbations a h ε =
      {A' : Set X | Set.IsAddSidonOfOrder A' h 1 ∧ IsPerturbation a ε A'} := by rfl

@[simp, grind =]
theorem mem_bhPerturbations_iff {a : I → X} {h : ℕ} {ε : I → ℝ} {A' : Set X} :
    A' ∈ bhPerturbations a h ε ↔ Set.IsAddSidonOfOrder A' h 1 ∧ IsPerturbation a ε A' := Iff.rfl

/-- For `1 ≤ h`, the range of any indexed `B_h`-family `a' : I → X` satisfying `‖a' i - a i‖ < ε i`
belongs to `bhPerturbations a h ε`. -/
theorem range_mem_bhPerturbations {a a' : I → X} {h : ℕ} {ε : I → ℝ}
    (ha' : IsIndexedBhFamily a' h) (hh : 1 ≤ h) (hε : ∀ i : I, ‖a' i - a i‖ < ε i) :
    Set.range a' ∈ bhPerturbations a h ε := by
  obtain ⟨ha'inj, ha'Sidon⟩ := (isIndexedBhFamily_iff_isAddSidonOfOrder hh).mp ha'
  exact ⟨ha'Sidon, a', ha'inj, rfl, hε⟩

/-- Characterization of `bhPerturbations a h ε` (`1 ≤ h`) directly in terms of `IsIndexedBhFamily`
witnesses. -/
theorem mem_bhPerturbations_iff_exists_isIndexedBhFamily {a : I → X} {h : ℕ} (hh : 1 ≤ h)
    {ε : I → ℝ} {A' : Set X} :
    A' ∈ bhPerturbations a h ε ↔
      ∃ a' : I → X, IsIndexedBhFamily a' h ∧ A' = Set.range a' ∧ ∀ i : I, ‖a' i - a i‖ < ε i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hSidon, a', ha'inj, rfl, hε⟩
    exact ⟨a', (isIndexedBhFamily_iff_isAddSidonOfOrder hh).mpr ⟨ha'inj, hSidon⟩, rfl, hε⟩
  · rintro ⟨a', ha', rfl, hε⟩
    exact range_mem_bhPerturbations ha' hh hε

/-- Enlarging the perturbation radii `ε` enlarges `bhPerturbations a h ε`. -/
theorem bhPerturbations_mono {a : I → X} {h : ℕ} {ε₁ ε₂ : I → ℝ} (hε : ∀ i : I, ε₁ i ≤ ε₂ i) :
    bhPerturbations a h ε₁ ⊆ bhPerturbations a h ε₂ :=
  fun _ ⟨hSidon, hPert⟩ ↦ ⟨hSidon, hPert.mono hε⟩

end TargetFamilies

/-- Perturbations of the identically zero family coincide with `smallBhSets`. -/
@[simp]
theorem bhPerturbations_zero_eq_smallBhSets (I X : Type*) [SeminormedAddCommGroup X] (h : ℕ)
    (ε : I → ℝ) :
    bhPerturbations (fun _ : I ↦ (0 : X)) h ε = smallBhSets I X h ε := by
  ext W
  simp [bhPerturbations_def, smallBhSets_def]

section NormedSeparation

variable {X : Type*} [NormedAddCommGroup X]

/-- Iterated Minkowski sumsets preserve subsingleton sets at every order `h : ℕ`. -/
private theorem subsingleton_sumsetNsmul {A : Set X} (hA : A.Subsingleton) (h : ℕ) :
    (Set.sumsetNsmul h A).Subsingleton := by
  induction h with
  | zero => exact Set.subsingleton_singleton
  | succ k ih =>
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    rw [ih hx₁ hx₂, hA hy₁ hy₂]

/-- Iterated Minkowski sumsets preserve finiteness at every order `h : ℕ`. -/
private theorem finite_sumsetNsmul {A : Set X} (hA : A.Finite) (h : ℕ) :
    (Set.sumsetNsmul h A).Finite := by
  induction h with
  | zero => exact Set.finite_singleton 0
  | succ k ih => exact ih.add hA

/-- Iterated Minkowski sumsets of order `h ≥ 1` preserve nontriviality in an additive group. -/
private theorem nontrivial_sumsetNsmul {A : Set X} (hnt : A.Nontrivial) {h : ℕ} (hh : 1 ≤ h) :
    (Set.sumsetNsmul h A).Nontrivial := by
  obtain ⟨a, ha, a', ha', hne⟩ := hnt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  refine ⟨k • a + a, ?_, k • a + a', ?_, fun heq ↦ hne (add_left_cancel heq)⟩
  · exact Set.add_mem_add (Set.nsmul_mem_sumsetNsmul ha k) ha
  · exact Set.add_mem_add (Set.nsmul_mem_sumsetNsmul ha k) ha'

/-- Every finite nontrivial subset `A` of a normed additive commutative group has strictly positive
minimum pairwise separation `\Delta_A > 0`. -/
theorem minPairDist_pos_of_finite {A : Set X} (hA : A.Finite) (hnt : A.Nontrivial) :
    0 < minPairDist A := by
  have hfin : (pairDistSet A).Finite := by
    refine ((hA.prod hA).image fun p : X × X ↦ ‖p.1 - p.2‖).subset ?_
    rintro d ⟨a, ha, a', ha', _, rfl⟩
    exact ⟨(a, a'), ⟨ha, ha'⟩, rfl⟩
  have hne : (pairDistSet A).Nonempty := nonempty_pairDistSet_iff.mpr hnt
  let F : Finset ℝ := hfin.toFinset
  have hFne : F.Nonempty := hfin.toFinset_nonempty.mpr hne
  let m : ℝ := F.min' hFne
  have hm_mem : m ∈ pairDistSet A := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
  obtain ⟨a, _, a', _, hne_aa', hm_eq⟩ := hm_mem
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact norm_sub_pos_iff.mpr hne_aa'
  have hm_le : m ≤ minPairDist A :=
    le_csInf hne fun d hd ↦ Finset.min'_le F d (hfin.mem_toFinset.mpr hd)
  exact hm_pos.trans_le hm_le

/-- Sumset separation monotonicity: for any subset `A` of a normed additive commutative group and
`1 ≤ h`, the pairwise separation of the `h`-fold sumset satisfies `\Delta_{hA} ≤ \Delta_A`. -/
theorem minPairDist_sumsetNsmul_le (A : Set X) {h : ℕ} (hh : 1 ≤ h) :
    minPairDist (Set.sumsetNsmul h A) ≤ minPairDist A := by
  rcases A.subsingleton_or_nontrivial with hsub | hnt
  · rw [minPairDist_of_subsingleton hsub,
      minPairDist_of_subsingleton (subsingleton_sumsetNsmul hsub h)]
  · rw [le_minPairDist_iff hnt]
    intro a ha a' ha' hne
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
    have hx : k • a + a ∈ Set.sumsetNsmul (k + 1) A :=
      Set.add_mem_add (Set.nsmul_mem_sumsetNsmul ha k) ha
    have hy : k • a + a' ∈ Set.sumsetNsmul (k + 1) A :=
      Set.add_mem_add (Set.nsmul_mem_sumsetNsmul ha k) ha'
    have hxy : k • a + a ≠ k • a + a' := fun heq ↦ hne (add_left_cancel heq)
    calc
      minPairDist (Set.sumsetNsmul (k + 1) A) ≤ ‖(k • a + a) - (k • a + a')‖ :=
        minPairDist_le_norm_sub hx hy hxy
      _ = ‖a - a'‖ := by rw [add_sub_add_left_eq_sub]

/-- For any finite nontrivial subset `A` of a normed additive commutative group and `1 ≤ h`, the
`h`-fold sumset `Set.sumsetNsmul h A` has strictly positive minimum pairwise separation. -/
theorem minPairDist_sumsetNsmul_pos_of_finite {A : Set X} (hA : A.Finite) (hnt : A.Nontrivial)
    {h : ℕ} (hh : 1 ≤ h) :
    0 < minPairDist (Set.sumsetNsmul h A) :=
  minPairDist_pos_of_finite (finite_sumsetNsmul hA h) (nontrivial_sumsetNsmul hnt hh)

end NormedSeparation

end Papers.arxiv_2609_09249
