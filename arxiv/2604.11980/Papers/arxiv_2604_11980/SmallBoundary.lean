module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Cordeiro, Maria José Pacifico,
   Xuan Zhang, "Mean dimension of general iterated function systems", arXiv:2604.11980,
   https://arxiv.org/abs/2604.11980. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.11980/README.md.
-/

public import PaperLib.Topology.Dimension.EuclideanDimension
public import Papers.arxiv_2604_11980.Defs
public import Papers.arxiv_2604_11980.MeanDimension
public import Papers.arxiv_2604_11980.MeanDimensionDynamics

import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Small-Boundary Property and Vanishing of Mean Dimension for Generalized IFS

This module formalizes Section 4 (`MeanIFS_Submeter.tex`, lines 436–505) and Theorem B
(`MeanIFS_Submeter.tex`, lines 104–109) of `arXiv:2604.11980`, under standard Lean axioms.

We define the empirical visit frequency `pathFreq`, `n`-step capacity `nCapacity`, supremum
capacity `supNCapacity`, and orbit capacity `orbitCapacity` (proving convergence of
`supNCapacity 𝔙 n A` to `orbitCapacity 𝔙 A` via Fekete's subadditive lemma), together with small
sets `IsSmallSet` and the small-boundary property `HasSmallBoundaryProperty`.

For infinite generalized iterated function systems, we construct an explicit counterexample on
`[0, 1]` (`not_exists_uniform_open_capacity_bound_infinite_ifs`) showing that the unquantified
bound $\mathrm{ocap}(\bigcup_j \varphi_j^{-1}(0, 1)) < \varepsilon$ fails, and prove the sharp
fixed-path finite-horizon partition-of-unity lemma (`exists_subordinate_pou_pathFrequency_lt`),
unconditional vanishing of topological mean dimension under the small-boundary property
(`meanDim_eq_zero_of_hasSmallBoundaryProperty`, Theorem B), and a joint intended-domain
non-vacuity witness on `[0, 1]` (`exists_nonvacuous_theoremB_witness`).

## Main declarations

- `Papers.«arxiv-2604.11980».pathFreq`, `Papers.«arxiv-2604.11980».nCapacity`,
  `Papers.«arxiv-2604.11980».supNCapacity`, `Papers.«arxiv-2604.11980».orbitCapacity`,
  `Papers.«arxiv-2604.11980».tendsto_supNCapacity_orbitCapacity`:
  empirical visit frequency, `n`-capacity, orbit capacity, and Fekete convergence.
- `Papers.«arxiv-2604.11980».orbitCapacity_nonneg`,
  `Papers.«arxiv-2604.11980».orbitCapacity_le_one`,
  `Papers.«arxiv-2604.11980».orbitCapacity_empty`, `Papers.«arxiv-2604.11980».orbitCapacity_mono`,
  `Papers.«arxiv-2604.11980».orbitCapacity_union_le`,
  `Papers.«arxiv-2604.11980».orbitCapacity_biUnion_le`:
  monotone finite-subadditive properties of orbit capacity.
- `Papers.«arxiv-2604.11980».IsSmallSet`, `Papers.«arxiv-2604.11980».HasSmallBoundaryProperty`:
  small sets and the small-boundary property for generalized function systems.
- `Papers.«arxiv-2604.11980».not_exists_uniform_open_capacity_bound_infinite_ifs`:
  counterexample on `[0, 1]` to the unquantified open-locus orbit-capacity bound for infinite IFS.
- `Papers.«arxiv-2604.11980».exists_subordinate_pou_pathFrequency_lt`:
  sharp Lemma 4.1 (`\label{LSBP}`) producing subordinate partitions of unity with small
  finite-horizon path visit frequency.
- `Papers.«arxiv-2604.11980».meanDim_eq_zero_of_hasSmallBoundaryProperty`:
  Theorem B (`\label{T2}`), vanishing of topological mean dimension under the small-boundary
  property.
- `Papers.«arxiv-2604.11980».exists_nonvacuous_theoremB_witness`:
  joint intended-domain non-vacuity witness on `[0, 1]`.

## Source correspondence

Corresponds to `MeanIFS_Submeter.tex`, lines 104–109 (`\label{T2}`) and Section 4
(`MeanIFS_Submeter.tex`, `\label{sec:sbp}`, lines 436–505): `nCapacity`, `orbitCapacity`,
`IsSmallSet`, and `HasSmallBoundaryProperty` (lines 437–442); sharp Lemma 4.1 (`\label{LSBP}`,
lines 445–472) and its infinite-IFS counterexample; and Theorem B (`\label{T2}`, lines 104–109
and lines 474–505).
-/

@[expose] public section

namespace Papers.arxiv_2604_11980

open Set Filter Topology
open scoped ENNReal

/-! ## Section 1: Orbit Capacity, Fekete Convergence, and the Small-Boundary Property -/

section OrbitCapacityAndSBP
variable {X : Type*} [TopologicalSpace X]

/-- Empirical visit frequency $\frac{1}{n}\sum_{i=0}^{n-1} 1_A(v^{\sigma(i)}(x))$ of a set
`A : Set X` along the first `n` steps of `σ : IFSPath 𝔙` starting at `x : X` (with value `0`
when `n = 0`). -/
noncomputable def pathFreq (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (A : Set X) (x : X) :
    ℝ :=
  if n = 0 then 0
  else
    let := Classical.propDecidable
    (((Finset.range n).filter fun i ↦ pathComp σ i x ∈ A).card : ℝ) / (n : ℝ)

/-- Definitional unfolding of `pathFreq`. -/
theorem pathFreq_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (A : Set X) (x : X) :
    pathFreq 𝔙 σ n A x =
      if n = 0 then 0
      else
        let := Classical.propDecidable
        (((Finset.range n).filter fun i ↦ pathComp σ i x ∈ A).card : ℝ) / (n : ℝ) := rfl

/-- At horizon `0`, `pathFreq` vanishes. -/
@[simp, grind =] theorem pathFreq_zero (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (A : Set X)
    (x : X) : pathFreq 𝔙 σ 0 A x = 0 := rfl

/-- Evaluation of `pathFreq` for positive horizon `0 < n`. -/
theorem pathFreq_of_pos (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) {n : ℕ} (hn : 0 < n) (A : Set X)
    (x : X) [DecidablePred fun i ↦ pathComp σ i x ∈ A] :
    pathFreq 𝔙 σ n A x =
      (((Finset.range n).filter fun i ↦ pathComp σ i x ∈ A).card : ℝ) / (n : ℝ) := by
  classical
  simp only [pathFreq_def, hn.ne', ↓reduceIte]
  congr 3; ext i; simp

/-- Nonnegativity of `pathFreq`. -/
theorem pathFreq_nonneg (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (A : Set X) (x : X) :
    0 ≤ pathFreq 𝔙 σ n A x := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [pathFreq_of_pos 𝔙 σ hn]; positivity

/-- Upper bound `pathFreq 𝔙 σ n A x ≤ 1`. -/
theorem pathFreq_le_one (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (A : Set X) (x : X) :
    pathFreq 𝔙 σ n A x ≤ 1 := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [pathFreq_of_pos 𝔙 σ hn, div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast (Finset.card_filter_le (Finset.range n) _).trans_eq (Finset.card_range n)

/-- On the empty set, `pathFreq` vanishes. -/
@[simp, grind =] theorem pathFreq_empty (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (x : X) :
    pathFreq 𝔙 σ n ∅ x = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn; · simp
  simp [pathFreq_of_pos 𝔙 σ hn]

/-- Subset monotonicity of `pathFreq` in `A`. -/
theorem pathFreq_mono (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) {A B : Set X} (hAB : A ⊆ B)
    (x : X) : pathFreq 𝔙 σ n A x ≤ pathFreq 𝔙 σ n B x := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn; · simp
  rw [pathFreq_of_pos 𝔙 σ hn, pathFreq_of_pos 𝔙 σ hn]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h ↦ hAB h)

/-- Finite subadditivity of `pathFreq` over binary unions. -/
theorem pathFreq_union_le (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (A B : Set X) (x : X) :
    pathFreq 𝔙 σ n (A ∪ B) x ≤ pathFreq 𝔙 σ n A x + pathFreq 𝔙 σ n B x := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn; · simp
  rw [pathFreq_of_pos 𝔙 σ hn, pathFreq_of_pos 𝔙 σ hn, pathFreq_of_pos 𝔙 σ hn, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hsub : ((Finset.range n).filter fun i ↦ pathComp σ i x ∈ A ∪ B) ⊆
      ((Finset.range n).filter fun i ↦ pathComp σ i x ∈ A) ∪
        ((Finset.range n).filter fun i ↦ pathComp σ i x ∈ B) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, mem_union, Finset.mem_union] at hi ⊢
    rcases hi.2 with hA | hB
    · exact Or.inl ⟨hi.1, hA⟩
    · exact Or.inr ⟨hi.1, hB⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Finite subadditivity of `pathFreq` over indexed finite unions. -/
theorem pathFreq_biUnion_le {ι : Type*} (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ)
    (s : Finset ι) (F : ι → Set X) (x : X) :
    pathFreq 𝔙 σ n (⋃ j ∈ s, F j) x ≤ ∑ j ∈ s, pathFreq 𝔙 σ n (F j) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (pathFreq_union_le 𝔙 σ n (F a) (⋃ j ∈ s, F j) x).trans (add_le_add_right ih _)

/-- Cocycle decomposition of cumulative visit counts `n * pathFreq 𝔙 σ n A x` across `m + n`. -/
theorem mul_pathFreq_add (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (m n : ℕ) (A : Set X) (x : X) :
    ((m + n : ℕ) : ℝ) * pathFreq 𝔙 σ (m + n) A x =
      (m : ℝ) * pathFreq 𝔙 σ m A x +
        (n : ℝ) * pathFreq 𝔙 (shiftPath σ m) n A (pathComp σ m x) := by
  classical
  have hterm : ∀ (k : ℕ) (τ : IFSPath 𝔙) (y : X),
      (k : ℝ) * pathFreq 𝔙 τ k A y =
        (((Finset.range k).filter fun i ↦ pathComp τ i y ∈ A).card : ℝ) := by
    intro k τ y; rcases k.eq_zero_or_pos with rfl | hk; · simp
    rw [pathFreq_of_pos 𝔙 τ hk, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  rw [hterm (m + n), hterm m, hterm n, ← Nat.cast_add]
  congr 1
  simp only [Finset.card_filter, Finset.sum_range_add, pathComp_add_apply]

/-- `n`-capacity
$\mathrm{cap}(n, x, A) = \sup_{\sigma \in \Sigma_x} \mathrm{pathFreq}(\sigma, n, A, x)$
of `x : X` relative to `A : Set X`. -/
noncomputable def nCapacity (𝔙 : FunctionSystem X) (n : ℕ) (x : X) (A : Set X) : ℝ :=
  ⨆ (σ : IFSPath 𝔙) (_ : σ ∈ admissiblePaths 𝔙 x), pathFreq 𝔙 σ n A x

/-- Definitional unfolding of `nCapacity`. -/
theorem nCapacity_def (𝔙 : FunctionSystem X) (n : ℕ) (x : X) (A : Set X) :
    nCapacity 𝔙 n x A =
      ⨆ (σ : IFSPath 𝔙) (_ : σ ∈ admissiblePaths 𝔙 x), pathFreq 𝔙 σ n A x := rfl

private lemma bddAbove_nCapacity (𝔙 : FunctionSystem X) (n : ℕ) (x : X) (A : Set X) :
    BddAbove (Set.range fun σ : IFSPath 𝔙 ↦
      ⨆ (_ : σ ∈ admissiblePaths 𝔙 x), pathFreq 𝔙 σ n A x) :=
  ⟨1, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_le (fun _ ↦ pathFreq_le_one 𝔙 σ n A x) zero_le_one⟩

/-- Nonnegativity of `nCapacity`. -/
theorem nCapacity_nonneg (𝔙 : FunctionSystem X) (n : ℕ) (x : X) (A : Set X) :
    0 ≤ nCapacity 𝔙 n x A :=
  Real.iSup_nonneg fun σ ↦ Real.iSup_nonneg fun _ ↦ pathFreq_nonneg 𝔙 σ n A x

/-- Upper bound `nCapacity 𝔙 n x A ≤ 1`. -/
theorem nCapacity_le_one (𝔙 : FunctionSystem X) (n : ℕ) (x : X) (A : Set X) :
    nCapacity 𝔙 n x A ≤ 1 :=
  Real.iSup_le (fun σ ↦ Real.iSup_le (fun _ ↦ pathFreq_le_one 𝔙 σ n A x) zero_le_one) zero_le_one

/-- Every admissible path `σ ∈ admissiblePaths 𝔙 x` bounds `nCapacity 𝔙 n x A` from below. -/
theorem pathFreq_le_nCapacity {𝔙 : FunctionSystem X} {x : X} {σ : IFSPath 𝔙}
    (hσ : σ ∈ admissiblePaths 𝔙 x) (n : ℕ) (A : Set X) :
    pathFreq 𝔙 σ n A x ≤ nCapacity 𝔙 n x A :=
  (le_ciSup (f := fun _ : σ ∈ admissiblePaths 𝔙 x ↦ pathFreq 𝔙 σ n A x)
    ⟨1, by rintro _ ⟨_, rfl⟩; exact pathFreq_le_one 𝔙 σ n A x⟩ hσ).trans
    (le_ciSup (bddAbove_nCapacity 𝔙 n x A) σ)

/-- At horizon `0`, `nCapacity` vanishes. -/
@[simp, grind =] theorem nCapacity_zero (𝔙 : FunctionSystem X) (x : X) (A : Set X) :
    nCapacity 𝔙 0 x A = 0 :=
  le_antisymm (Real.iSup_le (fun _ ↦ Real.iSup_le (fun _ ↦ by simp) le_rfl) le_rfl)
    (nCapacity_nonneg 𝔙 0 x A)

/-- On the empty set, `nCapacity` vanishes. -/
@[simp, grind =] theorem nCapacity_empty (𝔙 : FunctionSystem X) (n : ℕ) (x : X) :
    nCapacity 𝔙 n x ∅ = 0 :=
  le_antisymm (Real.iSup_le (fun _ ↦ Real.iSup_le (fun _ ↦ by simp) le_rfl) le_rfl)
    (nCapacity_nonneg 𝔙 n x ∅)

/-- Subset monotonicity of `nCapacity` in `A`. -/
theorem nCapacity_mono (𝔙 : FunctionSystem X) (n : ℕ) (x : X) {A B : Set X} (hAB : A ⊆ B) :
    nCapacity 𝔙 n x A ≤ nCapacity 𝔙 n x B :=
  Real.iSup_le (fun σ ↦ Real.iSup_le
    (fun hσ ↦ (pathFreq_mono 𝔙 σ n hAB x).trans (pathFreq_le_nCapacity hσ n B))
    (nCapacity_nonneg 𝔙 n x B)) (nCapacity_nonneg 𝔙 n x B)

/-- Finite subadditivity of `nCapacity` over binary unions. -/
theorem nCapacity_union_le (𝔙 : FunctionSystem X) (n : ℕ) (x : X) (A B : Set X) :
    nCapacity 𝔙 n x (A ∪ B) ≤ nCapacity 𝔙 n x A + nCapacity 𝔙 n x B := by
  have hnonneg := add_nonneg (nCapacity_nonneg 𝔙 n x A) (nCapacity_nonneg 𝔙 n x B)
  refine Real.iSup_le (fun σ ↦ Real.iSup_le (fun hσ ↦ ?_) hnonneg) hnonneg
  exact (pathFreq_union_le 𝔙 σ n A B x).trans
    (add_le_add (pathFreq_le_nCapacity hσ n A) (pathFreq_le_nCapacity hσ n B))

/-- Uniform `n`-capacity $\sup_{x \in X} \mathrm{cap}(n, x, A)$. -/
noncomputable def supNCapacity (𝔙 : FunctionSystem X) (n : ℕ) (A : Set X) : ℝ :=
  ⨆ x : X, nCapacity 𝔙 n x A

/-- Definitional unfolding of `supNCapacity`. -/
theorem supNCapacity_def (𝔙 : FunctionSystem X) (n : ℕ) (A : Set X) :
    supNCapacity 𝔙 n A = ⨆ x : X, nCapacity 𝔙 n x A := rfl

private lemma bddAbove_supNCapacity (𝔙 : FunctionSystem X) (n : ℕ) (A : Set X) :
    BddAbove (Set.range fun x : X ↦ nCapacity 𝔙 n x A) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact nCapacity_le_one 𝔙 n x A⟩

/-- Nonnegativity of `supNCapacity`. -/
theorem supNCapacity_nonneg (𝔙 : FunctionSystem X) (n : ℕ) (A : Set X) : 0 ≤ supNCapacity 𝔙 n A :=
  Real.iSup_nonneg fun x ↦ nCapacity_nonneg 𝔙 n x A

/-- Upper bound `supNCapacity 𝔙 n A ≤ 1`. -/
theorem supNCapacity_le_one (𝔙 : FunctionSystem X) (n : ℕ) (A : Set X) : supNCapacity 𝔙 n A ≤ 1 :=
  Real.iSup_le (fun x ↦ nCapacity_le_one 𝔙 n x A) zero_le_one

/-- Pointwise upper bound `nCapacity 𝔙 n x A ≤ supNCapacity 𝔙 n A`. -/
theorem nCapacity_le_supNCapacity (𝔙 : FunctionSystem X) (n : ℕ) (x : X) (A : Set X) :
    nCapacity 𝔙 n x A ≤ supNCapacity 𝔙 n A := le_ciSup (bddAbove_supNCapacity 𝔙 n A) x

/-- Pathwise upper bound `pathFreq 𝔙 σ n A x ≤ supNCapacity 𝔙 n A` for `σ ∈ admissiblePaths 𝔙 x`.
-/
theorem pathFreq_le_supNCapacity {𝔙 : FunctionSystem X} {x : X} {σ : IFSPath 𝔙}
    (hσ : σ ∈ admissiblePaths 𝔙 x) (n : ℕ) (A : Set X) :
    pathFreq 𝔙 σ n A x ≤ supNCapacity 𝔙 n A :=
  (pathFreq_le_nCapacity hσ n A).trans (nCapacity_le_supNCapacity 𝔙 n x A)

/-- At horizon `0`, `supNCapacity` vanishes. -/
@[simp, grind =] theorem supNCapacity_zero (𝔙 : FunctionSystem X) (A : Set X) :
    supNCapacity 𝔙 0 A = 0 :=
  le_antisymm (Real.iSup_le (fun _ ↦ by simp) le_rfl) (supNCapacity_nonneg 𝔙 0 A)

/-- On the empty set, `supNCapacity` vanishes. -/
@[simp, grind =] theorem supNCapacity_empty (𝔙 : FunctionSystem X) (n : ℕ) :
    supNCapacity 𝔙 n ∅ = 0 :=
  le_antisymm (Real.iSup_le (fun _ ↦ by simp) le_rfl) (supNCapacity_nonneg 𝔙 n ∅)

/-- Subset monotonicity of `supNCapacity` in `A`. -/
theorem supNCapacity_mono (𝔙 : FunctionSystem X) (n : ℕ) {A B : Set X} (hAB : A ⊆ B) :
    supNCapacity 𝔙 n A ≤ supNCapacity 𝔙 n B :=
  Real.iSup_le (fun x ↦ (nCapacity_mono 𝔙 n x hAB).trans (nCapacity_le_supNCapacity 𝔙 n x B))
    (supNCapacity_nonneg 𝔙 n B)

/-- Finite subadditivity of `supNCapacity` over binary unions. -/
theorem supNCapacity_union_le (𝔙 : FunctionSystem X) (n : ℕ) (A B : Set X) :
    supNCapacity 𝔙 n (A ∪ B) ≤ supNCapacity 𝔙 n A + supNCapacity 𝔙 n B := by
  have hnonneg := add_nonneg (supNCapacity_nonneg 𝔙 n A) (supNCapacity_nonneg 𝔙 n B)
  refine Real.iSup_le (fun x ↦ (nCapacity_union_le 𝔙 n x A B).trans ?_) hnonneg
  exact add_le_add (nCapacity_le_supNCapacity 𝔙 n x A) (nCapacity_le_supNCapacity 𝔙 n x B)

/-- Subadditivity of `n ↦ n * supNCapacity 𝔙 n A`. -/
theorem subadditive_mul_supNCapacity (𝔙 : FunctionSystem X) (A : Set X) :
    Subadditive fun n : ℕ ↦ (n : ℝ) * supNCapacity 𝔙 n A := by
  intro m n
  rcases m.eq_zero_or_pos with rfl | hm; · simp
  rcases n.eq_zero_or_pos with rfl | hn; · simp
  have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
  have hrhs_nonneg :
      0 ≤ ((m : ℝ) * supNCapacity 𝔙 m A + (n : ℝ) * supNCapacity 𝔙 n A) /
        ((m + n : ℕ) : ℝ) := by
    have hmA := supNCapacity_nonneg 𝔙 m A; have hnA := supNCapacity_nonneg 𝔙 n A; positivity
  rw [← le_div_iff₀' hmn_pos]
  refine Real.iSup_le (fun x ↦ Real.iSup_le (fun σ ↦ Real.iSup_le (fun hσ ↦ ?_) hrhs_nonneg)
    hrhs_nonneg) hrhs_nonneg
  rw [le_div_iff₀' hmn_pos, mul_pathFreq_add]
  have hσm : shiftPath σ m ∈ admissiblePaths 𝔙 (pathComp σ m x) :=
    mem_admissiblePaths_iff_mem_admissibleDomain.mpr
      (mapsTo_admissibleDomain 𝔙 σ m (mem_admissiblePaths_iff_mem_admissibleDomain.mp hσ))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pathFreq_le_supNCapacity hσ m A) (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left (pathFreq_le_supNCapacity hσm n A) (Nat.cast_nonneg n))

/-- Orbit capacity $\mathrm{ocap}(A) = \lim_{n \to \infty} \sup_{x \in X} \mathrm{cap}(n, x, A)$
of a subset `A : Set X` with respect to `𝔙`. -/
noncomputable def orbitCapacity (𝔙 : FunctionSystem X) (A : Set X) : ℝ :=
  limsup (fun n : ℕ ↦ supNCapacity 𝔙 n A) atTop

/-- Definitional unfolding of `orbitCapacity`. -/
theorem orbitCapacity_def (𝔙 : FunctionSystem X) (A : Set X) :
    orbitCapacity 𝔙 A = limsup (fun n : ℕ ↦ supNCapacity 𝔙 n A) atTop := rfl

/-- **Fekete convergence of orbit capacity**: `supNCapacity 𝔙 n A` converges to
`orbitCapacity 𝔙 A` as `n → ∞`. -/
theorem tendsto_supNCapacity_orbitCapacity (𝔙 : FunctionSystem X) (A : Set X) :
    Tendsto (fun n : ℕ ↦ supNCapacity 𝔙 n A) atTop (nhds (orbitCapacity 𝔙 A)) := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * supNCapacity 𝔙 n A
  have hu : Subadditive u := subadditive_mul_supNCapacity 𝔙 A
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩
    have hn := supNCapacity_nonneg 𝔙 n A; dsimp only [u]; positivity
  have hlim : Tendsto (fun n : ℕ ↦ supNCapacity 𝔙 n A) atTop (nhds hu.lim) := by
    refine (hu.tendsto_lim hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have heq : orbitCapacity 𝔙 A = hu.lim := hlim.limsup_eq
  rwa [heq]

/-- Nonnegativity of `orbitCapacity`. -/
theorem orbitCapacity_nonneg (𝔙 : FunctionSystem X) (A : Set X) : 0 ≤ orbitCapacity 𝔙 A :=
  ge_of_tendsto' (tendsto_supNCapacity_orbitCapacity 𝔙 A) fun n ↦ supNCapacity_nonneg 𝔙 n A

/-- Upper bound `orbitCapacity 𝔙 A ≤ 1`. -/
theorem orbitCapacity_le_one (𝔙 : FunctionSystem X) (A : Set X) : orbitCapacity 𝔙 A ≤ 1 :=
  le_of_tendsto' (tendsto_supNCapacity_orbitCapacity 𝔙 A) fun n ↦ supNCapacity_le_one 𝔙 n A

/-- On the empty set, `orbitCapacity` vanishes. -/
@[simp, grind =] theorem orbitCapacity_empty (𝔙 : FunctionSystem X) : orbitCapacity 𝔙 ∅ = 0 :=
  tendsto_nhds_unique
    (by simpa only [supNCapacity_empty] using tendsto_supNCapacity_orbitCapacity 𝔙 ∅)
    tendsto_const_nhds

/-- Subset monotonicity of `orbitCapacity` in `A`. -/
theorem orbitCapacity_mono (𝔙 : FunctionSystem X) {A B : Set X} (hAB : A ⊆ B) :
    orbitCapacity 𝔙 A ≤ orbitCapacity 𝔙 B :=
  le_of_tendsto_of_tendsto' (tendsto_supNCapacity_orbitCapacity 𝔙 A)
    (tendsto_supNCapacity_orbitCapacity 𝔙 B) fun n ↦ supNCapacity_mono 𝔙 n hAB

/-- Finite subadditivity of `orbitCapacity` over binary unions. -/
theorem orbitCapacity_union_le (𝔙 : FunctionSystem X) (A B : Set X) :
    orbitCapacity 𝔙 (A ∪ B) ≤ orbitCapacity 𝔙 A + orbitCapacity 𝔙 B :=
  le_of_tendsto_of_tendsto' (tendsto_supNCapacity_orbitCapacity 𝔙 (A ∪ B))
    ((tendsto_supNCapacity_orbitCapacity 𝔙 A).add (tendsto_supNCapacity_orbitCapacity 𝔙 B))
    fun n ↦ supNCapacity_union_le 𝔙 n A B

/-- Finite subadditivity of `orbitCapacity` over indexed finite unions. -/
theorem orbitCapacity_biUnion_le {ι : Type*} (𝔙 : FunctionSystem X) (s : Finset ι)
    (F : ι → Set X) :
    orbitCapacity 𝔙 (⋃ j ∈ s, F j) ≤ ∑ j ∈ s, orbitCapacity 𝔙 (F j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (orbitCapacity_union_le 𝔙 (F a) (⋃ j ∈ s, F j)).trans (add_le_add_right ih _)

/-- A subset `A : Set X` is small with respect to `𝔙` when `orbitCapacity 𝔙 A = 0`. -/
def IsSmallSet (𝔙 : FunctionSystem X) (A : Set X) : Prop := orbitCapacity 𝔙 A = 0

/-- Definitional unfolding of `IsSmallSet`. -/
theorem isSmallSet_def (𝔙 : FunctionSystem X) (A : Set X) :
    IsSmallSet 𝔙 A = (orbitCapacity 𝔙 A = 0) := rfl

/-- Equivalence characterization of `IsSmallSet`. -/
@[simp, grind =] theorem isSmallSet_iff {𝔙 : FunctionSystem X} {A : Set X} :
    IsSmallSet 𝔙 A ↔ orbitCapacity 𝔙 A = 0 := Iff.rfl

/-- The empty set is small. -/
theorem isSmallSet_empty (𝔙 : FunctionSystem X) : IsSmallSet 𝔙 ∅ := orbitCapacity_empty 𝔙

/-- Subsets of small sets are small. -/
theorem IsSmallSet.subset {𝔙 : FunctionSystem X} {A B : Set X} (hB : IsSmallSet 𝔙 B)
    (hAB : A ⊆ B) : IsSmallSet 𝔙 A :=
  le_antisymm ((orbitCapacity_mono 𝔙 hAB).trans_eq hB) (orbitCapacity_nonneg 𝔙 A)

/-- Finite unions of small sets are small. -/
theorem isSmallSet_biUnion {ι : Type*} {𝔙 : FunctionSystem X} {s : Finset ι} {F : ι → Set X}
    (hF : ∀ j ∈ s, IsSmallSet 𝔙 (F j)) : IsSmallSet 𝔙 (⋃ j ∈ s, F j) :=
  le_antisymm ((orbitCapacity_biUnion_le 𝔙 s F).trans_eq (Finset.sum_eq_zero hF))
    (orbitCapacity_nonneg 𝔙 _)

/-- A generalized function system `𝔙` on `X` has the small-boundary property (SBP) if every open
neighborhood `U` of every point `x ∈ X` contains an open neighborhood `V` of `x` whose boundary
`frontier V` is small (`IsSmallSet 𝔙 (frontier V)`). -/
def HasSmallBoundaryProperty (𝔙 : FunctionSystem X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSmallSet 𝔙 (frontier V)

/-- Definitional unfolding of `HasSmallBoundaryProperty`. -/
theorem hasSmallBoundaryProperty_def (𝔙 : FunctionSystem X) :
    HasSmallBoundaryProperty 𝔙 =
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSmallSet 𝔙 (frontier V) := rfl

/-- Equivalence characterization of `HasSmallBoundaryProperty`. -/
@[simp, grind =] theorem hasSmallBoundaryProperty_iff {𝔙 : FunctionSystem X} :
    HasSmallBoundaryProperty 𝔙 ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSmallSet 𝔙 (frontier V) := Iff.rfl

end OrbitCapacityAndSBP

/-! ## Section 2: Infinite-IFS Counterexample and Sharp Lemma 4.1 (`\label{LSBP}`) -/

section CounterexampleAndLemma41

private noncomputable def unitIntervalStepCoeff (k : ℕ) : ℝ := 1 / ((k : ℝ) + 3)

private lemma unitIntervalStepCoeff_pos (k : ℕ) : 0 < unitIntervalStepCoeff k := by
  dsimp only [unitIntervalStepCoeff]; positivity

private lemma unitIntervalStepCoeff_le_third (k : ℕ) : unitIntervalStepCoeff k ≤ 1 / 3 := by
  dsimp only [unitIntervalStepCoeff]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private noncomputable def unitIntervalStepFun (k : ℕ) (x : unitInterval) : unitInterval :=
  ⟨x.1 + unitIntervalStepCoeff k * x.1 * (1 - x.1), by
    have hc0 := (unitIntervalStepCoeff_pos k).le; have hc1 := unitIntervalStepCoeff_le_third k
    have hp0 : 0 ≤ unitIntervalStepCoeff k * x.1 * (1 - x.1) :=
      mul_nonneg (mul_nonneg hc0 x.2.1) (sub_nonneg.mpr x.2.2)
    have hp1 : unitIntervalStepCoeff k * x.1 * (1 - x.1) ≤ x.1 * (1 - x.1) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left x.2.1 (by linarith)) (sub_nonneg.mpr x.2.2)
    exact ⟨by linarith [x.2.1], by nlinarith [x.2.1, x.2.2]⟩⟩

private lemma strictMono_unitIntervalStepFun (k : ℕ) : StrictMono (unitIntervalStepFun k) := by
  intro x y hxy; rw [Subtype.mk_lt_mk] at hxy ⊢; dsimp only [unitIntervalStepFun]
  have hc0 := unitIntervalStepCoeff_pos k; have hc1 := unitIntervalStepCoeff_le_third k
  have hdiff : (y.1 + unitIntervalStepCoeff k * y.1 * (1 - y.1)) -
      (x.1 + unitIntervalStepCoeff k * x.1 * (1 - x.1)) =
      (y.1 - x.1) * (1 + unitIntervalStepCoeff k * (1 - x.1 - y.1)) := by ring
  have hpos : 0 < (y.1 - x.1) * (1 + unitIntervalStepCoeff k * (1 - x.1 - y.1)) :=
    mul_pos (sub_pos.mpr hxy) (by nlinarith [x.2.1, x.2.2, y.2.1, y.2.2])
  linarith

private lemma surjective_unitIntervalStepFun (k : ℕ) :
    Function.Surjective (unitIntervalStepFun k) := by
  intro y
  let g : ℝ → ℝ := fun t ↦ t + unitIntervalStepCoeff k * t * (1 - t)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuous_id.add
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by simp [g]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont (by simp [hg0, hg1] : y.1 ∈ _)
  exact ⟨⟨t, ht⟩, Subtype.ext hgt⟩

private noncomputable def unitIntervalStepHomeo (k : ℕ) : unitInterval ≃ₜ unitInterval :=
  ((strictMono_unitIntervalStepFun k).orderIsoOfSurjective (unitIntervalStepFun k)
    (surjective_unitIntervalStepFun k)).toHomeomorph

private lemma unitIntervalStepHomeo_apply (k : ℕ) (x : unitInterval) :
    unitIntervalStepHomeo k x = unitIntervalStepFun k x := rfl

private noncomputable def unitIntervalMoveSystem : FunctionSystem unitInterval :=
  FunctionSystem.ofHomeomorphs (Set.range unitIntervalStepHomeo)

private lemma isIteratedFunctionSystem_unitIntervalMoveSystem :
    unitIntervalMoveSystem.IsIteratedFunctionSystem := by
  let x₀ : unitInterval := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let v₀ : PartialHomeomorph unitInterval unitInterval :=
    (unitIntervalStepHomeo 0).toPartialHomeomorph
  have hv₀ : v₀ ∈ unitIntervalMoveSystem := ⟨unitIntervalStepHomeo 0, ⟨0, rfl⟩, rfl⟩
  refine ⟨Set.univ, ⟨v₀ x₀, mem_iUnion₂.mpr ⟨v₀, hv₀, ⟨x₀, ⟨trivial, trivial⟩, rfl⟩⟩⟩, ?_⟩
  intro z hz; obtain ⟨v, hv, x, _, rfl⟩ := mem_iUnion₂.mp hz; obtain ⟨f, _, rfl⟩ := hv
  exact mem_iUnion₂.mpr ⟨f.toPartialHomeomorph, ⟨f, ‹_›, rfl⟩, trivial, trivial⟩

private lemma pathComp_unitIntervalMoveSystem_gt_of_mem_Ioo
    (σ : IFSPath unitIntervalMoveSystem) {x : unitInterval} (hx0 : 0 < x.1) (hx1 : x.1 < 1)
    (n : ℕ) :
    0 < (pathComp σ n x).1 ∧ (pathComp σ n x).1 < 1 ∧
      (pathComp σ n x).1 < (pathComp σ (n + 1) x).1 := by
  induction n with
  | zero =>
    obtain ⟨f, ⟨k, rfl⟩, hf⟩ := (σ 0).2
    have h1 : (pathComp σ 1 x).1 = x.1 + unitIntervalStepCoeff k * x.1 * (1 - x.1) := by
      simp [← hf, unitIntervalStepHomeo_apply, unitIntervalStepFun]
    have hc := unitIntervalStepCoeff_pos k
    refine ⟨hx0, hx1, ?_⟩; rw [pathComp_zero_apply, h1]; nlinarith [mul_pos hc hx0]
  | succ n ih =>
    obtain ⟨f, ⟨k, rfl⟩, hf⟩ := (σ (n + 1)).2
    have h1 : (pathComp σ (n + 2) x).1 = (pathComp σ (n + 1) x).1 +
        unitIntervalStepCoeff k * (pathComp σ (n + 1) x).1 * (1 - (pathComp σ (n + 1) x).1) := by
      simp [← hf, unitIntervalStepHomeo_apply, unitIntervalStepFun]
    have hc := unitIntervalStepCoeff_pos k
    obtain ⟨f₀, ⟨k₀, rfl⟩, hf₀⟩ := (σ n).2
    have hy0 : 0 < (pathComp σ (n + 1) x).1 := ih.1.trans ih.2.2
    have hy_step : (pathComp σ (n + 1) x).1 = (pathComp σ n x).1 +
        unitIntervalStepCoeff k₀ * (pathComp σ n x).1 * (1 - (pathComp σ n x).1) := by
      simp [← hf₀, unitIntervalStepHomeo_apply, unitIntervalStepFun]
    have hy1 : (pathComp σ (n + 1) x).1 < 1 := by
      rw [hy_step]
      have h0 := unitIntervalStepCoeff_pos k₀; have h3 := unitIntervalStepCoeff_le_third k₀
      have hfac : 0 < (1 - (pathComp σ n x).1) *
          (1 - unitIntervalStepCoeff k₀ * (pathComp σ n x).1) :=
        mul_pos (sub_pos.mpr ih.2.1) (by nlinarith [ih.1])
      linarith [show 1 - ((pathComp σ n x).1 +
        unitIntervalStepCoeff k₀ * (pathComp σ n x).1 * (1 - (pathComp σ n x).1)) =
        (1 - (pathComp σ n x).1) * (1 - unitIntervalStepCoeff k₀ * (pathComp σ n x).1) by ring]
    refine ⟨hy0, hy1, ?_⟩; rw [h1]; nlinarith [mul_pos hc hy0]

private lemma isSmallSet_singleton_unitIntervalMoveSystem {p : unitInterval}
    (hp0 : 0 < p.1) (hp1 : p.1 < 1) : IsSmallSet unitIntervalMoveSystem {p} := by
  have hfix : ∀ (q : unitInterval), (∀ k : ℕ, unitIntervalStepHomeo k q = q) →
      ∀ (σ : IFSPath unitIntervalMoveSystem) (n : ℕ), pathComp σ n q = q := by
    intro q hq σ n; induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨f, ⟨k, rfl⟩, hf⟩ := (σ n).2; rw [pathComp_succ_apply, ih]; simp [← hf, hq k]
  have hzero := hfix ⟨0, left_mem_Icc.mpr zero_le_one⟩ fun k ↦ by
    ext; simp [unitIntervalStepHomeo_apply, unitIntervalStepFun]
  have hone := hfix ⟨1, right_mem_Icc.mpr zero_le_one⟩ fun k ↦ by
    ext; simp [unitIntervalStepHomeo_apply, unitIntervalStepFun]
  have hfreq_le : ∀ (x : unitInterval) (σ : IFSPath unitIntervalMoveSystem) (n : ℕ),
      1 ≤ n → pathFreq unitIntervalMoveSystem σ n {p} x ≤ 1 / (n : ℝ) := by
    intro x σ n hn; classical
    rw [pathFreq_of_pos unitIntervalMoveSystem σ (by omega)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n); norm_cast
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range, mem_singleton_iff] at hi hj
    rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
    · have hx_eq : x = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hx0.symm
      have hp_eq := hi.2; rw [hx_eq, hzero] at hp_eq; linarith [congrArg Subtype.val hp_eq]
    rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
    · have hx_eq : x = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hx1
      have hp_eq := hi.2; rw [hx_eq, hone] at hp_eq; linarith [congrArg Subtype.val hp_eq]
    have hmono : StrictMono fun m : ℕ ↦ (pathComp σ m x).1 :=
      strictMono_nat_of_lt_succ fun m ↦
        (pathComp_unitIntervalMoveSystem_gt_of_mem_Ioo σ hx0 hx1 m).2.2
    exact hmono.injective (congrArg Subtype.val (hi.2.trans hj.2.symm))
  have hsup_le : ∀ n : ℕ, 1 ≤ n → supNCapacity unitIntervalMoveSystem n {p} ≤ 1 / (n : ℝ) := by
    intro n hn; have hnonneg : 0 ≤ 1 / (n : ℝ) := by positivity
    exact Real.iSup_le (fun x ↦ Real.iSup_le (fun σ ↦ Real.iSup_le
      (fun _ ↦ hfreq_le x σ n hn) hnonneg) hnonneg) hnonneg
  have hlim0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact le_antisymm
    (le_of_tendsto_of_tendsto (tendsto_supNCapacity_orbitCapacity unitIntervalMoveSystem {p}) hlim0
      (eventually_atTop.mpr ⟨1, hsup_le⟩))
    (orbitCapacity_nonneg unitIntervalMoveSystem {p})

private lemma hasSmallBoundaryProperty_unitIntervalMoveSystem :
    HasSmallBoundaryProperty unitIntervalMoveSystem := by
  classical
  intro x U hUo hxU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo x hxU
  obtain ⟨ρ, ⟨hρ_pos, hρ_lt⟩, hρ_not⟩ :=
    (Set.Ioo_infinite hr_pos).exists_notMem_finset ({x.1, 1 - x.1} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hρ_not
  refine ⟨Metric.ball x ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos,
    (Metric.ball_subset_ball hρ_lt.le).trans hr_sub, ?_⟩
  let y₁ : unitInterval := ⟨max 0 (min 1 (x.1 - ρ)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let y₂ : unitInterval := ⟨max 0 (min 1 (x.1 + ρ)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hsub_pair : frontier (Metric.ball x ρ) ⊆ ({y₁, y₂} : Set unitInterval) := by
    intro y hy
    have hsph : dist y x = ρ := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hy)
    rw [Subtype.dist_eq, Real.dist_eq, abs_eq hρ_pos.le] at hsph
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hsph with hplus | hminus
    · right; ext; dsimp only [y₂]; have hy_eq : y.1 = x.1 + ρ := by linarith
      rw [← hy_eq, min_eq_right y.2.2, max_eq_right y.2.1]
    · left; ext; dsimp only [y₁]; have hy_eq : y.1 = x.1 - ρ := by linarith
      rw [← hy_eq, min_eq_right y.2.2, max_eq_right y.2.1]
  have hsmall_of_mem : ∀ z ∈ frontier (Metric.ball x ρ), IsSmallSet unitIntervalMoveSystem {z} := by
    intro z hz
    have hsph : dist z x = ρ := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hz)
    rw [Subtype.dist_eq, Real.dist_eq, abs_eq hρ_pos.le] at hsph
    have hz_eq : z.1 = x.1 - ρ ∨ z.1 = x.1 + ρ := by
      rcases hsph with h | h <;> [right; left] <;> linarith
    refine isSmallSet_singleton_unitIntervalMoveSystem ?_ ?_
    · rcases hz_eq with h | h <;> by_contra hle <;>
        have h0 : z.1 = 0 := le_antisymm (not_lt.mp hle) z.2.1
      · exact hρ_not.1 (by linarith)
      · linarith [x.2.1, hρ_pos]
    · rcases hz_eq with h | h <;> by_contra hle <;>
        have h1 : z.1 = 1 := le_antisymm z.2.2 (not_lt.mp hle)
      · linarith [x.2.2, hρ_pos]
      · exact hρ_not.2 (by linarith)
  refine (isSmallSet_biUnion (s := ({y₁, y₂} : Finset unitInterval))
    (F := fun z ↦ if z ∈ frontier (Metric.ball x ρ) then {z} else ∅) ?_).subset ?_
  · intro z _
    by_cases hz : z ∈ frontier (Metric.ball x ρ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]; exact hsmall_of_mem z hz
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]; exact isSmallSet_empty _
  · intro z hz; simp only [mem_iUnion, Finset.mem_insert, Finset.mem_singleton]
    rcases hsub_pair hz with rfl | rfl
    · exact ⟨y₁, Or.inl rfl, by simp [hz]⟩
    · exact ⟨y₂, Or.inr rfl, by simp [hz]⟩

/-- **Counterexample to unquantified Lemma 4.1 (`\label{LSBP}`) for infinite `𝔙`**: on
`unitInterval` (`[0, 1]`), there exist a generalized iterated function system `𝔙` with the
small-boundary property and a finite open cover `α` of `unitInterval` such that for every
continuous partition of unity `φ : ↥α → unitInterval → ℝ` subordinate to `α`, the open locus
`{x : unitInterval | ∃ U : ↥α, 0 < φ U x ∧ φ U x < 1}` has orbit capacity `1`. -/
theorem not_exists_uniform_open_capacity_bound_infinite_ifs :
    ∃ (𝔙 : FunctionSystem unitInterval) (α : Finset (Set unitInterval)),
      𝔙.IsIteratedFunctionSystem ∧
      HasSmallBoundaryProperty 𝔙 ∧
      IsOpenCoverOn Set.univ α ∧
      ∀ (φ : ↥α → unitInterval → ℝ),
        (∀ U : ↥α, Continuous (φ U)) →
        (∀ (U : ↥α) (x : unitInterval), 0 ≤ φ U x ∧ φ U x ≤ 1) →
        (∀ x : unitInterval, ∑ U : ↥α, φ U x = 1) →
        (∀ (U : ↥α) (x : unitInterval), φ U x ≠ 0 → x ∈ U.1) →
        orbitCapacity 𝔙 {x : unitInterval | ∃ U : ↥α, 0 < φ U x ∧ φ U x < 1} = 1 := by
  classical
  let U₀ : Set unitInterval := {x : unitInterval | x.1 < 2 / 3}
  let U₁ : Set unitInterval := {x : unitInterval | 1 / 3 < x.1}
  let α : Finset (Set unitInterval) := {U₀, U₁}
  have hU₀_open : IsOpen U₀ := isOpen_lt continuous_subtype_val continuous_const
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const continuous_subtype_val
  have hU₀_mem : U₀ ∈ α := Finset.mem_insert_self _ _
  have hU₁_mem : U₁ ∈ α := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hU₀_ne : U₀ ≠ U₁ := by
    intro h
    have hx0 : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : unitInterval) ∈ U₀ := by
      change (0 : ℝ) < 2 / 3; norm_num
    rw [h] at hx0; change (1 / 3 : ℝ) < 0 at hx0; norm_num at hx0
  have hα_cov : IsOpenCoverOn Set.univ α := by
    refine ⟨fun U hU ↦ ?_, fun x _ ↦ ?_⟩
    · simp only [α, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl <;> assumption
    · rcases lt_or_ge x.1 (2 / 3) with h | h
      · exact mem_iUnion₂.mpr ⟨U₀, hU₀_mem, h⟩
      · exact mem_iUnion₂.mpr ⟨U₁, hU₁_mem, by change (1 / 3 : ℝ) < x.1; linarith⟩
  refine ⟨unitIntervalMoveSystem, α, isIteratedFunctionSystem_unitIntervalMoveSystem,
    hasSmallBoundaryProperty_unitIntervalMoveSystem, hα_cov, ?_⟩
  intro φ hφ_cont hφ_range hφ_sum hφ_sub
  let x₀ : unitInterval := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x₁ : unitInterval := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hα_eq : (Finset.univ : Finset ↥α) = {⟨U₀, hU₀_mem⟩, ⟨U₁, hU₁_mem⟩} := by
    ext ⟨U, hU⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    simpa [α] using hU
  have hsum_pair : ∀ x : unitInterval, φ ⟨U₀, hU₀_mem⟩ x + φ ⟨U₁, hU₁_mem⟩ x = 1 := fun x ↦ by
    have hs := hφ_sum x; rwa [hα_eq, Finset.sum_pair (Subtype.coe_ne_coe.mp hU₀_ne)] at hs
  have hφ0_x₀ : φ ⟨U₀, hU₀_mem⟩ x₀ = 1 := by
    have h0 : φ ⟨U₁, hU₁_mem⟩ x₀ = 0 := by
      by_contra hne; exact (show ¬ ((1 / 3 : ℝ) < 0) by norm_num) (hφ_sub ⟨U₁, hU₁_mem⟩ x₀ hne)
    linarith [hsum_pair x₀]
  have hφ0_x₁ : φ ⟨U₀, hU₀_mem⟩ x₁ = 0 := by
    by_contra hne; exact (show ¬ ((1 : ℝ) < 2 / 3) by norm_num) (hφ_sub ⟨U₀, hU₀_mem⟩ x₁ hne)
  let clamp : ℝ → unitInterval := fun t ↦
    ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let g : ℝ → ℝ := fun t ↦ φ ⟨U₀, hU₀_mem⟩ (clamp t)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    ((hφ_cont ⟨U₀, hU₀_mem⟩).comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)).continuousOn
  have hg0 : g 0 = 1 := by
    have hpt : clamp 0 = x₀ := by ext; norm_num [clamp, x₀]
    dsimp only [g]; rw [hpt]; exact hφ0_x₀
  have hg1 : g 1 = 0 := by
    have hpt : clamp 1 = x₁ := by ext; norm_num [clamp, x₁]
    dsimp only [g]; rw [hpt]; exact hφ0_x₁
  obtain ⟨t, _, hgt⟩ := intermediate_value_Icc' zero_le_one hg_cont
    (by rw [hg0, hg1]; exact ⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (g 1) (g 0))
  let p : unitInterval := clamp t
  have hp0 : 0 < p.1 := by
    by_contra hle; have hp_eq : p = x₀ := Subtype.ext (le_antisymm (not_lt.mp hle) p.2.1)
    have hv : g t = 1 := by dsimp only [g, p] at hp_eq ⊢; rw [hp_eq]; exact hφ0_x₀
    linarith
  have hp1 : p.1 < 1 := by
    by_contra hle; have hp_eq : p = x₁ := Subtype.ext (le_antisymm p.2.2 (not_lt.mp hle))
    have hv : g t = 0 := by dsimp only [g, p] at hp_eq ⊢; rw [hp_eq]; exact hφ0_x₁
    linarith
  let A : Set unitInterval := {x : unitInterval | ∃ U : ↥α, 0 < φ U x ∧ φ U x < 1}
  have hA_open : IsOpen A := by
    have heq : A = ⋃ U : ↥α, (φ U) ⁻¹' Ioo (0 : ℝ) 1 := by ext x; simp [A]
    rw [heq]; exact isOpen_iUnion fun U ↦ isOpen_Ioo.preimage (hφ_cont U)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp hA_open p ⟨⟨U₀, hU₀_mem⟩, by linarith, by linarith⟩
  have hsup_eq : ∀ N : ℕ, 1 ≤ N → supNCapacity unitIntervalMoveSystem N A = 1 := by
    intro N hN; refine le_antisymm (supNCapacity_le_one unitIntervalMoveSystem N A) ?_
    let k : ℕ := Nat.ceil ((N : ℝ) / δ) + 1
    let v : PartialHomeomorph unitInterval unitInterval :=
      (unitIntervalStepHomeo k).toPartialHomeomorph
    have hv : v ∈ unitIntervalMoveSystem := ⟨unitIntervalStepHomeo k, ⟨k, rfl⟩, rfl⟩
    let σ : IFSPath unitIntervalMoveSystem := constPath hv
    have hσ_adm : σ ∈ admissiblePaths unitIntervalMoveSystem p := by
      dsimp only [unitIntervalMoveSystem]; rw [admissiblePaths_ofHomeomorphs]; exact mem_univ σ
    have hbound : ∀ i : ℕ, 0 ≤ (pathComp σ i p).1 - p.1 ∧
        (pathComp σ i p).1 - p.1 ≤ (i : ℝ) * unitIntervalStepCoeff k := by
      intro i; induction i with
      | zero => simp
      | succ i ih =>
        have hstep : (pathComp σ (i + 1) p).1 = (pathComp σ i p).1 +
            unitIntervalStepCoeff k * (pathComp σ i p).1 * (1 - (pathComp σ i p).1) := by
          simp [σ, v, unitIntervalStepHomeo_apply, unitIntervalStepFun]
        have hc := (unitIntervalStepCoeff_pos k).le
        have hy0 := (pathComp σ i p).2.1; have hy1 := (pathComp σ i p).2.2
        have hinc : 0 ≤ unitIntervalStepCoeff k * (pathComp σ i p).1 * (1 - (pathComp σ i p).1) ∧
            unitIntervalStepCoeff k * (pathComp σ i p).1 * (1 - (pathComp σ i p).1) ≤
              unitIntervalStepCoeff k :=
          ⟨by nlinarith [mul_nonneg hc hy0], by nlinarith [mul_nonneg hc hy0]⟩
        rw [hstep, Nat.cast_add, Nat.cast_one]
        exact ⟨by linarith [ih.1, hinc.1], by linarith [ih.2, hinc.2]⟩
    have hc_lt : (N : ℝ) * unitIntervalStepCoeff k < δ := by
      dsimp only [unitIntervalStepCoeff, k]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
      have h1 : (N : ℝ) ≤ (Nat.ceil ((N : ℝ) / δ) : ℝ) * δ :=
        (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
      push_cast; nlinarith
    have hfreq1 : pathFreq unitIntervalMoveSystem σ N A p = 1 := by
      classical
      rw [pathFreq_of_pos unitIntervalMoveSystem σ (by omega),
        div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega))]
      norm_cast; rw [Finset.filter_eq_self.mpr, Finset.card_range]
      intro i hi; rw [Finset.mem_range] at hi; refine hδ_sub ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (hbound i).1]
      have hi_lt : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hi
      have hc_pos := unitIntervalStepCoeff_pos k
      nlinarith [(hbound i).2]
    exact hfreq1.ge.trans (pathFreq_le_supNCapacity hσ_adm N A)
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop
      (nhds (orbitCapacity unitIntervalMoveSystem A)) :=
    (tendsto_supNCapacity_orbitCapacity unitIntervalMoveSystem A).congr'
      (eventually_atTop.mpr ⟨1, hsup_eq⟩)
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma exists_smallBoundary_shrinking {X : Type*} [MetricSpace X]
    {𝔙 : FunctionSystem X} (hsbp : HasSmallBoundaryProperty 𝔙) {K : Set X} (hK : IsCompact K)
    {α : Finset (Set X)} (hα : IsOpenCoverOn K α) :
    ∃ V : ↥α → Set X,
      (∀ U : ↥α, IsOpen (V U)) ∧
      (∀ U : ↥α, closure (V U) ⊆ U.1) ∧
      (K ⊆ ⋃ U : ↥α, V U) ∧
      ∀ U : ↥α, IsSmallSet 𝔙 (frontier (V U)) := by
  classical
  have hpt : ∀ x : ↥K, ∃ (U : ↥α) (G : Set X),
      IsOpen G ∧ x.1 ∈ G ∧ closure G ⊆ U.1 ∧ IsSmallSet 𝔙 (frontier G) := by
    intro x
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (hα.2 x.2)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hα.1 U hU) x.1 hxU
    obtain ⟨G, hGo, hxG, hG_sub, hG_small⟩ :=
      hsbp x.1 (Metric.ball x.1 (r / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr_pos))
    exact ⟨⟨U, hU⟩, G, hGo, hxG, (closure_mono hG_sub).trans
      (Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)), hG_small⟩
  choose U_of G_of hGo hxG hG_cl hG_small using hpt
  obtain ⟨S, hScov⟩ := hK.elim_finite_subcover (fun x : ↥K ↦ G_of x) hGo
    fun x hxK ↦ mem_iUnion.mpr ⟨⟨x, hxK⟩, hxG ⟨x, hxK⟩⟩
  let V : ↥α → Set X := fun U ↦ ⋃ x ∈ S.filter (fun x ↦ U_of x = U), G_of x
  refine ⟨V, fun U ↦ isOpen_biUnion fun x _ ↦ hGo x, fun U ↦ ?_, fun y hyK ↦ ?_, fun U ↦ ?_⟩
  · have hcl : IsClosed (⋃ x ∈ S.filter (fun x ↦ U_of x = U), closure (G_of x)) :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
    refine (hcl.closure_subset_iff.mpr (iUnion₂_mono fun _ _ ↦ subset_closure)).trans fun z hz ↦ ?_
    obtain ⟨x, hxS, hz_cl⟩ := mem_iUnion₂.mp hz; exact (Finset.mem_filter.mp hxS).2 ▸ hG_cl x hz_cl
  · obtain ⟨x, hxS, hyG⟩ := mem_iUnion₂.mp (hScov hyK)
    exact mem_iUnion.mpr ⟨U_of x, mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, rfl⟩, hyG⟩⟩
  · have hcl : IsClosed (⋃ x ∈ S.filter (fun x ↦ U_of x = U), closure (G_of x)) :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
    refine (isSmallSet_biUnion (s := S.filter fun x ↦ U_of x = U) fun x _ ↦ hG_small x).subset
      fun z hz ↦ ?_
    obtain ⟨x, hxS, hzx⟩ := mem_iUnion₂.mp
      (hcl.closure_subset_iff.mpr (iUnion₂_mono fun _ _ ↦ subset_closure) hz.1)
    exact mem_iUnion₂.mpr
      ⟨x, hxS, hzx, fun hzG ↦ hz.2 (interior_mono (subset_biUnion_of_mem hxS) hzG)⟩

private lemma exists_tubular_radius_pathFreq_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {K : Set X} (hK : IsCompact K)
    {α : Finset (Set X)} (hα_open : ∀ U ∈ α, IsOpen U) {V : ↥α → Set X}
    (hV_cl : ∀ U : ↥α, closure (V U) ⊆ U.1) {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hcap : ∀ U : ↥α, supNCapacity 𝔙 N (frontier (V U)) < r) :
    ∃ δ > 0,
      (∀ U : ↥α, (frontier (V U)).Nonempty →
        {y : X | Metric.infDist y (frontier (V U)) ≤ δ} ⊆ U.1) ∧
      ∀ U : ↥α, (frontier (V U)).Nonempty → ∀ x ∈ K ∩ admissibleDomain 𝔙 σ,
        pathFreq 𝔙 σ N {y : X | Metric.infDist y (frontier (V U)) < δ} x < r := by
  classical
  have hδ₁ : ∀ U : ↥α, ∃ δ₁ > 0, (frontier (V U)).Nonempty →
      {y : X | Metric.infDist y (frontier (V U)) ≤ δ₁} ⊆ U.1 := by
    intro U; by_cases hne : (frontier (V U)).Nonempty
    · by_cases hUu : U.1 = Set.univ
      · exact ⟨1, zero_lt_one, fun _ y _ ↦ hUu ▸ mem_univ y⟩
      · have hUc_ne : (U.1)ᶜ.Nonempty := nonempty_compl.mpr hUu
        have hUc_closed : IsClosed (U.1)ᶜ := (hα_open U.1 U.2).isClosed_compl
        have hF_comp : IsCompact (frontier (V U)) := isClosed_frontier.isCompact
        obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
          hF_comp.exists_isMinOn hne (Metric.continuous_infDist_pt (U.1)ᶜ).continuousOn
        have hd₀_pos : 0 < Metric.infDist z₀ (U.1)ᶜ :=
          (hUc_closed.notMem_iff_infDist_pos hUc_ne).mp
            (notMem_compl_iff.mpr (hV_cl U (frontier_subset_closure hz₀_mem)))
        refine ⟨Metric.infDist z₀ (U.1)ᶜ / 2, half_pos hd₀_pos, fun _ y hy ↦ ?_⟩
        obtain ⟨z, hz_mem, hyz⟩ := hF_comp.exists_infDist_eq_dist hne y
        have htri := Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := (U.1)ᶜ)
        rw [dist_comm] at htri
        have hmin : Metric.infDist z₀ (U.1)ᶜ ≤ Metric.infDist z (U.1)ᶜ := hz₀_min hz_mem
        change Metric.infDist y (frontier (V U)) ≤ Metric.infDist z₀ (U.1)ᶜ / 2 at hy
        exact notMem_compl_iff.mp ((hUc_closed.notMem_iff_infDist_pos hUc_ne).mpr (by linarith))
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hne⟩
  choose δ₁ hδ₁_pos hδ₁_sub using hδ₁
  let A_σ := K ∩ admissibleDomain 𝔙 σ
  have hA_comp : IsCompact A_σ := hK.inter_right (isClosed_admissibleDomain 𝔙 σ)
  have hM : ∀ U : ↥α, ∃ M : ℕ, (frontier (V U)).Nonempty → ∀ x ∈ A_σ,
      pathFreq 𝔙 σ N {y : X | Metric.infDist y (frontier (V U)) < 1 / ((M : ℝ) + 1)} x < r := by
    intro U; by_cases hne : (frontier (V U)).Nonempty
    · let B : ℕ → Set X := fun k ↦ {y : X | Metric.infDist y (frontier (V U)) < 1 / ((k : ℝ) + 1)}
      let F : ℕ → Set X := fun k ↦ {y : X | Metric.infDist y (frontier (V U)) ≤ 1 / ((k : ℝ) + 2)}
      have hF_closed : ∀ k : ℕ, IsClosed (F k) := fun k ↦
        isClosed_le (Metric.continuous_infDist_pt _) continuous_const
      have hloc : ∀ x : ↥A_σ, ∃ (O : Set X) (Kx : ℕ),
          IsOpen ((Subtype.val : A_σ → X) ⁻¹' O) ∧ x.1 ∈ O ∧
          ∀ z ∈ A_σ, z ∈ O → ∀ M ≥ Kx + 1, pathFreq 𝔙 σ N (B M) z < r := by
        intro x
        let J : Finset ℕ := (Finset.range N).filter fun i ↦ pathComp σ i x.1 ∈ frontier (V U)
        have hk_i : ∀ i ∈ (Finset.range N) \ J, ∃ k : ℕ, pathComp σ i x.1 ∈ (F k)ᶜ := by
          intro i hi
          have hnot : pathComp σ i x.1 ∉ frontier (V U) := by
            simp only [J, Finset.mem_sdiff, Finset.mem_filter] at hi; exact fun h ↦ hi.2 ⟨hi.1, h⟩
          have hd_pos : 0 < Metric.infDist (pathComp σ i x.1) (frontier (V U)) :=
            (isClosed_frontier.notMem_iff_infDist_pos hne).mp hnot
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / Metric.infDist (pathComp σ i x.1) (frontier (V U)))
          refine ⟨k, ?_⟩
          simp only [F, mem_compl_iff, mem_ofPred_eq, not_le]; rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (k : ℝ) * Metric.infDist (pathComp σ i x.1) (frontier (V U)) :=
            (div_lt_iff₀ hd_pos).mp hk
          nlinarith
        choose k_of hk_of using hk_i
        let Kx : ℕ := ((Finset.range N) \ J).attach.sup fun i ↦ k_of i.1 i.2
        let O : Set X := ⋂ i ∈ (Finset.range N) \ J, (pathComp σ i) ⁻¹' (F Kx)ᶜ
        have hO_open : IsOpen ((Subtype.val : A_σ → X) ⁻¹' O) := by
          have heq : (Subtype.val : A_σ → X) ⁻¹' O =
              ⋂ i ∈ (Finset.range N) \ J, (fun z : A_σ ↦ pathComp σ i z.1) ⁻¹' (F Kx)ᶜ := by
            ext z; simp [O]
          rw [heq]
          exact isOpen_biInter_finset fun i _ ↦ (hF_closed Kx).isOpen_compl.preimage
            (((continuousOn_pathComp_admissibleDomain 𝔙 σ i).mono inter_subset_right).domRestrict)
        have hxO : x.1 ∈ O := by
          refine mem_iInter₂.mpr fun i hi ↦ ?_
          have hle : k_of i hi ≤ Kx :=
            Finset.le_sup (f := fun j : ↥((Finset.range N) \ J) ↦ k_of j.1 j.2)
              (Finset.mem_attach _ ⟨i, hi⟩)
          have hle' : (k_of i hi : ℝ) + 2 ≤ (Kx : ℝ) + 2 := by
            exact_mod_cast Nat.add_le_add_right hle 2
          have hmem := hk_of i hi
          simp only [F, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_le] at hmem ⊢
          exact lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by positivity) hle') hmem
        refine ⟨O, Kx, hO_open, hxO, fun z hzA hzO M hM_ge ↦ ?_⟩
        have hsub_J : ((Finset.range N).filter fun i ↦ pathComp σ i z ∈ B M) ⊆ J := by
          intro i hi; rw [Finset.mem_filter] at hi; by_contra hiJ
          have hz_notF : pathComp σ i z ∈ (F Kx)ᶜ :=
            mem_iInter₂.mp hzO i (Finset.mem_sdiff.mpr ⟨hi.1, hiJ⟩)
          have hM_le : (Kx : ℝ) + 2 ≤ (M : ℝ) + 1 := by
            exact_mod_cast (show Kx + 2 ≤ M + 1 by omega)
          exact hz_notF (le_trans (show Metric.infDist (pathComp σ i z) (frontier (V U)) <
              1 / ((M : ℝ) + 1) from hi.2).le
            (div_le_div_of_nonneg_left zero_le_one (by positivity) hM_le))
        have hfreq_le : pathFreq 𝔙 σ N (B M) z ≤ pathFreq 𝔙 σ N (frontier (V U)) x.1 := by
          rw [pathFreq_of_pos 𝔙 σ (by omega), pathFreq_of_pos 𝔙 σ (by omega)]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_J))
            (Nat.cast_nonneg N)
        exact hfreq_le.trans_lt
          ((pathFreq_le_supNCapacity (mem_admissiblePaths_iff_mem_admissibleDomain.mpr x.2.2) N
            (frontier (V U))).trans_lt (hcap U))
      choose O_of K_of hO_open hxO hO_bound using hloc
      choose W_of hWo hWtr using fun x : ↥A_σ ↦ isOpen_induced_iff.mp (hO_open x)
      obtain ⟨S, hScov⟩ := hA_comp.elim_finite_subcover W_of hWo fun x hxA ↦ by
        have hmem : (⟨x, hxA⟩ : A_σ) ∈ (Subtype.val : A_σ → X) ⁻¹' W_of ⟨x, hxA⟩ := by
          rw [hWtr ⟨x, hxA⟩]; exact hxO ⟨x, hxA⟩
        exact mem_iUnion.mpr ⟨⟨x, hxA⟩, hmem⟩
      refine ⟨S.sup fun x ↦ K_of x + 1, fun _ z hzA ↦ ?_⟩
      obtain ⟨x, hxS, hzW⟩ := mem_iUnion₂.mp (hScov hzA)
      have hzO : z ∈ O_of x := by
        have hmem : (⟨z, hzA⟩ : A_σ) ∈ (Subtype.val : A_σ → X) ⁻¹' W_of x := hzW
        rwa [hWtr x] at hmem
      exact hO_bound x z hzA hzO _ (Finset.le_sup (f := fun y ↦ K_of y + 1) hxS)
    · exact ⟨0, fun h ↦ absurd h hne⟩
  choose M_of hM_bound using hM
  rcases α.eq_empty_or_nonempty with hα_emp | hα_ne
  · refine ⟨1, zero_lt_one, fun ⟨_, hU⟩ ↦ False.elim (by simp [hα_emp] at hU),
      fun ⟨_, hU⟩ ↦ False.elim (by simp [hα_emp] at hU)⟩
  · have huniv_ne : (Finset.univ : Finset ↥α).Nonempty := by
      obtain ⟨U, hU⟩ := hα_ne; exact ⟨⟨U, hU⟩, Finset.mem_univ _⟩
    let d₁ := (Finset.univ : Finset ↥α).inf' huniv_ne δ₁
    have hd₁_pos : 0 < d₁ := (Finset.lt_inf'_iff huniv_ne).mpr fun U _ ↦ hδ₁_pos U
    let M_max := (Finset.univ : Finset ↥α).sup M_of
    let d₂ : ℝ := 1 / ((M_max : ℝ) + 1)
    refine ⟨min d₁ d₂, lt_min hd₁_pos (by positivity), fun U hne y hy ↦ ?_, fun U hne x hxA ↦ ?_⟩
    · exact hδ₁_sub U hne
        (hy.trans ((min_le_left d₁ d₂).trans (Finset.inf'_le δ₁ (Finset.mem_univ U))))
    · have hM_le : (M_of U : ℝ) + 1 ≤ (M_max : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := M_of) (Finset.mem_univ U)) 1
      have hd_le : min d₁ d₂ ≤ 1 / ((M_of U : ℝ) + 1) :=
        (min_le_right d₁ d₂).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hM_le)
      exact (pathFreq_mono 𝔙 σ N (fun y hy ↦ lt_of_lt_of_le hy hd_le) x).trans_lt
        (hM_bound U hne x hxA)

private lemma exists_greedy_pou_of_shrinking {X : Type*} [MetricSpace X] {K : Set X}
    {α : Finset (Set X)} {V : ↥α → Set X}
    (hV_cl : ∀ U : ↥α, closure (V U) ⊆ U.1) (hV_cov : K ⊆ ⋃ U : ↥α, V U)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : ∀ U : ↥α, (frontier (V U)).Nonempty →
      {y : X | Metric.infDist y (frontier (V U)) ≤ δ} ⊆ U.1) :
    ∃ φ : ↥α → X → ℝ,
      (∀ U : ↥α, Continuous (φ U)) ∧
      (∀ (U : ↥α) (x : X), 0 ≤ φ U x ∧ φ U x ≤ 1) ∧
      (∀ x ∈ K, ∑ U : ↥α, φ U x = 1) ∧
      (∀ (U : ↥α) (x : X), φ U x ≠ 0 → x ∈ U.1) ∧
      (∀ U : ↥α, tsupport (fun x : K ↦ φ U x) ⊆ Subtype.val ⁻¹' U.1) ∧
      {x : X | ∃ U : ↥α, 0 < φ U x ∧ φ U x < 1} ⊆
        ⋃ (U : ↥α) (_ : (frontier (V U)).Nonempty),
          {y : X | Metric.infDist y (frontier (V U)) < δ} := by
  classical
  let e : ↥α ≃ Fin α.card := α.equivFin
  let ψ : ↥α → X → ℝ := fun U y ↦
    if (frontier (V U)).Nonempty then
      if y ∈ V U then 1 else max 0 (1 - Metric.infDist y (frontier (V U)) / δ)
    else if y ∈ V U then 1 else 0
  have hψ_cont : ∀ U : ↥α, Continuous (ψ U) := by
    intro U; by_cases hne : (frontier (V U)).Nonempty
    · have heq : ψ U = fun y ↦ if y ∈ V U then 1 else
          max 0 (1 - Metric.infDist y (frontier (V U)) / δ) :=
        funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hne h
      rw [heq]
      refine continuous_const.if (fun y hy ↦ ?_)
        (continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt _).div_const δ)))
      have hd0 : Metric.infDist y (frontier (V U)) = 0 := Metric.infDist_zero_of_mem hy
      simp [hd0]
    · have heq : ψ U = fun y ↦ if y ∈ V U then (1 : ℝ) else 0 :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [heq]; refine continuous_const.if (fun y hy ↦ ?_) continuous_const
      simp only [Set.ofPred_mem_eq, Set.not_nonempty_iff_eq_empty.mp hne, mem_empty_iff_false] at hy
  have hψ_range : ∀ (U : ↥α) (y : X), 0 ≤ ψ U y ∧ ψ U y ≤ 1 := by
    intro U y; dsimp only [ψ]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have hnonneg : 0 ≤ Metric.infDist y (frontier (V U)) / δ :=
        div_nonneg Metric.infDist_nonneg hδ.le
      linarith
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hψ_one_of_mem : ∀ (U : ↥α) {y : X}, y ∈ V U → ψ U y = 1 := fun U {y} hy ↦ by
    dsimp only [ψ]; split_ifs <;> rfl
  have hψ_supp : ∀ (U : ↥α), ∃ F : Set X, IsClosed F ∧ F ⊆ U.1 ∧ ∀ y : X, ψ U y ≠ 0 → y ∈ F := by
    intro U; by_cases hne : (frontier (V U)).Nonempty
    · refine ⟨closure (V U) ∪ {y : X | Metric.infDist y (frontier (V U)) ≤ δ},
        isClosed_closure.union (isClosed_le (Metric.continuous_infDist_pt _) continuous_const),
        union_subset (hV_cl U) (hδ_sub U hne), fun y hy ↦ ?_⟩
      dsimp only [ψ] at hy; split_ifs at hy
      · exact Or.inl (subset_closure ‹_›)
      · right; by_contra hnot; simp only [mem_ofPred_eq, not_le] at hnot
        have hgt1 : 1 < Metric.infDist y (frontier (V U)) / δ := (one_lt_div hδ).mpr hnot
        exact hy (max_eq_left (by linarith))
    · refine ⟨closure (V U), isClosed_closure, hV_cl U, fun y hy ↦ ?_⟩
      dsimp only [ψ] at hy; split_ifs at hy
      · exact subset_closure ‹_›
      · exact absurd rfl hy
  let ψNat : ℕ → X → ℝ := fun k y ↦ if hk : k < α.card then ψ (e.symm ⟨k, hk⟩) y else 0
  let rem : ℕ → X → ℝ := Nat.rec (fun _ ↦ 1) fun k prev y ↦ prev y - min (ψNat k y) (prev y)
  let φNat : ℕ → X → ℝ := fun k y ↦ min (ψNat k y) (rem k y)
  have hψNat_cont : ∀ k : ℕ, Continuous (ψNat k) := fun k ↦ by
    dsimp only [ψNat]; split_ifs; exacts [hψ_cont _, continuous_const]
  have hψNat_range : ∀ (k : ℕ) (y : X), 0 ≤ ψNat k y ∧ ψNat k y ≤ 1 := fun k y ↦ by
    dsimp only [ψNat]; split_ifs; exacts [hψ_range _ y, ⟨le_rfl, zero_le_one⟩]
  have hrem_cont : ∀ k : ℕ, Continuous (rem k) := fun k ↦ by
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact ih.sub ((hψNat_cont k).min ih)
  have hrem_range : ∀ (k : ℕ) (y : X), 0 ≤ rem k y ∧ rem k y ≤ 1 := fun k y ↦ by
    induction k with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ k ih =>
      have hmin0 : 0 ≤ min (ψNat k y) (rem k y) := le_min (hψNat_range k y).1 ih.1
      have hmin_le : min (ψNat k y) (rem k y) ≤ rem k y := min_le_right _ _
      exact ⟨by dsimp only [rem]; linarith, by dsimp only [rem]; linarith⟩
  have hrem_sum : ∀ (k : ℕ) (y : X), rem k y + ∑ l ∈ Finset.range k, φNat l y = 1 := fun k y ↦ by
    induction k with
    | zero => simp [rem]
    | succ k ih => rw [Finset.sum_range_succ]; dsimp only [rem, φNat]; linarith
  have hrem_zero_of_one : ∀ {k m : ℕ} {y : X}, k < m → ψNat k y = 1 → rem m y = 0 := by
    intro k m y hkm h1; induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hkm) with heq | hlt
      · have hkm_eq : k = m := Nat.succ.inj heq; subst hkm_eq
        dsimp only [rem]; rw [h1, min_eq_right (hrem_range k y).2, sub_self]
      · have hm0 := ih (Nat.lt_of_succ_lt_succ hlt)
        change rem m y - min (ψNat m y) (rem m y) = 0
        rw [hm0, min_eq_right (hψNat_range m y).1, sub_self]
  have hrem_inner : ∀ (k : ℕ) (y : X), 0 < rem k y → rem k y < 1 →
      ∃ l < k, 0 < ψNat l y ∧ ψNat l y < 1 := by
    intro k y; induction k with
    | zero => intro _ hlt; simp [rem] at hlt
    | succ k ih =>
      intro hpos hlt
      have hk0 := (hrem_range k y).1; have hk1 := (hrem_range k y).2
      have hψ0 := (hψNat_range k y).1; have hψ1 := (hψNat_range k y).2
      by_cases hψ_pos : 0 < ψNat k y
      · by_cases hψ_lt1 : ψNat k y < 1
        · exact ⟨k, Nat.lt_succ_self k, hψ_pos, hψ_lt1⟩
        · have h0 := hrem_zero_of_one (Nat.lt_succ_self k) (le_antisymm hψ1 (not_lt.mp hψ_lt1))
          linarith
      · have hstep : rem (k + 1) y = rem k y := by
          dsimp only [rem]; rw [le_antisymm (not_lt.mp hψ_pos) hψ0, min_eq_left hk0, sub_zero]
        rw [hstep] at hpos hlt; obtain ⟨l, hlk, hl⟩ := ih hpos hlt
        exact ⟨l, Nat.lt_succ_of_lt hlk, hl⟩
  let φ : ↥α → X → ℝ := fun U y ↦ φNat (e U).1 y
  have hφ_zero : ∀ (U : ↥α) (y : X), ψ U y = 0 → φ U y = 0 := fun U y h0 ↦ by
    have hψNat0 : ψNat (e U).1 y = 0 := by
      simp only [ψNat, (e U).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]; exact h0
    dsimp only [φ, φNat]; rw [hψNat0, min_eq_left (hrem_range _ y).1]
  refine ⟨φ, fun U ↦ (hψNat_cont (e U).1).min (hrem_cont (e U).1), fun U y ↦ ?_,
    fun y hyK ↦ ?_, fun U y hy ↦ ?_, fun U ↦ ?_, fun y hy ↦ ?_⟩
  · exact ⟨le_min (hψNat_range _ y).1 (hrem_range _ y).1,
      (min_le_left _ _).trans (hψNat_range _ y).2⟩
  · obtain ⟨U₀, hyU₀⟩ := mem_iUnion.mp (hV_cov hyK)
    have hψ_one : ψNat (e U₀).1 y = 1 := by
      simp only [ψNat, (e U₀).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact hψ_one_of_mem U₀ hyU₀
    have hrem_end : rem α.card y = 0 := hrem_zero_of_one (e U₀).2 hψ_one
    have hsum_range : ∑ l ∈ Finset.range α.card, φNat l y = 1 := by linarith [hrem_sum α.card y]
    rw [← hsum_range]
    refine Finset.sum_bij (fun (U : ↥α) _ ↦ (e U).1) (fun U _ ↦ Finset.mem_range.mpr (e U).2)
      (fun U₁ _ U₂ _ h ↦ e.injective (Fin.ext h)) ?_ (fun _ _ ↦ rfl)
    intro k hk; exact ⟨e.symm ⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, by simp⟩
  · obtain ⟨F, _, hFU, hψF⟩ := hψ_supp U; exact hFU (hψF y fun h0 ↦ hy (hφ_zero U y h0))
  · obtain ⟨F, hFc, hFU, hψF⟩ := hψ_supp U
    exact ((hFc.preimage continuous_subtype_val).closure_subset_iff.mpr
      fun x hx ↦ hψF x.1 fun h0 ↦ (Function.mem_support.mp hx) (hφ_zero U x.1 h0)).trans
      (preimage_mono hFU)
  · obtain ⟨U, hpos, hlt⟩ := hy
    have hex_k : ∃ k < α.card, 0 < ψNat k y ∧ ψNat k y < 1 := by
      dsimp only [φ, φNat] at hpos hlt
      rcases le_total (ψNat (e U).1 y) (rem (e U).1 y) with hle | hge
      · rw [min_eq_left hle] at hpos hlt; exact ⟨(e U).1, (e U).2, hpos, hlt⟩
      · rw [min_eq_right hge] at hpos hlt
        obtain ⟨l, hlk, hl⟩ := hrem_inner (e U).1 y hpos hlt; exact ⟨l, hlk.trans (e U).2, hl⟩
    obtain ⟨k, hk, hk_pos, hk_lt⟩ := hex_k
    let U' : ↥α := e.symm ⟨k, hk⟩
    have hU'_pos : 0 < ψ U' y := by simpa only [ψNat, hk, ↓reduceDIte] using hk_pos
    have hU'_lt : ψ U' y < 1 := by simpa only [ψNat, hk, ↓reduceDIte] using hk_lt
    have hne : (frontier (V U')).Nonempty := by
      by_contra hempty; dsimp only [ψ] at hU'_pos hU'_lt; split_ifs at hU'_pos hU'_lt <;> linarith
    have hy_notV : y ∉ V U' := fun hyV ↦ by linarith [hψ_one_of_mem U' hyV]
    dsimp only [ψ] at hU'_pos; split_ifs at hU'_pos
    have hsub_pos : 0 < 1 - Metric.infDist y (frontier (V U')) / δ := by
      by_contra hle; rw [max_eq_left (not_lt.mp hle)] at hU'_pos; exact lt_irrefl 0 hU'_pos
    exact mem_iUnion₂.mpr ⟨U', hne, (div_lt_one hδ).mp (by linarith)⟩

private lemma pathFreq_pou_locus_lt {X : Type*} [MetricSpace X]
    {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {K : Set X} {α : Finset (Set X)}
    (hα_ne : α.Nonempty) {V : ↥α → Set X} {N : ℕ} {δ r : ℝ} (hr_pos : 0 < r)
    (hδ_freq : ∀ U : ↥α, (frontier (V U)).Nonempty → ∀ x ∈ K ∩ admissibleDomain 𝔙 σ,
      pathFreq 𝔙 σ N {y : X | Metric.infDist y (frontier (V U)) < δ} x < r)
    {A_loc : Set X}
    (hA_sub : A_loc ⊆ ⋃ (U : ↥α) (_ : (frontier (V U)).Nonempty),
      {y : X | Metric.infDist y (frontier (V U)) < δ}) :
    ∀ x ∈ K ∩ admissibleDomain 𝔙 σ, pathFreq 𝔙 σ N A_loc x < (α.card : ℝ) * r := by
  classical
  intro x hx
  let B_union : Set X := ⋃ (U : ↥α) (_ : (frontier (V U)).Nonempty),
    {y : X | Metric.infDist y (frontier (V U)) < δ}
  have hfreq1 : pathFreq 𝔙 σ N B_union x ≤ ∑ U : ↥α, pathFreq 𝔙 σ N
      (if (frontier (V U)).Nonempty then {y : X | Metric.infDist y (frontier (V U)) < δ}
        else ∅) x := by
    have heq : B_union = ⋃ U ∈ (Finset.univ : Finset ↥α),
        if (frontier (V U)).Nonempty then {y : X | Metric.infDist y (frontier (V U)) < δ}
        else ∅ := by
      ext y; simp only [B_union, mem_iUnion, Finset.mem_univ]
      refine ⟨fun ⟨U, hne, hy⟩ ↦ ⟨U, trivial, ?_⟩, fun ⟨U, _, hy⟩ ↦ ?_⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]; exact hy
      · by_cases hne : (frontier (V U)).Nonempty
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h] at hy; exact ⟨U, hne, hy⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hy; exact False.elim hy
    rw [heq]; exact pathFreq_biUnion_le 𝔙 σ N Finset.univ _ x
  have hsum_lt : (∑ U ∈ (Finset.univ : Finset ↥α), pathFreq 𝔙 σ N
      (if (frontier (V U)).Nonempty then {y : X | Metric.infDist y (frontier (V U)) < δ}
        else ∅) x) < ∑ _U ∈ (Finset.univ : Finset ↥α), r := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr hα_ne.coe_sort)
      fun U _ ↦ ?_
    by_cases hne : (frontier (V U)).Nonempty
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]; exact hδ_freq U hne x hx
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, pathFreq_empty]; exact hr_pos
  have hsum_eq : (∑ _U ∈ (Finset.univ : Finset ↥α), r) = (α.card : ℝ) * r := by simp [nsmul_eq_mul]
  exact ((pathFreq_mono 𝔙 σ N hA_sub x).trans hfreq1).trans_lt (hsum_eq ▸ hsum_lt)

/-- **Sharp Lemma 4.1 (`\label{LSBP}`)**: if `(X, 𝔙)` is a generalized function system on a
compact metric space `X` having the small-boundary property, `σ : IFSPath 𝔙`, `α : Finset (Set X)`
is a finite open cover of `admissibleDomain 𝔙 σ`, and `ε > 0`, then there exist `N ≥ 1` and a
continuous partition of unity `φ : ↥α → admissibleDomain 𝔙 σ → ℝ` subordinate to `α` such that for
all `x ∈ admissibleDomain 𝔙 σ`, the finite-horizon visit frequency along `σ` up to time `N` of
`{y : X | ∃ hy : y ∈ admissibleDomain 𝔙 σ, ∃ U : ↥α, 0 < φ U ⟨y, hy⟩ ∧ φ U ⟨y, hy⟩ < 1}` is
strictly less than `ε`. -/
theorem exists_subordinate_pou_pathFrequency_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {𝔙 : FunctionSystem X} (hsbp : HasSmallBoundaryProperty 𝔙) (σ : IFSPath 𝔙)
    {α : Finset (Set X)} (hα : IsOpenCoverOn (admissibleDomain 𝔙 σ) α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (φ : ↥α → admissibleDomain 𝔙 σ → ℝ),
      1 ≤ N ∧
      (∀ U : ↥α, Continuous (φ U)) ∧
      (∀ (U : ↥α) (x : admissibleDomain 𝔙 σ), 0 ≤ φ U x ∧ φ U x ≤ 1) ∧
      (∀ x : admissibleDomain 𝔙 σ, ∑ U : ↥α, φ U x = 1) ∧
      (∀ (U : ↥α) (x : admissibleDomain 𝔙 σ), φ U x ≠ 0 → x.1 ∈ U.1) ∧
      (∀ U : ↥α, tsupport (φ U) ⊆ Subtype.val ⁻¹' U.1) ∧
      ∀ x ∈ admissibleDomain 𝔙 σ,
        pathFreq 𝔙 σ N
          {y : X | ∃ hy : y ∈ admissibleDomain 𝔙 σ, ∃ U : ↥α,
            0 < φ U ⟨y, hy⟩ ∧ φ U ⟨y, hy⟩ < 1} x < ε := by
  classical
  let K := admissibleDomain 𝔙 σ
  rcases K.eq_empty_or_nonempty with hK_emp | ⟨x₀, hx₀⟩
  · have hmf : ∀ x : K, False := fun x ↦ by have hx := x.2; simp [K, hK_emp] at hx
    exact ⟨1, fun _ x ↦ False.elim (hmf x), le_rfl,
      fun _ ↦ continuous_iff_continuousAt.mpr fun x ↦ False.elim (hmf x),
      fun _ x ↦ False.elim (hmf x), fun x ↦ False.elim (hmf x),
      fun _ x ↦ False.elim (hmf x), fun _ x ↦ False.elim (hmf x),
      fun y hy ↦ False.elim (hmf ⟨y, hy⟩)⟩
  · have hα_ne : α.Nonempty := by
      obtain ⟨U, hU, _⟩ := mem_iUnion₂.mp (hα.2 hx₀); exact ⟨U, hU⟩
    have hα_pos : (0 : ℝ) < (α.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hα_ne)
    let r : ℝ := ε / (α.card : ℝ)
    have hr_pos : 0 < r := div_pos hε hα_pos
    obtain ⟨V, _, hV_cl, hV_cov, hV_small⟩ :=
      exists_smallBoundary_shrinking hsbp (isCompact_admissibleDomain 𝔙 σ) hα
    have hN_U : ∀ U : ↥α, ∃ N_U : ℕ, ∀ n ≥ N_U, supNCapacity 𝔙 n (frontier (V U)) < r := by
      intro U; have hlim := tendsto_supNCapacity_orbitCapacity 𝔙 (frontier (V U))
      rw [hV_small U] at hlim; exact eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr_pos))
    choose N_of hN_of using hN_U
    let N : ℕ := max 1 (Finset.univ.sup N_of)
    have hN1 : 1 ≤ N := le_max_left _ _
    have hcap_N : ∀ U : ↥α, supNCapacity 𝔙 N (frontier (V U)) < r := fun U ↦
      hN_of U N ((Finset.le_sup (f := N_of) (Finset.mem_univ U)).trans (le_max_right _ _))
    obtain ⟨δ, hδ_pos, hδ_sub, hδ_freq⟩ :=
      exists_tubular_radius_pathFreq_lt σ (isCompact_admissibleDomain 𝔙 σ) hα.1 hV_cl hN1 hcap_N
    obtain ⟨φ₀, hφ₀_cont, hφ₀_range, hφ₀_sum, hφ₀_sub, hφ₀_supp, hφ₀_loc⟩ :=
      exists_greedy_pou_of_shrinking hV_cl hV_cov hδ_pos hδ_sub
    refine ⟨N, fun U x ↦ φ₀ U x.1, hN1, fun U ↦ (hφ₀_cont U).comp continuous_subtype_val,
      fun U x ↦ hφ₀_range U x.1, fun x ↦ hφ₀_sum x.1 x.2, fun U x ↦ hφ₀_sub U x.1,
      hφ₀_supp, fun x hxK ↦ ?_⟩
    have hlt := pathFreq_pou_locus_lt σ hα_ne hr_pos hδ_freq
      (A_loc := {y : X | ∃ hy : y ∈ admissibleDomain 𝔙 σ, ∃ U : ↥α,
        0 < φ₀ U y ∧ φ₀ U y < 1})
      (fun y ⟨_, U, hp, hl⟩ ↦ hφ₀_loc ⟨U, hp, hl⟩) x ⟨hxK, hxK⟩
    rwa [mul_div_cancel₀ ε hα_pos.ne'] at hlt

end CounterexampleAndLemma41

/-! ## Section 3: Vanishing of Mean Dimension under SBP (Theorem B, `\label{T2}`) -/

section TheoremB

private lemma hasCoveringDimLE_cubicalSubspace {N k : ℕ} (I : Finset (Fin N))
    (η : Fin N × Fin k → Bool) :
    HasCoveringDimLE
      {z : Fin N × Fin k → ℝ | ∀ i ∉ I, ∀ j : Fin k, z (i, j) = if η (i, j) then 1 else 0}
      (I.card * k) := by
  classical
  let C : Set (Fin N × Fin k → ℝ) :=
    {z | ∀ i ∉ I, ∀ j : Fin k, z (i, j) = if η (i, j) then 1 else 0}
  let e : C ≃ₜ (↥I × Fin k → ℝ) :=
    { toFun := fun z p ↦ z.1 (p.1.1, p.2)
      invFun := fun w ↦
        ⟨fun q ↦ if hq : q.1 ∈ I then w (⟨q.1, hq⟩, q.2) else if η q then 1 else 0,
          fun i hi j ↦ dite_eq_right fun h ↦ absurd h hi⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        ext ⟨i, j⟩; by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte]
        · simp only [hi, ↓reduceDIte]; exact (hz i hi j).symm
      right_inv := fun w ↦ by ext ⟨⟨i, hi⟩, j⟩; simp only [hi, ↓reduceDIte]
      continuous_toFun := continuous_pi fun p ↦
        (continuous_apply (p.1.1, p.2)).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun q ↦ by
        by_cases hq : q.1 ∈ I
        · simp only [hq, ↓reduceDIte]; exact continuous_apply _
        · simp only [hq, ↓reduceDIte]; exact continuous_const) _ }
  have hcard : Fintype.card (↥I × Fin k) = I.card * k := by simp
  let equivIdx : (↥I × Fin k) ≃ Fin (I.card * k) :=
    (Fintype.equivFin (↥I × Fin k)).trans (finCongr hcard)
  let e' : (↥I × Fin k → ℝ) ≃ₜ (Fin (I.card * k) → ℝ) :=
    { toFun := fun w m ↦ w (equivIdx.symm m)
      invFun := fun v p ↦ v (equivIdx p)
      left_inv := fun w ↦ funext fun p ↦ congrArg w (equivIdx.symm_apply_apply p)
      right_inv := fun v ↦ funext fun m ↦ congrArg v (equivIdx.apply_symm_apply m)
      continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
      continuous_invFun := continuous_pi fun _ ↦ continuous_apply _ }
  exact ((e.trans e').hasCoveringDimLE (I.card * k)).mpr (hasCoveringDimLE_pi_real (I.card * k))

private lemma mem_iteratedCover_of_forall {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (α : Finset (Set X)) (σ : IFSPath 𝔙) :
    ∀ (m : ℕ) (U : ∀ i ≤ m, Set X), (∀ (i : ℕ) (hi : i ≤ m), U i hi ∈ α) →
      (⋂ (i : ℕ) (hi : i ≤ m), (pathComp σ i).source ∩ (pathComp σ i) ⁻¹' U i hi) ∈
        iteratedCover 𝔙 α 0 m σ := by
  intro m; induction m with
  | zero =>
    intro U hU; rw [iteratedCover_self, mem_pullbackCover_iff]
    exact ⟨U 0 le_rfl, hU 0 le_rfl, by ext x; simp⟩
  | succ m ih =>
    intro U hU; rw [iteratedCover_succ_right 𝔙 α (Nat.zero_le m) σ, mem_coverJoin_iff]
    refine ⟨⋂ (i : ℕ) (hi : i ≤ m),
        (pathComp σ i).source ∩ (pathComp σ i) ⁻¹' U i (Nat.le_succ_of_le hi),
      ih _ fun i hi ↦ hU i (Nat.le_succ_of_le hi),
      (pathComp σ (m + 1)).source ∩ (pathComp σ (m + 1)) ⁻¹' U (m + 1) le_rfl,
      mem_pullbackCover_iff.mpr ⟨U (m + 1) le_rfl, hU (m + 1) le_rfl, rfl⟩, ?_⟩
    ext x; simp only [mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_,
      fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (m + 1) le_rfl⟩⟩
    rcases Nat.of_le_succ hi with him | rfl
    · exact h1 i him
    · exact h2

/-- **Theorem B (`\label{T2}`)**: if `(X, 𝔙)` is a generalized function system on a compact
metric space `X` having the small-boundary property (`HasSmallBoundaryProperty 𝔙`), then its
topological mean dimension vanishes (`meanDim 𝔙 = 0`). -/
theorem meanDim_eq_zero_of_hasSmallBoundaryProperty {X : Type*} [MetricSpace X] [CompactSpace X]
    {𝔙 : FunctionSystem X} (hsbp : HasSmallBoundaryProperty 𝔙) :
    meanDim 𝔙 = 0 := by
  classical
  rw [meanDim_def]
  refine le_antisymm (iSup_le fun σ ↦ ?_) (zero_le : (0 : ℝ≥0∞) ≤ _)
  rw [pathMeanDim_def]
  refine iSup₂_le fun α hα ↦ ?_
  let K := admissibleDomain 𝔙 σ
  rcases K.eq_empty_or_nonempty with hK_emp | ⟨x₀, hx₀⟩
  · have hzero : (fun n : ℕ ↦
        ((coverDeg (iteratedCover 𝔙 α 0 (n - 1) σ) K : ℝ≥0∞) / (n : ℝ≥0∞))) = fun _ ↦ 0 := by
      ext n; simp [K, hK_emp, coverDeg_empty]
    rw [hzero, limsup_const]
  · have hα_ne : α.Nonempty := by
      obtain ⟨U, hU, _⟩ := mem_iUnion₂.mp (hα.2 (mem_univ x₀)); exact ⟨U, hU⟩
    have hα_pos : (0 : ℝ) < (α.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hα_ne)
    obtain ⟨V, _, hV_cl, hV_cov, hV_small⟩ :=
      exists_smallBoundary_shrinking hsbp isCompact_univ hα
    suffices h_eps : ∀ ε : ℝ, 0 < ε →
        limsup (fun n : ℕ ↦
          ((coverDeg (iteratedCover 𝔙 α 0 (n - 1) σ) K : ℝ≥0∞) / (n : ℝ≥0∞))) atTop ≤
          ENNReal.ofReal ε by
      have hlim0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop
          (nhds (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [ENNReal.ofReal_zero] at hlim0
      exact ge_of_tendsto' hlim0 fun m ↦ h_eps _ (by positivity)
    intro ε hε
    let r : ℝ := ε / ((α.card : ℝ) * (α.card : ℝ))
    have hr_pos : 0 < r := by positivity
    have hN_U : ∀ U : ↥α, ∃ N_U : ℕ, ∀ n ≥ N_U, supNCapacity 𝔙 n (frontier (V U)) < r := by
      intro U; have hlim := tendsto_supNCapacity_orbitCapacity 𝔙 (frontier (V U))
      rw [hV_small U] at hlim; exact eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr_pos))
    choose N_of hN_of using hN_U
    let N₀ : ℕ := max 1 (Finset.univ.sup N_of)
    refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hcap_N : ∀ U : ↥α, supNCapacity 𝔙 N (frontier (V U)) < r := fun U ↦
      hN_of U N (((Finset.le_sup (f := N_of) (Finset.mem_univ U)).trans (le_max_right _ _)).trans
        hN)
    obtain ⟨δ, hδ_pos, hδ_sub, hδ_freq⟩ :=
      exists_tubular_radius_pathFreq_lt σ isCompact_univ hα.1 hV_cl hN1 hcap_N
    obtain ⟨φ, hφ_cont, hφ_range, hφ_sum, hφ_sub, _, hφ_loc⟩ :=
      exists_greedy_pou_of_shrinking hV_cl hV_cov hδ_pos hδ_sub
    let A_loc : Set X := {y : X | ∃ U : ↥α, 0 < φ U y ∧ φ U y < 1}
    have hfreq_lt : ∀ x ∈ K, pathFreq 𝔙 σ N A_loc x < ε / (α.card : ℝ) := fun x hxK ↦ by
      have hlt := pathFreq_pou_locus_lt σ hα_ne hr_pos hδ_freq hφ_loc x ⟨mem_univ x, hxK⟩
      have heq_r : (α.card : ℝ) * r = ε / (α.card : ℝ) := by dsimp only [r]; field_simp [hα_pos.ne']
      rwa [heq_r] at hlt
    let M : ℕ := Nat.floor ((ε / (α.card : ℝ)) * (N : ℝ))
    let eα : ↥α ≃ Fin α.card := α.equivFin
    let Idx := {p : Finset (Fin N) × (Fin N × Fin α.card → Bool) // p.1.card ≤ M}
    let Cube : Idx → Set (Fin N × Fin α.card → ℝ) := fun c ↦
      {z | ∀ i ∉ c.1.1, ∀ j : Fin α.card, z (i, j) = if c.1.2 (i, j) then 1 else 0}
    let Y₀ := ↥(⋃ c : Idx, Cube c)
    let fN : X → (Fin N × Fin α.card → ℝ) := fun x q ↦ φ (eα.symm q.2) (pathComp σ q.1.1 x)
    have hfN_mem : ∀ x ∈ K, fN x ∈ ⋃ c : Idx, Cube c := by
      intro x hxK
      let Ix : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ pathComp σ i.1 x ∈ A_loc
      have hIx_card : Ix.card ≤ M := by
        refine (Nat.le_floor_iff (by positivity)).mpr ?_
        have hbij : Ix.card = ((Finset.range N).filter fun i ↦ pathComp σ i x ∈ A_loc).card :=
          Finset.card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h) fun i hi ↦
              ⟨⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
        have hlt := hfreq_lt x hxK; rw [pathFreq_of_pos 𝔙 σ (by omega), ← hbij] at hlt
        exact ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp hlt).le
      let ηx : Fin N × Fin α.card → Bool := fun q ↦ decide (fN x q = 1)
      refine mem_iUnion.mpr ⟨⟨(Ix, ηx), hIx_card⟩, fun i hi j ↦ ?_⟩
      have hnotA : pathComp σ i.1 x ∉ A_loc := by
        simp only [Ix, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
      rcases eq_or_lt_of_le (hφ_range (eα.symm j) (pathComp σ i.1 x)).2 with heq1 | hlt1
      · simp [ηx, fN, heq1]
      · have heq0 : fN x (i, j) = 0 := by
          by_contra hne0
          exact hnotA ⟨eα.symm j,
            lt_of_le_of_ne (hφ_range (eα.symm j) (pathComp σ i.1 x)).1 (Ne.symm hne0), hlt1⟩
        simp [ηx, heq0]
    have h0_mem : (0 : Fin N × Fin α.card → ℝ) ∈ ⋃ c : Idx, Cube c :=
      mem_iUnion.mpr ⟨⟨(∅, fun _ ↦ false), by simp⟩, fun _ _ _ ↦ rfl⟩
    let gN : X → Y₀ := fun x ↦ if hx : x ∈ K then ⟨fN x, hfN_mem x hx⟩ else ⟨0, h0_mem⟩
    have hgN_cont : ContinuousOn gN K := by
      have hfN_cont : ContinuousOn fN K := continuousOn_pi.mpr fun q ↦
        (hφ_cont (eα.symm q.2)).comp_continuousOn (continuousOn_pathComp_admissibleDomain 𝔙 σ q.1.1)
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have heq : K.domRestrict gN = fun x : K ↦ ⟨fN x.1, hfN_mem x.1 x.2⟩ := funext fun x ↦ by
        dsimp only [gN, Set.domRestrict_apply]; exact dite_eq_left_of_eq_true (eq_true x.2)
      rw [heq]; exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hfN_cont) _
    let covN := iteratedCover 𝔙 α 0 (N - 1) σ
    choose W_lift hWo hWtr using fun W : ↥covN ↦
      isOpen_induced_iff.mp (isOpen_subspace_mem_iteratedCover 𝔙 hα.1 0 (N - 1) σ W.2)
    let γ : Finset (Set X) := covN.attach.image W_lift
    have hγ_cov : IsOpenCoverOn K γ := by
      refine ⟨fun Z hZ ↦ ?_, fun x hxK ↦ ?_⟩
      · obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ; exact hWo W
      · obtain ⟨W, hW, hxW⟩ :=
          mem_iUnion₂.mp (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 0 (N - 1) σ hxK)
        refine mem_iUnion₂.mpr ⟨W_lift ⟨W, hW⟩,
          Finset.mem_image_of_mem W_lift (Finset.mem_attach _ ⟨W, hW⟩), ?_⟩
        change (⟨x, hxK⟩ : K) ∈ (Subtype.val : K → X) ⁻¹' W_lift ⟨W, hW⟩; rwa [hWtr ⟨W, hW⟩]
    have href : RefinesOn K γ covN := by
      intro Z hZ; obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ
      refine ⟨W.1, W.2, fun x ⟨hxW', hxK⟩ ↦ ?_⟩
      have hxW : (⟨x, hxK⟩ : K) ∈ (Subtype.val : K → X) ⁻¹' W_lift W := hxW'
      rw [hWtr W] at hxW; exact ⟨hxW, hxK⟩
    have hcomp : IsMapCoverCompatible K γ gN := by
      refine isMapCoverCompatible_of_fiber_subset (isClosed_admissibleDomain 𝔙 σ) hgN_cont hγ_cov ?_
      rintro y ⟨x₁, hx₁K, rfl⟩
      have hU_ex : ∀ i : Fin N, ∃ U : ↥α, 0 < φ U (pathComp σ i.1 x₁) := fun i ↦ by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos (s := Finset.univ) fun U _ ↦ hall U,
          hφ_sum (pathComp σ i.1 x₁) (mem_univ _)]
      choose U_of hU_pos using hU_ex
      let W : Set X := ⋂ (i : ℕ) (hi : i ≤ N - 1),
        (pathComp σ i).source ∩ (pathComp σ i) ⁻¹' (U_of ⟨i, by omega⟩).1
      have hW_mem : W ∈ covN := mem_iteratedCover_of_forall 𝔙 α σ (N - 1)
        (fun i hi ↦ (U_of ⟨i, by omega⟩).1) (fun i hi ↦ (U_of ⟨i, by omega⟩).2)
      refine ⟨W_lift ⟨W, hW_mem⟩,
        Finset.mem_image_of_mem W_lift (Finset.mem_attach _ ⟨W, hW_mem⟩), ?_⟩
      rintro x ⟨hfx, hxK⟩
      have hgx : gN x = ⟨fN x, hfN_mem x hxK⟩ := by
        dsimp only [gN]; exact dite_eq_left_of_eq_true (eq_true hxK)
      have hgx₁ : gN x₁ = ⟨fN x₁, hfN_mem x₁ hx₁K⟩ := by
        dsimp only [gN]; exact dite_eq_left_of_eq_true (eq_true hx₁K)
      have heq_f : fN x = fN x₁ := congrArg Subtype.val (hgx.symm.trans (hfx.trans hgx₁))
      have hxW : x ∈ W := by
        refine mem_iInter₂.mpr fun i hi ↦ ⟨hxK i, hφ_sub (U_of ⟨i, by omega⟩) (pathComp σ i x) ?_⟩
        have hval := congrFun heq_f (⟨i, by omega⟩, eα (U_of ⟨i, by omega⟩))
        dsimp only [fN] at hval; simp only [Equiv.symm_apply_apply] at hval
        rw [hval]; exact (hU_pos ⟨i, by omega⟩).ne'
      change (⟨x, hxK⟩ : K) ∈ (Subtype.val : K → X) ⁻¹' W_lift ⟨W, hW_mem⟩; rwa [hWtr ⟨W, hW_mem⟩]
    have hY₀_dim : HasCoveringDimLE Y₀ (M * α.card) := by
      refine hasCoveringDimLE_of_finite_closed_cover
        (fun c : Idx ↦ isClosed_induced_iff.mpr ⟨Cube c, ?_, rfl⟩)
        (by ext y; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
            exact mem_iUnion.mp y.2)
        (fun c : Idx ↦ ?_)
      · have heq : Cube c = ⋂ (i : Fin N) (_ : i ∉ c.1.1) (j : Fin α.card),
            (fun z : Fin N × Fin α.card → ℝ ↦ z (i, j)) ⁻¹' {if c.1.2 (i, j) then 1 else 0} := by
          ext z; simp [Cube]
        rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_singleton.preimage (continuous_apply _)
      · let eCube : ((Subtype.val : Y₀ → _) ⁻¹' Cube c) ≃ₜ Cube c :=
          { toFun := fun y ↦ ⟨y.1.1, y.2⟩, invFun := fun z ↦ ⟨⟨z.1, mem_iUnion.mpr ⟨c, z.2⟩⟩, z.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
        exact (eCube.hasCoveringDimLE (M * α.card)).mpr
          ((hasCoveringDimLE_cubicalSubspace c.1.1 c.1.2).mono (Nat.mul_le_mul_right α.card c.2))
    have hdeg_le : coverDeg covN K ≤ M * α.card :=
      (coverDeg_mono_refinement hγ_cov href).trans
        (coverDeg_le_of_isMapCoverCompatible (isClosed_admissibleDomain 𝔙 σ) hgN_cont hcomp
          hY₀_dim)
    have hdeg_real : ((coverDeg covN K : ℕ) : ℝ) / (N : ℝ) ≤ ε := by
      have h1 : ((coverDeg covN K : ℕ) : ℝ) ≤ (M : ℝ) * (α.card : ℝ) := by exact_mod_cast hdeg_le
      have h2 : (M : ℝ) ≤ (ε / (α.card : ℝ)) * (N : ℝ) := Nat.floor_le (by positivity)
      have h3 : (M : ℝ) * (α.card : ℝ) ≤ ε * (N : ℝ) :=
        (mul_le_mul_of_nonneg_right h2 hα_pos.le).trans_eq (by field_simp [hα_pos.ne'])
      exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (h1.trans h3)
    calc ((coverDeg covN K : ℝ≥0∞) / (N : ℝ≥0∞))
        = ENNReal.ofReal ((coverDeg covN K : ℕ) : ℝ) / ENNReal.ofReal (N : ℝ) := by simp
      _ = ENNReal.ofReal (((coverDeg covN K : ℕ) : ℝ) / (N : ℝ)) :=
          (ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega))).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hdeg_real

end TheoremB

/-! ## Section 4: Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness for Theorem B
(`meanDim_eq_zero_of_hasSmallBoundaryProperty`): on `unitInterval` (`[0, 1]`),
`unitIntervalMoveSystem` is a non-trivial generalized iterated function system containing at least
two distinct maps, having the small-boundary property, and satisfying `meanDim 𝔙 = 0`. -/
theorem exists_nonvacuous_theoremB_witness :
    ∃ 𝔙 : FunctionSystem unitInterval,
      𝔙.IsIteratedFunctionSystem ∧
      (∃ v₁ ∈ 𝔙, ∃ v₂ ∈ 𝔙, v₁ ≠ v₂) ∧
      HasSmallBoundaryProperty 𝔙 ∧
      meanDim 𝔙 = 0 := by
  refine ⟨unitIntervalMoveSystem, isIteratedFunctionSystem_unitIntervalMoveSystem,
    ⟨(unitIntervalStepHomeo 0).toPartialHomeomorph, ⟨unitIntervalStepHomeo 0, ⟨0, rfl⟩, rfl⟩,
     (unitIntervalStepHomeo 1).toPartialHomeomorph, ⟨unitIntervalStepHomeo 1, ⟨1, rfl⟩, rfl⟩,
     fun heq ↦ ?_⟩,
    hasSmallBoundaryProperty_unitIntervalMoveSystem,
    meanDim_eq_zero_of_hasSmallBoundaryProperty hasSmallBoundaryProperty_unitIntervalMoveSystem⟩
  let mid : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hval := congrArg (fun v : PartialHomeomorph unitInterval unitInterval ↦ (v mid).1) heq
  simp only [unitIntervalStepHomeo_apply, unitIntervalStepFun, unitIntervalStepCoeff,
    mid, Homeomorph.toPartialHomeomorph_apply] at hval
  norm_num at hval

end NonVacuity

end Papers.arxiv_2604_11980
