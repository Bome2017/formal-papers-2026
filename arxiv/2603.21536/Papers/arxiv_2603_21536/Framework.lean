module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Singularity for
   graph-directed conjugate equations indexed by a two-vertex digraph", arXiv:2603.21536,
   https://arxiv.org/abs/2603.21536v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Basic.Real.Basic

/-!
# Graph-Directed Conjugate Functional Equations on `[0, 1]` (Framework)

This module formalizes the foundational framework of Section 2 of
Kazuki Okamura, *Singularity for graph-directed conjugate equations indexed by a two-vertex
digraph* (`arXiv:2603.21536v1`).

## Main declarations

* `IsPhiContractionOn`: Matkowski–Rus $\phi$-contraction property on $[0, 1]$.
* `IsCompatibleSystem`: doubly-indexed compatible system $\{h_{i,j}\}_{i,j \in \{0,1\}}$ of
  strictly increasing $\phi$-contractions on $[0, 1]$ satisfying
  $0 = h_{i,0}(0) < h_{i,0}(1) = h_{i,1}(0) < h_{i,1}(1) = 1$.
* `lastVertex`, `wordComp`: terminal vertex and iterated composition along paths in the complete
  two-vertex digraph with self-loops.
* `dyadicEndpointSet`, `endpointSet`: level-$n$ and full endpoint sets $D^h_{i,n}$ and $D^h_i$.
* `cylinderLeft`, `cylinderRight`, `cylinderInterval`, `cylinderLength`: cylinder intervals
  $I^h_i(i_1, \dots, i_n)$ and their lengths.
* `IsCompatibleSystem.exists_coding`, `IsCompatibleSystem.unique_coding_of_not_mem_endpointSet`,
  `IsCompatibleSystem.dense_endpointSet`: symbolic coding of points in $[0, 1]$, uniqueness of
  coding off $D^h_i$, and density of $D^h_i$ in $[0, 1]$.

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * `\label{eq:compatibility-def}` — `IsPhiContractionOn`, `IsCompatibleSystem`
  * `\label{eq:interval-split}` — `IsCompatibleSystem.cylinderInterval_eq_union`
  * `\label{eq:interval-shrink}` — `IsCompatibleSystem.cylinderLength_le_iterate`,
    `IsCompatibleSystem.tendsto_cylinderLength`, `IsCompatibleSystem.dense_endpointSet`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  omega

/-! ### $\phi$-contractions and compatible systems on `[0, 1]` -/

section CompatibleSystems

/-- A real function $h : \mathbb{R} \to \mathbb{R}$ is a *$\phi$-contraction on $[0, 1]$* if
$\phi$ is a Matkowski–Rus comparison function and $|h(x) - h(y)| \le \phi(|x - y|)$ for all
$x, y \in [0, 1]$. -/
def IsPhiContractionOn (φ : ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  IsComparisonFunction φ ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ φ |x - y|

/-- Unfolding identity for `IsPhiContractionOn`. -/
theorem isPhiContractionOn_def (φ : ℝ → ℝ) (h : ℝ → ℝ) :
    IsPhiContractionOn φ h =
      (IsComparisonFunction φ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ φ |x - y|) :=
  rfl

/-- Unfolding characterization of `IsPhiContractionOn`. -/
@[simp]
theorem isPhiContractionOn_iff {φ : ℝ → ℝ} {h : ℝ → ℝ} :
    IsPhiContractionOn φ h ↔
      IsComparisonFunction φ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ φ |x - y| :=
  Iff.rfl

/-- The control function of a $\phi$-contraction on $[0, 1]$ is a comparison function. -/
theorem IsPhiContractionOn.isComparisonFunction {φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : IsPhiContractionOn φ h) : IsComparisonFunction φ :=
  hh.1

/-- Distance contraction bound $|h(x) - h(y)| \le \phi(|x - y|)$ on $[0, 1]$. -/
theorem IsPhiContractionOn.abs_sub_le {φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : IsPhiContractionOn φ h) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : |h x - h y| ≤ φ |x - y| :=
  hh.2 x hx y hy

/-- Every $\phi$-contraction on $[0, 1]$ is $1$-Lipschitz on $[0, 1]$. -/
theorem IsPhiContractionOn.lipschitzOnWith_one {φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : IsPhiContractionOn φ h) : LipschitzOnWith 1 h (Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  exact (hh.abs_sub_le hx hy).trans (hh.1.apply_le_self (abs_nonneg _))

/-- Every $\phi$-contraction on $[0, 1]$ is uniformly continuous on $[0, 1]$. -/
theorem IsPhiContractionOn.uniformContinuousOn {φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : IsPhiContractionOn φ h) : UniformContinuousOn h (Set.Icc (0 : ℝ) 1) :=
  hh.lipschitzOnWith_one.uniformContinuousOn

/-- Every $\phi$-contraction on $[0, 1]$ is continuous on $[0, 1]$. -/
theorem IsPhiContractionOn.continuousOn {φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : IsPhiContractionOn φ h) : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
  hh.lipschitzOnWith_one.continuousOn

/-- A doubly-indexed family $\{h_{i,j}\}_{i,j \in \{0,1\}}$ on $[0, 1]$ is a *compatible system*
with comparison function $\phi$ if each $h_{i,j}$ maps $[0, 1]$ into $[0, 1]$, is strictly
increasing on $[0, 1]$, is a $\phi$-contraction on $[0, 1]$, and satisfies the boundary gluing
conditions $0 = h_{i,0}(0) < h_{i,0}(1) = h_{i,1}(0) < h_{i,1}(1) = 1$ for $i \in \{0, 1\}$. -/
def IsCompatibleSystem (φ : ℝ → ℝ) (h : Fin 2 → Fin 2 → ℝ → ℝ) : Prop :=
  IsComparisonFunction φ ∧
    (∀ i j : Fin 2, Set.MapsTo (h i j) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ i j : Fin 2, StrictMonoOn (h i j) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ i j : Fin 2, IsPhiContractionOn φ (h i j)) ∧
    (∀ i : Fin 2,
      h i 0 0 = 0 ∧ 0 < h i 0 1 ∧ h i 0 1 = h i 1 0 ∧ h i 1 0 < h i 1 1 ∧ h i 1 1 = 1)

/-- Unfolding identity for `IsCompatibleSystem`. -/
theorem isCompatibleSystem_def (φ : ℝ → ℝ) (h : Fin 2 → Fin 2 → ℝ → ℝ) :
    IsCompatibleSystem φ h =
      (IsComparisonFunction φ ∧
        (∀ i j : Fin 2, Set.MapsTo (h i j) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ i j : Fin 2, StrictMonoOn (h i j) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ i j : Fin 2, IsPhiContractionOn φ (h i j)) ∧
        (∀ i : Fin 2,
          h i 0 0 = 0 ∧ 0 < h i 0 1 ∧ h i 0 1 = h i 1 0 ∧ h i 1 0 < h i 1 1 ∧ h i 1 1 = 1)) :=
  rfl

/-- Unfolding characterization of `IsCompatibleSystem`. -/
@[simp]
theorem isCompatibleSystem_iff {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ} :
    IsCompatibleSystem φ h ↔
      IsComparisonFunction φ ∧
        (∀ i j : Fin 2, Set.MapsTo (h i j) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ i j : Fin 2, StrictMonoOn (h i j) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ i j : Fin 2, IsPhiContractionOn φ (h i j)) ∧
        (∀ i : Fin 2,
          h i 0 0 = 0 ∧ 0 < h i 0 1 ∧ h i 0 1 = h i 1 0 ∧ h i 1 0 < h i 1 1 ∧ h i 1 1 = 1) :=
  Iff.rfl

/-- The comparison function of a compatible system. -/
theorem IsCompatibleSystem.isComparisonFunction {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) : IsComparisonFunction φ :=
  hh.1

/-- Each branch $h_{i,j}$ maps $[0, 1]$ into $[0, 1]$. -/
theorem IsCompatibleSystem.mapsTo {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i j : Fin 2) :
    Set.MapsTo (h i j) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  hh.2.1 i j

/-- Each branch $h_{i,j}$ is strictly increasing on $[0, 1]$. -/
theorem IsCompatibleSystem.strictMonoOn {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i j : Fin 2) :
    StrictMonoOn (h i j) (Set.Icc (0 : ℝ) 1) :=
  hh.2.2.1 i j

/-- Each branch $h_{i,j}$ is monotone on $[0, 1]$. -/
theorem IsCompatibleSystem.monotoneOn {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i j : Fin 2) :
    MonotoneOn (h i j) (Set.Icc (0 : ℝ) 1) :=
  (hh.strictMonoOn i j).monotoneOn

/-- Each branch $h_{i,j}$ is a $\phi$-contraction on $[0, 1]$. -/
theorem IsCompatibleSystem.phiContractionOn {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i j : Fin 2) :
    IsPhiContractionOn φ (h i j) :=
  hh.2.2.2.1 i j

/-- Each branch $h_{i,j}$ is continuous on $[0, 1]$. -/
theorem IsCompatibleSystem.continuousOn {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i j : Fin 2) :
    ContinuousOn (h i j) (Set.Icc (0 : ℝ) 1) :=
  (hh.phiContractionOn i j).continuousOn

/-- Left endpoint identity $h_{i,0}(0) = 0$. -/
theorem IsCompatibleSystem.apply_zero_zero {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) : h i 0 0 = 0 :=
  (hh.2.2.2.2 i).1

/-- Right endpoint identity $h_{i,1}(1) = 1$. -/
theorem IsCompatibleSystem.apply_one_one {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) : h i 1 1 = 1 :=
  (hh.2.2.2.2 i).2.2.2.2

/-- Interior gluing identity $h_{i,0}(1) = h_{i,1}(0)$. -/
theorem IsCompatibleSystem.glue_eq {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) : h i 0 1 = h i 1 0 :=
  (hh.2.2.2.2 i).2.2.1

/-- Strict positivity $0 < h_{i,0}(1)$. -/
theorem IsCompatibleSystem.zero_lt_glue {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) : 0 < h i 0 1 :=
  (hh.2.2.2.2 i).2.1

/-- Strict upper bound $h_{i,1}(0) < 1$. -/
theorem IsCompatibleSystem.glue_lt_one {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) : h i 1 0 < 1 := by
  have hlt := (hh.2.2.2.2 i).2.2.2.1
  rwa [hh.apply_one_one i] at hlt

/-- Replacing $\phi$ by a larger comparison function preserves `IsCompatibleSystem`. -/
theorem IsCompatibleSystem.mono_comparison {φ ψ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (hψ : IsComparisonFunction ψ)
    (hle : ∀ t ≥ 0, φ t ≤ ψ t) : IsCompatibleSystem ψ h := by
  refine ⟨hψ, hh.2.1, hh.2.2.1, fun i j ↦ ⟨hψ, fun x hx y hy ↦ ?_⟩, hh.2.2.2.2⟩
  exact ((hh.phiContractionOn i j).abs_sub_le hx hy).trans (hle _ (abs_nonneg _))

end CompatibleSystems

/-! ### Word compositions, endpoint sets, and cylinder intervals -/

section Cylinders

/-- Terminal vertex of a path starting at `i` along edge labels `w : List (Fin 2)`. -/
def lastVertex (i : Fin 2) (w : List (Fin 2)) : Fin 2 :=
  w.getLastD i

/-- Unfolding identity for `lastVertex`. -/
theorem lastVertex_def (i : Fin 2) (w : List (Fin 2)) :
    lastVertex i w = w.getLastD i :=
  rfl

/-- `lastVertex` on the empty word is `i`. -/
@[simp]
theorem lastVertex_nil (i : Fin 2) : lastVertex i [] = i :=
  rfl

/-- `lastVertex` on `j :: w` equals `lastVertex j w`. -/
@[simp]
theorem lastVertex_cons (i j : Fin 2) (w : List (Fin 2)) :
    lastVertex i (j :: w) = lastVertex j w := by
  cases w <;> rfl

/-- `lastVertex` on `w ++ [k]` is `k`. -/
@[simp]
theorem lastVertex_append_singleton (i : Fin 2) (w : List (Fin 2)) (k : Fin 2) :
    lastVertex i (w ++ [k]) = k := by
  simp [lastVertex]

/-- Iterated composition $h_{i,i_1} \circ h_{i_1,i_2} \circ \cdots \circ h_{i_{n-1},i_n}(x)$
starting at vertex `i` along word `w = [i₁, ..., iₙ]`. -/
def wordComp (h : Fin 2 → Fin 2 → ℝ → ℝ) : Fin 2 → List (Fin 2) → ℝ → ℝ
  | _, [], x => x
  | i, j :: w, x => h i j (wordComp h j w x)

/-- `wordComp` along the empty word is the identity. -/
@[simp]
theorem wordComp_nil (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (x : ℝ) :
    wordComp h i [] x = x :=
  rfl

/-- `wordComp` along `j :: w` applies `h i j` to `wordComp h j w x`. -/
@[simp]
theorem wordComp_cons (h : Fin 2 → Fin 2 → ℝ → ℝ) (i j : Fin 2) (w : List (Fin 2)) (x : ℝ) :
    wordComp h i (j :: w) x = h i j (wordComp h j w x) :=
  rfl

/-- Appending a single edge label `k` composes on the right with `h (lastVertex i w) k`. -/
theorem wordComp_append_singleton (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2)
    (w : List (Fin 2)) (k : Fin 2) (x : ℝ) :
    wordComp h i (w ++ [k]) x = wordComp h i w (h (lastVertex i w) k x) := by
  induction w generalizing i with
  | nil => rfl
  | cons j w ih => simp [ih]

/-- Concatenating two words composes the corresponding iterated maps. -/
theorem wordComp_append (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2)
    (w₁ w₂ : List (Fin 2)) (x : ℝ) :
    wordComp h i (w₁ ++ w₂) x = wordComp h i w₁ (wordComp h (lastVertex i w₁) w₂ x) := by
  induction w₁ generalizing i with
  | nil => rfl
  | cons j w₁ ih => simp [ih]

/-- Every iterated composition maps $[0, 1]$ into $[0, 1]$. -/
theorem IsCompatibleSystem.wordComp_mapsTo {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    Set.MapsTo (wordComp h i w) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  induction w generalizing i with
  | nil => exact Set.mapsTo_id _
  | cons j w ih =>
    intro x hx
    exact hh.mapsTo i j (ih j hx)

/-- Every iterated composition is strictly increasing on $[0, 1]$. -/
theorem IsCompatibleSystem.wordComp_strictMonoOn {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    StrictMonoOn (wordComp h i w) (Set.Icc (0 : ℝ) 1) := by
  induction w generalizing i with
  | nil => exact strictMonoOn_id
  | cons j w ih =>
    intro x hx y hy hxy
    exact hh.strictMonoOn i j (hh.wordComp_mapsTo j w hx) (hh.wordComp_mapsTo j w hy)
      (ih j hx hy hxy)

/-- Every iterated composition contracts distances by $\phi^{[|w|]}$ on $[0, 1]$. -/
theorem IsCompatibleSystem.wordComp_abs_sub_le_iterate {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |wordComp h i w x - wordComp h i w y| ≤ (φ^[w.length]) |x - y| := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    simp only [wordComp_cons, List.length_cons, Function.iterate_succ_apply']
    have hstep := (hh.phiContractionOn i j).abs_sub_le
      (hh.wordComp_mapsTo j w hx) (hh.wordComp_mapsTo j w hy)
    exact hstep.trans (hh.1.monotoneOn (abs_nonneg _)
      (hh.1.iterate_nonneg w.length (abs_nonneg _)) (ih j))

/-- Level-$n$ endpoint set $D^h_{i, n}$ of images of $\{0, 1\}$ under length-$n$ compositions
starting at vertex `i`. -/
def dyadicEndpointSet (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (n : ℕ) : Set ℝ :=
  { x : ℝ | ∃ (w : List (Fin 2)) (b : Fin 2), w.length = n ∧ x = wordComp h i w ((b : ℕ) : ℝ) }

/-- Membership characterization for `dyadicEndpointSet`. -/
@[simp]
theorem mem_dyadicEndpointSet_iff {h : Fin 2 → Fin 2 → ℝ → ℝ} {i : Fin 2} {n : ℕ} {x : ℝ} :
    x ∈ dyadicEndpointSet h i n ↔
      ∃ (w : List (Fin 2)) (b : Fin 2), w.length = n ∧ x = wordComp h i w ((b : ℕ) : ℝ) :=
  Iff.rfl

/-- Union of all positive-level endpoint sets $D^h_i = \bigcup_{n \ge 1} D^h_{i, n}$. -/
def endpointSet (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) : Set ℝ :=
  ⋃ n ≥ 1, dyadicEndpointSet h i n

/-- Membership characterization for `endpointSet`. -/
@[simp]
theorem mem_endpointSet_iff {h : Fin 2 → Fin 2 → ℝ → ℝ} {i : Fin 2} {x : ℝ} :
    x ∈ endpointSet h i ↔ ∃ n ≥ 1, x ∈ dyadicEndpointSet h i n := by
  simp [endpointSet]

/-- `dyadicEndpointSet` is increasing in the level $n$. -/
theorem IsCompatibleSystem.dyadicEndpointSet_mono {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) {m n : ℕ} (hmn : m ≤ n) :
    dyadicEndpointSet h i m ⊆ dyadicEndpointSet h i n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    obtain ⟨w, b, hlen, rfl⟩ := ih (by omega) hx
    rcases fin_two_cases b with rfl | rfl
    · refine ⟨w ++ [0], 0, by simp [hlen]; omega, ?_⟩
      simp [wordComp_append_singleton, hh.apply_zero_zero]
    · refine ⟨w ++ [1], 1, by simp [hlen]; omega, ?_⟩
      simp [wordComp_append_singleton, hh.apply_one_one]

/-- Every element of `endpointSet h i` lies in $[0, 1]$. -/
theorem IsCompatibleSystem.endpointSet_subset_Icc {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) :
    endpointSet h i ⊆ Set.Icc (0 : ℝ) 1 := by
  intro z hz
  obtain ⟨_, _, w, b, _, rfl⟩ := mem_endpointSet_iff.mp hz
  rcases fin_two_cases b with rfl | rfl
  · exact hh.wordComp_mapsTo i w (by simp)
  · exact hh.wordComp_mapsTo i w (by simp)

/-- Each level-$n$ endpoint set $D^h_{i, n}$ is countable (in fact finite). -/
theorem countable_dyadicEndpointSet (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (n : ℕ) :
    (dyadicEndpointSet h i n).Countable := by
  have hsub : dyadicEndpointSet h i n ⊆
      Set.range (fun p : (Fin n → Fin 2) × Fin 2 ↦
        wordComp h i (List.ofFn p.1) ((p.2 : ℕ) : ℝ)) := by
    rintro x ⟨w, b, rfl, rfl⟩
    refine ⟨⟨fun k ↦ w.get k, b⟩, ?_⟩
    simp
  exact (Set.countable_range _).mono hsub

/-- The full endpoint set $D^h_i$ is countable. -/
theorem countable_endpointSet (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) :
    (endpointSet h i).Countable :=
  Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ countable_dyadicEndpointSet h i _

/-- Left endpoint $h_{i,i_1} \circ \cdots \circ h_{i_{n-1},i_n}(0)$ of the cylinder interval
$I^h_i(w)$. -/
def cylinderLeft (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) : ℝ :=
  wordComp h i w 0

/-- Right endpoint $h_{i,i_1} \circ \cdots \circ h_{i_{n-1},i_n}(1)$ of the cylinder interval
$I^h_i(w)$. -/
def cylinderRight (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) : ℝ :=
  wordComp h i w 1

/-- Cylinder interval $I^h_i(w) = [h^{(n)}_{i;w}(0), h^{(n)}_{i;w}(1)]$. -/
def cylinderInterval (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) : Set ℝ :=
  Set.Icc (cylinderLeft h i w) (cylinderRight h i w)

/-- Length $|I^h_i(w)| = h^{(n)}_{i;w}(1) - h^{(n)}_{i;w}(0)$ of the cylinder interval. -/
def cylinderLength (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) : ℝ :=
  cylinderRight h i w - cylinderLeft h i w

/-- Evaluation formula for `cylinderLeft`. -/
@[simp]
theorem cylinderLeft_apply (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLeft h i w = wordComp h i w 0 :=
  rfl

/-- Evaluation formula for `cylinderRight`. -/
@[simp]
theorem cylinderRight_apply (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) :
    cylinderRight h i w = wordComp h i w 1 :=
  rfl

/-- Membership characterization for `cylinderInterval`. -/
@[simp]
theorem mem_cylinderInterval_iff {h : Fin 2 → Fin 2 → ℝ → ℝ} {i : Fin 2} {w : List (Fin 2)}
    {x : ℝ} :
    x ∈ cylinderInterval h i w ↔ cylinderLeft h i w ≤ x ∧ x ≤ cylinderRight h i w :=
  Iff.rfl

/-- Unfolding identity for `cylinderInterval`. -/
theorem cylinderInterval_eq_Icc (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) :
    cylinderInterval h i w = Set.Icc (cylinderLeft h i w) (cylinderRight h i w) :=
  rfl

/-- Evaluation formula for `cylinderLength`. -/
@[simp]
theorem cylinderLength_apply (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLength h i w = cylinderRight h i w - cylinderLeft h i w :=
  rfl

/-- Cylinder interval along the empty word is `[0, 1]`. -/
@[simp]
theorem cylinderInterval_nil (h : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) :
    cylinderInterval h i [] = Set.Icc (0 : ℝ) 1 :=
  rfl

/-- Strict ordering `cylinderLeft h i w < cylinderRight h i w`. -/
theorem IsCompatibleSystem.cylinderLeft_lt_cylinderRight {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLeft h i w < cylinderRight h i w :=
  hh.wordComp_strictMonoOn i w ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

/-- Every cylinder interval has strictly positive length. -/
theorem IsCompatibleSystem.cylinderLength_pos {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    0 < cylinderLength h i w :=
  sub_pos.mpr (hh.cylinderLeft_lt_cylinderRight i w)

/-- Every cylinder interval is contained in $[0, 1]$. -/
theorem IsCompatibleSystem.cylinderInterval_subset_Icc {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    cylinderInterval h i w ⊆ Set.Icc (0 : ℝ) 1 := by
  have h0 := hh.wordComp_mapsTo i w ⟨le_rfl, zero_le_one⟩
  have h1 := hh.wordComp_mapsTo i w ⟨zero_le_one, le_rfl⟩
  exact Set.Icc_subset_Icc h0.1 h1.2

/-- Left endpoint of `w ++ [0]` coincides with left endpoint of `w`. -/
theorem IsCompatibleSystem.cylinderLeft_append_zero {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLeft h i (w ++ [0]) = cylinderLeft h i w := by
  simp [wordComp_append_singleton, hh.apply_zero_zero]

/-- Right endpoint of `w ++ [0]` equals left endpoint of `w ++ [1]`. -/
theorem IsCompatibleSystem.cylinderRight_append_zero_eq_left_one {φ : ℝ → ℝ}
    {h : Fin 2 → Fin 2 → ℝ → ℝ} (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    cylinderRight h i (w ++ [0]) = cylinderLeft h i (w ++ [1]) := by
  simp [wordComp_append_singleton, hh.glue_eq]

/-- Right endpoint of `w ++ [1]` coincides with right endpoint of `w`. -/
theorem IsCompatibleSystem.cylinderRight_append_one {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    cylinderRight h i (w ++ [1]) = cylinderRight h i w := by
  simp [wordComp_append_singleton, hh.apply_one_one]

/-- Interval-splitting identity `\eqref{eq:interval-split}`:
$I^h_i(i_1, \dots, i_n) = I^h_i(i_1, \dots, i_n, 0) \cup I^h_i(i_1, \dots, i_n, 1)$. -/
theorem IsCompatibleSystem.cylinderInterval_eq_union {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    cylinderInterval h i w =
      cylinderInterval h i (w ++ [0]) ∪ cylinderInterval h i (w ++ [1]) := by
  simp only [cylinderInterval_eq_Icc]
  rw [hh.cylinderLeft_append_zero, hh.cylinderRight_append_one,
    ← hh.cylinderRight_append_zero_eq_left_one]
  have hle1 : cylinderLeft h i w ≤ cylinderRight h i (w ++ [0]) :=
    (hh.cylinderLeft_append_zero i w) ▸ (hh.cylinderLeft_lt_cylinderRight i (w ++ [0])).le
  have hle2 : cylinderRight h i (w ++ [0]) ≤ cylinderRight h i w :=
    (hh.cylinderRight_append_one i w) ▸
      (hh.cylinderRight_append_zero_eq_left_one i w) ▸
        (hh.cylinderLeft_lt_cylinderRight i (w ++ [1])).le
  exact (Set.Icc_union_Icc_eq_Icc hle1 hle2).symm

/-- Prefix monotonicity of cylinder intervals:
`cylinderInterval h i (w ++ w') ⊆ cylinderInterval h i w`. -/
theorem IsCompatibleSystem.cylinderInterval_append_subset {φ : ℝ → ℝ}
    {h : Fin 2 → Fin 2 → ℝ → ℝ} (hh : IsCompatibleSystem φ h) (i : Fin 2)
    (w w' : List (Fin 2)) :
    cylinderInterval h i (w ++ w') ⊆ cylinderInterval h i w := by
  intro x hx
  have h0 := hh.wordComp_mapsTo (lastVertex i w) w' ⟨le_rfl, zero_le_one⟩
  have h1 := hh.wordComp_mapsTo (lastVertex i w) w' ⟨zero_le_one, le_rfl⟩
  have hmono := (hh.wordComp_strictMonoOn i w).monotoneOn
  have hleft : cylinderLeft h i w ≤ cylinderLeft h i (w ++ w') := by
    simp only [cylinderLeft_apply, wordComp_append]
    exact hmono ⟨le_rfl, zero_le_one⟩ h0 h0.1
  have hright : cylinderRight h i (w ++ w') ≤ cylinderRight h i w := by
    simp only [cylinderRight_apply, wordComp_append]
    exact hmono h1 ⟨zero_le_one, le_rfl⟩ h1.2
  exact ⟨hleft.trans hx.1, hx.2.trans hright⟩

/-- Diameter bound $|I^h_i(w)| \le \phi^{[|w|]}(1)$. -/
theorem IsCompatibleSystem.cylinderLength_le_iterate {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (w : List (Fin 2)) :
    cylinderLength h i w ≤ (φ^[w.length]) 1 := by
  have hpos := hh.cylinderLength_pos i w
  have habs : |wordComp h i w 1 - wordComp h i w 0| = cylinderLength h i w :=
    abs_of_pos hpos
  have hbound := hh.wordComp_abs_sub_le_iterate i w ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  simpa [habs] using hbound

/-- Diameter shrinkage `\eqref{eq:interval-shrink}`: along any infinite path `c : ℕ → Fin 2`,
$|I^h_i(c_0, \dots, c_{n-1})| \to 0$ as $n \to \infty$. -/
theorem IsCompatibleSystem.tendsto_cylinderLength {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) (c : ℕ → Fin 2) :
    Tendsto (fun n : ℕ ↦ cylinderLength h i (List.ofFn fun k : Fin n ↦ c k)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hh.1.tendsto_iterate_of_pos zero_lt_one)
    (fun n ↦ (hh.cylinderLength_pos i _).le)
    (fun n ↦ ?_)
  simpa using hh.cylinderLength_le_iterate i (List.ofFn fun k : Fin n ↦ c k)

private lemma list_ofFn_succ_append {α : Type*} (c : ℕ → α) (n : ℕ) :
    (List.ofFn fun k : Fin (n + 1) ↦ c k) = (List.ofFn fun k : Fin n ↦ c k) ++ [c n] := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  by_cases hjn : j < n
  · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hjn), List.getElem_ofFn]
  · have hjeq : j = n := by simp at hj1; omega
    subst hjeq
    rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
    simp

/-- Existence of symbolic coding: for every $x \in [0, 1]$ and starting vertex $i \in \{0, 1\}$,
there exists a sequence $(i_n)_{n \ge 0} \in \{0, 1\}^{\mathbb{N}}$ with
$x \in I^h_i(i_0, \dots, i_{n-1})$ for all $n \in \mathbb{N}$. -/
theorem IsCompatibleSystem.exists_coding {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c : ℕ → Fin 2, ∀ n : ℕ, x ∈ cylinderInterval h i (List.ofFn fun k : Fin n ↦ c k) := by
  classical
  have hstep : ∀ (w : List (Fin 2)), x ∈ cylinderInterval h i w →
      ∃ b : Fin 2, x ∈ cylinderInterval h i (w ++ [b]) := by
    intro w hw
    rw [hh.cylinderInterval_eq_union i w] at hw
    rcases hw with hw0 | hw1
    · exact ⟨0, hw0⟩
    · exact ⟨1, hw1⟩
  let next : { w : List (Fin 2) // x ∈ cylinderInterval h i w } →
      { w : List (Fin 2) // x ∈ cylinderInterval h i w } :=
    fun s ↦ ⟨s.1 ++ [Classical.choose (hstep s.1 s.2)], Classical.choose_spec (hstep s.1 s.2)⟩
  let base : { w : List (Fin 2) // x ∈ cylinderInterval h i w } :=
    ⟨[], by simpa using hx⟩
  let seq : ℕ → { w : List (Fin 2) // x ∈ cylinderInterval h i w } := fun n ↦ (next^[n]) base
  have hseq_succ : ∀ n : ℕ, (seq (n + 1)).1 =
      (seq n).1 ++ [Classical.choose (hstep (seq n).1 (seq n).2)] := fun n ↦ by
    simp only [seq, Function.iterate_succ_apply']
    rfl
  have hlen : ∀ n : ℕ, (seq n).1.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hseq_succ n, List.length_append, List.length_singleton, ih]
  have hseq_get : ∀ (n : ℕ) (k : ℕ) (hk : k < n),
      (seq n).1[k]'(by rw [hlen]; exact hk) = Classical.choose (hstep (seq k).1 (seq k).2) := by
    intro n
    induction n with
    | zero => intro _ hk; omega
    | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have h1 : (seq (n + 1)).1[k]'(by rw [hlen]; omega) =
            (seq n).1[k]'(by rw [hlen]; exact hlt) := by
          simp only [hseq_succ n]
          exact List.getElem_append_left (by rw [hlen]; exact hlt)
        exact h1.trans (ih k hlt)
      · simp only [hseq_succ k]
        have hlenk : (seq k).1.length = k := hlen k
        rw [List.getElem_append_right (by rw [hlenk])]
        simp [hlenk]
  let c : ℕ → Fin 2 := fun k ↦ Classical.choose (hstep (seq k).1 (seq k).2)
  have hpref : ∀ n : ℕ, (seq n).1 = List.ofFn fun k : Fin n ↦ c k := by
    intro n
    refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
    rw [List.getElem_ofFn]
    exact hseq_get n k (by rw [hlen] at hk1; exact hk1)
  refine ⟨c, fun n ↦ ?_⟩
  rw [← hpref n]
  exact (seq n).2

/-- If $x \in [0, 1] \setminus D^h_i$ lies in $I^h_i(w)$ with $|w| \ge 1$, then $x$ lies strictly in
the interior of $I^h_i(w)$. -/
theorem strict_mem_cylinderInterval_of_not_mem_endpointSet {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (i : Fin 2) {x : ℝ} (hxNot : x ∉ endpointSet h i) {w : List (Fin 2)} (hwlen : 1 ≤ w.length)
    (hxw : x ∈ cylinderInterval h i w) :
    cylinderLeft h i w < x ∧ x < cylinderRight h i w := by
  refine ⟨lt_of_le_of_ne hxw.1 ?_, lt_of_ne_of_le ?_ hxw.2⟩
  · intro heq
    apply hxNot
    refine Set.mem_iUnion.mpr ⟨w.length, Set.mem_iUnion.mpr ⟨hwlen, ?_⟩⟩
    exact ⟨w, 0, rfl, by simpa using heq.symm⟩
  · intro heq
    apply hxNot
    refine Set.mem_iUnion.mpr ⟨w.length, Set.mem_iUnion.mpr ⟨hwlen, ?_⟩⟩
    exact ⟨w, 1, rfl, by simpa using heq⟩

/-- Uniqueness of symbolic coding off $D^h_i$: if $x \in [0, 1] \setminus D^h_i$, then the coding
sequence $(i_n)_{n \ge 0}$ is unique. -/
theorem IsCompatibleSystem.unique_coding_of_not_mem_endpointSet {φ : ℝ → ℝ}
    {h : Fin 2 → Fin 2 → ℝ → ℝ} (hh : IsCompatibleSystem φ h) (i : Fin 2) {x : ℝ}
    (hxNot : x ∉ endpointSet h i) {c₁ c₂ : ℕ → Fin 2}
    (hc₁ : ∀ n : ℕ, x ∈ cylinderInterval h i (List.ofFn fun k : Fin n ↦ c₁ k))
    (hc₂ : ∀ n : ℕ, x ∈ cylinderInterval h i (List.ofFn fun k : Fin n ↦ c₂ k)) :
    c₁ = c₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let w : List (Fin 2) := List.ofFn fun k : Fin n ↦ c₁ k
    have hw_eq : (List.ofFn fun k : Fin n ↦ c₂ k) = w := by
      simp only [w, List.ofFn_inj]
      ext k
      exact (ih k k.isLt).symm
    have hm1 : x ∈ cylinderInterval h i (w ++ [c₁ n]) := by
      have h1 := hc₁ (n + 1)
      rwa [list_ofFn_succ_append] at h1
    have hm2 : x ∈ cylinderInterval h i (w ++ [c₂ n]) := by
      have h2 := hc₂ (n + 1)
      rw [list_ofFn_succ_append, hw_eq] at h2
      exact h2
    have hstr1 := strict_mem_cylinderInterval_of_not_mem_endpointSet i hxNot (by simp) hm1
    have hstr2 := strict_mem_cylinderInterval_of_not_mem_endpointSet i hxNot (by simp) hm2
    have hglue := hh.cylinderRight_append_zero_eq_left_one i w
    rcases fin_two_cases (c₁ n) with hc1z | hc1o <;>
        rcases fin_two_cases (c₂ n) with hc2z | hc2o
    · rw [hc1z, hc2z]
    · rw [hc1z] at hstr1
      rw [hc2o] at hstr2
      linarith
    · rw [hc1o] at hstr1
      rw [hc2z] at hstr2
      linarith
    · rw [hc1o, hc2o]

/-- Density of the endpoint set $D^h_i$ in $[0, 1]$. -/
theorem IsCompatibleSystem.dense_endpointSet {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → ℝ → ℝ}
    (hh : IsCompatibleSystem φ h) (i : Fin 2) :
    Set.Icc (0 : ℝ) 1 ⊆ closure (endpointSet h i) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c, hc⟩ := hh.exists_coding i hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hh.tendsto_cylinderLength i c) ε hε
  let n : ℕ := max N 1
  let w : List (Fin 2) := List.ofFn fun k : Fin n ↦ c k
  refine ⟨cylinderLeft h i w, ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨le_max_right N 1, ?_⟩⟩
    exact ⟨w, 0, by simp [w], by simp⟩
  · have hlen_lt : cylinderLength h i w < ε := by
      have hn := hN n (le_max_left N 1)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh.cylinderLength_pos i w)] at hn
      exact hn
    have hmem : x ∈ cylinderInterval h i w := hc n
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
    exact (sub_le_sub_right hmem.2 _).trans_lt hlen_lt

end Cylinders

end Papers.arxiv_2603_21536
