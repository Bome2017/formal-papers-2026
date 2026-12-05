module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.SimplexSimplexTail

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 4 Examples, Non-Vacuity Check, and Section 5.2 Heteroclinic Modification

Formalizes the concrete hierarchical digraph examples of Section 4 (`subsec:cyclic-super` and
`subsec:ks-super`) and the heteroclinic-only modification of Section 5.2 of *Design of Hierarchical
Excitable Networks* (`arXiv:2603.06157v2`).

## Main declarations

* `cycleDigraph`, `kirkSilberDigraph`: directed cycles on `Fin N` (`0 → 1 → ⋯ → N - 1 → 0`)
  and the 4-vertex Kirk--Silber digraph (`0 → 1 → {2, 3} → 0`).
* `ex1SuperMat`, `ex1Sub1Mat`, `ex1Sub2Mat`, `ex1Sub3Mat`, `ex2SuperMat`, `ex2Sub3Mat`,
  `ex2Sub4Mat`, and their `*_isSimplexCoeff` proofs: interaction matrices from Section 4.1
  (`subsec:cyclic-super`) and Section 4.2 (`subsec:ks-super`).
* `ex1_eps_bounds`, `ex1_realizes_hierarchical`, `ex1_adapted_realizes_hierarchical`,
  `ex2_realizes_hierarchical`, `ex2_adapted_realizes_hierarchical`: concrete intended-domain
  joint-inhabitation checks instantiating `simplexSimplexVF_realizes_hierarchical` (at `ε = 0.2`)
  and `simplexSimplexAdaptedVF_realizes_hierarchical` (at `ε = 0.2`, `Φ = 0.1`, `Ψ = 200`,
  `Ω = 0.05`) from `SimplexSimplexTail`.
* `simplexSimplexHeteroclinicVF_contDiff`, `simplexSimplexHeteroclinicVF_inactive_Icc_invariant`,
  `simplexSimplexHeteroclinicVF_extSlice_eq`, `simplexSimplexHeteroclinicVF_extSlice_invariant`:
  `C^∞` regularity, `[0, 1]`-confinement of inactive substructure coordinates, and flow invariance
  of extended slices `{X = e_k, x^l_i ∈ {0, 1}}` for the Section 5.2 modified vector field.

## Source correspondence

* `paper1_revision.tex:409-695` (`\Cref{sec:numerics}`, `subsec:cyclic-super`, `subsec:ks-super`):
  concrete digraphs, matrices, `ε = 0.2 < √2 / 2`, and `Φ = 0.1`, `Ψ = 200`, `Ω = 0.05`.
* `paper1_revision.tex:870-878` (Section 5.2, heteroclinic-only modification): `[0, 1]` confinement
  and extended invariant slices `{x^k_i ∈ {0, 1}}`.
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology

section Section4Examples

/-- Directed cycle digraph `0 → 1 → ⋯ → N - 1 → 0` on `Fin N`. -/
def cycleDigraph (N : ℕ) : Digraph (Fin N) where
  Adj i j := (i.val + 1) % N = j.val

/-- Definitional unfolding of `cycleDigraph`. -/
lemma cycleDigraph_def (N : ℕ) :
    cycleDigraph N = ⟨fun i j ↦ (i.val + 1) % N = j.val⟩ :=
  rfl

/-- Adjacency in `cycleDigraph N`. -/
@[simp]
theorem cycleDigraph_adj (N : ℕ) (i j : Fin N) :
    (cycleDigraph N).Adj i j ↔ (i.val + 1) % N = j.val :=
  .rfl

/-- For `N ≥ 3`, `cycleDigraph N` is oriented (loopless and `2`-cycle-free). -/
theorem cycleDigraph_isOriented {N : ℕ} (hN : 3 ≤ N) : (cycleDigraph N).IsOriented := by
  intro i j hij hji
  rw [cycleDigraph_adj] at hij hji
  have hi : i.val < N := i.isLt
  have hj : j.val < N := j.isLt
  by_cases hi1 : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hi1] at hij
    by_cases hj1 : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hj1] at hji
      omega
    · have hj_eq : j.val + 1 = N := by omega
      rw [hj_eq, Nat.mod_self] at hji
      omega
  · have hi_eq : i.val + 1 = N := by omega
    rw [hi_eq, Nat.mod_self] at hij
    have hj1 : j.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hj1] at hji
    omega

/-- Reversed `cycleDigraph N` is also oriented for `N ≥ 3`. -/
theorem cycleDigraph_reverse_isOriented {N : ℕ} (hN : 3 ≤ N) :
    (cycleDigraph N).reverse.IsOriented := by
  intro i j hij hji
  rw [Digraph.reverse_def] at hij hji
  exact cycleDigraph_isOriented hN hji hij

/-- The 4-vertex Kirk--Silber digraph (`paper1_revision.tex:415-422`, `fig:kirk-silber`): edges
`0 → 1`, `1 → 2`, `1 → 3`, `2 → 0`, `3 → 0`. -/
def kirkSilberDigraph : Digraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0)

/-- Definitional unfolding of `kirkSilberDigraph`. -/
lemma kirkSilberDigraph_def :
    kirkSilberDigraph =
      ⟨fun i j ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0)⟩ :=
  rfl

/-- Adjacency in `kirkSilberDigraph`. -/
@[simp]
theorem kirkSilberDigraph_adj (i j : Fin 4) :
    kirkSilberDigraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 0) :=
  .rfl

/-- The Kirk--Silber digraph is oriented (contains no `1`- or `2`-cycles). -/
theorem kirkSilberDigraph_isOriented : kirkSilberDigraph.IsOriented := by
  intro i j hij hji
  fin_cases i <;> fin_cases j <;> simp at hij hji

/-- Section 4.1 superstructure interaction matrix `a` (`paper1_revision.tex:462-466`). -/
noncomputable def ex1SuperMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => -1.5
    | 1, 0 => -1.5
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 1
    | 2, 1 => -1.5
    | 2, 2 => 0

/-- Entry evaluation of `ex1SuperMat`. -/
@[simp]
theorem ex1SuperMat_apply (i j : Fin 3) :
    ex1SuperMat i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 2 => -1.5
      | 1, 0 => -1.5
      | 1, 1 => 0
      | 1, 2 => 1
      | 2, 0 => 1
      | 2, 1 => -1.5
      | 2, 2 => 0 :=
  rfl

/-- Section 4.1 first substructure matrix `α¹` (`paper1_revision.tex:467-471`). -/
noncomputable def ex1Sub1Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => -1.1
    | 1, 0 => -1.1
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 1
    | 2, 1 => -1.1
    | 2, 2 => 0

/-- Entry evaluation of `ex1Sub1Mat`. -/
@[simp]
theorem ex1Sub1Mat_apply (i j : Fin 3) :
    ex1Sub1Mat i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 2 => -1.1
      | 1, 0 => -1.1
      | 1, 1 => 0
      | 1, 2 => 1
      | 2, 0 => 1
      | 2, 1 => -1.1
      | 2, 2 => 0 :=
  rfl

/-- Section 4.1 second substructure matrix `α²` (`paper1_revision.tex:472-476`). -/
noncomputable def ex1Sub2Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1.1
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, 2 => -1.1
    | 2, 0 => -1.1
    | 2, 1 => 1
    | 2, 2 => 0

/-- Entry evaluation of `ex1Sub2Mat`. -/
@[simp]
theorem ex1Sub2Mat_apply (i j : Fin 3) :
    ex1Sub2Mat i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -1.1
      | 0, 2 => 1
      | 1, 0 => 1
      | 1, 1 => 0
      | 1, 2 => -1.1
      | 2, 0 => -1.1
      | 2, 1 => 1
      | 2, 2 => 0 :=
  rfl

/-- Section 4.1 third substructure matrix `α³` (Kirk--Silber, `paper1_revision.tex:477-482`). -/
noncomputable def ex1Sub3Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => -1.5
    | 0, 3 => -1.5
    | 1, 0 => -1.5
    | 1, 1 => 0
    | 1, 2 => 0.5
    | 1, 3 => 2
    | 2, 0 => 1
    | 2, 1 => -1.5
    | 2, 2 => 0
    | 2, 3 => -1.5
    | 3, 0 => 1
    | 3, 1 => -1.5
    | 3, 2 => -1.5
    | 3, 3 => 0

/-- Entry evaluation of `ex1Sub3Mat`. -/
@[simp]
theorem ex1Sub3Mat_apply (i j : Fin 4) :
    ex1Sub3Mat i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 2 => -1.5
      | 0, 3 => -1.5
      | 1, 0 => -1.5
      | 1, 1 => 0
      | 1, 2 => 0.5
      | 1, 3 => 2
      | 2, 0 => 1
      | 2, 1 => -1.5
      | 2, 2 => 0
      | 2, 3 => -1.5
      | 3, 0 => 1
      | 3, 1 => -1.5
      | 3, 2 => -1.5
      | 3, 3 => 0 :=
  rfl

/-- Section 4.2 superstructure matrix `a` (Kirk--Silber, `paper1_revision.tex:659-664`). -/
noncomputable def ex2SuperMat : Matrix (Fin 4) (Fin 4) ℝ :=
  ex1Sub3Mat

/-- Equality between `ex2SuperMat` and `ex1Sub3Mat`. -/
@[simp]
theorem ex2SuperMat_eq : ex2SuperMat = ex1Sub3Mat :=
  rfl

/-- Section 4.2 third substructure matrix `α³` (`4`-cycle, `paper1_revision.tex:675-680`). -/
noncomputable def ex2Sub3Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => -1.01
    | 0, 3 => -1.1
    | 1, 0 => -1.01
    | 1, 1 => 0
    | 1, 2 => 1
    | 1, 3 => -1.01
    | 2, 0 => -1.01
    | 2, 1 => -1.01
    | 2, 2 => 0
    | 2, 3 => 1
    | 3, 0 => 1
    | 3, 1 => -1.01
    | 3, 2 => -1.01
    | 3, 3 => 0

/-- Entry evaluation of `ex2Sub3Mat`. -/
@[simp]
theorem ex2Sub3Mat_apply (i j : Fin 4) :
    ex2Sub3Mat i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 2 => -1.01
      | 0, 3 => -1.1
      | 1, 0 => -1.01
      | 1, 1 => 0
      | 1, 2 => 1
      | 1, 3 => -1.01
      | 2, 0 => -1.01
      | 2, 1 => -1.01
      | 2, 2 => 0
      | 2, 3 => 1
      | 3, 0 => 1
      | 3, 1 => -1.01
      | 3, 2 => -1.01
      | 3, 3 => 0 :=
  rfl

/-- Section 4.2 fourth substructure matrix `α⁴`
(reversed `4`-cycle, `paper1_revision.tex:681-686`). -/
noncomputable def ex2Sub4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1.01
    | 0, 2 => -1.01
    | 0, 3 => 1
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, 2 => -1.01
    | 1, 3 => -1.01
    | 2, 0 => -1.01
    | 2, 1 => 1
    | 2, 2 => 0
    | 2, 3 => -1.01
    | 3, 0 => -1.01
    | 3, 1 => -1.01
    | 3, 2 => 1
    | 3, 3 => 0

/-- Entry evaluation of `ex2Sub4Mat`. -/
@[simp]
theorem ex2Sub4Mat_apply (i j : Fin 4) :
    ex2Sub4Mat i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -1.01
      | 0, 2 => -1.01
      | 0, 3 => 1
      | 1, 0 => 1
      | 1, 1 => 0
      | 1, 2 => -1.01
      | 1, 3 => -1.01
      | 2, 0 => -1.01
      | 2, 1 => 1
      | 2, 2 => 0
      | 2, 3 => -1.01
      | 3, 0 => -1.01
      | 3, 1 => -1.01
      | 3, 2 => 1
      | 3, 3 => 0 :=
  rfl

/-- Section 4.1 superstructure matrix satisfies `IsSimplexCoeff (cycleDigraph 3) ex1SuperMat`. -/
theorem ex1SuperMat_isSimplexCoeff : IsSimplexCoeff (cycleDigraph 3) ex1SuperMat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ]
  norm_num

/-- `ex1Sub1Mat` satisfies `IsSimplexCoeff (cycleDigraph 3) ex1Sub1Mat`. -/
theorem ex1Sub1Mat_isSimplexCoeff : IsSimplexCoeff (cycleDigraph 3) ex1Sub1Mat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ]
  norm_num

/-- `ex1Sub2Mat` satisfies `IsSimplexCoeff (cycleDigraph 3).reverse ex1Sub2Mat`. -/
theorem ex1Sub2Mat_isSimplexCoeff : IsSimplexCoeff (cycleDigraph 3).reverse ex1Sub2Mat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ, Digraph.reverse_def]
  norm_num

/-- `ex1Sub3Mat` satisfies `IsSimplexCoeff kirkSilberDigraph ex1Sub3Mat`. -/
theorem ex1Sub3Mat_isSimplexCoeff : IsSimplexCoeff kirkSilberDigraph ex1Sub3Mat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ] <;>
    norm_num

/-- `ex2SuperMat` satisfies `IsSimplexCoeff kirkSilberDigraph ex2SuperMat`. -/
theorem ex2SuperMat_isSimplexCoeff : IsSimplexCoeff kirkSilberDigraph ex2SuperMat :=
  ex1Sub3Mat_isSimplexCoeff

/-- `ex2Sub3Mat` satisfies `IsSimplexCoeff (cycleDigraph 4) ex2Sub3Mat`. -/
theorem ex2Sub3Mat_isSimplexCoeff : IsSimplexCoeff (cycleDigraph 4) ex2Sub3Mat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ]
  norm_num

/-- `ex2Sub4Mat` satisfies `IsSimplexCoeff (cycleDigraph 4).reverse ex2Sub4Mat`. -/
theorem ex2Sub4Mat_isSimplexCoeff : IsSimplexCoeff (cycleDigraph 4).reverse ex2Sub4Mat := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ, Digraph.reverse_def]
  norm_num

/-- Section 4 parameter `ε = 0.2` satisfies `0 < ε ≤ 1 / 2`, `ε < √2 / 2`, and `ε < 2`. -/
theorem ex1_eps_bounds :
    (0 : ℝ) < 0.2 ∧ (0.2 : ℝ) ≤ 1 / 2 ∧ (0.2 : ℝ) < Real.sqrt 2 / 2 ∧ (0.2 : ℝ) < 2 := by
  have hsq : (0.4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by linarith, by norm_num⟩

/-- Vertex-dimension function `n = ![3, 3, 4]` for Section 4.1 (`subsec:cyclic-super`). -/
def ex1Dim : Fin 3 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 4

/-- Vertex-dimension function `n = ![3, 3, 4, 4]` for Section 4.2 (`subsec:ks-super`). -/
def ex2Dim : Fin 4 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 4
  | 3 => 4

/-- Lower-level digraph family `(G₁, G₂, G₃)` for Section 4.1 (`3`-cycle, reversed `3`-cycle,
Kirk--Silber). -/
def ex1SubDigraphs : ∀ j : Fin 3, Digraph (Fin (ex1Dim j))
  | 0 => cycleDigraph 3
  | 1 => (cycleDigraph 3).reverse
  | 2 => kirkSilberDigraph

/-- Lower-level interaction matrices `(α¹, α², α³)` from Section 4.1
(`paper1_revision.tex:467-482`). -/
noncomputable def ex1SubMats : ∀ j : Fin 3, Matrix (Fin (ex1Dim j)) (Fin (ex1Dim j)) ℝ
  | 0 => ex1Sub1Mat
  | 1 => ex1Sub2Mat
  | 2 => ex1Sub3Mat

/-- Lower-level digraph family `(G₁, G₂, G₃, G₄)` for Section 4.2 (`subsec:ks-super`). -/
def ex2SubDigraphs : ∀ j : Fin 4, Digraph (Fin (ex2Dim j))
  | 0 => cycleDigraph 3
  | 1 => (cycleDigraph 3).reverse
  | 2 => cycleDigraph 4
  | 3 => (cycleDigraph 4).reverse

/-- Lower-level interaction matrices `(α¹, α², α³, α⁴)` from Section 4.2
(`paper1_revision.tex:665-686`). -/
noncomputable def ex2SubMats : ∀ j : Fin 4, Matrix (Fin (ex2Dim j)) (Fin (ex2Dim j)) ℝ
  | 0 => ex1Sub1Mat
  | 1 => ex1Sub2Mat
  | 2 => ex2Sub3Mat
  | 3 => ex2Sub4Mat

private lemma ex1SubDigraphs_isOriented : ∀ j : Fin 3, (ex1SubDigraphs j).IsOriented := fun j ↦ by
  fin_cases j
  · exact cycleDigraph_isOriented (by norm_num)
  · exact cycleDigraph_reverse_isOriented (by norm_num)
  · exact kirkSilberDigraph_isOriented

private lemma ex1SubMats_isSimplexCoeff :
    ∀ j : Fin 3, IsSimplexCoeff (ex1SubDigraphs j) (ex1SubMats j) := fun j ↦ by
  fin_cases j
  · exact ex1Sub1Mat_isSimplexCoeff
  · exact ex1Sub2Mat_isSimplexCoeff
  · exact ex1Sub3Mat_isSimplexCoeff

private lemma ex2SubDigraphs_isOriented : ∀ j : Fin 4, (ex2SubDigraphs j).IsOriented := fun j ↦ by
  fin_cases j
  · exact cycleDigraph_isOriented (by norm_num)
  · exact cycleDigraph_reverse_isOriented (by norm_num)
  · exact cycleDigraph_isOriented (by norm_num)
  · exact cycleDigraph_reverse_isOriented (by norm_num)

private lemma ex2SubMats_isSimplexCoeff :
    ∀ j : Fin 4, IsSimplexCoeff (ex2SubDigraphs j) (ex2SubMats j) := fun j ↦ by
  fin_cases j
  · exact ex1Sub1Mat_isSimplexCoeff
  · exact ex1Sub2Mat_isSimplexCoeff
  · exact ex2Sub3Mat_isSimplexCoeff
  · exact ex2Sub4Mat_isSimplexCoeff

/-- **Intended-domain joint-inhabitation check (`subsec:cyclic-super` & `thm:simplex_simplex`,
`paper1_revision.tex:486`)**: all hypotheses of `simplexSimplexVF_realizes_hierarchical` are
jointly satisfied on the unadapted Section 4.1 hierarchical collection (`Γ = 3-cycle`,
`G₁ = 3-cycle`, `G₂ = rev 3-cycle`, `G₃ = Kirk--Silber`) with `ex1SuperMat`, `ex1SubMats`, and
`ε = 0.2`. -/
theorem ex1_realizes_hierarchical :
    IsHierarchicalTwoPlaneRealization
      (simplexSimplexVF ex1SuperMat ex1SubMats (0.2 : ℝ))
      (cycleDigraph 3) ex1SubDigraphs (subEqSet (N := 3) (n := ex1Dim))
      (subNetwork ex1SuperMat ex1SubMats (0.2 : ℝ) 1 1 1) := by
  have hn : ∀ j : Fin 3, 0 < ex1Dim j := fun j ↦ by fin_cases j <;> decide
  exact simplexSimplexVF_realizes_hierarchical hn (cycleDigraph_isOriented (by norm_num))
    ex1SubDigraphs_isOriented ex1SuperMat_isSimplexCoeff ex1SubMats_isSimplexCoeff
    ex1_eps_bounds.1 ex1_eps_bounds.2.2.2

/-- **Intended-domain joint-inhabitation check (`subsec:cyclic-super` & `thm:simplex_simplex`,
`paper1_revision.tex:488-490`)**: all hypotheses of `simplexSimplexAdaptedVF_realizes_hierarchical`
are jointly satisfied on the Section 4.1 hierarchical collection (`Γ = 3-cycle`, `G₁ = 3-cycle`,
`G₂ = rev 3-cycle`, `G₃ = Kirk--Silber`) with `ex1SuperMat`, `ex1SubMats`, `ε = 0.2`, `Φ = 0.1`,
`Ψ = 200`, and `Ω = 0.05`. -/
theorem ex1_adapted_realizes_hierarchical :
    IsHierarchicalTwoPlaneRealization
      (simplexSimplexAdaptedVF ex1SuperMat ex1SubMats (0.2 : ℝ) (0.1 : ℝ) (200 : ℝ) (0.05 : ℝ))
      (cycleDigraph 3) ex1SubDigraphs (subEqSet (N := 3) (n := ex1Dim))
      (subNetwork ex1SuperMat ex1SubMats (0.2 : ℝ) (0.1 : ℝ) (200 : ℝ) (0.05 : ℝ)) := by
  have hn : ∀ j : Fin 3, 0 < ex1Dim j := fun j ↦ by fin_cases j <;> decide
  exact simplexSimplexAdaptedVF_realizes_hierarchical hn (cycleDigraph_isOriented (by norm_num))
    ex1SubDigraphs_isOriented ex1SuperMat_isSimplexCoeff ex1SubMats_isSimplexCoeff
    ex1_eps_bounds.1 ex1_eps_bounds.2.2.2 (by norm_num) (by norm_num) (by norm_num)

/-- **Intended-domain joint-inhabitation check (`subsec:ks-super` & `thm:simplex_simplex`,
`paper1_revision.tex:690`)**: all hypotheses of `simplexSimplexVF_realizes_hierarchical` are
jointly satisfied on the unadapted Section 4.2 hierarchical collection (`Γ = Kirk--Silber`,
`G₁..G₄ = 3- or 4-cycles`) with `ex2SuperMat`, `ex2SubMats`, and `ε = 0.2`. -/
theorem ex2_realizes_hierarchical :
    IsHierarchicalTwoPlaneRealization
      (simplexSimplexVF ex2SuperMat ex2SubMats (0.2 : ℝ))
      kirkSilberDigraph ex2SubDigraphs (subEqSet (N := 4) (n := ex2Dim))
      (subNetwork ex2SuperMat ex2SubMats (0.2 : ℝ) 1 1 1) := by
  have hn : ∀ j : Fin 4, 0 < ex2Dim j := fun j ↦ by fin_cases j <;> decide
  exact simplexSimplexVF_realizes_hierarchical hn kirkSilberDigraph_isOriented
    ex2SubDigraphs_isOriented ex2SuperMat_isSimplexCoeff ex2SubMats_isSimplexCoeff
    ex1_eps_bounds.1 ex1_eps_bounds.2.2.2

/-- **Intended-domain joint-inhabitation check (`subsec:ks-super` & `thm:simplex_simplex`,
`paper1_revision.tex:692-694`)**: all hypotheses of
`simplexSimplexAdaptedVF_realizes_hierarchical` are jointly satisfied on the Section 4.2
hierarchical collection (`Γ = Kirk--Silber`, `G₁..G₄ = 3- or 4-cycles`) with `ex2SuperMat`,
`ex2SubMats`, `ε = 0.2`, `Φ = 0.1`, `Ψ = 200`, and `Ω = 0.05`. -/
theorem ex2_adapted_realizes_hierarchical :
    IsHierarchicalTwoPlaneRealization
      (simplexSimplexAdaptedVF ex2SuperMat ex2SubMats (0.2 : ℝ) (0.1 : ℝ) (200 : ℝ) (0.05 : ℝ))
      kirkSilberDigraph ex2SubDigraphs (subEqSet (N := 4) (n := ex2Dim))
      (subNetwork ex2SuperMat ex2SubMats (0.2 : ℝ) (0.1 : ℝ) (200 : ℝ) (0.05 : ℝ)) := by
  have hn : ∀ j : Fin 4, 0 < ex2Dim j := fun j ↦ by fin_cases j <;> decide
  exact simplexSimplexAdaptedVF_realizes_hierarchical hn kirkSilberDigraph_isOriented
    ex2SubDigraphs_isOriented ex2SuperMat_isSimplexCoeff ex2SubMats_isSimplexCoeff
    ex1_eps_bounds.1 ex1_eps_bounds.2.2.2 (by norm_num) (by norm_num) (by norm_num)

end Section4Examples

section HeteroclinicModification

/-- Coordinate projection `x ↦ x idx` on `EuclideanSpace ℝ ι` is `C^∞`. -/
private lemma contDiff_coord_hier {ι : Type*} [Fintype ι] (idx : ι) {m : ℕ∞} :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ ι ↦ x idx) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) idx).contDiff

/-- For `ε > 0`, the Section 5.2 heteroclinic-only vector field
`simplexSimplexHeteroclinicVF a α ε` is `C^∞` on `HierSpace N n`. -/
@[fun_prop]
theorem simplexSimplexHeteroclinicVF_contDiff {N : ℕ} {n : Fin N → ℕ}
    (a : Matrix (Fin N) (Fin N) ℝ) (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ∞} :
    ContDiff ℝ m (simplexSimplexHeteroclinicVF a α ε) := by
  rw [contDiff_euclidean]
  rintro (j | ⟨j, i⟩)
  · simp only [simplexSimplexHeteroclinicVF_inl]
    exact (contDiff_coord_hier j).comp ((simplexVF_contDiff a).comp superProj_contDiff)
  · simp only [simplexSimplexHeteroclinicVF_inr]
    have hb : ContDiff ℝ m fun x : HierSpace N n ↦ subBumpFn ε j (superProj x) :=
      (subBumpFn_contDiff hε j).comp superProj_contDiff
    have hs : ContDiff ℝ m fun x : HierSpace N n ↦ simplexVF (α j) (subProj x j) i :=
      (contDiff_coord_hier i).comp ((simplexVF_contDiff (α j)).comp (subProj_contDiff j))
    have hx : ContDiff ℝ m fun x : HierSpace N n ↦ x (Sum.inr ⟨j, i⟩) :=
      contDiff_coord_hier (Sum.inr (⟨j, i⟩ : Σ j : Fin N, Fin (n j)))
    exact (hs.mul hb).sub (((contDiff_const.sub hb).mul (contDiff_const.sub hx)).mul hx)

/-- Scalar logistic invariance: if `u'(t) = -(1 - u(t)) * u(t)` on `[t₁, t₂]` with
`0 ≤ u(t₁) ≤ 1`, then `0 ≤ u(t) ≤ 1` for all `t ∈ [t₁, t₂]`. -/
private lemma logistic_Icc_invariant {u : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hu_cont : ContinuousOn u (Icc t₁ t₂))
    (hu_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (-(1 - u t) * u t) t)
    (ht₁_nonneg : 0 ≤ u t₁) (ht₁_le : u t₁ ≤ 1) :
    ∀ t ∈ Icc t₁ t₂, 0 ≤ u t ∧ u t ≤ 1 := by
  intro t ht
  constructor
  · by_contra hlt
    push Not at hlt
    let S : Set ℝ := {s ∈ Icc t₁ t | 0 ≤ u s}
    have hS_closed : IsClosed S :=
      (hu_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    let tstar := sSup S
    have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨t₁, ⟨le_rfl, ht.1⟩, ht₁_nonneg⟩
      ⟨t, fun _ h ↦ h.1.2⟩
    have hlt_s : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by
      have := heq ▸ hmem.2
      linarith
    have hu0 : u tstar = 0 := by
      refine le_antisymm ?_ hmem.2
      have hsub : Ioc tstar t ⊆ Icc t₁ t := fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
      have hcont : ContinuousWithinAt u (Ioc tstar t) tstar :=
        (hu_cont tstar ⟨hmem.1.1, hmem.1.2.trans ht.2⟩).mono
          ((hsub.trans (Icc_subset_Icc_right ht.2)))
      have _ : (𝓝[Ioc tstar t] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt_s]
        infer_instance
      refine le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      by_contra hpos
      push Not at hpos
      have hmem' : s ∈ S := ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hpos.le⟩
      exact not_le_of_gt hs.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ hmem')
    let J' : Set ℝ := (fun q ↦ tstar + q) ⁻¹' Icc t₁ t₂
    have htstar_mem : tstar ∈ Icc t₁ t₂ := ⟨hmem.1.1, hmem.1.2.trans ht.2⟩
    have hJ'_ord : J'.OrdConnected := ⟨fun a ha b hb x hx ↦
      ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩⟩
    let g : ℝ → ℝ := fun s ↦ -(1 - u s)
    have hg_cont : ContinuousOn (fun q ↦ g (tstar + q)) J' :=
      (continuousOn_const.sub (hu_cont.comp (continuous_const.add continuous_id).continuousOn
        fun _ h ↦ h)).neg
    have hderiv' : ∀ q ∈ J',
        HasDerivAt (fun r ↦ u (tstar + r)) (g (tstar + q) * u (tstar + q)) q := fun q hq ↦ by
      have hc := (hu_deriv (tstar + q) hq).comp q ((hasDerivAt_id' q).const_add tstar)
      simpa [g, Function.comp_def, mul_one] using hc
    have hzero := eq_zero_of_hasDerivAt_eq_mul hJ'_ord (by simpa [J'] using htstar_mem)
      hg_cont hderiv' (by simpa using hu0)
    have ht_mem : t - tstar ∈ J' := by simpa [J'] using ht
    have htz : u t = 0 := by simpa using hzero (t - tstar) ht_mem
    linarith
  · by_contra hgt
    push Not at hgt
    let S : Set ℝ := {s ∈ Icc t₁ t | u s ≤ 1}
    have hS_closed : IsClosed S :=
      (hu_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let tstar := sSup S
    have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨t₁, ⟨le_rfl, ht.1⟩, ht₁_le⟩
      ⟨t, fun _ h ↦ h.1.2⟩
    have hlt_s : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by
      have := heq ▸ hmem.2
      linarith
    have hu1 : u tstar = 1 := by
      refine le_antisymm hmem.2 ?_
      have hsub : Ioc tstar t ⊆ Icc t₁ t := fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
      have hcont : ContinuousWithinAt u (Ioc tstar t) tstar :=
        (hu_cont tstar ⟨hmem.1.1, hmem.1.2.trans ht.2⟩).mono
          ((hsub.trans (Icc_subset_Icc_right ht.2)))
      have _ : (𝓝[Ioc tstar t] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt_s]
        infer_instance
      refine ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      by_contra hlt'
      push Not at hlt'
      have hmem' : s ∈ S := ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hlt'.le⟩
      exact not_le_of_gt hs.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ hmem')
    let J' : Set ℝ := (fun q ↦ tstar + q) ⁻¹' Icc t₁ t₂
    have htstar_mem : tstar ∈ Icc t₁ t₂ := ⟨hmem.1.1, hmem.1.2.trans ht.2⟩
    have hJ'_ord : J'.OrdConnected := ⟨fun a ha b hb x hx ↦
      ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩⟩
    let w : ℝ → ℝ := fun q ↦ 1 - u (tstar + q)
    let g : ℝ → ℝ := fun s ↦ u s
    have hg_cont : ContinuousOn (fun q ↦ g (tstar + q)) J' :=
      hu_cont.comp (continuous_const.add continuous_id).continuousOn fun _ h ↦ h
    have hderiv' : ∀ q ∈ J', HasDerivAt w (g (tstar + q) * w q) q := fun q hq ↦ by
      have hc := (hu_deriv (tstar + q) hq).comp q ((hasDerivAt_id' q).const_add tstar)
      have hc' : HasDerivAt (fun r ↦ 1 - u (tstar + r))
          (-(-(1 - u (tstar + q)) * u (tstar + q))) q := by
        simpa [Function.comp_def, mul_one] using hc.const_sub 1
      refine hc'.congr_deriv ?_
      dsimp only [g, w]
      ring
    have hzero := eq_zero_of_hasDerivAt_eq_mul hJ'_ord (by simpa [J'] using htstar_mem)
      hg_cont hderiv' (by simp [w, hu1])
    have ht_mem : t - tstar ∈ J' := by simpa [J'] using ht
    have htw : 1 - u t = 0 := by simpa [w] using hzero (t - tstar) ht_mem
    linarith

/-- On any interval `[t₁, t₂]` where `subBumpFn ε j (superProj (γ t)) = 0`, the Section 5.2
modified system `simplexSimplexHeteroclinicVF` confines `x^j_i` to `[0, 1]` whenever `x^j_i(t₁) ∈
[0, 1]` (`paper1_revision.tex:870-878`). -/
theorem simplexSimplexHeteroclinicVF_inactive_Icc_invariant {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (α : ∀ j : Fin N, Matrix (Fin (n j)) (Fin (n j)) ℝ)
    (ε : ℝ) {j : Fin N} {i : Fin (n j)}
    {J : Set ℝ} {γ : ℝ → HierSpace N n}
    (hγ : IsIntegralCurve (simplexSimplexHeteroclinicVF a α ε) J γ)
    {t₁ t₂ : ℝ} (hsub : Icc t₁ t₂ ⊆ J)
    (hinact : ∀ t ∈ Icc t₁ t₂, subBumpFn ε j (superProj (γ t)) = 0)
    (ht₁_mem : 0 ≤ γ t₁ (Sum.inr ⟨j, i⟩) ∧ γ t₁ (Sum.inr ⟨j, i⟩) ≤ 1) :
    ∀ t ∈ Icc t₁ t₂, 0 ≤ γ t (Sum.inr ⟨j, i⟩) ∧ γ t (Sum.inr ⟨j, i⟩) ≤ 1 := by
  let u : ℝ → ℝ := fun t ↦ γ t (Sum.inr ⟨j, i⟩)
  have hu_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivAt u (-(1 - u t) * u t) t := by
    intro t ht
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨j, i⟩ : Σ l, Fin (n l)))).hasFDerivAt.comp_hasDerivAt t
      (hγ.2.2.2 t (hsub ht))
    refine hp.congr_deriv ?_
    have hb : subBumpFn ε j (superProj (γ t)) = 0 := hinact t ht
    change simplexSimplexHeteroclinicVF a α ε (γ t) (Sum.inr ⟨j, i⟩) = -(1 - u t) * u t
    rw [simplexSimplexHeteroclinicVF_inr, hb, mul_zero, sub_zero, zero_sub]
    dsimp only [u]
    ring
  have hu_cont : ContinuousOn u (Icc t₁ t₂) := fun t ht ↦
    (hu_deriv t ht).continuousAt.continuousWithinAt
  exact logistic_Icc_invariant hu_cont hu_deriv ht₁_mem.1 ht₁_mem.2

/-- **Extended affine slices (`paper1_revision.tex:877`)**: for `a l l = 0`, `0 < ε ≤ 2`, and any
`0/1`-assignment `c l i ∈ {0, 1}` on inactive blocks `l ≠ k`, points with `X = basisVec k` and
`x^l_i = c l i` (`l ≠ k`) have `0` drift in superstructure and inactive substructure coordinates,
and follow `simplexVF (α k)` in the `k`-th block. -/
theorem simplexSimplexHeteroclinicVF_extSlice_eq {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (k : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l i, c l i = 0 ∨ c l i = 1)
    (y : EuclideanSpace ℝ (Fin (n k))) :
    let x : HierSpace N n := WithLp.toLp 2 fun idx ↦
      match idx with
      | Sum.inl l => if l = k then 1 else 0
      | Sum.inr ⟨l, i⟩ => if h : l = k then y (h ▸ i) else c l i
    simplexSimplexHeteroclinicVF a α ε x =
      WithLp.toLp 2 fun idx ↦
        match idx with
        | Sum.inl _ => 0
        | Sum.inr ⟨l, i⟩ => if h : l = k then simplexVF (α k) y (h ▸ i) else 0 := by
  intro x
  have hsuper : superProj x = basisVec k := by ext l; simp [x]
  ext idx
  rcases idx with l | ⟨l, i⟩
  · rw [simplexSimplexHeteroclinicVF_inl, hsuper, simplexVF_basisVec ha]
    simp
  · by_cases hlk : l = k
    · subst hlk
      have hb1 : subBumpFn ε l (superProj x) = 1 := by
        rw [hsuper, subBumpFn_basisVec_self]
      have hsub : subProj x l = y := by ext m; simp [x]
      have hcoord : x (Sum.inr ⟨l, i⟩) = y i := by simp [x]
      rw [simplexSimplexHeteroclinicVF_inr, hb1, hsub, hcoord]
      simp
    · have hb0 : subBumpFn ε l (superProj x) = 0 := by
        rw [hsuper]
        exact subBumpFn_basisVec_of_ne hε0 hε2 hlk
      have hx_eq : x (Sum.inr ⟨l, i⟩) = c l i := by simp [x, hlk]
      rw [simplexSimplexHeteroclinicVF_inr, hb0, hx_eq]
      rcases hc l i with h0 | h1
      · simp [hlk, h0]
      · simp [hlk, h1]

/-- **Flow invariance of extended slices (`paper1_revision.tex:877`)**: under
`simplexSimplexHeteroclinicVF` (`a l l = 0`, `0 < ε ≤ 2`), any maximal trajectory starting with
`X = basisVec k` and `x^l_i = c l i ∈ {0, 1}` for `l ≠ k` keeps `X(t) = basisVec k` and
`x^l_i(t) = c l i` for all `t ∈ J`. -/
theorem simplexSimplexHeteroclinicVF_extSlice_invariant {N : ℕ} {n : Fin N → ℕ}
    {a : Matrix (Fin N) (Fin N) ℝ} (ha : ∀ l, a l l = 0)
    (α : ∀ l : Fin N, Matrix (Fin (n l)) (Fin (n l)) ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (k : Fin N) (c : ∀ l : Fin N, Fin (n l) → ℝ) (hc : ∀ l i, c l i = 0 ∨ c l i = 1) :
    let S : Set (HierSpace N n) :=
      {x | superProj x = basisVec k ∧ ∀ l ≠ k, ∀ i, x (Sum.inr ⟨l, i⟩) = c l i}
    IsFlowInvariant (simplexSimplexHeteroclinicVF a α ε) S := by
  intro S J γ hmax h0 t ht
  classical
  have hsuper_ic : IsIntegralCurve (simplexVF a) J (fun s ↦ superProj (γ s)) := by
    refine ⟨hmax.1.1, hmax.1.2.1, hmax.1.2.2.1, fun s hs ↦ ?_⟩
    have hP : HasDerivAt (fun r ↦ superProj (γ r))
        (superProj (simplexSimplexHeteroclinicVF a α ε (γ s))) s := by
      let L : HierSpace N n →L[ℝ] EuclideanSpace ℝ (Fin N) :=
        LinearMap.toContinuousLinearMap
          { toFun := superProj
            map_add' := fun u v ↦ by ext l; simp
            map_smul' := fun r u ↦ by ext l; simp }
      exact L.hasFDerivAt.comp_hasDerivAt s (hmax.1.2.2.2 s hs)
    refine hP.congr_deriv ?_
    ext l
    rw [superProj_apply, simplexSimplexHeteroclinicVF_inl]
  have hconst : IsIntegralCurve (simplexVF a) univ (fun _ ↦ basisVec k) :=
    (isMaximalIntegralCurve_const (simplexVF_basisVec ha k)).1
  have hsuper_eq : ∀ s ∈ J, superProj (γ s) = basisVec k := fun s hs ↦
    eqOn_inter_of_isIntegralCurve_of_contDiff (simplexVF_contDiff a) hsuper_ic hconst h0.1
      ⟨hs, mem_univ _⟩
  refine ⟨hsuper_eq t ht, fun l hlk i ↦ ?_⟩
  have hcont_γ : ContinuousOn γ J := fun s hs ↦
    (hmax.1.2.2.2 s hs).continuousAt.continuousWithinAt
  have hcoord_deriv : ∀ s ∈ J,
      HasDerivAt (fun r ↦ γ r (Sum.inr ⟨l, i⟩))
        (-(1 - γ s (Sum.inr ⟨l, i⟩)) * γ s (Sum.inr ⟨l, i⟩)) s := fun s hs ↦ by
    have hb0 : subBumpFn ε l (superProj (γ s)) = 0 := by
      rw [hsuper_eq s hs]
      exact subBumpFn_basisVec_of_ne hε0 hε2 hlk
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
      (Sum.inr (⟨l, i⟩ : Σ p, Fin (n p)))).hasFDerivAt.comp_hasDerivAt s
      (hmax.1.2.2.2 s hs)
    refine hd.congr_deriv ?_
    change simplexSimplexHeteroclinicVF a α ε (γ s) (Sum.inr ⟨l, i⟩) =
      -(1 - γ s (Sum.inr ⟨l, i⟩)) * γ s (Sum.inr ⟨l, i⟩)
    rw [simplexSimplexHeteroclinicVF_inr, hb0, mul_zero, sub_zero, zero_sub]
    ring
  rcases hc l i with hc0 | hc1
  · have hg : ContinuousOn (fun s ↦ -(1 - γ s (Sum.inr ⟨l, i⟩))) J :=
      (continuousOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
        (Sum.inr (⟨l, i⟩ : Σ p, Fin (n p)))).continuous.comp_continuousOn hcont_γ)).neg
    have hall := eq_zero_of_hasDerivAt_eq_mul hmax.1.2.1 hmax.1.2.2.1 hg hcoord_deriv
      ((h0.2 l hlk i).trans hc0)
    exact (hall t ht).trans hc0.symm
  · let w : ℝ → ℝ := fun s ↦ 1 - γ s (Sum.inr ⟨l, i⟩)
    have hw_deriv : ∀ s ∈ J, HasDerivAt w (γ s (Sum.inr ⟨l, i⟩) * w s) s := fun s hs ↦ by
      have hd := (hcoord_deriv s hs).const_sub 1
      refine hd.congr_deriv ?_
      dsimp only [w]
      ring
    have hg : ContinuousOn (fun s ↦ γ s (Sum.inr ⟨l, i⟩)) J :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := HierIdx N n)
        (Sum.inr (⟨l, i⟩ : Σ p, Fin (n p)))).continuous.comp_continuousOn hcont_γ
    have hw0 : w 0 = 0 := by simp [w, h0.2 l hlk i, hc1]
    have hall := eq_zero_of_hasDerivAt_eq_mul hmax.1.2.1 hmax.1.2.2.1 hg hw_deriv hw0
    have hwt : 1 - γ t (Sum.inr ⟨l, i⟩) = 0 := hall t ht
    linarith [hc1]

end HeteroclinicModification

end Papers.arxiv_2603_06157
