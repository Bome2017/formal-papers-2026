module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Rainbow Stackings of Edge-Colourings, Uniform Model, and First-Moment Rigidity

Foundational definitions, uniform random edge-colouring model, exact first-moment expectation
identities, free diagonal symmetry action, factorial divisibility of the rainbow-stacking count,
sharp Markov bound, and concrete `[Nontrivial]` witnesses for Sections 1–2 of *The sharp threshold
for rainbow stackings of random edge-colourings* by Hong Liu, Guorui Ma, Yangrui Xiang, and
Zhifei Yan (`rainbow_stacking.tex`).

## Main declarations

- **Complete-graph edges & permutation action**: `CompleteEdge`, `card_completeEdge`,
  `mkCompleteEdge`, `permCompleteEdge`, `permCompleteEdgeEquiv`.
- **Edge-colourings, stackings & rainbow predicates**: `Stacking`, `card_edgeColoringSpace`,
  `card_stacking`, `IsRainbowStacking`, `instDecidableIsRainbowStacking`, `HasRainbowStacking`,
  `instDecidableHasRainbowStacking`, `rainbowStackingIndicator`, `rainbowStackingCount`,
  `rainbowStackingCount_eq_card_filter`, `hasRainbowStacking_iff_rainbowStackingCount_pos`.
- **Threshold parameters & expected single-stacking probability**: `edgeCount`, `logFact`,
  `logFact_pos`, `entropyThreshold`, `entropyThreshold_pos`, `thresholdConst`,
  `criticalThreshold`, `expectedStackingProb`, `descFactorial_div_pow_eq_prod_sub_div`.
- **Uniform probability space & first-moment identities**: `uniformEdgeColoringMeasure`,
  `instIsFiniteMeasureUniformEdgeColoringMeasure`,
  `instIsProbabilityMeasureUniformEdgeColoringMeasure`, `rainbowStackingProb`,
  `rainbowStackingProb_eq_card_div`, `rainbowColoringEquiv`, `card_filter_isRainbowStacking`,
  `measureReal_isRainbowStacking`, `integral_rainbowStackingIndicator`,
  `integral_rainbowStackingCount`.
- **Diagonal symmetry, factorial divisibility & sharp Markov inequality**: `diagShift`,
  `diagShift_inj_left`, `isRainbowStacking_diagShift`, `rainbowStackingIndicator_diagShift`,
  `diagSliceEquiv`, `rainbowStackingCount_succ_layers`, `factorial_dvd_rainbowStackingCount`,
  `factorial_le_rainbowStackingCount_of_hasRainbowStacking`,
  `rainbowStackingProb_eq_prob_ge_factorial`, `rainbowStackingProb_le_integral_div_factorial`,
  `integral_rainbowStackingCount_div_factorial`,
  `rainbowStackingProb_le_pow_mul_expectedStackingProb`.
- **`[Nontrivial]` witnesses**: `nontrivial_edgeColoring_of_two_le`, `witnessPosColoring`,
  `rainbowStackingCount_witnessPosColoring`, `witnessNegColoring`,
  `rainbowStackingCount_witnessNegColoring`, `witnessSingleLayerColoring`,
  `rainbowStackingCount_witnessSingleLayerColoring`, `witnessSharpTwoLayerColoring`,
  `rainbowStackingCount_witnessSharpTwoLayerColoring`.

## Source correspondence

- Section 1 (`\label{thm:main_stacking}`, lines 165–205): definition of rainbow stackings of $m$
  edge-colourings of $K_n$, random $r$-edge-colouring probability model, and critical threshold
  $r_0(n) = R_n + c_m$ (`criticalThreshold`).
- Section 2 (`\label{sec:first_moment}`, lines 210–237): parameters $N, L, R_n, c_m$
  (`edgeCount`, `logFact`, `entropyThreshold`, `thresholdConst`), indicators $Z_\sigma$ and count
  $Z$ (`rainbowStackingIndicator`, `rainbowStackingCount`), single-stacking and total expectations
  `\label{eq:EZ_sigma}` (`integral_rainbowStackingIndicator`) and `\label{eq:EZ_total}`
  (`integral_rainbowStackingCount`), free diagonal $\mathfrak{S}_n$-action (`diagShift`),
  $n! \mid Z$ (`factorial_dvd_rainbowStackingCount`), and sharp Markov inequality
  `\label{eq:markov_sharp}` (`rainbowStackingProb_eq_prob_ge_factorial`,
  `rainbowStackingProb_le_integral_div_factorial`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_31376

/-! ### 1. Complete-Graph Edges and Vertex-Permutation Action -/

section CompleteEdge

/-- Edge type of the complete simple graph $K_n$ on `Fin n`, canonically representing
$\binom{[n]}{2}$ as `(⊤ : SimpleGraph (Fin n)).edgeSet`. -/
abbrev CompleteEdge (n : ℕ) : Type := (⊤ : SimpleGraph (Fin n)).edgeSet

/-- The edge set of $K_n$ has cardinality $\binom{n}{2}$. -/
theorem card_completeEdge (n : ℕ) :
    Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet = n.choose 2 := by
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

/-- For $n \le 1$, the complete graph $K_n$ has no edges. -/
theorem isEmpty_completeEdge_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsEmpty (⊤ : SimpleGraph (Fin n)).edgeSet := by
  rw [← Fintype.card_eq_zero_iff, card_completeEdge]
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- For $2 \le n$, the complete graph $K_n$ has at least one edge. -/
theorem nonempty_completeEdge_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (⊤ : SimpleGraph (Fin n)).edgeSet := by
  rw [← Fintype.card_pos_iff, card_completeEdge]
  exact Nat.choose_pos hn

/-- Constructs the undirected edge $\{u, v\}$ in `(⊤ : SimpleGraph (Fin n)).edgeSet` from distinct
vertices `u ≠ v` in `Fin n`. -/
def mkCompleteEdge {n : ℕ} (u v : Fin n) (huv : u ≠ v) : (⊤ : SimpleGraph (Fin n)).edgeSet :=
  ⟨s(u, v), by simp [huv]⟩

theorem mkCompleteEdge_def {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    mkCompleteEdge u v huv = ⟨s(u, v), by simp [huv]⟩ := by rfl

@[simp, grind =]
theorem val_mkCompleteEdge {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    (mkCompleteEdge u v huv).1 = s(u, v) := by rfl

/-- Symmetry of the undirected edge constructor `mkCompleteEdge`. -/
theorem mkCompleteEdge_comm {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    mkCompleteEdge u v huv = mkCompleteEdge v u huv.symm :=
  Subtype.ext Sym2.eq_swap

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin n)` on an edge of $K_n$ by mapping both
endpoints via `Sym2.map σ`. -/
def permCompleteEdge {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) : (⊤ : SimpleGraph (Fin n)).edgeSet :=
  ⟨Sym2.map σ e.1, by
    have he : ¬ e.1.IsDiag := by simpa [SimpleGraph.edgeSet_top] using e.2
    simpa [SimpleGraph.edgeSet_top, Sym2.isDiag_map σ.injective] using he⟩

theorem permCompleteEdge_def {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permCompleteEdge σ e =
      ⟨Sym2.map σ e.1, by
        have he : ¬ e.1.IsDiag := by simpa [SimpleGraph.edgeSet_top] using e.2
        simpa [SimpleGraph.edgeSet_top, Sym2.isDiag_map σ.injective] using he⟩ := by rfl

@[simp, grind =]
theorem val_permCompleteEdge {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (permCompleteEdge σ e).1 = Sym2.map σ e.1 := by rfl

@[simp, grind =]
theorem permCompleteEdge_mkCompleteEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) {u v : Fin n}
    (huv : u ≠ v) :
    permCompleteEdge σ (mkCompleteEdge u v huv) =
      mkCompleteEdge (σ u) (σ v) (σ.injective.ne huv) := by
  ext; simp

@[simp, grind =]
theorem permCompleteEdge_one {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permCompleteEdge (1 : Equiv.Perm (Fin n)) e = e := by
  ext; simp

@[simp, grind =]
theorem permCompleteEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permCompleteEdge (σ * τ) e = permCompleteEdge σ (permCompleteEdge τ e) := by
  ext; simp [Equiv.Perm.coe_mul, Sym2.map_map]

@[simp, grind =]
theorem permCompleteEdge_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permCompleteEdge σ⁻¹ (permCompleteEdge σ e) = e := by
  rw [← permCompleteEdge_mul, inv_mul_cancel, permCompleteEdge_one]

@[simp, grind =]
theorem permCompleteEdge_apply_inv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permCompleteEdge σ (permCompleteEdge σ⁻¹ e) = e := by
  rw [← permCompleteEdge_mul, mul_inv_cancel, permCompleteEdge_one]

/-- `permCompleteEdge σ` as a self-equivalence of `(⊤ : SimpleGraph (Fin n)).edgeSet`. -/
def permCompleteEdgeEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).edgeSet ≃ (⊤ : SimpleGraph (Fin n)).edgeSet where
  toFun := permCompleteEdge σ
  invFun := permCompleteEdge σ⁻¹
  left_inv := permCompleteEdge_inv_apply σ
  right_inv := permCompleteEdge_apply_inv σ

theorem permCompleteEdgeEquiv_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permCompleteEdgeEquiv σ =
      ⟨permCompleteEdge σ, permCompleteEdge σ⁻¹,
        permCompleteEdge_inv_apply σ, permCompleteEdge_apply_inv σ⟩ := by rfl

@[simp, grind =]
theorem permCompleteEdgeEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permCompleteEdgeEquiv σ e = permCompleteEdge σ e := by rfl

@[simp, grind =]
theorem permCompleteEdgeEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permCompleteEdgeEquiv σ).symm = permCompleteEdgeEquiv σ⁻¹ := by rfl

theorem permCompleteEdgeEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (permCompleteEdgeEquiv σ).symm e = permCompleteEdge σ⁻¹ e := by rfl

@[simp, grind =]
theorem permCompleteEdgeEquiv_one {n : ℕ} :
    permCompleteEdgeEquiv (1 : Equiv.Perm (Fin n)) = Equiv.refl _ := by
  ext e; simp

theorem permCompleteEdgeEquiv_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permCompleteEdgeEquiv (σ * τ) = (permCompleteEdgeEquiv τ).trans (permCompleteEdgeEquiv σ) := by
  ext e; simp

/-- `permCompleteEdge σ` is injective. -/
theorem permCompleteEdge_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permCompleteEdge σ) :=
  (permCompleteEdgeEquiv σ).injective

/-- `permCompleteEdge σ` is surjective. -/
theorem permCompleteEdge_surjective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Surjective (permCompleteEdge σ) :=
  (permCompleteEdgeEquiv σ).surjective

/-- `permCompleteEdge σ` is bijective. -/
theorem permCompleteEdge_bijective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Bijective (permCompleteEdge σ) :=
  (permCompleteEdgeEquiv σ).bijective

@[simp, grind =]
theorem permCompleteEdge_inj {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet} :
    permCompleteEdge σ e₁ = permCompleteEdge σ e₂ ↔ e₁ = e₂ :=
  (permCompleteEdge_injective σ).eq_iff

theorem permCompleteEdge_eq_iff_eq_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet} :
    permCompleteEdge σ e₁ = e₂ ↔ e₁ = permCompleteEdge σ⁻¹ e₂ :=
  (permCompleteEdgeEquiv σ).eq_symm_apply.symm

end CompleteEdge

/-! ### 2. Edge-Colourings, Stackings, Rainbow Predicate, and Rainbow-Stacking Count -/

section RainbowDefs

/-- An $m$-tuple of vertex permutations of `Fin n` representing a stacking of $m$ copies of
$K_n$. -/
abbrev Stacking (m n : ℕ) : Type := Fin m → Equiv.Perm (Fin n)

/-- The space of $m$-tuples of $r$-edge-colourings of $K_n$ has cardinality
$r^{m \binom{n}{2}}$. -/
theorem card_edgeColoringSpace (m n r : ℕ) :
    Fintype.card (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) = r ^ (m * n.choose 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_completeEdge,
    ← pow_mul, mul_comm]

/-- The space of stackings `Stacking m n` has cardinality $(n!)^m$. -/
theorem card_stacking (m n : ℕ) : Fintype.card (Stacking m n) = n.factorial ^ m := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- A stacking `σ : Fin m → Equiv.Perm (Fin n)` is a *rainbow stacking* of an $m$-tuple of
$r$-edge-colourings `χ` of $K_n$ if at every final edge position `e`, the $m$ superimposed colours
`χ i (permCompleteEdge (σ i)⁻¹ e)` are pairwise distinct. -/
def IsRainbowStacking {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ : Fin m → Equiv.Perm (Fin n)) : Prop :=
  ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
    Function.Injective (fun i : Fin m ↦ χ i (permCompleteEdge (σ i)⁻¹ e))

theorem isRainbowStacking_def {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) (σ : Fin m → Equiv.Perm (Fin n)) :
    IsRainbowStacking χ σ =
      ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
        Function.Injective (fun i : Fin m ↦ χ i (permCompleteEdge (σ i)⁻¹ e)) := by rfl

theorem isRainbowStacking_iff {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} {σ : Fin m → Equiv.Perm (Fin n)} :
    IsRainbowStacking χ σ ↔
      ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
        Function.Injective (fun i : Fin m ↦ χ i (permCompleteEdge (σ i)⁻¹ e)) := by rfl

/-- Explicit pairwise-distinctness reformulation of `IsRainbowStacking χ σ`. -/
theorem isRainbowStacking_iff_forall_ne {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} {σ : Fin m → Equiv.Perm (Fin n)} :
    IsRainbowStacking χ σ ↔
      ∀ (e : (⊤ : SimpleGraph (Fin n)).edgeSet) (i j : Fin m),
        i ≠ j → χ i (permCompleteEdge (σ i)⁻¹ e) ≠ χ j (permCompleteEdge (σ j)⁻¹ e) := by
  simp only [isRainbowStacking_iff, Function.Injective]
  exact ⟨fun h e i j hij hcol ↦ hij (h e hcol), fun h e i j hcol ↦ by
    by_contra hij
    exact h e i j hij hcol⟩

/-- For the identity stacking `1 : Fin m → Equiv.Perm (Fin n)`, `IsRainbowStacking χ 1` holds iff
at every edge `e`, the layer colour assignment `i ↦ χ i e` is injective. -/
theorem isRainbowStacking_one_iff {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} :
    IsRainbowStacking χ 1 ↔
      ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, Function.Injective (fun i : Fin m ↦ χ i e) := by
  simp [isRainbowStacking_iff]

/-- Constructive decidability of `IsRainbowStacking χ σ` via finite quantification over edges and
layers. -/
instance instDecidableIsRainbowStacking {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ : Fin m → Equiv.Perm (Fin n)) : Decidable (IsRainbowStacking χ σ) :=
  decidable_of_iff
    (∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
      Function.Injective (fun i : Fin m ↦ χ i (permCompleteEdge (σ i)⁻¹ e)))
    isRainbowStacking_iff.symm

/-- When $m \le 1$, every stacking is a rainbow stacking. -/
theorem isRainbowStacking_of_layers_le_one {m n r : ℕ} (hm : m ≤ 1)
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ : Fin m → Equiv.Perm (Fin n)) : IsRainbowStacking χ σ := by
  have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 hm
  intro _ _ _ _
  exact Subsingleton.elim _ _

/-- When $n \le 1$, $K_n$ has no edges, so every stacking is vacuously rainbow. -/
theorem isRainbowStacking_of_vertices_le_one {m n r : ℕ} (hn : n ≤ 1)
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ : Fin m → Equiv.Perm (Fin n)) : IsRainbowStacking χ σ := by
  have := isEmpty_completeEdge_of_le_one hn
  exact fun e ↦ isEmptyElim e

/-- When $2 \le n$ and $r < m$, pigeonhole on any edge precludes any rainbow stacking. -/
theorem not_isRainbowStacking_of_palette_lt {m n r : ℕ} (hn : 2 ≤ n) (hr : r < m)
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ : Fin m → Equiv.Perm (Fin n)) : ¬ IsRainbowStacking χ σ := by
  obtain ⟨e⟩ := nonempty_completeEdge_of_two_le hn
  intro h
  have hle := Fintype.card_le_of_injective _ (h e)
  simp only [Fintype.card_fin] at hle
  omega

/-- Post-composing every layer's palette with an injective map `f : Fin r → Fin r'` preserves and
reflects `IsRainbowStacking`. -/
theorem isRainbowStacking_comp_injective {m n r r' : ℕ} {f : Fin r → Fin r'}
    (hf : Function.Injective f) (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ : Fin m → Equiv.Perm (Fin n)) :
    IsRainbowStacking (fun i e ↦ f (χ i e)) σ ↔ IsRainbowStacking χ σ := by
  simp only [isRainbowStacking_iff]
  exact forall_congr' fun _ ↦ ⟨fun h _ _ hij ↦ h (congrArg f hij), fun h ↦ hf.comp h⟩

/-- An $m$-tuple of $r$-edge-colourings `χ` of $K_n$ admits a rainbow stacking if there exists a
vertex-permutation tuple `σ : Fin m → Equiv.Perm (Fin n)` satisfying `IsRainbowStacking χ σ`. -/
def HasRainbowStacking {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) : Prop :=
  ∃ σ : Fin m → Equiv.Perm (Fin n), IsRainbowStacking χ σ

theorem hasRainbowStacking_def {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    HasRainbowStacking χ = ∃ σ : Fin m → Equiv.Perm (Fin n), IsRainbowStacking χ σ := by rfl

theorem hasRainbowStacking_iff {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} :
    HasRainbowStacking χ ↔ ∃ σ : Fin m → Equiv.Perm (Fin n), IsRainbowStacking χ σ := by rfl

/-- Any concrete rainbow stacking `σ` witnesses `HasRainbowStacking χ`. -/
theorem IsRainbowStacking.hasRainbowStacking {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r}
    {σ : Fin m → Equiv.Perm (Fin n)} (h : IsRainbowStacking χ σ) : HasRainbowStacking χ :=
  ⟨σ, h⟩

/-- Constructive decidability of `HasRainbowStacking χ` via finite search over stackings. -/
instance instDecidableHasRainbowStacking {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) : Decidable (HasRainbowStacking χ) :=
  decidable_of_iff (∃ σ : Fin m → Equiv.Perm (Fin n), IsRainbowStacking χ σ)
    hasRainbowStacking_iff.symm

/-- When $m \le 1$, every colouring tuple admits a rainbow stacking. -/
theorem hasRainbowStacking_of_layers_le_one {m n r : ℕ} (hm : m ≤ 1)
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) : HasRainbowStacking χ :=
  ⟨1, isRainbowStacking_of_layers_le_one hm χ 1⟩

/-- When $n \le 1$, every colouring tuple admits a rainbow stacking. -/
theorem hasRainbowStacking_of_vertices_le_one {m n r : ℕ} (hn : n ≤ 1)
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) : HasRainbowStacking χ :=
  ⟨1, isRainbowStacking_of_vertices_le_one hn χ 1⟩

/-- When $2 \le n$ and $r < m$, no colouring tuple admits a rainbow stacking. -/
theorem not_hasRainbowStacking_of_palette_lt {m n r : ℕ} (hn : 2 ≤ n) (hr : r < m)
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) : ¬ HasRainbowStacking χ := by
  rintro ⟨σ, hσ⟩
  exact not_isRainbowStacking_of_palette_lt hn hr χ σ hσ

/-- Post-composing colours with an injection `f : Fin r → Fin r'` preserves and reflects
`HasRainbowStacking`. -/
theorem hasRainbowStacking_comp_injective {m n r r' : ℕ} {f : Fin r → Fin r'}
    (hf : Function.Injective f) (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    HasRainbowStacking (fun i e ↦ f (χ i e)) ↔ HasRainbowStacking χ :=
  exists_congr fun σ ↦ isRainbowStacking_comp_injective hf χ σ

/-- Indicator random variable $Z_\sigma(\chi) \in \{0, 1\}$ of the event that `σ` is a rainbow
stacking of `χ`. -/
def rainbowStackingIndicator {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ : Fin m → Equiv.Perm (Fin n)) : ℕ :=
  if IsRainbowStacking χ σ then 1 else 0

theorem rainbowStackingIndicator_def {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) (σ : Fin m → Equiv.Perm (Fin n)) :
    rainbowStackingIndicator χ σ = if IsRainbowStacking χ σ then 1 else 0 := by rfl

@[simp, grind =]
theorem rainbowStackingIndicator_eq_one_iff {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} {σ : Fin m → Equiv.Perm (Fin n)} :
    rainbowStackingIndicator χ σ = 1 ↔ IsRainbowStacking χ σ := by
  simp [rainbowStackingIndicator_def]

@[simp, grind =]
theorem rainbowStackingIndicator_eq_zero_iff {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} {σ : Fin m → Equiv.Perm (Fin n)} :
    rainbowStackingIndicator χ σ = 0 ↔ ¬ IsRainbowStacking χ σ := by
  simp [rainbowStackingIndicator_def]

theorem rainbowStackingIndicator_of_isRainbowStacking {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} {σ : Fin m → Equiv.Perm (Fin n)}
    (h : IsRainbowStacking χ σ) : rainbowStackingIndicator χ σ = 1 := by
  simp [rainbowStackingIndicator_def, h]

theorem rainbowStackingIndicator_of_not_isRainbowStacking {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} {σ : Fin m → Equiv.Perm (Fin n)}
    (h : ¬ IsRainbowStacking χ σ) : rainbowStackingIndicator χ σ = 0 := by
  simp [rainbowStackingIndicator_def, h]

theorem rainbowStackingIndicator_le_one {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) (σ : Fin m → Equiv.Perm (Fin n)) :
    rainbowStackingIndicator χ σ ≤ 1 := by
  rw [rainbowStackingIndicator_def]; split_ifs <;> omega

@[simp, grind =]
theorem rainbowStackingIndicator_mul_self {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) (σ : Fin m → Equiv.Perm (Fin n)) :
    rainbowStackingIndicator χ σ * rainbowStackingIndicator χ σ = rainbowStackingIndicator χ σ := by
  rw [rainbowStackingIndicator_def]; split_ifs <;> rfl

theorem rainbowStackingIndicator_mul_eq_ite {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (σ τ : Fin m → Equiv.Perm (Fin n)) :
    rainbowStackingIndicator χ σ * rainbowStackingIndicator χ τ =
      if IsRainbowStacking χ σ ∧ IsRainbowStacking χ τ then 1 else 0 := by
  simp only [rainbowStackingIndicator_def]; split_ifs <;> simp_all

/-- Total number $Z(\chi) = \sum_{\sigma \in \mathfrak{S}_n^m} Z_\sigma(\chi)$ of rainbow
stackings of `χ`. -/
def rainbowStackingCount {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) : ℕ :=
  ∑ σ : Fin m → Equiv.Perm (Fin n), rainbowStackingIndicator χ σ

theorem rainbowStackingCount_def {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    rainbowStackingCount χ =
      ∑ σ : Fin m → Equiv.Perm (Fin n), rainbowStackingIndicator χ σ := by rfl

/-- `rainbowStackingCount χ` equals the cardinality of the filtered `Finset` of stackings `σ`
satisfying `IsRainbowStacking χ σ`. -/
theorem rainbowStackingCount_eq_card_filter {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    rainbowStackingCount χ = (Finset.univ.filter (IsRainbowStacking χ)).card := by
  simp [rainbowStackingCount_def, rainbowStackingIndicator_def]

@[simp, grind =]
theorem rainbowStackingCount_eq_zero_iff {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} :
    rainbowStackingCount χ = 0 ↔ ¬ HasRainbowStacking χ := by
  simp [rainbowStackingCount_eq_card_filter, Finset.filter_eq_empty_iff, hasRainbowStacking_iff]

@[simp, grind =]
theorem rainbowStackingCount_pos_iff {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} :
    0 < rainbowStackingCount χ ↔ HasRainbowStacking χ := by
  rw [Nat.pos_iff_ne_zero, Ne, rainbowStackingCount_eq_zero_iff, Classical.not_not]

/-- `HasRainbowStacking χ` holds if and only if the total rainbow-stacking count $Z(\chi)$ is
strictly positive. -/
@[grind =]
theorem hasRainbowStacking_iff_rainbowStackingCount_pos {m n r : ℕ}
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} :
    HasRainbowStacking χ ↔ 0 < rainbowStackingCount χ :=
  rainbowStackingCount_pos_iff.symm

/-- The number of rainbow stackings never exceeds the total number $(n!)^m$ of stackings. -/
theorem rainbowStackingCount_le {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    rainbowStackingCount χ ≤ n.factorial ^ m := by
  rw [rainbowStackingCount_eq_card_filter, ← card_stacking]
  exact Finset.card_filter_le _ _

end RainbowDefs

/-! ### 3. Threshold Parameters and Single-Stacking Expectation Formula -/

section Parameters

/-- Number of edges $N = \binom{n}{2}$ of $K_n$. -/
def edgeCount (n : ℕ) : ℕ := n.choose 2

theorem edgeCount_def (n : ℕ) : edgeCount n = n.choose 2 := by rfl

@[simp, grind =]
theorem edgeCount_zero : edgeCount 0 = 0 := by rfl

@[simp, grind =]
theorem edgeCount_one : edgeCount 1 = 0 := by rfl

/-- For $2 \le n$, $K_n$ has $N = \binom{n}{2} > 0$ edges. -/
theorem edgeCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < edgeCount n :=
  Nat.choose_pos hn

/-- `Fintype.card` of `CompleteEdge n` equals `edgeCount n`. -/
theorem card_completeEdge_eq_edgeCount (n : ℕ) :
    Fintype.card (CompleteEdge n) = edgeCount n :=
  card_completeEdge n

/-- Logarithm $L = \log(n!)$ of the order of $\mathfrak{S}_n$. -/
noncomputable def logFact (n : ℕ) : ℝ := Real.log (n.factorial : ℝ)

theorem logFact_def (n : ℕ) : logFact n = Real.log (n.factorial : ℝ) := by rfl

@[simp, grind =]
theorem logFact_zero : logFact 0 = 0 := by simp [logFact_def]

@[simp, grind =]
theorem logFact_one : logFact 1 = 0 := by simp [logFact_def]

/-- `logFact n` is nonnegative for every `n : ℕ`. -/
theorem logFact_nonneg (n : ℕ) : 0 ≤ logFact n :=
  Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)

/-- For $2 \le n$, $L = \log(n!)$ is strictly positive. -/
theorem logFact_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logFact n := by
  rw [logFact_def]
  apply Real.log_pos
  have hlt : 1 < n.factorial := lt_of_lt_of_le (by decide : 1 < (2 : ℕ).factorial)
    (Nat.factorial_le hn)
  exact_mod_cast hlt

/-- $\exp(\log(n!)) = n!$ for every `n : ℕ`. -/
@[simp, grind =]
theorem exp_logFact (n : ℕ) : Real.exp (logFact n) = (n.factorial : ℝ) :=
  Real.exp_log (Nat.cast_pos.2 (Nat.factorial_pos n))

/-- First-order entropy threshold $R_n = \frac{m \binom{n}{2}}{2 \log(n!)}$. -/
noncomputable def entropyThreshold (m n : ℕ) : ℝ :=
  (m : ℝ) * (edgeCount n : ℝ) / (2 * logFact n)

theorem entropyThreshold_def (m n : ℕ) :
    entropyThreshold m n = (m : ℝ) * (edgeCount n : ℝ) / (2 * logFact n) := by rfl

/-- `entropyThreshold m n` is nonnegative for all `m n : ℕ`. -/
theorem entropyThreshold_nonneg (m n : ℕ) : 0 ≤ entropyThreshold m n := by
  rw [entropyThreshold_def]; positivity [logFact_nonneg n]

/-- For $1 \le m$ and $2 \le n$, the entropy threshold $R_n$ is strictly positive. -/
theorem entropyThreshold_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    0 < entropyThreshold m n := by
  rw [entropyThreshold_def]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hN : (0 : ℝ) < edgeCount n := Nat.cast_pos.2 (edgeCount_pos hn)
  have hL : 0 < logFact n := logFact_pos hn
  positivity

/-- Exact inversion identity $\frac{m N}{2 R_n} = L$ for $1 \le m$ and $2 \le n$. -/
theorem mul_edgeCount_div_two_entropyThreshold {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (m : ℝ) * (edgeCount n : ℝ) / (2 * entropyThreshold m n) = logFact n := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN : (edgeCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (edgeCount_pos hn).ne'
  have hL : logFact n ≠ 0 := (logFact_pos hn).ne'
  rw [entropyThreshold_def]; field_simp

/-- Second-order constant shift $c_m = \frac{2m - 1}{6}$ in the rainbow-stacking threshold. -/
noncomputable def thresholdConst (m : ℕ) : ℝ := (2 * (m : ℝ) - 1) / 6

theorem thresholdConst_def (m : ℕ) : thresholdConst m = (2 * (m : ℝ) - 1) / 6 := by rfl

/-- For $1 \le m$, the constant shift $c_m = \frac{2m - 1}{6}$ is strictly positive. -/
theorem thresholdConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < thresholdConst m := by
  rw [thresholdConst_def]
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  linarith

/-- Critical threshold $r_0(n) = R_n + c_m = \frac{m \binom{n}{2}}{2 \log(n!)} + \frac{2m - 1}{6}$
governing the existence of rainbow stackings. -/
noncomputable def criticalThreshold (m n : ℕ) : ℝ := entropyThreshold m n + thresholdConst m

theorem criticalThreshold_def (m n : ℕ) :
    criticalThreshold m n = entropyThreshold m n + thresholdConst m := by rfl

/-- For $1 \le m$ and $2 \le n$, the critical threshold $r_0(n)$ is strictly positive. -/
theorem criticalThreshold_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    0 < criticalThreshold m n :=
  add_pos (entropyThreshold_pos hm hn) (thresholdConst_pos hm)

/-- Single-stacking rainbow probability formula
$E_{n, m, r} = \left(\prod_{i=1}^{m-1} (1 - i / r)\right)^{\binom{n}{2}}$. -/
noncomputable def expectedStackingProb (n m r : ℕ) : ℝ :=
  (∏ i ∈ Finset.Ico 1 m, (1 - (i : ℝ) / (r : ℝ))) ^ edgeCount n

theorem expectedStackingProb_def (n m r : ℕ) :
    expectedStackingProb n m r =
      (∏ i ∈ Finset.Ico 1 m, (1 - (i : ℝ) / (r : ℝ))) ^ edgeCount n := by rfl

/-- Equivalent product-of-powers form $\prod_{i=1}^{m-1} (1 - i / r)^N$ of $E_{n,m,r}$. -/
theorem expectedStackingProb_eq_prod_pow (n m r : ℕ) :
    expectedStackingProb n m r =
      ∏ i ∈ Finset.Ico 1 m, (1 - (i : ℝ) / (r : ℝ)) ^ edgeCount n := by
  rw [expectedStackingProb_def, Finset.prod_pow]

/-- Ratio identity $\frac{r(r-1)\cdots(r-m+1)}{r^m} = \prod_{i=1}^{m-1} (1 - i/r)$ holding for all
`m : ℕ` and nonzero palette sizes `r`. -/
theorem descFactorial_div_pow_eq_prod_sub_div (m r : ℕ) [NeZero r] :
    (r.descFactorial m : ℝ) / (r : ℝ) ^ m =
      ∏ i ∈ Finset.Ico 1 m, (1 - (i : ℝ) / (r : ℝ)) := by
  have hr0 : 0 < r := NeZero.pos r
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr0.ne'
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases lt_or_ge r m with hlt | hle
  · rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_div]
    symm
    refine Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hr0, hlt⟩) ?_
    rw [div_self hr_ne, sub_self]
  · have hdesc : ∀ k ≤ r, (r.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((r : ℝ) - i) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), Finset.prod_range_succ, mul_comm,
          Nat.cast_sub (by omega)]
    have hrm : (r : ℝ) ^ m = ∏ i ∈ Finset.range m, (r : ℝ) := by simp
    rw [hdesc m hle, hrm, ← Finset.prod_div_distrib]
    have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    simp only [Nat.cast_zero, sub_zero, div_self hr_ne, one_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_div, div_self hr_ne]

/-- For nonzero `r`, `expectedStackingProb n m r` is nonnegative. -/
theorem expectedStackingProb_nonneg (n m r : ℕ) [NeZero r] :
    0 ≤ expectedStackingProb n m r := by
  rw [expectedStackingProb_def, ← descFactorial_div_pow_eq_prod_sub_div]; positivity

/-- When $2 \le n$ and $1 \le r < m$, `expectedStackingProb n m r = 0`. -/
theorem expectedStackingProb_eq_zero_of_lt {n m r : ℕ} [NeZero r] (hn : 2 ≤ n) (hr : r < m) :
    expectedStackingProb n m r = 0 := by
  rw [expectedStackingProb_def, ← descFactorial_div_pow_eq_prod_sub_div,
    Nat.descFactorial_of_lt hr, Nat.cast_zero, zero_div, zero_pow (edgeCount_pos hn).ne']

/-- When $m \le r$ and `r` is nonzero, `expectedStackingProb n m r` is strictly positive. -/
theorem expectedStackingProb_pos_of_le {n m r : ℕ} [NeZero r] (hmr : m ≤ r) :
    0 < expectedStackingProb n m r := by
  rw [expectedStackingProb_def]
  refine pow_pos (Finset.prod_pos fun i hi ↦ ?_) _
  rw [Finset.mem_Ico] at hi
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hir : (i : ℝ) < r := Nat.cast_lt.2 (lt_of_lt_of_le hi.2 hmr)
  exact sub_pos.2 ((div_lt_one hr).2 hir)

end Parameters

/-! ### 4. Uniform Edge-Colouring Probability Model and First-Moment Identities -/

section ProbabilityModel

/-- Uniform probability measure on the finite sample space
`Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r` of $m$ independent uniformly random
$r$-edge-colourings of $K_n$. -/
noncomputable def uniformEdgeColoringMeasure (m n r : ℕ) :
    Measure (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :=
  uniformOn Set.univ

theorem uniformEdgeColoringMeasure_def (m n r : ℕ) :
    uniformEdgeColoringMeasure m n r = uniformOn Set.univ := by rfl

/-- `uniformEdgeColoringMeasure m n r` is either zero (when the sample space is empty) or a
probability measure. -/
instance instIsZeroOrProbabilityMeasureUniformEdgeColoringMeasure (m n r : ℕ) :
    IsZeroOrProbabilityMeasure (uniformEdgeColoringMeasure m n r) := by
  rw [uniformEdgeColoringMeasure_def]; infer_instance

/-- `uniformEdgeColoringMeasure m n r` is unconditionally a finite measure for all `m n r : ℕ`. -/
instance instIsFiniteMeasureUniformEdgeColoringMeasure (m n r : ℕ) :
    IsFiniteMeasure (uniformEdgeColoringMeasure m n r) := by
  rcases eq_zero_or_isProbabilityMeasure (uniformEdgeColoringMeasure m n r) with h0 | hprob
  · rw [h0]; infer_instance
  · infer_instance

/-- For any nonempty palette `[NeZero r]`, `uniformEdgeColoringMeasure m n r` is a probability
measure. -/
instance instIsProbabilityMeasureUniformEdgeColoringMeasure (m n r : ℕ) [NeZero r] :
    IsProbabilityMeasure (uniformEdgeColoringMeasure m n r) := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.1 (NeZero.pos r)
  rw [uniformEdgeColoringMeasure_def]; infer_instance

/-- When $n \le 1$, $K_n$ has no edges, so the sample space is a singleton and
`uniformEdgeColoringMeasure m n r` is a probability measure even when $r = 0$. -/
theorem isProbabilityMeasure_uniformEdgeColoringMeasure_of_vertices_le_one
    (m : ℕ) {n : ℕ} (hn : n ≤ 1) (r : ℕ) :
    IsProbabilityMeasure (uniformEdgeColoringMeasure m n r) := by
  have := isEmpty_completeEdge_of_le_one hn
  have : Nonempty (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) := ⟨fun _ e ↦ isEmptyElim e⟩
  rw [uniformEdgeColoringMeasure_def]; infer_instance

/-- When $1 \le m$, $2 \le n$, and $r = 0$, the sample space of $0$-colourings is empty and
`uniformEdgeColoringMeasure m n 0 = 0`. -/
theorem uniformEdgeColoringMeasure_zero_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    uniformEdgeColoringMeasure m n 0 = 0 := by
  obtain ⟨e⟩ := nonempty_completeEdge_of_two_le hn
  have hEmpty : IsEmpty (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0) :=
    ⟨fun χ ↦ Fin.elim0 (χ ⟨0, hm⟩ e)⟩
  rw [uniformEdgeColoringMeasure_def, Set.univ_eq_empty_iff.2 hEmpty, uniformOn_empty_meas]

/-- Every real-valued function on `Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r` is Bochner
integrable under `uniformEdgeColoringMeasure m n r`. -/
theorem integrable_uniformEdgeColoringMeasure (m n r : ℕ)
    (f : (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) → ℝ) :
    Integrable f (uniformEdgeColoringMeasure m n r) :=
  Integrable.of_finite

/-- Under `[NeZero r]`, the real measure of any event `S` under `uniformEdgeColoringMeasure m n r`
equals the ratio of valid colourings in `S` to $r^{m \binom{n}{2}}$. -/
theorem uniformEdgeColoringMeasure_real_eq_card_div (m n r : ℕ) [NeZero r]
    (S : Set (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)) [DecidablePred (· ∈ S)] :
    (uniformEdgeColoringMeasure m n r).real S =
      ((Finset.univ.filter (· ∈ S)).card : ℝ) / ((r : ℝ) ^ (m * n.choose 2)) := by
  classical
  let F : Finset (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :=
    Finset.univ.filter (· ∈ S)
  have hF : (F : Set (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)) = S := by
    ext χ; simp [F]
  have hrR : ((r : ℝ) ^ (m * n.choose 2)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne r))
  have hrE : ((r : ENNReal) ^ (m * n.choose 2)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne r))
  have hrE_top : ((r : ENNReal) ^ (m * n.choose 2)) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top r)
  change (uniformEdgeColoringMeasure m n r).real S = (F.card : ℝ) / ((r : ℝ) ^ (m * n.choose 2))
  rw [eq_div_iff hrR, ← hF, measureReal_def, uniformEdgeColoringMeasure_def, ← Finset.coe_univ,
    uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, card_edgeColoringSpace,
    Nat.cast_pow, ← Nat.cast_pow (α := ℝ), ← ENNReal.toReal_natCast (r ^ (m * n.choose 2)),
    Nat.cast_pow, ← ENNReal.toReal_mul, ENNReal.div_mul_cancel hrE hrE_top,
    ENNReal.toReal_natCast]

/-- Under `[NeZero r]`, each singleton colouring tuple has probability mass
$1 / r^{m \binom{n}{2}}$. -/
theorem uniformEdgeColoringMeasure_real_singleton (m n r : ℕ) [NeZero r]
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    (uniformEdgeColoringMeasure m n r).real {χ} = 1 / ((r : ℝ) ^ (m * n.choose 2)) := by
  classical
  rw [uniformEdgeColoringMeasure_real_eq_card_div]
  have hcard :
      (Finset.univ.filter
        (· ∈ ({χ} : Set (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)))).card = 1 := by
    rw [Finset.card_eq_one]; refine ⟨χ, ?_⟩; ext χ'; simp
  rw [hcard, Nat.cast_one]

/-- Under `[NeZero r]`, the Bochner integral with respect to `uniformEdgeColoringMeasure m n r`
equals the finite average over all $r^{m \binom{n}{2}}$ colouring tuples. -/
theorem integral_uniformEdgeColoringMeasure_eq_sum (m n r : ℕ) [NeZero r]
    (f : (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) → ℝ) :
    ∫ χ, f χ ∂uniformEdgeColoringMeasure m n r =
      (∑ χ, f χ) / ((r : ℝ) ^ (m * n.choose 2)) := by
  rw [integral_fintype (integrable_uniformEdgeColoringMeasure m n r f)]
  simp only [uniformEdgeColoringMeasure_real_singleton, smul_eq_mul, one_div]
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- Probability $\mathbb{P}[\exists \sigma,\ \sigma \text{ is a rainbow stacking of } \chi]$ under
`uniformEdgeColoringMeasure m n r`. -/
noncomputable def rainbowStackingProb (m n r : ℕ) : ℝ :=
  (uniformEdgeColoringMeasure m n r).real {χ | HasRainbowStacking χ}

theorem rainbowStackingProb_def (m n r : ℕ) :
    rainbowStackingProb m n r =
      (uniformEdgeColoringMeasure m n r).real {χ | HasRainbowStacking χ} := by rfl

/-- `rainbowStackingProb m n r` is nonnegative for all `m n r : ℕ`. -/
theorem rainbowStackingProb_nonneg (m n r : ℕ) : 0 ≤ rainbowStackingProb m n r :=
  measureReal_nonneg

/-- `rainbowStackingProb m n r ≤ 1` for all `m n r : ℕ`. -/
theorem rainbowStackingProb_le_one (m n r : ℕ) : rainbowStackingProb m n r ≤ 1 := by
  rw [rainbowStackingProb_def]
  rcases eq_zero_or_isProbabilityMeasure (uniformEdgeColoringMeasure m n r) with h0 | hprob
  · simp [h0]
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Complement probability identity
$\mathbb{P}[\mathrm{HasRainbowStacking}] + \mathbb{P}[\neg \mathrm{HasRainbowStacking}] = 1$
for any nonempty palette `[NeZero r]`. -/
theorem rainbowStackingProb_add_compl (m n r : ℕ) [NeZero r] :
    rainbowStackingProb m n r +
      (uniformEdgeColoringMeasure m n r).real {χ | ¬ HasRainbowStacking χ} = 1 := by
  rw [rainbowStackingProb_def]
  have hcompl :
      ({χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r | ¬ HasRainbowStacking χ}) =
        {χ | HasRainbowStacking χ}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  ring

/-- Probability of non-existence equals `1 - rainbowStackingProb m n r` under `[NeZero r]`. -/
theorem measureReal_not_hasRainbowStacking (m n r : ℕ) [NeZero r] :
    (uniformEdgeColoringMeasure m n r).real {χ | ¬ HasRainbowStacking χ} =
      1 - rainbowStackingProb m n r := by
  linarith [rainbowStackingProb_add_compl m n r]

/-- Exact finite counting formula for `rainbowStackingProb m n r` under `[NeZero r]`. -/
theorem rainbowStackingProb_eq_card_div (m n r : ℕ) [NeZero r] :
    rainbowStackingProb m n r =
      ((Finset.univ.filter (HasRainbowStacking (m := m) (n := n) (r := r))).card : ℝ) /
        ((r : ℝ) ^ (m * n.choose 2)) := by
  rw [rainbowStackingProb_def, uniformEdgeColoringMeasure_real_eq_card_div]
  rfl

/-- When $1 \le m$, $2 \le n$, and $r = 0$, `rainbowStackingProb m n 0 = 0`. -/
theorem rainbowStackingProb_zero_palette_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    rainbowStackingProb m n 0 = 0 := by
  rw [rainbowStackingProb_def, uniformEdgeColoringMeasure_zero_of_two_le hm hn,
    measureReal_zero_apply]

/-- Explicit bijection between $r$-edge-colouring tuples `χ` for which a fixed stacking `σ` is
rainbow and functions assigning to each edge position `e` of $K_n$ an injective layer-colouring
`Fin m ↪ Fin r`. -/
def rainbowColoringEquiv {m n r : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r // IsRainbowStacking χ σ} ≃
      ((⊤ : SimpleGraph (Fin n)).edgeSet → (Fin m ↪ Fin r)) where
  toFun hχ e := ⟨fun i ↦ hχ.1 i (permCompleteEdge (σ i)⁻¹ e), hχ.2 e⟩
  invFun f := ⟨fun i e ↦ f (permCompleteEdge (σ i) e) i,
    fun e _ _ hij ↦ (f e).injective (by simpa [permCompleteEdge_apply_inv] using hij)⟩
  left_inv hχ := by ext i e; simp
  right_inv f := by ext e i; simp

@[simp, grind =]
theorem rainbowColoringEquiv_apply {m n r : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (hχ : {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r // IsRainbowStacking χ σ})
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) (i : Fin m) :
    rainbowColoringEquiv σ hχ e i = hχ.1 i (permCompleteEdge (σ i)⁻¹ e) := by rfl

@[simp, grind =]
theorem rainbowColoringEquiv_symm_apply {m n r : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (f : (⊤ : SimpleGraph (Fin n)).edgeSet → (Fin m ↪ Fin r))
    (i : Fin m) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    ((rainbowColoringEquiv σ).symm f).1 i e = f (permCompleteEdge (σ i) e) i := by rfl

/-- For any fixed stacking `σ`, the exact number of $r$-edge-colouring tuples `χ` such that
`IsRainbowStacking χ σ` equals $(r^{\underline{m}})^{\binom{n}{2}}$. -/
theorem card_filter_isRainbowStacking {m n r : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r ↦
      IsRainbowStacking χ σ).card = (r.descFactorial m) ^ edgeCount n := by
  rw [← Fintype.card_subtype, Fintype.card_congr (rainbowColoringEquiv σ), Fintype.card_fun,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, card_completeEdge_eq_edgeCount]

/-- Exact probability $\mathbb{P}[Z_\sigma = 1] = E_{n,m,r}$ that a fixed stacking `σ` is rainbow
under `uniformEdgeColoringMeasure m n r`. -/
theorem measureReal_isRainbowStacking {m n r : ℕ} [NeZero r] (σ : Fin m → Equiv.Perm (Fin n)) :
    (uniformEdgeColoringMeasure m n r).real {χ | IsRainbowStacking χ σ} =
      expectedStackingProb n m r := by
  rw [uniformEdgeColoringMeasure_real_eq_card_div]
  have hfilt :
      (Finset.univ.filter fun χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r ↦
        χ ∈ {χ' | IsRainbowStacking χ' σ}) =
      Finset.univ.filter (fun χ ↦ IsRainbowStacking χ σ) := rfl
  rw [hfilt, card_filter_isRainbowStacking, Nat.cast_pow, ← edgeCount_def, pow_mul, ← div_pow,
    descFactorial_div_pow_eq_prod_sub_div, expectedStackingProb_def]

/-- Single-stacking expectation identity $\mathbb{E}[Z_\sigma] = E_{n,m,r}$ under
`uniformEdgeColoringMeasure m n r`. -/
theorem integral_rainbowStackingIndicator {m n r : ℕ} [NeZero r]
    (σ : Fin m → Equiv.Perm (Fin n)) :
    ∫ χ, (rainbowStackingIndicator χ σ : ℝ) ∂uniformEdgeColoringMeasure m n r =
      expectedStackingProb n m r := by
  have h_ind :
      (fun χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r ↦
        (rainbowStackingIndicator χ σ : ℝ)) =
      Set.indicator {χ | IsRainbowStacking χ σ} (fun _ ↦ (1 : ℝ)) := by
    ext χ; by_cases h : IsRainbowStacking χ σ <;> simp [rainbowStackingIndicator_def, h]
  rw [h_ind, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
    measureReal_isRainbowStacking]

/-- First-moment expectation identity $\mathbb{E}[Z] = (n!)^m E_{n,m,r}$ for the total number of
rainbow stackings under `uniformEdgeColoringMeasure m n r`. -/
theorem integral_rainbowStackingCount (m n r : ℕ) [NeZero r] :
    ∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r =
      (n.factorial : ℝ) ^ m * expectedStackingProb n m r := by
  rw [integral_uniformEdgeColoringMeasure_eq_sum]
  have hsum :
      (∑ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
        (rainbowStackingCount χ : ℝ)) =
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        ∑ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
          (rainbowStackingIndicator χ σ : ℝ) := by
    simp only [rainbowStackingCount_def, Nat.cast_sum]; exact Finset.sum_comm
  rw [hsum, Finset.sum_div]
  simp only [← integral_uniformEdgeColoringMeasure_eq_sum, integral_rainbowStackingIndicator,
    Finset.sum_const, Finset.card_univ, card_stacking, nsmul_eq_mul, Nat.cast_pow]

end ProbabilityModel

/-! ### 5. Diagonal Symmetry Action, Factorial Divisibility, and Sharp Markov Bound -/

section DiagonalSymmetry

/-- Diagonal relabelling action $\tau \sigma = (\tau \sigma_1, \dots, \tau \sigma_m)$ of
$\tau \in \mathfrak{S}_n$ on the space of stackings `Fin m → Equiv.Perm (Fin n)`. -/
def diagShift {m n : ℕ} (τ : Equiv.Perm (Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) : Fin m → Equiv.Perm (Fin n) :=
  fun i ↦ τ * σ i

theorem diagShift_def {m n : ℕ} (τ : Equiv.Perm (Fin n)) (σ : Fin m → Equiv.Perm (Fin n)) :
    diagShift τ σ = fun i ↦ τ * σ i := by rfl

@[simp, grind =]
theorem diagShift_apply {m n : ℕ} (τ : Equiv.Perm (Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) (i : Fin m) :
    diagShift τ σ i = τ * σ i := by rfl

@[simp, grind =]
theorem diagShift_one {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    diagShift (1 : Equiv.Perm (Fin n)) σ = σ := by
  ext i; simp

@[simp, grind =]
theorem diagShift_mul {m n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) :
    diagShift (τ₁ * τ₂) σ = diagShift τ₁ (diagShift τ₂ σ) := by
  ext i; simp [mul_assoc]

@[simp, grind =]
theorem diagShift_inv_diagShift {m n : ℕ} (τ : Equiv.Perm (Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) :
    diagShift τ⁻¹ (diagShift τ σ) = σ := by
  rw [← diagShift_mul, inv_mul_cancel, diagShift_one]

@[simp, grind =]
theorem diagShift_diagShift_inv {m n : ℕ} (τ : Equiv.Perm (Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) :
    diagShift τ (diagShift τ⁻¹ σ) = σ := by
  rw [← diagShift_mul, mul_inv_cancel, diagShift_one]

theorem diagShift_eq_smul {m n : ℕ} (τ : Equiv.Perm (Fin n)) (σ : Fin m → Equiv.Perm (Fin n)) :
    diagShift τ σ = τ • σ := by rfl

/-- `diagShift τ` is injective on stackings for every `τ : Equiv.Perm (Fin n)`. -/
theorem diagShift_injective {m n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Function.Injective (diagShift (m := m) τ) :=
  Function.LeftInverse.injective (diagShift_inv_diagShift τ)

/-- Freeness of the diagonal $\mathfrak{S}_n$-action when $1 \le m$:
`diagShift τ σ = diagShift τ' σ` holds if and only if `τ = τ'`. -/
theorem diagShift_inj_left {m n : ℕ} (hm : 1 ≤ m) (σ : Fin m → Equiv.Perm (Fin n))
    {τ τ' : Equiv.Perm (Fin n)} : diagShift τ σ = diagShift τ' σ ↔ τ = τ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 := congr_fun h ⟨0, hm⟩
  simp only [diagShift_apply] at h0
  exact mul_right_cancel h0

theorem permCompleteEdge_diagShift_inv {m n : ℕ} (τ : Equiv.Perm (Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) (i : Fin m) (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    permCompleteEdge (diagShift τ σ i)⁻¹ e =
      permCompleteEdge (σ i)⁻¹ (permCompleteEdge τ⁻¹ e) := by
  simp [mul_inv_rev]

/-- Rainbow invariance under diagonal relabelling: `diagShift τ σ` is a rainbow stacking of `χ`
if and only if `σ` is. -/
@[simp, grind =]
theorem isRainbowStacking_diagShift {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (τ : Equiv.Perm (Fin n)) (σ : Fin m → Equiv.Perm (Fin n)) :
    IsRainbowStacking χ (diagShift τ σ) ↔ IsRainbowStacking χ σ := by
  simp only [isRainbowStacking_iff, permCompleteEdge_diagShift_inv]
  exact ⟨fun h e ↦ by simpa using h (permCompleteEdge τ e), fun h e ↦ h (permCompleteEdge τ⁻¹ e)⟩

/-- Indicator invariance $Z_{\tau \sigma}(\chi) = Z_\sigma(\chi)$ under diagonal relabelling. -/
@[simp, grind =]
theorem rainbowStackingIndicator_diagShift {m n r : ℕ}
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r)
    (τ : Equiv.Perm (Fin n)) (σ : Fin m → Equiv.Perm (Fin n)) :
    rainbowStackingIndicator χ (diagShift τ σ) = rainbowStackingIndicator χ σ := by
  simp [rainbowStackingIndicator_def]

/-- Slice equivalence decomposing `Fin (k + 1) → Equiv.Perm (Fin n)` into the diagonal group factor
`Equiv.Perm (Fin n)` and normalized relative stackings `Fin k → Equiv.Perm (Fin n)` via
`(τ, ρ) ↦ diagShift τ (Fin.cons 1 ρ)`. -/
def diagSliceEquiv (k n : ℕ) :
    Equiv.Perm (Fin n) × (Fin k → Equiv.Perm (Fin n)) ≃
      (Fin (k + 1) → Equiv.Perm (Fin n)) where
  toFun p := diagShift p.1 (Fin.cons 1 p.2)
  invFun σ := (σ 0, fun j ↦ (σ 0)⁻¹ * σ j.succ)
  left_inv p := by rcases p with ⟨τ, ρ⟩; ext <;> simp
  right_inv σ := by ext i; refine Fin.cases ?_ ?_ i <;> simp

@[simp, grind =]
theorem diagSliceEquiv_apply (k n : ℕ)
    (p : Equiv.Perm (Fin n) × (Fin k → Equiv.Perm (Fin n))) :
    diagSliceEquiv k n p = diagShift p.1 (Fin.cons 1 p.2) := by rfl

@[simp, grind =]
theorem diagSliceEquiv_symm_apply (k n : ℕ) (σ : Fin (k + 1) → Equiv.Perm (Fin n)) :
    (diagSliceEquiv k n).symm σ = (σ 0, fun j ↦ (σ 0)⁻¹ * σ j.succ) := by rfl

/-- Exact orbit-factorization formula factoring $n!$ out of `rainbowStackingCount χ` on $k + 1$
layers by normalizing layer $0$ to the identity permutation. -/
theorem rainbowStackingCount_succ_layers {k n r : ℕ}
    (χ : Fin (k + 1) → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    rainbowStackingCount χ =
      n.factorial * ∑ ρ : Fin k → Equiv.Perm (Fin n),
        rainbowStackingIndicator χ (Fin.cons 1 ρ) := by
  rw [rainbowStackingCount_def, ← Equiv.sum_comp (diagSliceEquiv k n)]
  simp only [Fintype.sum_prod_type, diagSliceEquiv_apply, rainbowStackingIndicator_diagShift,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- For $1 \le m$, the total number $Z(\chi)$ of rainbow stackings is always divisible by $n!$. -/
theorem factorial_dvd_rainbowStackingCount {m n r : ℕ} (hm : 1 ≤ m)
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    n.factorial ∣ rainbowStackingCount χ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm)
  exact ⟨_, rainbowStackingCount_succ_layers χ⟩

/-- Rigidity lower bound: for $1 \le m$, if `χ` admits at least one rainbow stacking, then
$n! \le Z(\chi)$. -/
theorem factorial_le_rainbowStackingCount_of_hasRainbowStacking {m n r : ℕ} (hm : 1 ≤ m)
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} (h : HasRainbowStacking χ) :
    n.factorial ≤ rainbowStackingCount χ :=
  Nat.le_of_dvd (rainbowStackingCount_pos_iff.2 h) (factorial_dvd_rainbowStackingCount hm χ)

/-- For $1 \le m$, `HasRainbowStacking χ` holds if and only if $n! \le Z(\chi)$. -/
theorem hasRainbowStacking_iff_factorial_le_rainbowStackingCount {m n r : ℕ} (hm : 1 ≤ m)
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r} :
    HasRainbowStacking χ ↔ n.factorial ≤ rainbowStackingCount χ :=
  ⟨factorial_le_rainbowStackingCount_of_hasRainbowStacking hm,
    fun h ↦ rainbowStackingCount_pos_iff.1 (lt_of_lt_of_le (Nat.factorial_pos n) h)⟩

/-- Set-level identity $\{Z > 0\} = \{Z \ge n!\}$ for $1 \le m$. -/
theorem setOf_hasRainbowStacking_eq_setOf_factorial_le {m n r : ℕ} (hm : 1 ≤ m) :
    {χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r | HasRainbowStacking χ} =
      {χ | n.factorial ≤ rainbowStackingCount χ} := by
  ext χ; exact hasRainbowStacking_iff_factorial_le_rainbowStackingCount hm

/-- Equality $\mathbb{P}[Z > 0] = \mathbb{P}[Z \ge n!]$ of rainbow-stacking existence probability
and the event $Z \ge n!$ for $1 \le m$. -/
theorem rainbowStackingProb_eq_prob_ge_factorial {m n : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    rainbowStackingProb m n r =
      (uniformEdgeColoringMeasure m n r).real {χ | n.factorial ≤ rainbowStackingCount χ} := by
  rw [rainbowStackingProb_def, setOf_hasRainbowStacking_eq_setOf_factorial_le hm]

/-- Sharp Markov inequality $\mathbb{P}[Z > 0] \le \frac{\mathbb{E}[Z]}{n!}$ exploiting
$n!$-divisibility of $Z$ for $1 \le m$. -/
theorem rainbowStackingProb_le_integral_div_factorial {m n r : ℕ} (hm : 1 ≤ m) :
    rainbowStackingProb m n r ≤
      (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r) /
        (n.factorial : ℝ) := by
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  rw [le_div_iff₀ hfact_pos, mul_comm, rainbowStackingProb_def]
  have hpointwise :
      ∀ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
        Set.indicator {χ' | HasRainbowStacking χ'} (fun _ ↦ (n.factorial : ℝ)) χ ≤
          (rainbowStackingCount χ : ℝ) := by
    intro χ
    by_cases hχ : HasRainbowStacking χ
    · rw [Set.indicator_of_mem hχ]
      exact_mod_cast factorial_le_rainbowStackingCount_of_hasRainbowStacking hm hχ
    · rw [Set.indicator_of_notMem hχ]; positivity
  calc
    (n.factorial : ℝ) * (uniformEdgeColoringMeasure m n r).real {χ | HasRainbowStacking χ} =
        ∫ χ, Set.indicator {χ' | HasRainbowStacking χ'} (fun _ ↦ (n.factorial : ℝ)) χ
          ∂uniformEdgeColoringMeasure m n r := by
      rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
    _ ≤ ∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r :=
      integral_mono (integrable_uniformEdgeColoringMeasure m n r _)
        (integrable_uniformEdgeColoringMeasure m n r _) hpointwise

/-- Exact scaled first moment $\frac{\mathbb{E}[Z]}{n!} = (n!)^{m-1} E_{n,m,r}$ for $1 \le m$ and
`[NeZero r]`. -/
theorem integral_rainbowStackingCount_div_factorial {m n r : ℕ} (hm : 1 ≤ m) [NeZero r] :
    (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r) /
        (n.factorial : ℝ) =
      (n.factorial : ℝ) ^ (m - 1) * expectedStackingProb n m r := by
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos n).ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm)
  rw [integral_rainbowStackingCount, pow_succ, Nat.succ_sub_one]; field_simp

/-- Explicit sharp first-moment upper bound
$\mathbb{P}[Z > 0] \le (n!)^{m-1} E_{n,m,r}$ for $1 \le m$ and `[NeZero r]`. -/
theorem rainbowStackingProb_le_pow_mul_expectedStackingProb {m n r : ℕ} (hm : 1 ≤ m) [NeZero r] :
    rainbowStackingProb m n r ≤
      (n.factorial : ℝ) ^ (m - 1) * expectedStackingProb n m r :=
  (rainbowStackingProb_le_integral_div_factorial hm).trans_eq
    (integral_rainbowStackingCount_div_factorial hm)

end DiagonalSymmetry

/-! ### 6. `[Nontrivial]` Positive, Negative, and Sharp-Rigidity Witnesses -/

section Witnesses

/-- Whenever $1 \le m$, $2 \le n$, and $2 \le r$, the edge-colouring space
`Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r` is `[Nontrivial]`. -/
theorem nontrivial_edgeColoring_of_two_le {m n r : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    Nontrivial (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) := by
  refine ⟨fun _ _ ↦ ⟨0, by omega⟩, fun _ _ ↦ ⟨1, by omega⟩, fun h ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_completeEdge_of_two_le hn
  have h01 := congr_fun (congr_fun h ⟨0, hm⟩) e
  simp at h01

/-- Concrete positive witness on $K_3$ with $m = 2$ layers and $r = 2$ colours: layer $0$ is
monochromatic of colour $0$ and layer $1$ is monochromatic of colour $1$. -/
def witnessPosColoring : Fin 2 → (⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 2 := fun i _ ↦ i

/-- Every stacking of `witnessPosColoring` is rainbow, so `HasRainbowStacking witnessPosColoring`
holds. -/
theorem hasRainbowStacking_witnessPosColoring : HasRainbowStacking witnessPosColoring :=
  ⟨1, fun _ _ _ hij ↦ by simpa [witnessPosColoring] using hij⟩

/-- All $(3!)^2 = 36$ stackings of `witnessPosColoring` are rainbow stackings. -/
theorem rainbowStackingCount_witnessPosColoring :
    rainbowStackingCount witnessPosColoring = 36 := by
  have hall : ∀ σ : Fin 2 → Equiv.Perm (Fin 3), IsRainbowStacking witnessPosColoring σ :=
    fun _ _ _ _ hij ↦ by simpa [witnessPosColoring] using hij
  rw [rainbowStackingCount_eq_card_filter, Finset.filter_true_of_mem (fun σ _ ↦ hall σ),
    Finset.card_univ, card_stacking]
  norm_num

/-- Concrete negative witness on $K_3$ with $m = 2$ layers and $r = 2$ colours: both layers assign
colour $0$ to every edge. -/
def witnessNegColoring : Fin 2 → (⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 2 := fun _ _ ↦ 0

/-- `witnessNegColoring` admits no rainbow stacking on $K_3$. -/
theorem not_hasRainbowStacking_witnessNegColoring : ¬ HasRainbowStacking witnessNegColoring := by
  rintro ⟨σ, hσ⟩
  have he := hσ (mkCompleteEdge 0 1 (by decide))
  exact absurd (he (by simp [witnessNegColoring]) : (0 : Fin 2) = 1) (by decide)

/-- `rainbowStackingCount witnessNegColoring = 0`. -/
theorem rainbowStackingCount_witnessNegColoring :
    rainbowStackingCount witnessNegColoring = 0 :=
  rainbowStackingCount_eq_zero_iff.2 not_hasRainbowStacking_witnessNegColoring

/-- Both existence and non-existence of rainbow stackings occur on the `[Nontrivial]` 2-layer,
2-colour $K_3$ colouring space. -/
theorem exists_pos_and_neg_witness_two_three_two :
    (∃ χ : Fin 2 → (⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 2, HasRainbowStacking χ) ∧
      (∃ χ : Fin 2 → (⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 2, ¬ HasRainbowStacking χ) :=
  ⟨⟨witnessPosColoring, hasRainbowStacking_witnessPosColoring⟩,
    ⟨witnessNegColoring, not_hasRainbowStacking_witnessNegColoring⟩⟩

/-- Single-layer witness on $K_3$ with $r = 2$ achieving `rainbowStackingCount = 6 = 3!`. -/
def witnessSingleLayerColoring : Fin 1 → (⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 2 := fun _ _ ↦ 0

/-- `witnessSingleLayerColoring` has exact rainbow-stacking count $3! = 6$. -/
theorem rainbowStackingCount_witnessSingleLayerColoring :
    rainbowStackingCount witnessSingleLayerColoring = 6 := by
  rw [rainbowStackingCount_eq_card_filter,
    Finset.filter_true_of_mem (fun σ _ ↦
      isRainbowStacking_of_layers_le_one le_rfl witnessSingleLayerColoring σ),
    Finset.card_univ, card_stacking]
  norm_num

private def asymmetricSixAdj (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 1 && v == 5) || (u == 5 && v == 1)

private lemma asymmetricSixAdj_symm (u v : Fin 6) :
    asymmetricSixAdj u v = asymmetricSixAdj v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma asymmetricSixAdj_irrefl (u : Fin 6) :
    asymmetricSixAdj u u = false := by
  fin_cases u <;> rfl

private def asymmetricSixEdgeMem (e : (⊤ : SimpleGraph (Fin 6)).edgeSet) : Bool :=
  Sym2.lift ⟨asymmetricSixAdj, asymmetricSixAdj_symm⟩ e.1

private def asymmetricSixDeg (u : Fin 6) : ℕ :=
  ∑ v : Fin 6, if asymmetricSixAdj u v then 1 else 0

private def asymmetricSixDegTable : Fin 6 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 2
  | 4 => 1
  | 5 => 1

private lemma asymmetricSixDeg_eq_table (u : Fin 6) :
    asymmetricSixDeg u = asymmetricSixDegTable u := by
  fin_cases u <;> decide

private lemma asymmetricSixDegTable_preserve (ρ : Equiv.Perm (Fin 6))
    (h : ∀ u v : Fin 6, asymmetricSixAdj (ρ u) (ρ v) = asymmetricSixAdj u v) (u : Fin 6) :
    asymmetricSixDegTable (ρ u) = asymmetricSixDegTable u := by
  rw [← asymmetricSixDeg_eq_table, ← asymmetricSixDeg_eq_table]
  simp only [asymmetricSixDeg]
  rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [h u v]

private lemma eq_one_of_asymmetricSixAdj_preserve (ρ : Equiv.Perm (Fin 6))
    (h : ∀ u v : Fin 6, asymmetricSixAdj (ρ u) (ρ v) = asymmetricSixAdj u v) : ρ = 1 := by
  have hdeg := asymmetricSixDegTable_preserve ρ h
  have hd4 : ρ 4 = 4 ∨ ρ 4 = 5 := by
    have := hdeg 4; generalize ρ 4 = x at this ⊢; fin_cases x <;> simp_all [asymmetricSixDegTable]
  have h4 : ρ 4 = 4 := by
    rcases hd4 with h4 | h5
    · exact h4
    · exfalso
      have hadj : asymmetricSixAdj 5 (ρ 3) = true := by
        simpa [h5] using (h 4 3).trans (by rfl)
      have hr3 : ρ 3 = 1 := by
        generalize ρ 3 = y at hadj ⊢; fin_cases y <;> simp_all [asymmetricSixAdj]
      have hd3 := hdeg 3
      rw [hr3] at hd3
      exact absurd hd3 (by decide)
  have h3 : ρ 3 = 3 := by
    have hadj : asymmetricSixAdj 4 (ρ 3) = true := by simpa [h4] using (h 4 3).trans (by rfl)
    generalize ρ 3 = y at hadj ⊢; fin_cases y <;> simp_all [asymmetricSixAdj]
  have h5 : ρ 5 = 5 := by
    have hd5 : ρ 5 = 4 ∨ ρ 5 = 5 := by
      have := hdeg 5; generalize ρ 5 = x at this ⊢; fin_cases x <;> simp_all [asymmetricSixDegTable]
    rcases hd5 with h54 | h55
    · exact absurd (ρ.injective (h54.trans h4.symm)) (by decide)
    · exact h55
  have h1 : ρ 1 = 1 := by
    have hadj : asymmetricSixAdj 5 (ρ 1) = true := by simpa [h5] using (h 5 1).trans (by rfl)
    generalize ρ 1 = y at hadj ⊢; fin_cases y <;> simp_all [asymmetricSixAdj]
  have h2 : ρ 2 = 2 := by
    have hd2 : ρ 2 = 1 ∨ ρ 2 = 2 := by
      have := hdeg 2; generalize ρ 2 = x at this ⊢; fin_cases x <;> simp_all [asymmetricSixDegTable]
    rcases hd2 with h21 | h22
    · exact absurd (ρ.injective (h21.trans h1.symm)) (by decide)
    · exact h22
  have h0 : ρ 0 = 0 := by
    have hd0 : ρ 0 = 0 ∨ ρ 0 = 3 := by
      have := hdeg 0; generalize ρ 0 = x at this ⊢; fin_cases x <;> simp_all [asymmetricSixDegTable]
    rcases hd0 with h00 | h03
    · exact h00
    · exact absurd (ρ.injective (h03.trans h3.symm)) (by decide)
  apply Equiv.ext
  intro x; fin_cases x
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- Two-layer 2-edge-colouring of $K_6$ built from the minimal 6-vertex asymmetric graph (layer $0$
is its indicator, layer $1$ is the indicator of its complement), achieving the sharp single-orbit
rigidity bound $Z(\chi) = 6!$ with $m = 2 \ge 2$. -/
def witnessSharpTwoLayerColoring : Fin 2 → (⊤ : SimpleGraph (Fin 6)).edgeSet → Fin 2 :=
  fun i e ↦
    if i = 0 then
      if asymmetricSixEdgeMem e then 1 else 0
    else
      if asymmetricSixEdgeMem e then 0 else 1

private lemma isRainbowStacking_witnessSharpTwoLayerColoring_cons_iff
    (ρ : Equiv.Perm (Fin 6)) :
    IsRainbowStacking witnessSharpTwoLayerColoring (Fin.cons 1 (fun _ : Fin 1 ↦ ρ)) ↔ ρ = 1 := by
  constructor
  · intro h
    refine eq_one_of_asymmetricSixAdj_preserve ρ fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [asymmetricSixAdj_irrefl]
    · have he := h (mkCompleteEdge (ρ u) (ρ v) (ρ.injective.ne huv))
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hne :
          witnessSharpTwoLayerColoring 0 (mkCompleteEdge (ρ u) (ρ v) (ρ.injective.ne huv)) ≠
            witnessSharpTwoLayerColoring 1 (mkCompleteEdge u v huv) := by
        intro hcol
        refine h01 (@he 0 1 ?_)
        simpa [permCompleteEdge_mkCompleteEdge] using hcol
      simp only [witnessSharpTwoLayerColoring, ↓reduceIte, Fin.one_eq_zero_iff,
        asymmetricSixEdgeMem, val_mkCompleteEdge, Sym2.lift_mk] at hne
      cases hA : asymmetricSixAdj (ρ u) (ρ v) <;> cases hB : asymmetricSixAdj u v <;> simp_all
  · rintro rfl
    intro e i j hij
    let σ₀ : Fin 2 → Equiv.Perm (Fin 6) := Fin.cons 1 (fun _ : Fin 1 ↦ 1)
    have h01 :
        witnessSharpTwoLayerColoring 0 (permCompleteEdge (σ₀ 0)⁻¹ e) ≠
          witnessSharpTwoLayerColoring 1 (permCompleteEdge (σ₀ 1)⁻¹ e) := by
      simp only [σ₀, Fin.cons_zero, inv_one, permCompleteEdge_one, Fin.cons_one,
        witnessSharpTwoLayerColoring, ↓reduceIte, Fin.one_eq_zero_iff]
      cases asymmetricSixEdgeMem e <;> decide
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h01 hij)
    · exact False.elim (h01 hij.symm)
    · rfl

/-- `witnessSharpTwoLayerColoring` admits a rainbow stacking on $K_6$. -/
theorem hasRainbowStacking_witnessSharpTwoLayerColoring :
    HasRainbowStacking witnessSharpTwoLayerColoring :=
  ⟨Fin.cons 1 (fun _ ↦ 1), (isRainbowStacking_witnessSharpTwoLayerColoring_cons_iff 1).2 rfl⟩

/-- `witnessSharpTwoLayerColoring` has exact rainbow-stacking count $6! = 720$, proving sharpness
of the lower bound $n! \le Z(\chi)$ for $Z(\chi) > 0$ even when $m = 2$. -/
theorem rainbowStackingCount_witnessSharpTwoLayerColoring :
    rainbowStackingCount witnessSharpTwoLayerColoring = (6 : ℕ).factorial := by
  rw [rainbowStackingCount_succ_layers]
  let e1 : Equiv.Perm (Fin 6) ≃ (Fin 1 → Equiv.Perm (Fin 6)) :=
    { toFun := fun ρ _ ↦ ρ
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
  have hsum :
      (∑ f : Fin 1 → Equiv.Perm (Fin 6),
        rainbowStackingIndicator witnessSharpTwoLayerColoring (Fin.cons 1 f)) = 1 := by
    rw [← Equiv.sum_comp e1]
    simp only [e1, Equiv.coe_fn_mk, rainbowStackingIndicator_def,
      isRainbowStacking_witnessSharpTwoLayerColoring_cons_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [hsum, mul_one]

end Witnesses

end Papers.arxiv_2606_31376
