module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Liu, "Some Eigenvalue Inequalities
   for the Schrödinger Operator on Integer Lattices", arXiv:2601.10523 (v1, 2026-01-15),
   https://arxiv.org/abs/2601.10523. Original paper copyright (c) 2026 Wentao Liu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LatticeSobolev.Green
public import PaperLib.Combinatorics.GraphCurvature.BakryEmery

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Discrete Laplacian, Carré du Champ, Green's Formula, and Lattice Gradient Identities

This module develops the discrete graph calculus and $\mathbb{Z}^n$ lattice identities used in
Section 2 and Section 3 of Wentao Liu, *"Some Eigenvalue Inequalities for the Schrödinger Operator
on Integer Lattices"* (`arXiv:2601.10523v1`), building on `SimpleGraph.intLatticeGraph`
(`PaperLib.Combinatorics.Grid.IntLattice`), `DiscreteBox`
(`PaperLib.Analysis.LatticeSobolev.Green`), and `SimpleGraph.weightedLaplacian` /
`SimpleGraph.gammaBilin` (`PaperLib.Combinatorics.GraphCurvature.BakryEmery`).

## Main declarations

- `Papers.arxiv_2601_10523.graphLaplacian`: normalized graph Laplacian
  $\Delta f(x) = \frac{1}{d_x} \sum_{y \sim x} (f(y) - f(x))$.
- `Papers.arxiv_2601_10523.carreDuChampBilin`, `Papers.arxiv_2601_10523.carreDuChamp`:
  bilinear and diagonal carré du champ operators $\Gamma(f, g)(x)$ and $\Gamma(f)(x)$.
- `Papers.arxiv_2601_10523.carreDuChampBilin_eq_laplacian`,
  `Papers.arxiv_2601_10523.graphLaplacian_mul_eq`: Leibniz identities for $\Gamma(f, g)$ and
  $\Delta(fg)$.
- `Papers.arxiv_2601_10523.closedNeighborFinset`,
  `Papers.arxiv_2601_10523.greens_formula_finset`,
  `Papers.arxiv_2601_10523.greens_formula_tsum`,
  `Papers.arxiv_2601_10523.sum_neg_graphLaplacian_mul_eq_carreDuChampBilin`: discrete Green's
  formula on locally finite graphs for finitely supported functions.
- `Papers.arxiv_2601_10523.coordFun`, `Papers.arxiv_2601_10523.graphLaplacian_coordFun`,
  `Papers.arxiv_2601_10523.carreDuChamp_coordFun`,
  `Papers.arxiv_2601_10523.graphLaplacian_coordFun_sq`: harmonicity of coordinate functions
  $\Delta x_\alpha = 0$ and $\Delta(x_\alpha^2) = 1 / n$ on $\mathbb{Z}^n$.
- `Papers.arxiv_2601_10523.latticeGradEnergy_coord_sum_finset`,
  `Papers.arxiv_2601_10523.latticeGradEnergy_coord_sum_tsum`,
  `Papers.arxiv_2601_10523.sum_carreDuChampBilin_coord_sq_le_finset`,
  `Papers.arxiv_2601_10523.sum_carreDuChampBilin_coord_sq_le_tsum`: coordinate gradient sum
  identity and carré du champ bound on $\mathbb{Z}^n$.

## Source correspondence

- `On_Schodinger_Equation.tex`:
  - Proposition 2.1 (`greens_formula_tsum`, `greens_formula_finset`)
  - Definition 2.2 (`carreDuChampBilin`, `carreDuChamp`, `carreDuChampBilin_eq_laplacian`)
  - Lemma 2.3, eq. (2.3)–(2.4) (`latticeGradEnergy_coord_sum_tsum`,
    `latticeGradEnergy_coord_sum_finset`, `sum_carreDuChampBilin_coord_sq_le_tsum`,
    `sum_carreDuChampBilin_coord_sq_le_finset`)
  - Section 3, eq. (3.2) (`graphLaplacian_coordFun`, `graphLaplacian_coordFun_sq`)

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2601_10523

/-! ### Normalized Discrete Laplacian and Carré du Champ on Locally Finite Graphs -/

section GraphOperators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The normalized discrete graph Laplacian
$\Delta f(x) = \frac{1}{d_x} \sum_{y \sim x} (f(y) - f(x))$ on a locally finite simple graph `G`,
defined as `G.weightedLaplacian (fun _ _ ↦ 1) (fun v ↦ (G.degree v : ℝ))`. -/
noncomputable def graphLaplacian (f : V → ℝ) (x : V) : ℝ :=
  G.weightedLaplacian (fun _ _ ↦ (1 : ℝ)) (fun v ↦ (G.degree v : ℝ)) f x

/-- Definitional unfolding of `graphLaplacian`. -/
lemma graphLaplacian_def (f : V → ℝ) (x : V) :
    graphLaplacian G f x =
      G.weightedLaplacian (fun _ _ ↦ (1 : ℝ)) (fun v ↦ (G.degree v : ℝ)) f x := rfl

/-- Explicit neighbor-sum formula for `graphLaplacian`. -/
lemma graphLaplacian_eq_sum (f : V → ℝ) (x : V) :
    graphLaplacian G f x =
      (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, (f y - f x) := by
  rw [graphLaplacian_def, G.weightedLaplacian_def]
  simp

/-- Multiplying `graphLaplacian G f x` by the vertex degree `G.degree x` clears the normalizing
denominator and yields `∑ y ∈ G.neighborFinset x, (f y - f x)`. -/
lemma graphLaplacian_mul_degree (f : V → ℝ) (x : V) :
    graphLaplacian G f x * (G.degree x : ℝ) = ∑ y ∈ G.neighborFinset x, (f y - f x) := by
  rw [graphLaplacian_eq_sum]
  by_cases hdeg : G.degree x = 0
  · have hnb : G.neighborFinset x = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hdeg]
    simp [hdeg, hnb]
  · have hne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
    rw [mul_comm _ (G.degree x : ℝ), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Linearity of `graphLaplacian` under addition. -/
lemma graphLaplacian_add (f g : V → ℝ) (x : V) :
    graphLaplacian G (fun v ↦ f v + g v) x = graphLaplacian G f x + graphLaplacian G g x := by
  simp only [graphLaplacian_eq_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `graphLaplacian` under subtraction. -/
lemma graphLaplacian_sub (f g : V → ℝ) (x : V) :
    graphLaplacian G (fun v ↦ f v - g v) x = graphLaplacian G f x - graphLaplacian G g x := by
  simp only [graphLaplacian_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `graphLaplacian` under scalar multiplication. -/
lemma graphLaplacian_smul (c : ℝ) (f : V → ℝ) (x : V) :
    graphLaplacian G (fun v ↦ c * f v) x = c * graphLaplacian G f x := by
  simp only [graphLaplacian_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `graphLaplacian` under finite sums. -/
lemma graphLaplacian_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) (x : V) :
    graphLaplacian G (fun v ↦ ∑ i ∈ s, f i v) x = ∑ i ∈ s, graphLaplacian G (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [graphLaplacian_eq_sum]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [graphLaplacian_add, ih]

/-- The bilinear carré du champ operator
$\Gamma(f, g)(x) = \frac{1}{2 d_x} \sum_{y \sim x} (f(y) - f(x))(g(y) - g(x))$. -/
noncomputable def carreDuChampBilin (f g : V → ℝ) (x : V) : ℝ :=
  G.gammaBilin (fun _ _ ↦ (1 : ℝ)) (fun v ↦ (G.degree v : ℝ)) f g x

/-- Definitional unfolding of `carreDuChampBilin`. -/
lemma carreDuChampBilin_def (f g : V → ℝ) (x : V) :
    carreDuChampBilin G f g x =
      G.gammaBilin (fun _ _ ↦ (1 : ℝ)) (fun v ↦ (G.degree v : ℝ)) f g x := rfl

/-- The diagonal carré du champ operator $\Gamma(f)(x) := \Gamma(f, f)(x)$. -/
noncomputable def carreDuChamp (f : V → ℝ) (x : V) : ℝ :=
  G.gamma (fun _ _ ↦ (1 : ℝ)) (fun v ↦ (G.degree v : ℝ)) f x

/-- Definitional unfolding of `carreDuChamp`. -/
lemma carreDuChamp_def (f : V → ℝ) (x : V) :
    carreDuChamp G f x = G.gamma (fun _ _ ↦ (1 : ℝ)) (fun v ↦ (G.degree v : ℝ)) f x := rfl

/-- `carreDuChamp G f x` equals `carreDuChampBilin G f f x`. -/
@[simp]
lemma carreDuChamp_eq_bilin (f : V → ℝ) (x : V) :
    carreDuChamp G f x = carreDuChampBilin G f f x := by
  rw [carreDuChamp_def, carreDuChampBilin_def, G.gamma_def]

/-- Explicit neighbor-sum formula for `carreDuChampBilin`. -/
lemma carreDuChampBilin_eq_sum (f g : V → ℝ) (x : V) :
    carreDuChampBilin G f g x =
      (1 / 2 : ℝ) * (G.degree x : ℝ)⁻¹ *
        ∑ y ∈ G.neighborFinset x, (f y - f x) * (g y - g x) := by
  rw [carreDuChampBilin_def, G.gammaBilin_def]
  simp

/-- Clearing the degree factor in `carreDuChampBilin G f g x * G.degree x`. -/
lemma carreDuChampBilin_mul_degree (f g : V → ℝ) (x : V) :
    carreDuChampBilin G f g x * (G.degree x : ℝ) =
      (1 / 2 : ℝ) * ∑ y ∈ G.neighborFinset x, (f y - f x) * (g y - g x) := by
  rw [carreDuChampBilin_eq_sum]
  by_cases hdeg : G.degree x = 0
  · have hnb : G.neighborFinset x = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hdeg]
    simp [hdeg, hnb]
  · have hne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
    calc (1 / 2 : ℝ) * (G.degree x : ℝ)⁻¹ *
          (∑ y ∈ G.neighborFinset x, (f y - f x) * (g y - g x)) * (G.degree x : ℝ)
        = (1 / 2 : ℝ) * ((G.degree x : ℝ)⁻¹ * (G.degree x : ℝ)) *
            ∑ y ∈ G.neighborFinset x, (f y - f x) * (g y - g x) := by ring
      _ = (1 / 2 : ℝ) * ∑ y ∈ G.neighborFinset x, (f y - f x) * (g y - g x) := by
          rw [inv_mul_cancel₀ hne, mul_one]

/-- Clearing the degree factor in `carreDuChamp G f x * G.degree x`. -/
lemma carreDuChamp_mul_degree (f : V → ℝ) (x : V) :
    carreDuChamp G f x * (G.degree x : ℝ) =
      (1 / 2 : ℝ) * ∑ y ∈ G.neighborFinset x, (f y - f x) ^ 2 := by
  rw [carreDuChamp_eq_bilin, carreDuChampBilin_mul_degree]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Symmetry of the bilinear carré du champ operator. -/
lemma carreDuChampBilin_symm (f g : V → ℝ) (x : V) :
    carreDuChampBilin G f g x = carreDuChampBilin G g f x := by
  simp only [carreDuChampBilin_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Linearity of `carreDuChampBilin` in its second argument under addition. -/
lemma carreDuChampBilin_add_right (f g₁ g₂ : V → ℝ) (x : V) :
    carreDuChampBilin G f (fun v ↦ g₁ v + g₂ v) x =
      carreDuChampBilin G f g₁ x + carreDuChampBilin G f g₂ x := by
  simp only [carreDuChampBilin_eq_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `carreDuChampBilin` in its second argument under subtraction. -/
lemma carreDuChampBilin_sub_right (f g₁ g₂ : V → ℝ) (x : V) :
    carreDuChampBilin G f (fun v ↦ g₁ v - g₂ v) x =
      carreDuChampBilin G f g₁ x - carreDuChampBilin G f g₂ x := by
  simp only [carreDuChampBilin_eq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `carreDuChampBilin` in its second argument under scalar multiplication. -/
lemma carreDuChampBilin_smul_right (f : V → ℝ) (c : ℝ) (g : V → ℝ) (x : V) :
    carreDuChampBilin G f (fun v ↦ c * g v) x = c * carreDuChampBilin G f g x := by
  simp only [carreDuChampBilin_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `carreDuChampBilin` in its second argument under finite sums. -/
lemma carreDuChampBilin_sum_right {ι : Type*} (s : Finset ι) (f : V → ℝ)
    (g : ι → V → ℝ) (x : V) :
    carreDuChampBilin G f (fun v ↦ ∑ i ∈ s, g i v) x =
      ∑ i ∈ s, carreDuChampBilin G f (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [carreDuChampBilin_eq_sum]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [carreDuChampBilin_add_right, ih]

/-- Nonnegativity of the diagonal carré du champ `carreDuChamp`. -/
lemma carreDuChamp_nonneg (f : V → ℝ) (x : V) : 0 ≤ carreDuChamp G f x := by
  rw [carreDuChamp_eq_bilin, carreDuChampBilin_eq_sum]
  refine mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Identity expressing `carreDuChampBilin G f g` in terms of `graphLaplacian`:
$\Gamma(f, g)(x) = \frac{1}{2}(\Delta(fg)(x) - f(x)\Delta g(x) - g(x)\Delta f(x))$. -/
theorem carreDuChampBilin_eq_laplacian (f g : V → ℝ) (x : V) :
    carreDuChampBilin G f g x =
      (1 / 2 : ℝ) * (graphLaplacian G (fun v ↦ f v * g v) x -
        f x * graphLaplacian G g x - g x * graphLaplacian G f x) := by
  rw [carreDuChampBilin_def, graphLaplacian_def, graphLaplacian_def, graphLaplacian_def]
  exact G.gammaBilin_eq_weightedLaplacian_mul_sub
    (fun _ _ ↦ 1) (fun v ↦ (G.degree v : ℝ)) f g x

/-- Discrete Leibniz rule for the Laplacian of a product:
$\Delta(fg)(x) = f(x)\Delta g(x) + g(x)\Delta f(x) + 2\Gamma(f, g)(x)$. -/
theorem graphLaplacian_mul_eq (f g : V → ℝ) (x : V) :
    graphLaplacian G (fun v ↦ f v * g v) x =
      f x * graphLaplacian G g x + g x * graphLaplacian G f x +
        2 * carreDuChampBilin G f g x := by
  rw [carreDuChampBilin_eq_laplacian G f g x]
  ring

end GraphOperators

/-! ### Discrete Green's Formula on Locally Finite Graphs -/

section GreensFormula

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- The $1$-neighborhood `S ∪ S.biUnion (fun v ↦ G.neighborFinset v)` of a finite vertex subset
`S`. -/
def closedNeighborFinset (S : Finset V) : Finset V :=
  S ∪ S.biUnion fun v ↦ G.neighborFinset v

/-- Definitional unfolding of `closedNeighborFinset`. -/
lemma closedNeighborFinset_def (S : Finset V) :
    closedNeighborFinset G S = S ∪ S.biUnion fun v ↦ G.neighborFinset v := rfl

/-- Membership in `closedNeighborFinset G S`. -/
@[simp]
lemma mem_closedNeighborFinset {S : Finset V} {x : V} :
    x ∈ closedNeighborFinset G S ↔ x ∈ S ∨ ∃ y ∈ S, G.Adj y x := by
  simp [closedNeighborFinset_def]

/-- Every element of `S` belongs to `closedNeighborFinset G S`. -/
lemma subset_closedNeighborFinset (S : Finset V) : S ⊆ closedNeighborFinset G S :=
  Finset.subset_union_left

lemma adj_edge_vanishes_outside_closedNeighborFinset {S : Finset V} {f : V → ℝ}
    (hf : ∀ x ∉ S, f x = 0) {x y : V} (hxy : G.Adj x y)
    (hnot : x ∉ closedNeighborFinset G S ∨ y ∉ closedNeighborFinset G S) :
    f y - f x = 0 := by
  rcases hnot with hx | hy
  · have hxS : x ∉ S := fun h ↦ hx (subset_closedNeighborFinset G S h)
    have hyS : y ∉ S := fun h ↦
      hx ((mem_closedNeighborFinset G).mpr (Or.inr ⟨y, h, hxy.symm⟩))
    rw [hf y hyS, hf x hxS, sub_zero]
  · have hyS : y ∉ S := fun h ↦ hy (subset_closedNeighborFinset G S h)
    have hxS : x ∉ S := fun h ↦
      hy ((mem_closedNeighborFinset G).mpr (Or.inr ⟨x, h, hxy⟩))
    rw [hf y hyS, hf x hxS, sub_zero]

lemma graphLaplacian_mul_degree_eq_zero_outside {S : Finset V} {f : V → ℝ}
    (hf : ∀ x ∉ S, f x = 0) {x : V} (hx : x ∉ closedNeighborFinset G S) :
    graphLaplacian G f x * (G.degree x : ℝ) = 0 := by
  rw [graphLaplacian_mul_degree]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  exact adj_edge_vanishes_outside_closedNeighborFinset G hf
    ((G.mem_neighborFinset x y).mp hy) (Or.inl hx)

private lemma sum_neighborFinset_sub_mul_eq_sum_closed [DecidableRel G.Adj]
    {S : Finset V} {f : V → ℝ} (hf : ∀ x ∉ S, f x = 0) (g : V → ℝ) (x : V) :
    (∑ y ∈ G.neighborFinset x, (f y - f x)) * g x =
      ∑ y ∈ closedNeighborFinset G S,
        (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * g x := by
  set B := closedNeighborFinset G S
  rw [Finset.sum_mul]
  have hsub : B.filter (fun y ↦ G.Adj x y) ⊆ G.neighborFinset x := by
    intro y hy
    rw [G.mem_neighborFinset]
    exact (Finset.mem_filter.mp hy).2
  have h1 :
      ∑ y ∈ G.neighborFinset x, (f y - f x) * g x =
        ∑ y ∈ B.filter (fun y ↦ G.Adj x y), (f y - f x) * g x := by
    refine (Finset.sum_subset hsub fun y hy hyB ↦ ?_).symm
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    have hyNotB : y ∉ B := fun h ↦ hyB (Finset.mem_filter.mpr ⟨h, hxy⟩)
    rw [adj_edge_vanishes_outside_closedNeighborFinset G hf hxy (Or.inr hyNotB), zero_mul]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

private lemma sum_closed_neighborFinset_sub_mul_eq_sum_closed [DecidableRel G.Adj]
    {S : Finset V} {f : V → ℝ} (hf : ∀ x ∉ S, f x = 0) (g : V → ℝ) :
    ∑ x ∈ closedNeighborFinset G S,
        graphLaplacian G g x * f x * (G.degree x : ℝ) =
      ∑ x ∈ closedNeighborFinset G S, ∑ y ∈ closedNeighborFinset G S,
        (if G.Adj x y then (1 : ℝ) else 0) * (g y - g x) * f x := by
  set B := closedNeighborFinset G S
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc graphLaplacian G g x * f x * (G.degree x : ℝ)
      = (graphLaplacian G g x * (G.degree x : ℝ)) * f x := by ring
    _ = (∑ y ∈ G.neighborFinset x, (g y - g x)) * f x := by rw [graphLaplacian_mul_degree]
    _ = ∑ y ∈ B, (if G.Adj x y then (1 : ℝ) else 0) * (g y - g x) * f x := by
        by_cases hxS : x ∈ S
        · rw [Finset.sum_mul]
          have heq : G.neighborFinset x = B.filter (fun y ↦ G.Adj x y) := by
            ext y
            simp only [G.mem_neighborFinset, Finset.mem_filter]
            exact ⟨fun hxy ↦ ⟨(mem_closedNeighborFinset G).mpr (Or.inr ⟨x, hxS, hxy⟩), hxy⟩,
              fun h ↦ h.2⟩
          rw [heq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> ring
        · simp [hf x hxS]

/-- Discrete Green's formula over `B = closedNeighborFinset G S` for a function `f` supported
inside `S` and an arbitrary function `g`:
$\sum_{x \in B} (\Delta f)(x) g(x) d_x
  = -\frac{1}{2} \sum_{x \in B} \sum_{y \in B} \mu_{xy}(f(y) - f(x))(g(y) - g(x))
  = \sum_{x \in B} (\Delta g)(x) f(x) d_x$. -/
theorem greens_formula_finset [DecidableRel G.Adj] {S : Finset V} {f g : V → ℝ}
    (hf : ∀ x ∉ S, f x = 0) :
    (∑ x ∈ closedNeighborFinset G S,
        graphLaplacian G f x * g x * (G.degree x : ℝ)) =
      -(1 / 2 : ℝ) * ∑ x ∈ closedNeighborFinset G S, ∑ y ∈ closedNeighborFinset G S,
        (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x) ∧
    (-(1 / 2 : ℝ) * ∑ x ∈ closedNeighborFinset G S, ∑ y ∈ closedNeighborFinset G S,
        (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x)) =
      ∑ x ∈ closedNeighborFinset G S,
        graphLaplacian G g x * f x * (G.degree x : ℝ) := by
  set B := closedNeighborFinset G S
  set μ : V → V → ℝ := fun x y ↦ if G.Adj x y then 1 else 0
  have h1 :
      ∑ x ∈ B, graphLaplacian G f x * g x * (G.degree x : ℝ) =
        ∑ x ∈ B, ∑ y ∈ B, μ x y * (f y - f x) * g x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc graphLaplacian G f x * g x * (G.degree x : ℝ)
        = (graphLaplacian G f x * (G.degree x : ℝ)) * g x := by ring
      _ = (∑ y ∈ G.neighborFinset x, (f y - f x)) * g x := by rw [graphLaplacian_mul_degree]
      _ = ∑ y ∈ B, μ x y * (f y - f x) * g x :=
          sum_neighborFinset_sub_mul_eq_sum_closed G hf g x
  have h2 :
      ∑ x ∈ B, graphLaplacian G g x * f x * (G.degree x : ℝ) =
        ∑ x ∈ B, ∑ y ∈ B, μ x y * (g y - g x) * f x :=
    sum_closed_neighborFinset_sub_mul_eq_sum_closed G hf g
  have hswap1 :
      (∑ x ∈ B, ∑ y ∈ B, μ x y * (f y - f x) * g y) =
        -(∑ x ∈ B, ∑ y ∈ B, μ x y * (f y - f x) * g x) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hμ : μ x y = μ y x := by simp only [μ, G.adj_comm]
    rw [hμ]
    ring
  have hswap2 :
      (∑ x ∈ B, ∑ y ∈ B, μ x y * (g y - g x) * f y) =
        -(∑ x ∈ B, ∑ y ∈ B, μ x y * (g y - g x) * f x) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hμ : μ x y = μ y x := by simp only [μ, G.adj_comm]
    rw [hμ]
    ring
  have hsplit1 :
      (∑ x ∈ B, ∑ y ∈ B, μ x y * (f y - f x) * (g y - g x)) =
        (∑ x ∈ B, ∑ y ∈ B, μ x y * (f y - f x) * g y) -
          (∑ x ∈ B, ∑ y ∈ B, μ x y * (f y - f x) * g x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hsplit2 :
      (∑ x ∈ B, ∑ y ∈ B, μ x y * (f y - f x) * (g y - g x)) =
        (∑ x ∈ B, ∑ y ∈ B, μ x y * (g y - g x) * f y) -
          (∑ x ∈ B, ∑ y ∈ B, μ x y * (g y - g x) * f x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  constructor
  · rw [h1, hsplit1, hswap1]
    ring
  · rw [h2, hsplit2, hswap2]
    ring

/-- Sum of `carreDuChampBilin G f g x * G.degree x` over `closedNeighborFinset G S` equals the
symmetric edge-gradient form for any `f` supported inside `S`. -/
lemma sum_carreDuChampBilin_mul_degree_eq [DecidableRel G.Adj] {S : Finset V} {f : V → ℝ}
    (hf : ∀ x ∉ S, f x = 0) (g : V → ℝ) :
    (∑ x ∈ closedNeighborFinset G S,
        carreDuChampBilin G f g x * (G.degree x : ℝ)) =
      (1 / 2 : ℝ) * ∑ x ∈ closedNeighborFinset G S, ∑ y ∈ closedNeighborFinset G S,
        (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x) := by
  set B := closedNeighborFinset G S
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [carreDuChampBilin_mul_degree]
  have hsub : B.filter (fun y ↦ G.Adj x y) ⊆ G.neighborFinset x := by
    intro y hy
    rw [G.mem_neighborFinset]
    exact (Finset.mem_filter.mp hy).2
  have h1 :
      ∑ y ∈ G.neighborFinset x, (f y - f x) * (g y - g x) =
        ∑ y ∈ B.filter (fun y ↦ G.Adj x y), (f y - f x) * (g y - g x) := by
    refine (Finset.sum_subset hsub fun y hy hyB ↦ ?_).symm
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    have hyNotB : y ∉ B := fun h ↦ hyB (Finset.mem_filter.mpr ⟨h, hxy⟩)
    rw [adj_edge_vanishes_outside_closedNeighborFinset G hf hxy (Or.inr hyNotB), zero_mul]
  rw [h1, Finset.sum_filter]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

/-- Green's identity pairing `-graphLaplacian G f` against `g` over `closedNeighborFinset G S`
equals the integral of `carreDuChampBilin G f g`. -/
lemma sum_neg_graphLaplacian_mul_eq_carreDuChampBilin {S : Finset V} {f : V → ℝ}
    (hf : ∀ x ∉ S, f x = 0) (g : V → ℝ) :
    (∑ x ∈ closedNeighborFinset G S,
        (-graphLaplacian G f x) * g x * (G.degree x : ℝ)) =
      ∑ x ∈ closedNeighborFinset G S,
        carreDuChampBilin G f g x * (G.degree x : ℝ) := by
  classical
  have hgreen := (greens_formula_finset G hf (g := g)).1
  have hgamma := sum_carreDuChampBilin_mul_degree_eq G hf g
  have hneg :
      (∑ x ∈ closedNeighborFinset G S,
          (-graphLaplacian G f x) * g x * (G.degree x : ℝ)) =
        -(∑ x ∈ closedNeighborFinset G S,
          graphLaplacian G f x * g x * (G.degree x : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hneg, hgreen, hgamma]
  ring

end GreensFormula

/-- Discrete Green's formula over the full vertex set `V` for any finitely supported function
`f : V → ℝ` (`(Function.support f).Finite`) and arbitrary function `g : V → ℝ`:
$\sum_{x \in V} (\Delta f)(x) g(x) d_x
  = -\frac{1}{2} \sum_{x, y \in V} \mu_{xy} (f(y) - f(x))(g(y) - g(x))
  = \sum_{x \in V} (\Delta g)(x) f(x) d_x$. -/
theorem greens_formula_tsum {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableRel G.Adj] {f g : V → ℝ} (hf : (Function.support f).Finite) :
    (∑' x : V, graphLaplacian G f x * g x * (G.degree x : ℝ)) =
      -(1 / 2 : ℝ) * ∑' x : V, ∑' y : V,
        (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x) ∧
    (-(1 / 2 : ℝ) * ∑' x : V, ∑' y : V,
        (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x)) =
      ∑' x : V, graphLaplacian G g x * f x * (G.degree x : ℝ) := by
  classical
  let S := hf.toFinset
  let B := closedNeighborFinset G S
  have hfS : ∀ x ∉ S, f x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hmem ↦ hx (hf.mem_toFinset.mpr hmem)
  have h1 :
      (∑' x : V, graphLaplacian G f x * g x * (G.degree x : ℝ)) =
        ∑ x ∈ B, graphLaplacian G f x * g x * (G.degree x : ℝ) := by
    refine tsum_eq_sum fun x hx ↦ ?_
    have h0 := graphLaplacian_mul_degree_eq_zero_outside G hfS hx
    calc graphLaplacian G f x * g x * (G.degree x : ℝ)
        = (graphLaplacian G f x * (G.degree x : ℝ)) * g x := by ring
      _ = 0 := by rw [h0, zero_mul]
  have h2 :
      (∑' x : V, graphLaplacian G g x * f x * (G.degree x : ℝ)) =
        ∑ x ∈ B, graphLaplacian G g x * f x * (G.degree x : ℝ) := by
    refine tsum_eq_sum fun x hx ↦ ?_
    rw [hfS x fun h ↦ hx (subset_closedNeighborFinset G S h), mul_zero, zero_mul]
  have h3 :
      (∑' x : V, ∑' y : V,
          (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x)) =
        ∑ x ∈ B, ∑ y ∈ B,
          (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x) := by
    rw [tsum_eq_sum (s := B)]
    · refine Finset.sum_congr rfl fun x _ ↦ tsum_eq_sum fun y hy ↦ ?_
      by_cases hxy : G.Adj x y
      · rw [adj_edge_vanishes_outside_closedNeighborFinset G hfS hxy (Or.inr hy),
          mul_zero, zero_mul]
      · simp [hxy]
    · intro x hx
      have hinner :
          (fun y : V ↦ (if G.Adj x y then (1 : ℝ) else 0) * (f y - f x) * (g y - g x)) =
            fun _ ↦ 0 := by
        ext y
        by_cases hxy : G.Adj x y
        · rw [adj_edge_vanishes_outside_closedNeighborFinset G hfS hxy (Or.inl hx),
            mul_zero, zero_mul]
        · simp [hxy]
      rw [hinner, tsum_zero]
  rw [h1, h2, h3]
  exact greens_formula_finset G hfS

/-! ### Coordinate Functions and Lattice Gradient Estimates on $\mathbb{Z}^n$ -/

section LatticeIdentities

/-- The $\alpha$-th real coordinate function $x \mapsto (x_\alpha : \mathbb{R})$ on
$\mathbb{Z}^n$. -/
def coordFun {n : ℕ} (α : Fin n) (x : Fin n → ℤ) : ℝ :=
  (x α : ℝ)

/-- Definitional unfolding of `coordFun`. -/
lemma coordFun_def {n : ℕ} (α : Fin n) (x : Fin n → ℤ) :
    coordFun α x = (x α : ℝ) := rfl

@[simp]
lemma coordFun_apply {n : ℕ} (α : Fin n) (x : Fin n → ℤ) :
    coordFun α x = (x α : ℝ) := rfl

/-- On $\mathbb{Z}^n$, every coordinate function is harmonic: $\Delta x_\alpha = 0$. -/
theorem graphLaplacian_coordFun (n : ℕ) (α : Fin n) (x : Fin n → ℤ) :
    graphLaplacian (SimpleGraph.intLatticeGraph n) (coordFun α) x = 0 := by
  rw [graphLaplacian_eq_sum, SimpleGraph.intLatticeGraph_neighborFinset,
    DiscreteBox.sum_intLatticeNeighbors]
  have hsum :
      (∑ i : Fin n,
          ((coordFun α (x + Pi.single i (1 : ℤ)) - coordFun α x) +
            (coordFun α (x - Pi.single i (1 : ℤ)) - coordFun α x))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = α
    · subst hi
      simp [coordFun_apply]
    · have hi' : α ≠ i := Ne.symm hi
      simp [coordFun_apply, hi']
  rw [hsum, mul_zero]

/-- On $\mathbb{Z}^n$, the diagonal carré du champ of $x_\alpha$ equals $\frac{1}{2n}$. -/
theorem carreDuChamp_coordFun (n : ℕ) (α : Fin n) (x : Fin n → ℤ) :
    carreDuChamp (SimpleGraph.intLatticeGraph n) (coordFun α) x = 1 / (2 * (n : ℝ)) := by
  rw [carreDuChamp_eq_bilin, carreDuChampBilin_eq_sum, SimpleGraph.intLatticeGraph_degree,
    SimpleGraph.intLatticeGraph_neighborFinset, DiscreteBox.sum_intLatticeNeighbors]
  have hsum :
      (∑ i : Fin n,
          ((coordFun α (x + Pi.single i (1 : ℤ)) - coordFun α x) *
              (coordFun α (x + Pi.single i (1 : ℤ)) - coordFun α x) +
            (coordFun α (x - Pi.single i (1 : ℤ)) - coordFun α x) *
              (coordFun α (x - Pi.single i (1 : ℤ)) - coordFun α x))) = 2 := by
    rw [Finset.sum_eq_single α]
    · simp only [coordFun_apply, Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]
      push_cast
      ring
    · intro i _ hi
      have hi' : α ≠ i := Ne.symm hi
      simp [coordFun_apply, hi']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ α))
  rw [hsum]
  push_cast
  ring

/-- On $\mathbb{Z}^n$, the Laplacian of $x_\alpha^2$ equals $\frac{1}{n}$. -/
theorem graphLaplacian_coordFun_sq (n : ℕ) (α : Fin n) (x : Fin n → ℤ) :
    graphLaplacian (SimpleGraph.intLatticeGraph n) (fun y ↦ coordFun α y ^ 2) x =
      1 / (n : ℝ) := by
  have hmul :=
    graphLaplacian_mul_eq (SimpleGraph.intLatticeGraph n) (coordFun α) (coordFun α) x
  have hsq : (fun v ↦ coordFun α v * coordFun α v) = fun y ↦ coordFun α y ^ 2 := by
    ext v; ring
  rw [hsq, graphLaplacian_coordFun, ← carreDuChamp_eq_bilin, carreDuChamp_coordFun] at hmul
  rw [hmul]
  ring

/-- Coordinate gradient sum identity on $\mathbb{Z}^n$:
$\sum_{\alpha=1}^n \frac{1}{2} \sum_{x, y \in B} \mu_{xy} (y_\alpha - x_\alpha)^2 (u(y) - u(x))^2
  = \sum_{x \in B} \Gamma(u)(x) d_x$
for any `u` supported inside `S` and
`B = closedNeighborFinset (SimpleGraph.intLatticeGraph n) S`. -/
theorem latticeGradEnergy_coord_sum_finset {n : ℕ} (S : Finset (Fin n → ℤ))
    {u : (Fin n → ℤ) → ℝ} (hu : ∀ x ∉ S, u x = 0) :
    (∑ α : Fin n, (1 / 2 : ℝ) *
        ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) S,
          ∑ y ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) S,
            (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
              (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2) =
      ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) S,
        carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
          ((SimpleGraph.intLatticeGraph n).degree x : ℝ) := by
  set G := SimpleGraph.intLatticeGraph n
  set B := closedNeighborFinset G S
  set μ : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun x y ↦ if G.Adj x y then 1 else 0
  have hgamma :
      ∑ x ∈ B, carreDuChamp G u x * (G.degree x : ℝ) =
        (1 / 2 : ℝ) * ∑ x ∈ B, ∑ y ∈ B, μ x y * (u y - u x) ^ 2 := by
    have h := sum_carreDuChampBilin_mul_degree_eq G hu u
    simp_rw [← carreDuChamp_eq_bilin] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hgamma, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : (SimpleGraph.intLatticeGraph n).Adj x y
  · obtain ⟨α₀, heq, habs⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hxy
    have hcoord : (∑ α : Fin n, (coordFun α y - coordFun α x) ^ 2) = 1 := by
      rw [Finset.sum_eq_single α₀]
      · have habs' : x α₀ - y α₀ = 1 ∨ x α₀ - y α₀ = -1 :=
          (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs
        have h1 : (y α₀ - x α₀) ^ 2 = (1 : ℤ) := by
          rcases habs' with hpos | hneg
          · have hsub : y α₀ - x α₀ = -1 := by omega
            simp [hsub]
          · have hsub : y α₀ - x α₀ = 1 := by omega
            simp [hsub]
        rw [coordFun_apply, coordFun_apply]
        exact_mod_cast h1
      · intro α _ hα
        have hxyα : x α = y α := heq α hα
        simp [coordFun_apply, hxyα]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ α₀))
    have hfact :
        (∑ α : Fin n, μ x y * (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2) =
          μ x y * (∑ α : Fin n, (coordFun α y - coordFun α x) ^ 2) * (u y - u x) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact, hcoord, mul_one]
  · have hμ0 : μ x y = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hxy
    have hite : (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hxy
    rw [hμ0, hite]
    simp

/-- Coordinate carré du champ square bound on $\mathbb{Z}^n$:
$\sum_{\alpha=1}^n \sum_{x \in B} \Gamma(x_\alpha, u)(x)^2 d_x
  \le \frac{1}{2n} \sum_{x \in B} \Gamma(u)(x) d_x$
for any `u` supported inside `S` and
`B = closedNeighborFinset (SimpleGraph.intLatticeGraph n) S`. -/
theorem sum_carreDuChampBilin_coord_sq_le_finset {n : ℕ} (S : Finset (Fin n → ℤ))
    {u : (Fin n → ℤ) → ℝ} (hu : ∀ x ∉ S, u x = 0) :
    (∑ α : Fin n, ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) S,
        carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α) u x ^ 2 *
          ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) ≤
      (1 / (2 * (n : ℝ))) *
        ∑ x ∈ closedNeighborFinset (SimpleGraph.intLatticeGraph n) S,
          carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) := by
  set G := SimpleGraph.intLatticeGraph n
  set B := closedNeighborFinset G S
  by_cases hn : n = 0
  · subst hn
    simp [B]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpoint : ∀ (α : Fin n) (x : Fin n → ℤ),
        carreDuChampBilin G (coordFun α) u x ^ 2 * (G.degree x : ℝ) ≤
          (1 / (4 * (n : ℝ))) *
            ((u (x + Pi.single α (1 : ℤ)) - u x) ^ 2 +
              (u (x - Pi.single α (1 : ℤ)) - u x) ^ 2) := by
      intro α x
      have hbilin :
          carreDuChampBilin G (coordFun α) u x =
            (1 / (4 * (n : ℝ))) *
              ((u (x + Pi.single α (1 : ℤ)) - u x) -
                (u (x - Pi.single α (1 : ℤ)) - u x)) := by
        rw [carreDuChampBilin_eq_sum, SimpleGraph.intLatticeGraph_degree,
          SimpleGraph.intLatticeGraph_neighborFinset, DiscreteBox.sum_intLatticeNeighbors]
        rw [Finset.sum_eq_single α]
        · have hplus : coordFun α (x + Pi.single α (1 : ℤ)) - coordFun α x = 1 := by
            simp only [coordFun_apply, Pi.add_apply, Pi.single_eq_same]
            push_cast
            ring
          have hminus : coordFun α (x - Pi.single α (1 : ℤ)) - coordFun α x = -1 := by
            simp only [coordFun_apply, Pi.sub_apply, Pi.single_eq_same]
            push_cast
            ring
          rw [hplus, hminus]
          push_cast
          ring
        · intro β _ hβα
          have hβα' : α ≠ β := Ne.symm hβα
          simp [coordFun_apply, hβα']
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ α))
      rw [hbilin, SimpleGraph.intLatticeGraph_degree]
      push_cast
      have hsq :
          ((u (x + Pi.single α (1 : ℤ)) - u x) -
              (u (x - Pi.single α (1 : ℤ)) - u x)) ^ 2 ≤
            2 * ((u (x + Pi.single α (1 : ℤ)) - u x) ^ 2 +
              (u (x - Pi.single α (1 : ℤ)) - u x) ^ 2) := by
        nlinarith [sq_nonneg ((u (x + Pi.single α (1 : ℤ)) - u x) +
          (u (x - Pi.single α (1 : ℤ)) - u x))]
      have hcoeff : 0 ≤ (1 / (8 * (n : ℝ))) := by positivity
      calc ((1 / (4 * (n : ℝ))) *
              ((u (x + Pi.single α (1 : ℤ)) - u x) -
                (u (x - Pi.single α (1 : ℤ)) - u x))) ^ 2 * (2 * (n : ℝ))
          = (1 / (8 * (n : ℝ))) *
              ((u (x + Pi.single α (1 : ℤ)) - u x) -
                (u (x - Pi.single α (1 : ℤ)) - u x)) ^ 2 := by
              field_simp [hn_pos.ne']
              ring
        _ ≤ (1 / (8 * (n : ℝ))) *
              (2 * ((u (x + Pi.single α (1 : ℤ)) - u x) ^ 2 +
                (u (x - Pi.single α (1 : ℤ)) - u x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq hcoeff
        _ = (1 / (4 * (n : ℝ))) *
              ((u (x + Pi.single α (1 : ℤ)) - u x) ^ 2 +
                (u (x - Pi.single α (1 : ℤ)) - u x) ^ 2) := by
            field_simp [hn_pos.ne']
            ring
    calc (∑ α : Fin n, ∑ x ∈ B,
            carreDuChampBilin G (coordFun α) u x ^ 2 * (G.degree x : ℝ))
        ≤ ∑ α : Fin n, ∑ x ∈ B, (1 / (4 * (n : ℝ))) *
            ((u (x + Pi.single α (1 : ℤ)) - u x) ^ 2 +
              (u (x - Pi.single α (1 : ℤ)) - u x) ^ 2) :=
          Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun x _ ↦ hpoint α x
      _ = (1 / (2 * (n : ℝ))) *
            ∑ x ∈ B, (1 / 2 : ℝ) * ∑ α : Fin n,
              ((u (x + Pi.single α (1 : ℤ)) - u x) ^ 2 +
                (u (x - Pi.single α (1 : ℤ)) - u x) ^ 2) := by
          rw [Finset.sum_comm, ← Finset.mul_sum]
          simp_rw [← Finset.mul_sum]
          rw [← mul_assoc]
          congr 1
          ring
      _ = (1 / (2 * (n : ℝ))) *
            ∑ x ∈ B, carreDuChamp G u x * (G.degree x : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [carreDuChamp_mul_degree, SimpleGraph.intLatticeGraph_neighborFinset,
            DiscreteBox.sum_intLatticeNeighbors]

private lemma carreDuChamp_mul_degree_eq_zero_outside {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {S : Finset V} {u : V → ℝ}
    (hu : ∀ x ∉ S, u x = 0) {x : V} (hx : x ∉ closedNeighborFinset G S) :
    carreDuChamp G u x * (G.degree x : ℝ) = 0 := by
  rw [carreDuChamp_mul_degree]
  have h0 : ∑ y ∈ G.neighborFinset x, (u y - u x) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [adj_edge_vanishes_outside_closedNeighborFinset G hu
      ((G.mem_neighborFinset x y).mp hy) (Or.inl hx), sq, mul_zero]
  rw [h0, mul_zero]

private lemma carreDuChampBilin_eq_zero_outside {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {S : Finset V} {u : V → ℝ}
    (hu : ∀ x ∉ S, u x = 0) (f : V → ℝ) {x : V} (hx : x ∉ closedNeighborFinset G S) :
    carreDuChampBilin G f u x = 0 := by
  rw [carreDuChampBilin_eq_sum]
  have h0 : ∑ y ∈ G.neighborFinset x, (f y - f x) * (u y - u x) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [adj_edge_vanishes_outside_closedNeighborFinset G hu
      ((G.mem_neighborFinset x y).mp hy) (Or.inl hx), mul_zero]
  rw [h0, mul_zero]

/-- Coordinate gradient sum identity on $\mathbb{Z}^n$ over all vertices for any finitely supported
`u : (Fin n → ℤ) → ℝ`:
$\sum_{\alpha=1}^n \frac{1}{2} \sum_{x, y \in \mathbb{Z}^n} \mu_{xy} (y_\alpha - x_\alpha)^2
  (u(y) - u(x))^2 = \sum_{x \in \mathbb{Z}^n} \Gamma(u)(x) d_x$. -/
theorem latticeGradEnergy_coord_sum_tsum {n : ℕ} {u : (Fin n → ℤ) → ℝ}
    (hu : (Function.support u).Finite) :
    (∑ α : Fin n, (1 / 2 : ℝ) *
        ∑' x : Fin n → ℤ,
          ∑' y : Fin n → ℤ,
            (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
              (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2) =
      ∑' x : Fin n → ℤ,
        carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
          ((SimpleGraph.intLatticeGraph n).degree x : ℝ) := by
  let G := SimpleGraph.intLatticeGraph n
  let S := hu.toFinset
  let B := closedNeighborFinset G S
  have huS : ∀ x ∉ S, u x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hmem ↦ hx (hu.mem_toFinset.mpr hmem)
  have h1 : ∀ α : Fin n,
      (∑' x : Fin n → ℤ, ∑' y : Fin n → ℤ,
          (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
            (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2) =
        ∑ x ∈ B, ∑ y ∈ B,
          (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
            (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2 := by
    intro α
    rw [tsum_eq_sum (s := B)]
    · refine Finset.sum_congr rfl fun x _ ↦ tsum_eq_sum fun y hy ↦ ?_
      by_cases hxy : (SimpleGraph.intLatticeGraph n).Adj x y
      · rw [adj_edge_vanishes_outside_closedNeighborFinset G huS hxy (Or.inr hy)]
        simp
      · simp only [hxy, ↓reduceIte, zero_mul]
    · intro x hx
      have hinner :
          (fun y : Fin n → ℤ ↦
            (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
              (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2) = fun _ ↦ 0 := by
        ext y
        by_cases hxy : (SimpleGraph.intLatticeGraph n).Adj x y
        · rw [adj_edge_vanishes_outside_closedNeighborFinset G huS hxy (Or.inl hx)]
          simp
        · simp only [hxy, ↓reduceIte, zero_mul]
      rw [hinner, tsum_zero]
  have h2 :
      (∑' x : Fin n → ℤ,
          carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) =
        ∑ x ∈ B,
          carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) :=
    tsum_eq_sum fun x hx ↦ carreDuChamp_mul_degree_eq_zero_outside G huS hx
  have hsum1 :
      (∑ α : Fin n, (1 / 2 : ℝ) *
          ∑' x : Fin n → ℤ, ∑' y : Fin n → ℤ,
            (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
              (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2) =
        ∑ α : Fin n, (1 / 2 : ℝ) *
          ∑ x ∈ B, ∑ y ∈ B,
            (if (SimpleGraph.intLatticeGraph n).Adj x y then (1 : ℝ) else 0) *
              (coordFun α y - coordFun α x) ^ 2 * (u y - u x) ^ 2 :=
    Finset.sum_congr rfl fun α _ ↦ by rw [h1 α]
  rw [hsum1, h2]
  exact latticeGradEnergy_coord_sum_finset S huS

/-- Coordinate carré du champ square bound on $\mathbb{Z}^n$ over all vertices for any finitely
supported `u : (Fin n → ℤ) → ℝ`:
$\sum_{\alpha=1}^n \sum_{x \in \mathbb{Z}^n} \Gamma(x_\alpha, u)(x)^2 d_x
  \le \frac{1}{2n} \sum_{x \in \mathbb{Z}^n} \Gamma(u)(x) d_x$. -/
theorem sum_carreDuChampBilin_coord_sq_le_tsum {n : ℕ} {u : (Fin n → ℤ) → ℝ}
    (hu : (Function.support u).Finite) :
    (∑ α : Fin n, ∑' x : Fin n → ℤ,
        carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α) u x ^ 2 *
          ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) ≤
      (1 / (2 * (n : ℝ))) *
        ∑' x : Fin n → ℤ,
          carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) := by
  let G := SimpleGraph.intLatticeGraph n
  let S := hu.toFinset
  let B := closedNeighborFinset G S
  have huS : ∀ x ∉ S, u x = 0 := fun x hx ↦
    Function.notMem_support.mp fun hmem ↦ hx (hu.mem_toFinset.mpr hmem)
  have h1 : ∀ α : Fin n,
      (∑' x : Fin n → ℤ,
          carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α) u x ^ 2 *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) =
        ∑ x ∈ B,
          carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α) u x ^ 2 *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) := by
    intro α
    refine tsum_eq_sum fun x hx ↦ ?_
    rw [carreDuChampBilin_eq_zero_outside G huS (coordFun α) hx, sq, mul_zero, zero_mul]
  have h2 :
      (∑' x : Fin n → ℤ,
          carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) =
        ∑ x ∈ B,
          carreDuChamp (SimpleGraph.intLatticeGraph n) u x *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) :=
    tsum_eq_sum fun x hx ↦ carreDuChamp_mul_degree_eq_zero_outside G huS hx
  have hsum1 :
      (∑ α : Fin n, ∑' x : Fin n → ℤ,
          carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α) u x ^ 2 *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ)) =
        ∑ α : Fin n, ∑ x ∈ B,
          carreDuChampBilin (SimpleGraph.intLatticeGraph n) (coordFun α) u x ^ 2 *
            ((SimpleGraph.intLatticeGraph n).degree x : ℝ) :=
    Finset.sum_congr rfl fun α _ ↦ h1 α
  rw [hsum1, h2]
  exact sum_carreDuChampBilin_coord_sq_le_finset S huS

end LatticeIdentities

end Papers.arxiv_2601_10523
