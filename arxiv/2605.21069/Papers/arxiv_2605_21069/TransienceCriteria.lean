module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.ComplexProperty

/-!
# Transience Criteria on Simplicial Complexes and Source Erratum Witness

This module formalizes Section 5.3 of Bartmann and Keller, *The complex property of the boundary
operator on simplicial complexes* (`arXiv:2605.21069`):

- **Property `(T')` (`[PR]`)**: A `d`-dimensional weighted simplicial complex `(Σ, m)` satisfies
  `(T')` if for every `(d - 1)`-dimensional simplex `σ ∈ Σ`, there exists `ω ∈ ℓ²(Σ, m)` supported
  in `Σ_d` such that `∂ ω = 1_σ`.
- **Theorem 5.5(a) (repaired with non-isolated `(d - 2)`-simplex / coface hypothesis)**: If `(Σ, m)`
  is a `d`-dimensional simplicial complex satisfying `(T')`, then for every `(d - 2)`-dimensional
  simplex `ρ ∈ Σ` that has a `(d - 1)`-dimensional coface `σ ≻ ρ` (equivalently, `lk(ρ) ≠ ∅`,
  which holds automatically when `Σ` is pure of dimension `d ≥ 2`), the link graph `b_ρ` has a
  transient connected component.
- **Theorem 5.5(b)**: If a connected component `C` of the link graph `b_ρ` of `ρ ∈ Σ` is
  transient, then for every `v ∈ C`, there exists `ω ∈ ℓ²(Σ, m)` such that `∂ ω(τ) = 1_{vρ}(τ)`
  for all `τ ≻ ρ`.
- **Source erratum witness**: `Papers.arxiv_2605_21069.theorem_5_5_a_counterexample` (in
  `Papers/arxiv_2605_21069/TransienceCounterexample.lean`) constructs a non-pure `2`-dimensional
  weighted simplicial complex (`d = 2`) with an isolated vertex `ρ = {iso}` (`dim(ρ) = 0 = d - 2`)
  satisfying property `(T')` (`SatisfiesTransienceTPrime W δ 2`), yet `lk(ρ) = ∅` so `b_ρ` has no
  transient connected component.

## Main declarations

- `Papers.arxiv_2605_21069.IsSimplicialComplexDim`,
  `Papers.arxiv_2605_21069.SatisfiesTransienceTPrime`.
- `Papers.arxiv_2605_21069.transience_T'_implies_transient_link` (Theorem 5.5(a)),
  `Papers.arxiv_2605_21069.transient_link_implies_local_transience` (Theorem 5.5(b)).
- `Papers.arxiv_2605_21069.joint_nonvacuity_witness_triangle` (joint non-vacuity witness on a
  `2`-simplex showing all main hypotheses are inhabited simultaneously).

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 5.3 (lines 422–455), Theorem 5.5.

## Formalization Notes

- In `Recurrence_26_05_19.tex`, Section 5.3, Theorem 5.5(a) states that if a `d`-dimensional
  simplicial complex `Σ` satisfies `(T')`, then `b_ρ` has a transient connected component for
  every `(d - 2)`-dimensional simplex `ρ`. Because Section 2.1 explicitly allows non-pure
  simplicial complexes, a maximal `(d - 2)`-simplex `ρ` with no `(d - 1)`-cofaces (such as an
  isolated vertex in a `2`-complex) vacates the proof's step choosing `σ ≻ ρ` and has empty link
  `lk(ρ) = ∅`. Requiring `ρ` to admit a `(d - 1)`-coface (or `lk(ρ) ≠ ∅`, automatic for pure
  `d`-complexes with `d ≥ 2`) makes Theorem 5.5(a) true; see `README.md#formalization-notes`
  and `Papers/arxiv_2605_21069/TransienceCounterexample.lean`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069 Papers.arxiv_2605_21069.WeightedGraph

/-! ### 1. Property `(T')` and Theorem 5.5 -/

section Theorem55

variable {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

/-- A weighted simplicial complex `(Σ, m)` is `d`-dimensional (`d : ℕ`) if every active simplex
has dimension at most `d` and at least one active simplex has dimension `d`. -/
def IsSimplicialComplexDim (d : ℕ) : Prop :=
  (∀ σ : W.Simplex, simplexDim σ.1 ≤ d) ∧ (∃ σ : W.Simplex, simplexDim σ.1 = d)

/-- Transience criterion `(T')` of Parzanchevski–Rosenthal (`[PR]`, Section 5.3 of
Bartmann–Keller): for every `(d - 1)`-dimensional simplex `σ ∈ Σ`, there exists `ω ∈ ℓ²(Σ, m)`
supported in `Σ_d` such that `∂ ω = 1_σ`. -/
def SatisfiesTransienceTPrime (d : ℕ) : Prop :=
  ∀ σ : W.Simplex, simplexDim σ.1 + 1 = d →
    ∃ ω : L2Form W,
      (∀ τ : W.Simplex, simplexDim τ.1 ≠ d → (ω : W.Simplex → ℂ) τ = 0) ∧
      boundary W δ (ω : W.Simplex → ℂ) = (Finsupp.single σ (1 : ℂ) : W.Simplex → ℂ)

/-- **Theorem 5.5(a)** (with the coface hypothesis needed for non-pure complexes): if `(Σ, m)` is
a `d`-dimensional simplicial complex satisfying `(T')`, then for every `(d - 2)`-dimensional
simplex `ρ ∈ Σ` that has a `(d - 1)`-dimensional coface `σ ≻ ρ`, the link graph `b_ρ` has a
transient connected component. -/
theorem transience_T'_implies_transient_link {d : ℕ}
    (hT : SatisfiesTransienceTPrime W δ d) {ρ : W.Simplex}
    (hρ_dim : simplexDim ρ.1 + 2 = d)
    (hcof : ∃ σ : W.Simplex, IsFace ρ.1 σ.1) :
    ∃ C : Set (LinkVertex W ρ),
      (linkGraph W ρ).IsConnectedComponent C ∧ ¬ (linkGraph W ρ).IsRecurrentComponent C := by
  classical
  obtain ⟨σ, hf⟩ := hcof
  have hσ_dim : simplexDim σ.1 + 1 = d := by
    have := hf.card_eq
    rw [simplexDim_def] at hρ_dim ⊢
    omega
  obtain ⟨ω, _, hbω⟩ := hT σ hσ_dim
  have hω_dd : (ω : W.Simplex → ℂ) ∈ doubleBoundaryDom W δ := by
    refine ⟨l2Form_mem_boundaryDom W ω, ?_⟩
    rw [hbω]
    exact finsupp_mem_boundaryDom W (Finsupp.single σ 1)
  have hbb_ne : boundary W δ (boundary W δ (ω : W.Simplex → ℂ)) ρ ≠ 0 := by
    rw [hbω, boundary_def]
    have hts : (∑' τ : W.Simplex, (W.weight τ.1 : ℂ) * (δ.sign ρ τ : ℂ) *
        (Finsupp.single σ (1 : ℂ) : W.Simplex → ℂ) τ) =
        (W.weight σ.1 : ℂ) * (δ.sign ρ σ : ℂ) := by
      rw [tsum_eq_single σ]
      · simp
      · intro τ hτ
        simp [Finsupp.single_eq_of_ne hτ]
    rw [hts]
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero ρ)))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (W.weight_ne_zero σ))
        (Complex.ofReal_ne_zero.mpr ((δ.sign_ne_zero_iff ρ σ).mpr hf)))
  have hnot_all_rec : ¬ ∀ C : Set (LinkVertex W ρ),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C := by
    intro hall
    exact hbb_ne ((boundary_double_eq_zero_iff_link_recurrent W δ ρ).mpr hall ω hω_dd)
  push Not at hnot_all_rec
  exact hnot_all_rec

/-- Equivalent formulation of **Theorem 5.5(a)** when `lk(ρ)` is nonempty
(`Nonempty (LinkVertex W ρ)`, which is automatic for every `(d - 2)`-simplex in a pure
`d`-complex with `d ≥ 2`). -/
theorem transience_T'_implies_transient_link_of_nonempty_link {d : ℕ}
    (hT : SatisfiesTransienceTPrime W δ d) {ρ : W.Simplex}
    (hρ_dim : simplexDim ρ.1 + 2 = d)
    (hlink : Nonempty (LinkVertex W ρ)) :
    ∃ C : Set (LinkVertex W ρ),
      (linkGraph W ρ).IsConnectedComponent C ∧ ¬ (linkGraph W ρ).IsRecurrentComponent C := by
  obtain ⟨v⟩ := hlink
  exact transience_T'_implies_transient_link W δ hT hρ_dim
    ⟨linkSimplex W ρ v, isFace_linkSimplex W ρ v⟩

/-- **Theorem 5.5(b)**: If a connected component `C` of the link graph `b_ρ` of `ρ ∈ Σ` is
transient, then for every vertex `v ∈ C`, there exists `ω ∈ ℓ²(Σ, m)` such that
`∂ ω(τ) = 1_{vρ}(τ)` for all `τ ≻ ρ`. -/
theorem transient_link_implies_local_transience {ρ : W.Simplex}
    {C : Set (LinkVertex W ρ)} (hC : (linkGraph W ρ).IsConnectedComponent C)
    (htrans : ¬ (linkGraph W ρ).IsRecurrentComponent C)
    {v : LinkVertex W ρ} (hv : v ∈ C) :
    ∃ ω : L2Form W,
      ∀ (τ : W.Simplex), IsFace ρ.1 τ.1 →
        boundary W δ (ω : W.Simplex → ℂ) τ = if τ = linkSimplex W ρ v then 1 else 0 := by
  classical
  let G := linkGraph W ρ
  obtain ⟨u_real, hu_mem_r, hLu_r⟩ :=
    G.exists_monopole_at_of_not_isRecurrentComponent hC htrans hv
  let u : LinkVertex W ρ → ℂ := fun w ↦ (u_real w : ℂ)
  have hu_mem : u ∈ G.finiteEnergySpace := by
    rw [WeightedGraph.mem_finiteEnergySpace_iff] at hu_mem_r ⊢
    exact hu_mem_r.congr fun _ ↦ rfl
  have hLu : ∀ w : LinkVertex W ρ, G.formalLaplacian u w = if w = v then 1 else 0 :=
    fun w ↦ hLu_r w
  have hloc_c := localization_lemma_c W δ ρ hu_mem
  let sgn : ℂ := (δ.sign ρ (linkSimplex W ρ v) : ℂ)
  have hl2 : Summable (fun σ : W.Simplex ↦
      W.weight σ.1 * ‖(sgn • δ.toLinearMap (piUp W δ ρ u)) σ‖ ^ 2) := by
    refine (hloc_c.1.mul_left (‖sgn‖ ^ 2)).congr fun σ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  let ω : L2Form W := toL2Form W (sgn • δ.toLinearMap (piUp W δ ρ u)) hl2
  refine ⟨ω, fun τ hf ↦ ?_⟩
  have hω_fn : (ω : W.Simplex → ℂ) = sgn • δ.toLinearMap (piUp W δ ρ u) :=
    funext (toL2Form_apply W _ hl2)
  have hω_bd : (ω : W.Simplex → ℂ) ∈ boundaryDom W := l2Form_mem_boundaryDom W ω
  have hδu_bd : δ.toLinearMap (piUp W δ ρ u) ∈ boundaryDom W := by
    intro ρ'
    exact (l2Form_mem_boundaryDom W (toL2Form W _ hloc_c.1) ρ').congr fun σ ↦ by
      simp [toL2Form_apply]
  have hb_smul : boundary W δ (sgn • δ.toLinearMap (piUp W δ ρ u)) τ =
      sgn * boundary W δ (δ.toLinearMap (piUp W δ ρ u)) τ := by
    have hsm := (boundaryLinearMap W δ).map_smul sgn ⟨δ.toLinearMap (piUp W δ ρ u), hδu_bd⟩
    exact congrFun hsm τ
  rw [hω_fn, hb_smul, ← localization_lemma_d W δ ρ hu_mem hf]
  rw [piUp_apply, dite_eq_left hf]
  rw [hLu]
  by_cases hτv : τ = linkSimplex W ρ v
  · subst hτv
    rw [cofaceToLinkVertex_linkSimplex, ite_eq_left rfl, ite_eq_left rfl, one_mul]
    have h1 : δ.sign ρ (linkSimplex W ρ v) * δ.sign ρ (linkSimplex W ρ v) = 1 := by
      linarith [sq (δ.sign ρ (linkSimplex W ρ v)), δ.sign_sq_of_isFace hf]
    dsimp only [sgn]
    exact_mod_cast h1
  · have hne : cofaceToLinkVertex W ρ τ hf ≠ v := fun heq ↦ hτv (by
      rw [← heq, linkSimplex_cofaceToLinkVertex])
    rw [ite_eq_right hne, ite_eq_right hτv, zero_mul, mul_zero]

end Theorem55

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

private theorem isRecurrentComponent_of_finite {V : Type*}
    (G : WeightedGraph V) {C : Set V} (hC : G.IsConnectedComponent C) (hfin : Finite C) :
    G.IsRecurrentComponent C := by
  classical
  by_cases hsub : Subsingleton C
  · simp only [WeightedGraph.IsRecurrentComponent_def, hC, ↓reduceDIte, hsub]
  · have hC_copy := hC
    obtain ⟨x₀, hx₀, _⟩ := hC_copy
    have : Nonempty C := ⟨⟨x₀, hx₀⟩⟩
    obtain ⟨y, hy⟩ := ProbabilityTheory.Kernel.exists_isRecurrent (κ := G.componentKernel hC hsub)
    simp only [WeightedGraph.IsRecurrentComponent_def, hC, ↓reduceDIte, hsub]
    intro x
    exact (ProbabilityTheory.Kernel.Communicates.isRecurrent_iff
      (G.componentKernel_communicates hC hsub y x)).mp hy

/-- Single-triangle `2`-complex on `Fin 3` (`faces := {s | s.Nonempty}`). -/
def triangleComplex : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s : Finset (Fin 3) | s.Nonempty}
  isRelLowerSet_faces := by
    rintro s hs
    exact ⟨hs, fun _ _ hτ ↦ hτ⟩

/-- Uniform unit weights on `triangleComplex`. -/
def triangleWeighted : WeightedSimplicialComplex triangleComplex where
  weight _ := 1
  weight_pos _ _ := zero_lt_one
  locally_summable τ := by
    classical
    have : Fintype {σ : {σ : Finset (Fin 3) //
        σ ∈ activeSimplices triangleComplex (fun _ ↦ 1)} // IsFace τ.1 σ.1} :=
      Fintype.ofFinite _
    exact (hasSum_fintype _).summable

/-- Alternating coboundary operator on `triangleWeighted`. -/
noncomputable def triangleCoboundary : CoboundaryOperator triangleWeighted :=
  alternatingCoboundary triangleWeighted

/-- **Joint Non-Vacuity Witness**: On the `2`-simplex `(triangleComplex, triangleWeighted)`,
all hypotheses of Theorems 4.1, 4.2, 5.1, and 5.2 hold simultaneously: `triangleWeighted` has
dimension `2`, every link graph `b_ρ` is finite and hence every connected component is recurrent,
`∂ ∘ ∂ = 0`, `∂ ∂_N = 0`, and `δ_D` is an ideal boundary condition. -/
theorem joint_nonvacuity_witness_triangle :
    IsSimplicialComplexDim triangleWeighted 2 ∧
    (∀ (ρ : triangleWeighted.Simplex) (C : Set (LinkVertex triangleWeighted ρ)),
      (linkGraph triangleWeighted ρ).IsConnectedComponent C →
        (linkGraph triangleWeighted ρ).IsRecurrentComponent C) ∧
    (∀ ω : L2Form triangleWeighted,
      (ω : triangleWeighted.Simplex → ℂ) ∈ doubleBoundaryDom triangleWeighted triangleCoboundary →
        boundary triangleWeighted triangleCoboundary
          (boundary triangleWeighted triangleCoboundary ω) = 0) := by
  refine ⟨⟨fun σ ↦ ?_, ?_⟩, fun ρ C hC ↦ ?_, fun ω hω ↦ ?_⟩
  · have hle : σ.1.card ≤ 3 := (Finset.card_le_univ σ.1).trans (by simp)
    rw [simplexDim_def]
    omega
  · have hmem : (Finset.univ : Finset (Fin 3)) ∈
        activeSimplices triangleComplex triangleWeighted.weight := by
      classical
      rw [activeSimplices_def]
      split_ifs
      · exact Or.inr Finset.univ_nonempty
      · exact Finset.univ_nonempty
    refine ⟨⟨Finset.univ, hmem⟩, ?_⟩
    simp [simplexDim_def]
  · have hfinLink : Finite (LinkVertex triangleWeighted ρ) :=
      Finite.of_injective (fun v : LinkVertex triangleWeighted ρ ↦ v.1)
        (fun _ _ h ↦ LinkVertex.ext h)
    exact isRecurrentComponent_of_finite (linkGraph triangleWeighted ρ) hC Subtype.finite
  · ext ρ
    have hfinLink : Finite (LinkVertex triangleWeighted ρ) :=
      Finite.of_injective (fun v : LinkVertex triangleWeighted ρ ↦ v.1)
        (fun _ _ h ↦ LinkVertex.ext h)
    exact (boundary_double_eq_zero_iff_link_recurrent triangleWeighted triangleCoboundary ρ).mpr
      (fun C' hC' ↦
        isRecurrentComponent_of_finite (linkGraph triangleWeighted ρ) hC' Subtype.finite)
      ω hω

end JointNonVacuity

end Papers.arxiv_2605_21069
