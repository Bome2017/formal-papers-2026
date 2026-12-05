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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Probability.MarkovChain.Recurrence

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Weighted Graphs, Energy Forms, Formal Laplacians, and Markov Kernels

This module formalizes the weighted-graph setting of Section 2.2 and the connected-component
reversible Markov chains of Section 4 of Bartmann and Keller, *The complex property of the
boundary operator on simplicial complexes* (`arXiv:2605.21069`):

- Locally summable weighted graphs `WeightedGraph V` with symmetric nonnegative zero-diagonal edge
  weights `b : V → V → ℝ` and positive vertex weights `m : V → ℝ`.
- Quadratic energy form `𝒬(f) = (1/2) ∑_{x, y} b(x, y) ‖f(x) - f(y)‖²`, finite-energy space
  `𝒟`, formal domain `ℱ`, inclusion `𝒟 ≤ ℱ`, and formal graph Laplacian `ℒ`.
- Connected components, reversible transition kernels `componentKernel`, and recurrence
  predicates `IsRecurrentComponent` and `IsRecurrent`.

## Main declarations

- `Papers.arxiv_2605_21069.WeightedGraph`,
  `Papers.arxiv_2605_21069.WeightedGraph.graphEnergy`,
  `Papers.arxiv_2605_21069.WeightedGraph.finiteEnergySpace`,
  `Papers.arxiv_2605_21069.WeightedGraph.formalDomain`,
  `Papers.arxiv_2605_21069.WeightedGraph.formalLaplacian`.
- `Papers.arxiv_2605_21069.WeightedGraph.IsConnectedComponent`,
  `Papers.arxiv_2605_21069.WeightedGraph.componentKernel`,
  `Papers.arxiv_2605_21069.WeightedGraph.IsRecurrentComponent`,
  `Papers.arxiv_2605_21069.WeightedGraph.IsRecurrent`.

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 2.2 (lines 141–153) and Section 4 (lines 227–231, 245, 254,
  308, 445).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2605_21069

/-- A locally summable weighted graph `(V, b, m)` in the sense of Keller–Lenz–Wojciechowski
(Section 2.2 of Bartmann–Keller). -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Symmetric nonnegative edge weight `b(x, y) ≥ 0`. -/
  b : V → V → ℝ
  /-- Nonnegativity of edge weights. -/
  b_nonneg : ∀ x y, 0 ≤ b x y
  /-- Symmetry of edge weights `b(x, y) = b(y, x)`. -/
  b_symm : ∀ x y, b x y = b y x
  /-- Vanishing diagonal `b(x, x) = 0`. -/
  b_diag : ∀ x, b x x = 0
  /-- Local summability `∑_{y ∈ V} b(x, y) < ∞` for all `x ∈ V`. -/
  b_summable : ∀ x, Summable (b x)
  /-- Positive vertex weight `m(x) > 0`. -/
  m : V → ℝ
  /-- Strict positivity of vertex weights. -/
  m_pos : ∀ x, 0 < m x

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

/-- Every vertex weight is nonzero. -/
theorem m_ne_zero (x : V) : G.m x ≠ 0 := (G.m_pos x).ne'

/-- Weighted vertex degree `deg(x) = ∑_{y ∈ V} b(x, y)`. -/
def deg (x : V) : ℝ := ∑' y : V, G.b x y

/-- Definitional equation for `deg`. -/
theorem deg_def (x : V) : G.deg x = ∑' y : V, G.b x y := rfl

/-- Weighted vertex degree is nonnegative. -/
theorem deg_nonneg (x : V) : 0 ≤ G.deg x :=
  tsum_nonneg fun y ↦ G.b_nonneg x y

/-- Quadratic energy form `𝒬(f) = (1/2) ∑_{x, y ∈ V} b(x, y) ‖f(x) - f(y)‖² ∈ [0, ∞]`. -/
def graphEnergy (f : V → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) *
    ∑' p : V × V, ENNReal.ofReal (G.b p.1 p.2 * ‖f p.1 - f p.2‖ ^ 2)

/-- Definitional equation for `graphEnergy`. -/
theorem graphEnergy_def (f : V → ℂ) :
    G.graphEnergy f = ENNReal.ofReal (1 / 2) *
      ∑' p : V × V, ENNReal.ofReal (G.b p.1 p.2 * ‖f p.1 - f p.2‖ ^ 2) := rfl

/-- Space `𝒟` of functions of finite energy `∑_{x, y ∈ V} b(x, y) ‖f(x) - f(y)‖² < ∞`. -/
def finiteEnergySpace : Submodule ℂ (V → ℂ) where
  carrier := {g | Summable (fun p : V × V ↦ G.b p.1 p.2 * ‖g p.1 - g p.2‖ ^ 2)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (G.b_nonneg _ _) (sq_nonneg _))
      (fun p ↦ ?_) ((hf.mul_left 2).add (hg.mul_left 2))
    have hb := G.b_nonneg p.1 p.2
    have htri : ‖(f + g) p.1 - (f + g) p.2‖ ≤ ‖f p.1 - f p.2‖ + ‖g p.1 - g p.2‖ := by
      simpa [sub_add_sub_comm] using norm_add_le (f p.1 - f p.2) (g p.1 - g p.2)
    have hsq1 : ‖(f + g) p.1 - (f + g) p.2‖ ^ 2 ≤ (‖f p.1 - f p.2‖ + ‖g p.1 - g p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : 0 ≤ (‖f p.1 - f p.2‖ - ‖g p.1 - g p.2‖) ^ 2 := sq_nonneg _
    nlinarith
  smul_mem' c {f} hf := by
    refine (hf.mul_left (‖c‖ ^ 2)).congr fun p ↦ ?_
    change ‖c‖ ^ 2 * (G.b p.1 p.2 * ‖f p.1 - f p.2‖ ^ 2) =
      G.b p.1 p.2 * ‖c * f p.1 - c * f p.2‖ ^ 2
    rw [← mul_sub, norm_mul, mul_pow]
    ring

/-- Membership characterization for `finiteEnergySpace G`. -/
@[simp]
theorem mem_finiteEnergySpace_iff {f : V → ℂ} :
    f ∈ G.finiteEnergySpace ↔ Summable (fun p : V × V ↦ G.b p.1 p.2 * ‖f p.1 - f p.2‖ ^ 2) :=
  Iff.rfl

/-- Formal domain `ℱ` of the graph Laplacian: `∑_{y ∈ V} b(x, y) ‖g(y)‖ < ∞` for all `x ∈ V`. -/
def formalDomain : Submodule ℂ (V → ℂ) where
  carrier := {g | ∀ x : V, Summable (fun y : V ↦ G.b x y * ‖g y‖)}
  zero_mem' := fun _ ↦ by simp
  add_mem' {f g} hf hg x := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (G.b_nonneg _ _) (norm_nonneg _))
      (fun y ↦ ?_) ((hf x).add (hg x))
    calc
      G.b x y * ‖(f + g) y‖ ≤ G.b x y * (‖f y‖ + ‖g y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (G.b_nonneg _ _)
      _ = G.b x y * ‖f y‖ + G.b x y * ‖g y‖ := mul_add _ _ _
  smul_mem' c {f} hf x := by
    simpa [norm_smul, mul_left_comm] using (hf x).const_smul ‖c‖

/-- Every finite-energy function lies in the formal domain `𝒟 ≤ ℱ` (`[KLW, Proposition 1.4(b)]`). -/
theorem finiteEnergySpace_le_formalDomain : G.finiteEnergySpace ≤ G.formalDomain := by
  intro f hf x
  have hrow : Summable (fun y : V ↦ G.b x y * ‖f x - f y‖ ^ 2) :=
    hf.comp_injective fun y₁ y₂ h ↦ (Prod.mk.inj h).2
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (G.b_nonneg _ _) (norm_nonneg _))
    (fun y ↦ ?_) (((G.b_summable x).mul_left (‖f x‖ + 1 / 2)).add (hrow.mul_left (1 / 2)))
  have hb := G.b_nonneg x y
  have htri : ‖f y‖ ≤ ‖f x‖ + ‖f x - f y‖ := by
    simpa [sub_sub_cancel, norm_sub_rev] using norm_add_le (f x) (f y - f x)
  have hsq : 0 ≤ (‖f x - f y‖ - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- Formal graph Laplacian `ℒ f(x) = m(x)⁻¹ ∑_{y ∈ V} b(x, y) (f(x) - f(y))`. -/
def formalLaplacian (f : V → ℂ) (x : V) : ℂ :=
  ((G.m x : ℂ))⁻¹ * ∑' y : V, (G.b x y : ℂ) * (f x - f y)

/-- Definitional equation for `formalLaplacian`. -/
theorem formalLaplacian_def (f : V → ℂ) (x : V) :
    G.formalLaplacian f x = ((G.m x : ℂ))⁻¹ * ∑' y : V, (G.b x y : ℂ) * (f x - f y) := rfl

/-- Summability of `y ↦ b(x, y) (f(x) - f(y))` for `f ∈ formalDomain G`. -/
theorem summable_formalLaplacian_term {f : V → ℂ} (hf : f ∈ G.formalDomain) (x : V) :
    Summable (fun y : V ↦ (G.b x y : ℂ) * (f x - f y)) := by
  have h1 : Summable (fun y : V ↦ (G.b x y : ℂ) * f x) :=
    (Complex.ofRealCLM.summable (G.b_summable x)).mul_right (f x)
  have h2 : Summable (fun y : V ↦ (G.b x y : ℂ) * f y) := by
    refine Summable.of_norm_bounded (hf x) fun y ↦ ?_
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G.b_nonneg x y)]
  simpa [mul_sub] using h1.sub h2

/-- The formal graph Laplacian restricted to `formalDomain G` as a `ℂ`-linear map. -/
def formalLaplacianLinearMap : G.formalDomain →ₗ[ℂ] (V → ℂ) where
  toFun f := G.formalLaplacian f.1
  map_add' f g := by
    ext x
    simp only [Submodule.coe_add, Pi.add_apply, formalLaplacian_def]
    have hsplit : ∀ y : V, (G.b x y : ℂ) * ((f.1 x + g.1 x) - (f.1 y + g.1 y)) =
        (G.b x y : ℂ) * (f.1 x - f.1 y) + (G.b x y : ℂ) * (g.1 x - g.1 y) := fun y ↦ by ring
    simp_rw [hsplit]
    rw [Summable.tsum_add (G.summable_formalLaplacian_term f.2 x)
      (G.summable_formalLaplacian_term g.2 x), mul_add]
  map_smul' c f := by
    ext x
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, formalLaplacian_def,
      RingHom.id_apply]
    have hsplit : ∀ y : V, (G.b x y : ℂ) * (c * f.1 x - c * f.1 y) =
        c * ((G.b x y : ℂ) * (f.1 x - f.1 y)) := fun y ↦ by ring
    simp_rw [hsplit, tsum_mul_left]
    ring

/-! ### Connected components, reversible Markov chains, and recurrence -/

/-- Edge adjacency `0 < b(x, y)` on `V`. -/
def Adj (x y : V) : Prop := 0 < G.b x y

/-- Definitional equation for `Adj`. -/
theorem Adj_def (x y : V) : G.Adj x y ↔ 0 < G.b x y := Iff.rfl

/-- Graph reachability `Relation.ReflTransGen G.Adj`. -/
def Reachable (x y : V) : Prop := Relation.ReflTransGen G.Adj x y

/-- Definitional equation for `Reachable`. -/
theorem Reachable_def (x y : V) : G.Reachable x y ↔ Relation.ReflTransGen G.Adj x y := Iff.rfl

/-- Reachability is reflexive. -/
theorem reachable_refl (x : V) : G.Reachable x x := Relation.ReflTransGen.refl

/-- Reachability is symmetric. -/
theorem reachable_symm {x y : V} (h : G.Reachable x y) : G.Reachable y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ hbc ih =>
    have hcb : G.Adj v u := by
      unfold Adj at hbc ⊢
      rwa [G.b_symm]
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hcb) ih

/-- Reachability is transitive. -/
theorem reachable_trans {x y z : V} (hxy : G.Reachable x y) (hyz : G.Reachable y z) :
    G.Reachable x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- A subset `C : Set V` is a connected component of `G` if `C = {y | G.Reachable x y}` for some
`x ∈ C`. -/
def IsConnectedComponent (C : Set V) : Prop :=
  ∃ x ∈ C, C = {y | G.Reachable x y}

/-- Every vertex belongs to a unique connected component `{y | G.Reachable x y}`. -/
theorem isConnectedComponent_reachable (x : V) :
    G.IsConnectedComponent {y | G.Reachable x y} :=
  ⟨x, G.reachable_refl x, rfl⟩

/-- Between distinct connected components `C₁ ≠ C₂`, edge weights vanish (`b(x, y) = 0`). -/
theorem b_eq_zero_of_not_reachable {x y : V} (h : ¬ G.Reachable x y) : G.b x y = 0 := by
  by_contra hne
  have hpos : 0 < G.b x y := lt_of_le_of_ne (G.b_nonneg x y) (Ne.symm hne)
  exact h (Relation.ReflTransGen.single hpos)

/-- On a connected component `C` with at least two vertices, every vertex `x ∈ C` has strictly
positive weighted degree `0 < G.deg x`. -/
theorem deg_pos_of_nontrivial {C : Set V} (hC : G.IsConnectedComponent C) (hnt : ¬ Subsingleton C)
    {x : V} (hx : x ∈ C) : 0 < G.deg x := by
  rcases hC with ⟨x₀, _, rfl⟩
  rw [not_subsingleton_iff_nontrivial] at hnt
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩, hyz⟩ := hnt.exists_pair_ne
  have hyz' : y ≠ z := fun h ↦ hyz (Subtype.ext h)
  have hreach_xy : G.Reachable x y := G.reachable_trans (G.reachable_symm hx) hy
  have hreach_xz : G.Reachable x z := G.reachable_trans (G.reachable_symm hx) hz
  have hex_step : ∃ w, G.Adj x w := by
    by_cases hxy : x = y
    · subst hxy
      cases Relation.ReflTransGen.cases_head hreach_xz with
      | inl hxz0 => exact absurd hxz0 hyz'
      | inr hstep => obtain ⟨w, hxw, _⟩ := hstep; exact ⟨w, hxw⟩
    · cases Relation.ReflTransGen.cases_head hreach_xy with
      | inl hxy0 => exact absurd hxy0 hxy
      | inr hstep => obtain ⟨w, hxw, _⟩ := hstep; exact ⟨w, hxw⟩
  obtain ⟨w, hxw⟩ := hex_step
  exact lt_of_lt_of_le hxw (Summable.le_tsum (G.b_summable x) w (fun u _ ↦ G.b_nonneg x u))

/-- Discrete measurable space on any subtype `C : Set V`. -/
scoped instance instMeasurableSpaceSubtype (C : Set V) :
    MeasurableSpace C := ⊤

/-- Reversible transition kernel `P(x, y) = b(x, y) / deg(x)` on a non-singleton connected
component `C`. -/
def componentKernel {C : Set V} (_hC : G.IsConnectedComponent C) (_hnt : ¬ Subsingleton C) :
    Kernel C C where
  toFun x := Measure.sum (fun y : C ↦
    ENNReal.ofReal (G.b x.1 y.1 / G.deg x.1) • Measure.dirac y)
  measurable' := Measurable.of_discrete

/-- `componentKernel` is a Markov kernel on any non-singleton connected component `C`. -/
instance instIsMarkovKernelComponentKernel {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) : IsMarkovKernel (G.componentKernel hC hnt) where
  isProbabilityMeasure x := by
    constructor
    rw [componentKernel]
    dsimp only [Kernel.coe_mk]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    have hdeg_pos : 0 < G.deg x.1 := G.deg_pos_of_nontrivial hC hnt x.2
    have hsum_c : Summable (fun y : C ↦ G.b x.1 y.1) :=
      (G.b_summable x.1).subtype (p := fun y ↦ y ∈ C)
    have hsum_eq : (∑' y : C, G.b x.1 y.1) = G.deg x.1 := by
      rw [deg, tsum_subtype C (G.b x.1)]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y ∈ C
      · simp [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy]
        rcases hC with ⟨x₀, _, rfl⟩
        exact (G.b_eq_zero_of_not_reachable fun hxy ↦ hy (G.reachable_trans x.2 hxy)).symm
    have hsum_div : Summable (fun y : C ↦ G.b x.1 y.1 / G.deg x.1) :=
      hsum_c.div_const (G.deg x.1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun y : C ↦ G.b x.1 y.1 / G.deg x.1)
      (fun y ↦ div_nonneg (G.b_nonneg x.1 y.1) hdeg_pos.le) hsum_div]
    rw [tsum_div_const, hsum_eq, div_self hdeg_pos.ne', ENNReal.ofReal_one]

/-- A connected component `C` is recurrent if either `C` is a singleton (an isolated vertex) or
every state of the reversible Markov chain `G.componentKernel hC hnt` is recurrent in the sense of
`ProbabilityTheory.Kernel.IsRecurrent`. -/
def IsRecurrentComponent (G : WeightedGraph V) (C : Set V) : Prop := by
  classical
  exact if hC : G.IsConnectedComponent C then
    if hnt : Subsingleton C then True
    else ∀ x : C, (G.componentKernel hC hnt).IsRecurrent x
  else False

/-- Definitional equation for `IsRecurrentComponent`. -/
theorem IsRecurrentComponent_def (G : WeightedGraph V) (C : Set V) :
    G.IsRecurrentComponent C ↔
      by classical exact if hC : G.IsConnectedComponent C then
        if hnt : Subsingleton C then True
        else ∀ x : C, (G.componentKernel hC hnt).IsRecurrent x
      else False := Iff.rfl

/-- A weighted graph `G` is recurrent if every connected component of `G` is recurrent. -/
def IsRecurrent (G : WeightedGraph V) : Prop :=
  ∀ C : Set V, G.IsConnectedComponent C → G.IsRecurrentComponent C

/-- Single-step transition probability
`(componentKernel x) {y} = ENNReal.ofReal (b(x,y)/deg(x))`. -/
theorem componentKernel_apply_singleton {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (x y : C) :
    (G.componentKernel hC hnt x) {y} = ENNReal.ofReal (G.b x.1 y.1 / G.deg x.1) := by
  classical
  rw [componentKernel]
  dsimp only [Kernel.coe_mk]
  rw [Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
  · simp
  · intro z hzy
    simp [hzy]

/-- Any two states in a non-singleton connected component communicate under `componentKernel`. -/
theorem componentKernel_communicates {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (x y : C) :
    (G.componentKernel hC hnt).Communicates x y := by
  have hreach : ∀ a b : V, G.Reachable a b → ∀ ha : a ∈ C, ∀ hb : b ∈ C,
      (G.componentKernel hC hnt).Reaches ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | refl => intro ha hb; exact ProbabilityTheory.Kernel.Reaches.refl _
    | @tail u v h12 huv ih =>
      intro ha hv
      have hu : u ∈ C := by
        rcases ‹G.IsConnectedComponent C› with ⟨a₀, _, hCeq⟩
        rw [hCeq]
        have ha' : G.Reachable a₀ a := by simpa [hCeq] using ha
        unfold Reachable at ha'
        exact Relation.ReflTransGen.trans ha' h12
      refine (ih ha hu).trans ((ProbabilityTheory.Kernel.reaches_def
        (κ := G.componentKernel hC hnt) ⟨u, hu⟩ ⟨v, hv⟩).mpr ⟨1, ?_⟩)
      rw [pow_one, G.componentKernel_apply_singleton hC hnt _ ⟨v, hv⟩]
      have hdeg := G.deg_pos_of_nontrivial hC hnt hu
      simp [div_pos huv hdeg]
  rcases hC with ⟨x₀, _, hCeq⟩
  have hx : G.Reachable x₀ x.1 := by simpa [hCeq] using x.2
  have hy : G.Reachable x₀ y.1 := by simpa [hCeq] using y.2
  exact (ProbabilityTheory.Kernel.communicates_def x y).mpr
    ⟨hreach x.1 y.1 (G.reachable_trans (G.reachable_symm hx) hy) x.2 y.2,
     hreach y.1 x.1 (G.reachable_trans (G.reachable_symm hy) hx) y.2 x.2⟩

/-- Every connected component of a locally summable weighted graph is countable. -/
theorem countable_of_isConnectedComponent {C : Set V} (hC : G.IsConnectedComponent C) :
    Countable C := by
  classical
  rcases hC with ⟨x₀, _, rfl⟩
  let step : Set V → Set V := fun S ↦ S ∪ ⋃ x ∈ S, {y : V | 0 < G.b x y}
  have hstep_cnt : ∀ S : Set V, S.Countable → (step S).Countable := by
    intro S hS
    refine hS.union (hS.biUnion fun x _ ↦ ?_)
    have hsub : {y : V | 0 < G.b x y} ⊆ Function.support (G.b x) := fun y hy ↦ ne_of_gt hy
    exact (G.b_summable x).countable_support.mono hsub
  have hball_cnt : ∀ n : ℕ, ((step^[n]) {x₀}).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton x₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hstep_cnt _ ih
  have hsub : {y : V | G.Reachable x₀ y} ⊆ ⋃ n : ℕ, (step^[n]) {x₀} := by
    intro y hy
    induction hy with
    | refl => exact Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x₀⟩
    | @tail u v _ huv ih =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ih
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact Or.inr (Set.mem_biUnion hn huv)
  exact (Set.countable_iUnion hball_cnt).mono hsub

/-- Real-valued `n`-step transition probabilities `P^n(x, y)` on a non-singleton component `C`. -/
def iterP {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) : ℕ → C → C → ℝ
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n + 1, x, y => ∑' z : C, iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1)

/-- Zero-step equation for `iterP`. -/
theorem iterP_zero {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (x y : C) :
    G.iterP hC hnt 0 x y = by classical exact if x = y then 1 else 0 := rfl

/-- Step equation for `iterP`. -/
theorem iterP_succ {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (n : ℕ) (x y : C) :
    G.iterP hC hnt (n + 1) x y =
      ∑' z : C, G.iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1) := rfl

/-- Nonnegativity of `n`-step transition probabilities `iterP`. -/
theorem iterP_nonneg {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (n : ℕ) (x y : C) : 0 ≤ G.iterP hC hnt n x y := by
  induction n generalizing x y with
  | zero =>
    classical
    simp only [iterP]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [iterP]
    refine tsum_nonneg fun z ↦ mul_nonneg (ih x z) ?_
    exact div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _)

/-- Summability and total probability `1` for `iterP hC hnt n x`. -/
theorem iterP_summable_and_tsum_eq_one {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (n : ℕ) (x : C) :
    Summable (fun y : C ↦ G.iterP hC hnt n x y) ∧ (∑' y : C, G.iterP hC hnt n x y) = 1 := by
  have : Countable C := G.countable_of_isConnectedComponent hC
  have hrow : ∀ z : C, Summable (fun y : C ↦ G.b z.1 y.1 / G.deg z.1) ∧
      (∑' y : C, G.b z.1 y.1 / G.deg z.1) = 1 := by
    intro z
    have hdeg := G.deg_pos_of_nontrivial hC hnt z.2
    have hs : Summable (fun y : C ↦ G.b z.1 y.1) :=
      (G.b_summable z.1).subtype (p := fun y ↦ y ∈ C)
    refine ⟨hs.div_const _, ?_⟩
    have hsub_eq : (∑' y : C, G.b z.1 y.1) = ∑' y : V, C.indicator (G.b z.1) y :=
      tsum_subtype C (G.b z.1)
    rw [tsum_div_const, hsub_eq]
    have heq : (∑' y : V, C.indicator (G.b z.1) y) = G.deg z.1 := by
      rw [deg]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y ∈ C
      · simp [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy]
        rcases hC with ⟨x₀, _, rfl⟩
        exact (G.b_eq_zero_of_not_reachable fun h ↦ hy (G.reachable_trans z.2 h)).symm
    rw [heq, div_self hdeg.ne']
  induction n generalizing x with
  | zero =>
    classical
    refine ⟨summable_of_ne_finset_zero (s := {x}) fun y hy ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hy
      simp [iterP, Ne.symm hy]
    · rw [tsum_eq_single x]
      · simp [iterP]
      · intro y hy; simp [iterP, Ne.symm hy]
  | succ n ih =>
    obtain ⟨hs_n, hsum_n⟩ := ih x
    have hbound : ∀ z : C,
        Summable (fun y : C ↦ G.iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1)) :=
      fun z ↦ (hrow z).1.mul_left _
    have htsum_z : ∀ z : C,
        (∑' y : C, G.iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1)) = G.iterP hC hnt n x z := by
      intro z
      rw [tsum_mul_left, (hrow z).2, mul_one]
    have hnn : ∀ p : C × C, 0 ≤ G.iterP hC hnt n x p.1 * (G.b p.1.1 p.2.1 / G.deg p.1.1) :=
      fun p ↦ mul_nonneg (G.iterP_nonneg hC hnt n x p.1)
        (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))
    have hprod : Summable (fun p : C × C ↦
        G.iterP hC hnt n x p.1 * (G.b p.1.1 p.2.1 / G.deg p.1.1)) := by
      rw [summable_prod_of_nonneg hnn]
      refine ⟨hbound, ?_⟩
      simp_rw [htsum_z]
      exact hs_n
    refine ⟨((summable_prod_of_nonneg fun p : C × C ↦ hnn (p.2, p.1)).mp hprod.prod_symm).2, ?_⟩
    simp_rw [iterP]
    rw [Summable.tsum_comm hprod]
    simp_rw [htsum_z]
    exact hsum_n

/-- Identification of the `n`-step Markov kernel `((componentKernel)^n) x {y}` with `iterP`. -/
theorem pow_componentKernel_apply_singleton {C : Set V} (hC : G.IsConnectedComponent C)
    (hnt : ¬ Subsingleton C) (n : ℕ) (x y : C) :
    ((G.componentKernel hC hnt) ^ n) x {y} = ENNReal.ofReal (G.iterP hC hnt n x y) := by
  have : Countable C := G.countable_of_isConnectedComponent hC
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, ProbabilityTheory.Kernel.one_def, ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    simp only [iterP]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  | succ n ih =>
    rw [pow_succ']
    change ((G.componentKernel hC hnt) ∘ₖ ((G.componentKernel hC hnt) ^ n)) x {y} = _
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurableSet_singleton y)]
    rw [← (((G.componentKernel hC hnt) ^ n) x).sum_smul_dirac, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, ih,
      G.componentKernel_apply_singleton hC hnt, smul_eq_mul]
    have hnn : ∀ z : C, 0 ≤ G.iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1) := fun z ↦
      mul_nonneg (G.iterP_nonneg hC hnt n x z) (div_nonneg (G.b_nonneg _ _) (G.deg_nonneg _))
    have hs : Summable (fun z : C ↦ G.iterP hC hnt n x z * (G.b z.1 y.1 / G.deg z.1)) := by
      refine Summable.of_nonneg_of_le hnn (fun z ↦ ?_)
        (G.iterP_summable_and_tsum_eq_one hC hnt n x).1
      have hdeg := G.deg_pos_of_nontrivial hC hnt z.2
      have hle1 : G.b z.1 y.1 / G.deg z.1 ≤ 1 := by
        rw [div_le_one hdeg]
        exact Summable.le_tsum (G.b_summable z.1) y.1 (fun w _ ↦ G.b_nonneg z.1 w)
      exact mul_le_of_le_one_right (G.iterP_nonneg hC hnt n x z) hle1
    rw [iterP, ENNReal.ofReal_tsum_of_nonneg hnn hs]
    refine tsum_congr fun z ↦ ?_
    rw [ENNReal.ofReal_mul (G.iterP_nonneg hC hnt n x z)]

end WeightedGraph

end Papers.arxiv_2605_21069
