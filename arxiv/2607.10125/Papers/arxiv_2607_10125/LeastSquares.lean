module

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2607_10125.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Least-Squares Lemma for Square-Closed Edge-Labels

This module formalizes Section 3 (*A least-squares lemma for square-closed edge labels*) of
Christopher Williamson, *Finite Three-Colourable $(0,2)$-Graphs Are Bipartite*
(`arXiv:2607.10125v1`, `final02__1_.tex`, lines 115–275).

On any simple graph `G`, a *real edge-label* (`Papers.arxiv_2607_10125.EdgeLabel`) is a real-valued
function `ω` on oriented edges (`G.Dart`) satisfying skew-symmetry `ω d.symm = -ω d`. Its squared
norm `EdgeLabel.normSq` sums the orientation-independent squared weights `EdgeLabel.sym2Sq` over
all undirected edges of `G`. The discrete gradient `Papers.arxiv_2607_10125.edgeGrad` sends
`f : V → ℝ` to `(x, y) ↦ f y - f x`, and the discrete divergence
`Papers.arxiv_2607_10125.edgeDiv` sends `ω` to `x ↦ ∑_{y ~ x} ω(x, y)`.

An edge-label `α` is *square-closed* (`EdgeLabel.IsSquareClosed`) if its sum `EdgeLabel.walkSum`
around every `4`-cycle of `G` vanishes. Minimizing `normSq` over the affine coset
`{α + edgeGrad G f | f : V → ℝ}` produces a divergence-free square-closed representative `ω`. On a
finite `(0,2)`-graph, every divergence-free square-closed edge-label vanishes identically by a
maximum-edge double-counting argument across the neighbour-complement bijection
`IsZeroTwoGraph.neighborDiffEquiv`, yielding `α = edgeGrad G F` for `F = -f₀`. Because
`isCycle_four_iff` and `isCycle_neighborDiffEquiv` hold for arbitrary `(0,2)`-graphs without
assuming triangle-freeness, the vanishing theorem and gradient-representation lemma are stated at
their natural generality for all finite `(0,2)`-graphs without an unused `CliqueFree 3` binder.

## Main declarations

* Real edge-labels and `ℝ`-module structure:
  `EdgeLabel`, `EdgeLabel.map_symm`, `EdgeLabel.eval`, `EdgeLabel.eval_def`, `EdgeLabel.eval_symm`.
* Squared edge weights and norm:
  `EdgeLabel.sym2Sq`, `EdgeLabel.sym2Sq_def`, `EdgeLabel.sym2Sq_mk_of_adj`,
  `EdgeLabel.sym2Sq_mk_of_not_adj`, `EdgeLabel.sym2Sq_dart_edge`, `EdgeLabel.sym2Sq_nonneg`,
  `EdgeLabel.normSq`, `EdgeLabel.normSq_def`, `EdgeLabel.normSq_eq_sum_edgeFinset`,
  `EdgeLabel.two_mul_normSq_eq_sum_dart`, `EdgeLabel.normSq_nonneg`,
  `EdgeLabel.normSq_eq_zero_iff`, `EdgeLabel.edgeNorm`, `EdgeLabel.edgeNorm_def`,
  `EdgeLabel.edgeNorm_nonneg`, `EdgeLabel.edgeNorm_sq`, `EdgeLabel.edgeNorm_eq_zero_iff`,
  `EdgeLabel.edgeNorm_le_iff_normSq_le`.
* Discrete gradient and divergence:
  `edgeGrad`, `edgeGrad_def`, `edgeGrad_apply`, `edgeGrad_eval`, `edgeDiv`, `edgeDiv_apply`,
  `edgeDiv_apply_eq_sum_neighborSet`, `edgeDiv_apply_eq_sum_neighborFinset`.
* Walk sums and square-closed edge-labels:
  `EdgeLabel.walkSum`, `EdgeLabel.walkSum_def`, `EdgeLabel.walkSum_nil`,
  `EdgeLabel.walkSum_cons`, `EdgeLabel.walkSum_append`, `EdgeLabel.walkSum_reverse`,
  `edgeGrad_walkSum`, `edgeGrad_walkSum_closed`, `EdgeLabel.IsSquareClosed`,
  `EdgeLabel.isSquareClosed_def`, `EdgeLabel.isSquareClosed_iff_four_cycle`,
  `isSquareClosed_edgeGrad`.
* Least-squares minimizer, divergence-free stationarity, and exactness on finite `(0,2)`-graphs:
  `exists_isMin_normSq_add_edgeGrad`, `exists_isMin_edgeNorm_add_edgeGrad`,
  `sum_dart_mul_edgeGrad`, `edgeDiv_eq_zero_of_forall_normSq_le_add_edgeGrad`,
  `eq_zero_of_isSquareClosed_of_edgeDiv_eq_zero`, `exists_edgeGrad_eq_of_isSquareClosed`,
  `isSquareClosed_iff_exists_edgeGrad`.
* Sharpness witnesses:
  `boxSquareCirculation`, `not_isSquareClosed_boxSquareCirculation`,
  `not_exists_edgeGrad_eq_boxSquareCirculation`, `boxSquareCirculation_sharpness`,
  `triangleCirculation`, `isSquareClosed_triangleCirculation`,
  `not_exists_edgeGrad_eq_triangleCirculation`.

## Source correspondence

* Section 3, real edge-labels and squared norm (`final02__1_.tex`, lines 117–125):
  `EdgeLabel`, `EdgeLabel.sym2Sq`, `EdgeLabel.normSq`, `EdgeLabel.edgeNorm`.
* Section 3, gradient and divergence (`final02__1_.tex`, lines 127–134):
  `edgeGrad`, `edgeDiv`.
* Section 3, compact norm-minimizer step (`final02__1_.tex`, lines 149–177):
  `exists_isMin_normSq_add_edgeGrad`, `exists_isMin_edgeNorm_add_edgeGrad`.
* Section 3, equation `eq:div-free` (`final02__1_.tex`, lines 181–222):
  `edgeDiv_eq_zero_of_forall_normSq_le_add_edgeGrad`.
* Section 3, equation `eq:too-large` and vanishing of divergence-free square-closed labels
  (`final02__1_.tex`, lines 224–269):
  `eq_zero_of_isSquareClosed_of_edgeDiv_eq_zero`.
* Section 3, Lemma 6 (`lem:least-squares`, lines 136–141, generalized to all finite
  `(0,2)`-graphs):
  `exists_edgeGrad_eq_of_isSquareClosed`, `isSquareClosed_iff_exists_edgeGrad`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_10125

/-! ### 1. Real Edge-Labels on Oriented Edges -/

/-- A real edge-label on a simple graph `G`: a real-valued function on oriented edges (`G.Dart`)
that changes sign under orientation reversal (`ω d.symm = -ω d`). -/
structure EdgeLabel {V : Type*} (G : SimpleGraph V) where
  /-- Underlying real-valued function on the oriented edges of `G`. -/
  toFun : G.Dart → ℝ
  /-- Skew-symmetry under reversing the orientation of a dart. -/
  map_symm' : ∀ d : G.Dart, toFun d.symm = -toFun d

namespace EdgeLabel

section Basic

variable {V : Type*} {G : SimpleGraph V}

/-- `FunLike` coercion from `EdgeLabel G` to functions `G.Dart → ℝ`. -/
instance instFunLike : FunLike (EdgeLabel G) G.Dart ℝ where
  coe := EdgeLabel.toFun
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ rfl
    rfl

@[simp, grind =]
theorem coe_mk (f : G.Dart → ℝ) (hf : ∀ d : G.Dart, f d.symm = -f d) :
    ⇑(EdgeLabel.mk f hf) = f :=
  rfl

/-- Two real edge-labels are equal if and only if they agree on every dart of `G`. -/
@[ext]
theorem ext {ω₁ ω₂ : EdgeLabel G} (h : ∀ d : G.Dart, ω₁ d = ω₂ d) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

/-- Reversing the orientation of a dart negates its edge-label. -/
@[simp, grind =]
theorem map_symm (ω : EdgeLabel G) (d : G.Dart) : ω d.symm = -ω d :=
  ω.map_symm' d

/-- Zero edge-label assigning `0` to every dart. -/
instance instZero : Zero (EdgeLabel G) where
  zero := ⟨0, fun _ ↦ neg_zero.symm⟩

/-- Pointwise addition of real edge-labels. -/
instance instAdd : Add (EdgeLabel G) where
  add ω₁ ω₂ := ⟨fun d ↦ ω₁ d + ω₂ d, fun d ↦ by rw [ω₁.map_symm, ω₂.map_symm, neg_add]⟩

/-- Pointwise negation of a real edge-label. -/
instance instNeg : Neg (EdgeLabel G) where
  neg ω := ⟨fun d ↦ -ω d, fun d ↦ by rw [ω.map_symm]⟩

/-- Pointwise subtraction of real edge-labels. -/
instance instSub : Sub (EdgeLabel G) where
  sub ω₁ ω₂ := ⟨fun d ↦ ω₁ d - ω₂ d, fun d ↦ by rw [ω₁.map_symm, ω₂.map_symm]; ring⟩

/-- Pointwise natural-number scalar multiplication on `EdgeLabel G`. -/
instance instSMulNat : SMul ℕ (EdgeLabel G) where
  smul n ω := ⟨fun d ↦ n • ω d, fun d ↦ by rw [ω.map_symm, smul_neg]⟩

/-- Pointwise integer scalar multiplication on `EdgeLabel G`. -/
instance instSMulInt : SMul ℤ (EdgeLabel G) where
  smul z ω := ⟨fun d ↦ z • ω d, fun d ↦ by rw [ω.map_symm, smul_neg]⟩

/-- Pointwise real scalar multiplication on `EdgeLabel G`. -/
instance instSMulReal : SMul ℝ (EdgeLabel G) where
  smul r ω := ⟨fun d ↦ r • ω d, fun d ↦ by rw [ω.map_symm, smul_neg]⟩

@[simp, grind =]
theorem zero_apply (d : G.Dart) : (0 : EdgeLabel G) d = 0 := rfl

@[simp, grind =]
theorem add_apply (ω₁ ω₂ : EdgeLabel G) (d : G.Dart) : (ω₁ + ω₂) d = ω₁ d + ω₂ d := rfl

@[simp, grind =]
theorem neg_apply (ω : EdgeLabel G) (d : G.Dart) : (-ω) d = -ω d := rfl

@[simp, grind =]
theorem sub_apply (ω₁ ω₂ : EdgeLabel G) (d : G.Dart) : (ω₁ - ω₂) d = ω₁ d - ω₂ d := rfl

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (ω : EdgeLabel G) (d : G.Dart) : (n • ω) d = n • ω d := rfl

@[simp, grind =]
theorem zsmul_apply (z : ℤ) (ω : EdgeLabel G) (d : G.Dart) : (z • ω) d = z • ω d := rfl

@[simp, grind =]
theorem smul_apply (r : ℝ) (ω : EdgeLabel G) (d : G.Dart) : (r • ω) d = r • ω d := rfl

/-- Additive commutative group structure on `EdgeLabel G`. -/
instance instAddCommGroup : AddCommGroup (EdgeLabel G) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `EdgeLabel G`. -/
instance instModuleReal : Module ℝ (EdgeLabel G) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Evaluate an edge-label `ω` on an oriented adjacency witness `h : G.Adj x y`. -/
def eval (ω : EdgeLabel G) {x y : V} (h : G.Adj x y) : ℝ := ω ⟨(x, y), h⟩

/-- Definitional expansion of `EdgeLabel.eval`. -/
theorem eval_def (ω : EdgeLabel G) {x y : V} (h : G.Adj x y) : ω.eval h = ω ⟨(x, y), h⟩ := rfl

/-- Reversing the endpoints of an adjacency proof negates `EdgeLabel.eval`. -/
theorem eval_symm (ω : EdgeLabel G) {x y : V} (h : G.Adj x y) : ω.eval h.symm = -ω.eval h :=
  ω.map_symm ⟨(x, y), h⟩

@[simp]
theorem zero_eval {x y : V} (h : G.Adj x y) : (0 : EdgeLabel G).eval h = 0 := rfl

@[simp]
theorem add_eval (ω₁ ω₂ : EdgeLabel G) {x y : V} (h : G.Adj x y) :
    (ω₁ + ω₂).eval h = ω₁.eval h + ω₂.eval h := rfl

@[simp]
theorem neg_eval (ω : EdgeLabel G) {x y : V} (h : G.Adj x y) : (-ω).eval h = -ω.eval h := rfl

@[simp]
theorem sub_eval (ω₁ ω₂ : EdgeLabel G) {x y : V} (h : G.Adj x y) :
    (ω₁ - ω₂).eval h = ω₁.eval h - ω₂.eval h := rfl

@[simp]
theorem smul_eval (r : ℝ) (ω : EdgeLabel G) {x y : V} (h : G.Adj x y) :
    (r • ω).eval h = r • ω.eval h := rfl

end Basic

/-! ### 2. Squared Norm of an Edge-Label -/

section NormSq

variable {V : Type*} {G : SimpleGraph V}

/-- Orientation-independent squared edge weight on `Sym2 V`: assigns `ω(x, y)^2` when `x` and `y`
are adjacent and `0` otherwise. Well-defined because reversing orientation negates `ω` without
changing its square. -/
noncomputable def sym2Sq (ω : EdgeLabel G) : Sym2 V → ℝ :=
  have := Classical.propDecidable
  Sym2.lift ⟨fun x y ↦ if h : G.Adj x y then (ω ⟨(x, y), h⟩) ^ 2 else 0, fun x y ↦ by
    by_cases h : G.Adj x y
    · have h' : G.Adj y x := h.symm
      simp only [h, h', ↓reduceDIte]
      have hsymm : (⟨(y, x), h'⟩ : G.Dart) = (⟨(x, y), h⟩ : G.Dart).symm := rfl
      rw [hsymm, ω.map_symm, neg_sq]
    · have h' : ¬ G.Adj y x := fun hyx ↦ h hyx.symm
      simp [h, h']⟩

/-- Evaluation of `EdgeLabel.sym2Sq` on an unordered pair `s(x, y)`. -/
theorem sym2Sq_def (ω : EdgeLabel G) (x y : V) :
    ω.sym2Sq s(x, y) =
      @dite ℝ (G.Adj x y) (Classical.propDecidable _) (fun h ↦ (ω ⟨(x, y), h⟩) ^ 2) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem sym2Sq_mk_of_adj (ω : EdgeLabel G) {x y : V} (h : G.Adj x y) :
    ω.sym2Sq s(x, y) = (ω ⟨(x, y), h⟩) ^ 2 := by
  simp [sym2Sq_def, h]

@[simp, grind =]
theorem sym2Sq_mk_of_not_adj (ω : EdgeLabel G) {x y : V} (h : ¬ G.Adj x y) :
    ω.sym2Sq s(x, y) = 0 := by
  simp [sym2Sq_def, h]

@[simp]
theorem sym2Sq_dart_edge (ω : EdgeLabel G) (d : G.Dart) :
    ω.sym2Sq d.edge = (ω d) ^ 2 :=
  ω.sym2Sq_mk_of_adj d.adj

/-- The squared weight `ω.sym2Sq e` is nonnegative on every unordered pair `e : Sym2 V`. -/
theorem sym2Sq_nonneg (ω : EdgeLabel G) (e : Sym2 V) : 0 ≤ ω.sym2Sq e := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h : G.Adj x y
    · rw [ω.sym2Sq_mk_of_adj h]
      exact sq_nonneg _
    · rw [ω.sym2Sq_mk_of_not_adj h]

@[simp]
theorem sym2Sq_zero (e : Sym2 V) : (0 : EdgeLabel G).sym2Sq e = 0 := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h : G.Adj x y <;> simp [h]

@[simp]
theorem sym2Sq_neg (ω : EdgeLabel G) (e : Sym2 V) : (-ω).sym2Sq e = ω.sym2Sq e := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h : G.Adj x y <;> simp [h]

/-- Squared Euclidean norm `‖ω‖^2 = ∑_{e ∈ E(G)} ω(e)^2` of an edge-label on a finite graph `G`. -/
noncomputable def normSq [Finite V] (ω : EdgeLabel G) : ℝ :=
  ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, ω.sym2Sq e

/-- Expansion of `EdgeLabel.normSq` as a `finsum` over `G.edgeSet`. -/
theorem normSq_def [Finite V] (ω : EdgeLabel G) :
    ω.normSq = ∑ᶠ e : G.edgeSet, ω.sym2Sq e.1 := by
  classical
  cases nonempty_fintype V
  rw [normSq, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun e he ↦ ⟨e, (Set.Finite.mem_toFinset _).mp he⟩)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun e _ ↦ ⟨e.1, (Set.Finite.mem_toFinset _).mpr e.2, rfl⟩) (fun _ _ ↦ rfl)

/-- On a `Fintype` vertex type with decidable adjacency, `ω.normSq` equals the sum of `ω.sym2Sq`
over `G.edgeFinset`. -/
theorem normSq_eq_sum_edgeFinset [Fintype V] [DecidableRel G.Adj] (ω : EdgeLabel G) :
    ω.normSq = ∑ e ∈ G.edgeFinset, ω.sym2Sq e := by
  rw [normSq]
  congr 1
  ext e
  simp

/-- Twice the squared norm of `ω` equals the sum of `(ω d)^2` over all oriented darts `d : G.Dart`,
since each undirected edge contributes two opposite darts of equal square. -/
theorem two_mul_normSq_eq_sum_dart [Fintype V] [DecidableRel G.Adj] (ω : EdgeLabel G) :
    2 * ω.normSq = ∑ d : G.Dart, (ω d) ^ 2 := by
  classical
  rw [ω.normSq_eq_sum_edgeFinset, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hedge : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hedge
    let d₀ : G.Dart := ⟨(u, v), huv⟩
    have hfib : ({d : G.Dart | d.edge = s(u, v)} : Finset G.Dart) = {d₀, d₀.symm} :=
      d₀.edge_fiber
    rw [ω.sym2Sq_mk_of_adj huv, hfib,
      Finset.sum_pair d₀.symm_ne.symm, ω.map_symm, neg_sq, two_mul]

/-- The squared norm of any real edge-label on a finite graph is nonnegative. -/
theorem normSq_nonneg [Finite V] (ω : EdgeLabel G) : 0 ≤ ω.normSq := by
  classical
  cases nonempty_fintype V
  have hsum : 0 ≤ ∑ d : G.Dart, (ω d) ^ 2 :=
    Finset.sum_nonneg fun d _ ↦ sq_nonneg (ω d)
  linarith [ω.two_mul_normSq_eq_sum_dart]

@[simp]
theorem normSq_zero [Finite V] : (0 : EdgeLabel G).normSq = 0 := by
  simp [normSq]

@[simp]
theorem normSq_neg [Finite V] (ω : EdgeLabel G) : (-ω).normSq = ω.normSq := by
  simp [normSq]

/-- The squared norm of `ω` vanishes if and only if `ω = 0`. -/
@[simp]
theorem normSq_eq_zero_iff [Finite V] (ω : EdgeLabel G) : ω.normSq = 0 ↔ ω = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, normSq_zero]⟩
  classical
  cases nonempty_fintype V
  have hdart : ∑ d : G.Dart, (ω d) ^ 2 = 0 := by
    linarith [ω.two_mul_normSq_eq_sum_dart]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ ↦ sq_nonneg (ω d))).mp hdart
  ext d
  exact sq_eq_zero_iff.mp (hall d (mem_univ d))

/-- Euclidean norm `‖ω‖ = √(ω.normSq)` of a real edge-label on a finite graph `G`. -/
noncomputable def edgeNorm [Finite V] (ω : EdgeLabel G) : ℝ := √ω.normSq

/-- Definitional expansion of `EdgeLabel.edgeNorm`. -/
theorem edgeNorm_def [Finite V] (ω : EdgeLabel G) : ω.edgeNorm = √ω.normSq := rfl

/-- The edge-label norm `ω.edgeNorm` is nonnegative. -/
theorem edgeNorm_nonneg [Finite V] (ω : EdgeLabel G) : 0 ≤ ω.edgeNorm := Real.sqrt_nonneg ω.normSq

@[simp]
theorem edgeNorm_sq [Finite V] (ω : EdgeLabel G) : ω.edgeNorm ^ 2 = ω.normSq :=
  Real.sq_sqrt ω.normSq_nonneg

@[simp]
theorem edgeNorm_zero [Finite V] : (0 : EdgeLabel G).edgeNorm = 0 := by simp [edgeNorm_def]

@[simp]
theorem edgeNorm_neg [Finite V] (ω : EdgeLabel G) : (-ω).edgeNorm = ω.edgeNorm := by
  simp [edgeNorm_def]

@[simp]
theorem edgeNorm_eq_zero_iff [Finite V] (ω : EdgeLabel G) : ω.edgeNorm = 0 ↔ ω = 0 := by
  rw [edgeNorm_def, Real.sqrt_eq_zero ω.normSq_nonneg, normSq_eq_zero_iff]

/-- Monotonicity equivalence between `EdgeLabel.edgeNorm` and `EdgeLabel.normSq`. -/
theorem edgeNorm_le_iff_normSq_le [Finite V] (ω₁ ω₂ : EdgeLabel G) :
    ω₁.edgeNorm ≤ ω₂.edgeNorm ↔ ω₁.normSq ≤ ω₂.normSq :=
  Real.sqrt_le_sqrt_iff ω₂.normSq_nonneg

end NormSq

end EdgeLabel

/-! ### 3. Gradient and Divergence Operators -/

section GradDiv

variable {V : Type*}

/-- Discrete gradient linear map `df(x, y) = f(y) - f(x)` sending vertex functions `V → ℝ` to real
edge-labels on `G`. -/
def edgeGrad (G : SimpleGraph V) : (V → ℝ) →ₗ[ℝ] EdgeLabel G where
  toFun f := ⟨fun d ↦ f d.snd - f d.fst, fun d ↦ by simp⟩
  map_add' f g := by
    ext d
    simp [add_sub_add_comm]
  map_smul' r f := by
    ext d
    simp [mul_sub]

/-- Definitional expansion of `edgeGrad`. -/
theorem edgeGrad_def (G : SimpleGraph V) (f : V → ℝ) :
    edgeGrad G f = ⟨fun d ↦ f d.snd - f d.fst, fun d ↦ by simp⟩ :=
  rfl

@[simp, grind =]
theorem edgeGrad_apply {G : SimpleGraph V} (f : V → ℝ) (d : G.Dart) :
    edgeGrad G f d = f d.snd - f d.fst :=
  rfl

@[simp, grind =]
theorem edgeGrad_eval {G : SimpleGraph V} (f : V → ℝ) {x y : V} (h : G.Adj x y) :
    (edgeGrad G f).eval h = f y - f x :=
  rfl

/-- Discrete divergence linear map `(div ω)(x) = ∑_{y ~ x} ω(x, y)` sending real edge-labels on a
finite graph `G` to vertex functions `V → ℝ`. -/
noncomputable def edgeDiv (G : SimpleGraph V) [Finite V] : EdgeLabel G →ₗ[ℝ] (V → ℝ) where
  toFun ω x := ∑ᶠ y : G.neighborSet x, ω (G.dartOfNeighborSet x y)
  map_add' ω₁ ω₂ := by
    classical
    cases nonempty_fintype V
    ext x
    simp [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' r ω := by
    classical
    cases nonempty_fintype V
    ext x
    simp [finsum_eq_sum_of_fintype, Finset.mul_sum]

/-- Pointwise evaluation of `edgeDiv` as a `finsum` over `G.neighborSet x`. -/
theorem edgeDiv_apply {G : SimpleGraph V} [Finite V] (ω : EdgeLabel G) (x : V) :
    edgeDiv G ω x = ∑ᶠ y : G.neighborSet x, ω (G.dartOfNeighborSet x y) :=
  rfl

/-- On a `Fintype` vertex type with decidable adjacency, `edgeDiv G ω x` equals the sum over the
subtype `G.neighborSet x`. -/
theorem edgeDiv_apply_eq_sum_neighborSet {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ω : EdgeLabel G) (x : V) :
    edgeDiv G ω x = ∑ y : G.neighborSet x, ω (G.dartOfNeighborSet x y) := by
  rw [edgeDiv_apply, finsum_eq_sum_of_fintype]

/-- On a `Fintype` vertex type with decidable adjacency, `edgeDiv G ω x` equals the sum over
`(G.neighborFinset x).attach`. -/
theorem edgeDiv_apply_eq_sum_neighborFinset {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (ω : EdgeLabel G) (x : V) :
    edgeDiv G ω x =
      ∑ y ∈ (G.neighborFinset x).attach, ω ⟨(x, y.1), (G.mem_neighborFinset x y.1).mp y.2⟩ := by
  rw [edgeDiv_apply_eq_sum_neighborSet]
  refine Finset.sum_bij (fun y _ ↦ ⟨y.1, (G.mem_neighborFinset x y.1).mpr y.2⟩)
    (fun _ _ ↦ mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun y _ ↦ ⟨⟨y.1, (G.mem_neighborFinset x y.1).mp y.2⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end GradDiv

/-! ### 4. Walk Sums and Square-Closed Edge-Labels -/

section WalkSum

variable {V : Type*} {G : SimpleGraph V}

namespace EdgeLabel

/-- Sum of an edge-label `ω` along the oriented darts traversed by a walk `W`. -/
def walkSum (ω : EdgeLabel G) {u v : V} (W : G.Walk u v) : ℝ := (W.darts.map ω).sum

/-- Definitional expansion of `EdgeLabel.walkSum`. -/
theorem walkSum_def (ω : EdgeLabel G) {u v : V} (W : G.Walk u v) :
    ω.walkSum W = (W.darts.map ω).sum := rfl

@[simp, grind =]
theorem walkSum_nil (ω : EdgeLabel G) {u : V} : ω.walkSum (Walk.nil : G.Walk u u) = 0 := rfl

@[simp, grind =]
theorem walkSum_cons (ω : EdgeLabel G) {u v w : V} (h : G.Adj u v) (W : G.Walk v w) :
    ω.walkSum (Walk.cons h W) = ω ⟨(u, v), h⟩ + ω.walkSum W := by simp [walkSum]

@[simp]
theorem walkSum_append (ω : EdgeLabel G) {u v w : V} (W₁ : G.Walk u v) (W₂ : G.Walk v w) :
    ω.walkSum (W₁.append W₂) = ω.walkSum W₁ + ω.walkSum W₂ := by simp [walkSum, Walk.darts_append]

@[simp]
theorem walkSum_copy (ω : EdgeLabel G) {u v u' v' : V} (W : G.Walk u v) (hu : u = u')
    (hv : v = v') : ω.walkSum (W.copy hu hv) = ω.walkSum W := by subst hu hv; rfl

@[simp]
theorem walkSum_reverse (ω : EdgeLabel G) {u v : V} (W : G.Walk u v) :
    ω.walkSum W.reverse = -ω.walkSum W := by
  induction W with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkSum_append, ih, walkSum_cons, walkSum_nil, add_zero]
    have hsymm : (⟨(_, _), h.symm⟩ : G.Dart) = (⟨(_, _), h⟩ : G.Dart).symm := rfl
    rw [hsymm, ω.map_symm, walkSum_cons]
    ring

@[simp]
theorem zero_walkSum {u v : V} (W : G.Walk u v) : (0 : EdgeLabel G).walkSum W = 0 := by
  induction W <;> simp [*]

@[simp]
theorem add_walkSum (ω₁ ω₂ : EdgeLabel G) {u v : V} (W : G.Walk u v) :
    (ω₁ + ω₂).walkSum W = ω₁.walkSum W + ω₂.walkSum W := by
  induction W with
  | nil => simp
  | cons _ _ ih =>
    simp only [walkSum_cons, add_apply, ih]
    ring

@[simp]
theorem neg_walkSum (ω : EdgeLabel G) {u v : V} (W : G.Walk u v) :
    (-ω).walkSum W = -ω.walkSum W := by
  induction W with
  | nil => simp
  | cons _ _ ih =>
    simp only [walkSum_cons, neg_apply, ih]
    ring

@[simp]
theorem sub_walkSum (ω₁ ω₂ : EdgeLabel G) {u v : V} (W : G.Walk u v) :
    (ω₁ - ω₂).walkSum W = ω₁.walkSum W - ω₂.walkSum W := by
  rw [sub_eq_add_neg, add_walkSum, neg_walkSum, sub_eq_add_neg]

@[simp]
theorem smul_walkSum (r : ℝ) (ω : EdgeLabel G) {u v : V} (W : G.Walk u v) :
    (r • ω).walkSum W = r * ω.walkSum W := by
  induction W with
  | nil => simp
  | cons _ _ ih =>
    simp only [walkSum_cons, smul_apply, smul_eq_mul, ih]
    ring

end EdgeLabel

/-- The walk sum of a discrete gradient `edgeGrad G f` along any walk from `u` to `v` telescopes
to `f v - f u`. -/
@[simp, grind =]
theorem edgeGrad_walkSum (f : V → ℝ) {u v : V} (W : G.Walk u v) :
    (edgeGrad G f).walkSum W = f v - f u := by
  induction W with
  | nil => simp
  | cons _ _ ih =>
    simp only [EdgeLabel.walkSum_cons, edgeGrad_apply, ih]
    ring

/-- The walk sum of a discrete gradient `edgeGrad G f` around any closed walk vanishes. -/
theorem edgeGrad_walkSum_closed (f : V → ℝ) {u : V} (W : G.Walk u u) :
    (edgeGrad G f).walkSum W = 0 := by
  simp

namespace EdgeLabel

/-- An edge-label `ω` is *square-closed* if its sum around every `4`-cycle of `G` is zero. -/
def IsSquareClosed (ω : EdgeLabel G) : Prop :=
  ∀ ⦃v : V⦄ (C : G.Walk v v), C.IsCycle → C.length = 4 → ω.walkSum C = 0

/-- Definitional expansion of `EdgeLabel.IsSquareClosed`. -/
theorem isSquareClosed_def (ω : EdgeLabel G) :
    ω.IsSquareClosed =
      ∀ ⦃v : V⦄ (C : G.Walk v v), C.IsCycle → C.length = 4 → ω.walkSum C = 0 :=
  rfl

/-- Explicit `4`-vertex characterization of `EdgeLabel.IsSquareClosed`: `ω` is square-closed if and
only if `ω(a, u) + ω(u, v) + ω(v, b) + ω(b, a) = 0` for every `4`-cycle `a - u - v - b - a` with
`a ≠ v` and `u ≠ b`. -/
theorem isSquareClosed_iff_four_cycle (ω : EdgeLabel G) :
    ω.IsSquareClosed ↔
      ∀ ⦃a u v b : V⦄ (hau : G.Adj a u) (huv : G.Adj u v) (hvb : G.Adj v b) (hba : G.Adj b a),
        a ≠ v → u ≠ b →
          ω ⟨(a, u), hau⟩ + ω ⟨(u, v), huv⟩ + ω ⟨(v, b), hvb⟩ + ω ⟨(b, a), hba⟩ = 0 := by
  refine ⟨fun hsq a u v b hau huv hvb hba hav hub ↦ ?_, fun h4 a C hC hl ↦ ?_⟩
  · have hcyc :
        (Walk.cons hau (Walk.cons huv (Walk.cons hvb (Walk.cons hba Walk.nil)))).IsCycle :=
      (isCycle_four_iff hau huv hvb hba).mpr ⟨hav, hub⟩
    have hsum := hsq _ hcyc rfl
    simp only [walkSum_cons, walkSum_nil, add_zero] at hsum
    linarith
  · obtain ⟨u, v, b, hau, huv, hvb, hba, hav, hub, rfl⟩ :=
      exists_eq_cons_of_isCycle_length_four hC hl
    have hsum := h4 hau huv hvb hba hav hub
    simp only [walkSum_cons, walkSum_nil, add_zero]
    linarith

@[simp]
theorem isSquareClosed_zero : (0 : EdgeLabel G).IsSquareClosed := by
  intro _ C _ _
  simp

/-- Pointwise sums of square-closed edge-labels are square-closed. -/
theorem IsSquareClosed.add {ω₁ ω₂ : EdgeLabel G} (h₁ : ω₁.IsSquareClosed)
    (h₂ : ω₂.IsSquareClosed) : (ω₁ + ω₂).IsSquareClosed := by
  intro _ C hC hl
  rw [add_walkSum, h₁ C hC hl, h₂ C hC hl, add_zero]

/-- Negation preserves square-closedness. -/
theorem IsSquareClosed.neg {ω : EdgeLabel G} (h : ω.IsSquareClosed) : (-ω).IsSquareClosed := by
  intro _ C hC hl
  rw [neg_walkSum, h C hC hl, neg_zero]

/-- Pointwise differences of square-closed edge-labels are square-closed. -/
theorem IsSquareClosed.sub {ω₁ ω₂ : EdgeLabel G} (h₁ : ω₁.IsSquareClosed)
    (h₂ : ω₂.IsSquareClosed) : (ω₁ - ω₂).IsSquareClosed := by
  intro _ C hC hl
  rw [sub_walkSum, h₁ C hC hl, h₂ C hC hl, sub_zero]

/-- Real scalar multiples of square-closed edge-labels are square-closed. -/
theorem IsSquareClosed.smul {ω : EdgeLabel G} (r : ℝ) (h : ω.IsSquareClosed) :
    (r • ω).IsSquareClosed := by
  intro _ C hC hl
  rw [smul_walkSum, h C hC hl, mul_zero]

end EdgeLabel

/-- Every gradient edge-label `edgeGrad G f` is square-closed. -/
@[simp]
theorem isSquareClosed_edgeGrad (f : V → ℝ) :
    (edgeGrad G f).IsSquareClosed := by
  intro _ C _ _
  exact edgeGrad_walkSum_closed f C

end WalkSum

/-! ### 5. Least-Squares Minimizer, Divergence-Free Stationarity, and Exactness -/

section LeastSquares

variable {V : Type*} {G : SimpleGraph V}

/-- Every edge-label `α` on a finite graph `G` admits a vertex potential `f₀ : V → ℝ` minimizing
the squared norm `(α + edgeGrad G f).normSq` over all `f : V → ℝ`. -/
theorem exists_isMin_normSq_add_edgeGrad [Finite V] (α : EdgeLabel G) :
    ∃ f₀ : V → ℝ, ∀ f : V → ℝ, (α + edgeGrad G f₀).normSq ≤ (α + edgeGrad G f).normSq := by
  classical
  cases nonempty_fintype V
  let E := EuclideanSpace ℝ G.Dart
  let ι : EdgeLabel G →ₗ[ℝ] E :=
    { toFun := fun ω ↦ (WithLp.equiv 2 (G.Dart → ℝ)).symm ω
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hι_sq : ∀ ω : EdgeLabel G, ‖ι ω‖ ^ 2 = 2 * ω.normSq := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq, ω.two_mul_normSq_eq_sum_dart]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [ι, Real.norm_eq_abs]
  let L : (V → ℝ) →ₗ[ℝ] E := ι.comp (edgeGrad G)
  let B : Submodule ℝ E := LinearMap.range L
  have hA_closed : IsClosed {x : E | x - ι α ∈ B} :=
    B.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  let K : Set E := {x : E | x - ι α ∈ B} ∩ Metric.closedBall 0 ‖ι α‖
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : E) ‖ι α‖).inter_left hA_closed
  have hα_mem : ι α ∈ K :=
    ⟨by simpa only [Set.mem_ofPred_eq, sub_self] using B.zero_mem,
      by simp [Metric.mem_closedBall]⟩
  obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
    hK_compact.exists_isMinOn ⟨ι α, hα_mem⟩ continuous_norm.continuousOn
  obtain ⟨⟨f₀, hf₀⟩, hx₀_ball⟩ := hx₀K
  have hx₀_eq : x₀ = ι (α + edgeGrad G f₀) := by
    rw [map_add]
    exact eq_add_of_sub_eq' hf₀.symm
  have hx₀_le_α : ‖x₀‖ ≤ ‖ι α‖ := by simpa [Metric.mem_closedBall] using hx₀_ball
  refine ⟨f₀, fun f ↦ ?_⟩
  let x : E := ι (α + edgeGrad G f)
  have hx_norm_le : ‖x₀‖ ≤ ‖x‖ := by
    by_cases hball : ‖x‖ ≤ ‖ι α‖
    · refine hx₀_min ⟨?_, by simpa [Metric.mem_closedBall] using hball⟩
      change x - ι α ∈ LinearMap.range L
      exact ⟨f, by simp [x, L, map_add]⟩
    · exact hx₀_le_α.trans (le_of_not_ge hball)
  have hsq_le : ‖x₀‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x₀) hx_norm_le 2
  rw [hx₀_eq, hι_sq] at hsq_le
  have hx_sq : ‖x‖ ^ 2 = 2 * (α + edgeGrad G f).normSq := hι_sq (α + edgeGrad G f)
  linarith

/-- Norm version of `exists_isMin_normSq_add_edgeGrad`: every edge-label `α` on a finite graph
admits `f₀ : V → ℝ` minimizing `(α + edgeGrad G f).edgeNorm`. -/
theorem exists_isMin_edgeNorm_add_edgeGrad [Finite V] (α : EdgeLabel G) :
    ∃ f₀ : V → ℝ, ∀ f : V → ℝ, (α + edgeGrad G f₀).edgeNorm ≤ (α + edgeGrad G f).edgeNorm := by
  obtain ⟨f₀, hf₀⟩ := exists_isMin_normSq_add_edgeGrad α
  exact ⟨f₀, fun f ↦ ((α + edgeGrad G f₀).edgeNorm_le_iff_normSq_le _).mpr (hf₀ f)⟩

/-- Discrete integration-by-parts identity pairing `edgeGrad` and `edgeDiv` across all oriented
darts of a finite graph. -/
theorem sum_dart_mul_edgeGrad [Fintype V] [DecidableRel G.Adj] (ω : EdgeLabel G) (f : V → ℝ) :
    ∑ d : G.Dart, ω d * edgeGrad G f d = -2 * ∑ x : V, f x * edgeDiv G ω x := by
  classical
  have hsub :
      ∑ d : G.Dart, ω d * edgeGrad G f d =
        (∑ d : G.Dart, ω d * f d.snd) - ∑ d : G.Dart, ω d * f d.fst := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [edgeGrad_apply, mul_sub]
  have hsymm_sum :
      ∑ d : G.Dart, ω d * f d.snd = -∑ d : G.Dart, ω d * f d.fst := by
    let e : G.Dart ≃ G.Dart := Dart.symm_involutive.toPerm
    rw [← Equiv.sum_comp e (fun d ↦ ω d * f d.snd)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hsnd : (e d).snd = d.fst := rfl
    have hcoe : e d = d.symm := rfl
    rw [hsnd, hcoe, ω.map_symm, neg_mul]
  have hfst_sum :
      ∑ d : G.Dart, ω d * f d.fst = ∑ x : V, f x * edgeDiv G ω x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst) (t := univ)
      (fun _ _ ↦ mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfib : ({d : G.Dart | d.fst = x} : Finset G.Dart) = univ.image (G.dartOfNeighborSet x) :=
      G.dart_fst_fiber x
    rw [hfib, Finset.sum_image (fun _ _ _ _ h ↦ G.dartOfNeighborSet_injective x h),
      edgeDiv_apply_eq_sum_neighborSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [mul_comm]
  linarith

/-- First-variation stationarity: if `ω` minimizes `normSq` along `{ω + edgeGrad G f | f : V → ℝ}`
on a finite graph `G`, then `ω` is divergence-free (`edgeDiv G ω = 0`). -/
theorem edgeDiv_eq_zero_of_forall_normSq_le_add_edgeGrad [Finite V] {ω : EdgeLabel G}
    (hmin : ∀ f : V → ℝ, ω.normSq ≤ (ω + edgeGrad G f).normSq) :
    edgeDiv G ω = 0 := by
  classical
  cases nonempty_fintype V
  ext x
  rw [Pi.zero_apply]
  let δ : V → ℝ := Pi.single x 1
  let D : ℝ := edgeDiv G ω x
  let Q : ℝ := ∑ d : G.Dart, (edgeGrad G δ d) ^ 2
  have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun d _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ -4 * t * D + t ^ 2 * Q := by
    intro t
    have hle : 2 * ω.normSq ≤ 2 * (ω + edgeGrad G (t • δ)).normSq := by
      linarith [hmin (t • δ)]
    rw [ω.two_mul_normSq_eq_sum_dart, (ω + edgeGrad G (t • δ)).two_mul_normSq_eq_sum_dart,
      map_smul] at hle
    have hexp :
        ∑ d : G.Dart, ((ω + t • edgeGrad G δ) d) ^ 2 =
          (∑ d : G.Dart, (ω d) ^ 2) +
            2 * t * (∑ d : G.Dart, ω d * edgeGrad G δ d) + t ^ 2 * Q := by
      simp only [Q, EdgeLabel.add_apply, EdgeLabel.smul_apply, smul_eq_mul]
      have hterm :
          ∀ d : G.Dart,
            (ω d + t * edgeGrad G δ d) ^ 2 =
              (ω d) ^ 2 + 2 * t * (ω d * edgeGrad G δ d) + t ^ 2 * (edgeGrad G δ d) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpair : ∑ d : G.Dart, ω d * edgeGrad G δ d = -2 * D := by
      rw [sum_dart_mul_edgeGrad ω δ,
        Finset.sum_eq_single x (fun y _ hyx ↦ by simp [δ, Pi.single_eq_of_ne hyx])
          (fun hx ↦ absurd (mem_univ x) hx)]
      simp [δ, D]
    rw [hexp, hpair] at hle
    linarith
  have hQ1_pos : 0 < Q + 1 := by linarith
  have hspec := hquad (D / (Q + 1))
  have hmul : 0 ≤ (-4 * (D / (Q + 1)) * D + (D / (Q + 1)) ^ 2 * Q) * (Q + 1) ^ 2 :=
    mul_nonneg hspec (sq_nonneg (Q + 1))
  have hsimp :
      (-4 * (D / (Q + 1)) * D + (D / (Q + 1)) ^ 2 * Q) * (Q + 1) ^ 2 =
        -D ^ 2 * (3 * Q + 4) := by
    field_simp [hQ1_pos.ne']
    ring
  rw [hsimp] at hmul
  have hD_sq : D ^ 2 ≤ 0 := by nlinarith
  exact sq_eq_zero_iff.mp (le_antisymm hD_sq (sq_nonneg D))

private lemma edgeDiv_eq_add_sum_ne [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ω : EdgeLabel G) {u v : V} (huv : G.Adj u v) :
    edgeDiv G ω u =
      ω ⟨(u, v), huv⟩ + ∑ a : {x : V // G.Adj u x ∧ x ≠ v}, ω ⟨(u, a.1), a.2.1⟩ := by
  rw [edgeDiv_apply_eq_sum_neighborSet]
  let v₀ : G.neighborSet u := ⟨v, huv⟩
  rw [← Finset.add_sum_erase univ _ (mem_univ v₀)]
  congr 1
  refine (Finset.sum_bij
    (fun (a : {x : V // G.Adj u x ∧ x ≠ v}) _ ↦ (⟨a.1, a.2.1⟩ : G.neighborSet u))
    (fun a _ ↦ mem_erase.mpr ⟨fun h ↦ a.2.2 (Subtype.mk.inj h), mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun y hy ↦
      ⟨⟨y.1, y.2, fun h ↦ (mem_erase.mp hy).1 (Subtype.ext (h : y.1 = v₀.1))⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- On any finite `(0,2)`-graph, every square-closed divergence-free real edge-label vanishes
identically. -/
theorem eq_zero_of_isSquareClosed_of_edgeDiv_eq_zero [Finite V] (hG : IsZeroTwoGraph G)
    {ω : EdgeLabel G} (hsq : ω.IsSquareClosed) (hdiv : edgeDiv G ω = 0) :
    ω = 0 := by
  classical
  cases nonempty_fintype V
  by_contra hω
  have hex : ∃ d : G.Dart, ω d ≠ 0 := by
    by_contra! hall
    exact hω (EdgeLabel.ext hall)
  obtain ⟨d₁, hd₁⟩ := hex
  obtain ⟨d₀, -, hd₀_max⟩ := Finset.exists_max_image univ ω ⟨d₁, mem_univ d₁⟩
  let u : V := d₀.fst
  let v : V := d₀.snd
  have huv : G.Adj u v := d₀.adj
  let W : ℝ := ω ⟨(u, v), huv⟩
  have hd₀_eq : ω d₀ = W := rfl
  have hle_W : ∀ d : G.Dart, ω d ≤ W := fun d ↦ hd₀_eq ▸ hd₀_max d (mem_univ d)
  have hW_pos : 0 < W := by
    rcases lt_trichotomy (ω d₁) 0 with hlt | heq | hgt
    · have hsymm : 0 < ω d₁.symm := by rw [ω.map_symm]; linarith
      exact hsymm.trans_le (hle_W d₁.symm)
    · exact absurd heq hd₁
    · exact hgt.trans_le (hle_W d₁)
  let e := hG.neighborDiffEquiv huv
  have hdiv_u : ∑ a : {x : V // G.Adj u x ∧ x ≠ v}, ω ⟨(a.1, u), a.2.1.symm⟩ = W := by
    have hu0 : edgeDiv G ω u = 0 := congr_fun hdiv u
    rw [edgeDiv_eq_add_sum_ne ω huv] at hu0
    have hflip :
        ∑ a : {x : V // G.Adj u x ∧ x ≠ v}, ω ⟨(a.1, u), a.2.1.symm⟩ =
          -∑ a : {x : V // G.Adj u x ∧ x ≠ v}, ω ⟨(u, a.1), a.2.1⟩ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact ω.map_symm ⟨(u, a.1), a.2.1⟩
    rw [hflip]
    have hW_def : ω ⟨(u, v), huv⟩ = W := rfl
    linarith
  have hdiv_v : ∑ b : {y : V // G.Adj v y ∧ y ≠ u}, ω ⟨(v, b.1), b.2.1⟩ = W := by
    have hv0 : edgeDiv G ω v = 0 := congr_fun hdiv v
    rw [edgeDiv_eq_add_sum_ne ω huv.symm] at hv0
    have hvu : ω ⟨(v, u), huv.symm⟩ = -W := ω.map_symm ⟨(u, v), huv⟩
    linarith
  have hsq_term :
      ∀ a : {x : V // G.Adj u x ∧ x ≠ v},
        ω ⟨(a.1, (e a).1), adj_neighborDiffEquiv hG huv a⟩ =
          W + ω ⟨(v, (e a).1), (e a).2.1⟩ + ω ⟨(a.1, u), a.2.1.symm⟩ := by
    intro a
    have hC := hsq _ (isCycle_neighborDiffEquiv hG huv a) rfl
    simp only [EdgeLabel.walkSum_cons, EdgeLabel.walkSum_nil, add_zero] at hC
    have hba :
        ω ⟨((e a).1, a.1), (adj_neighborDiffEquiv hG huv a).symm⟩ =
          -ω ⟨(a.1, (e a).1), adj_neighborDiffEquiv hG huv a⟩ :=
      ω.map_symm ⟨(a.1, (e a).1), adj_neighborDiffEquiv hG huv a⟩
    have hW_def : ω ⟨(u, v), huv⟩ = W := rfl
    rw [hW_def] at hC
    dsimp only [e] at hba ⊢
    linarith
  let k : ℝ := (Fintype.card {x : V // G.Adj u x ∧ x ≠ v} : ℝ)
  have hsum_eq :
      ∑ a : {x : V // G.Adj u x ∧ x ≠ v},
          ω ⟨(a.1, (e a).1), adj_neighborDiffEquiv hG huv a⟩ =
        (k + 2) * W := by
    simp_rw [hsq_term, Finset.sum_add_distrib]
    have hconst : ∑ _a : {x : V // G.Adj u x ∧ x ≠ v}, W = k * W := by
      simp [k]
    have hcomp :
        ∑ a : {x : V // G.Adj u x ∧ x ≠ v}, ω ⟨(v, (e a).1), (e a).2.1⟩ = W := by
      rw [Equiv.sum_comp e (fun b ↦ ω ⟨(v, b.1), b.2.1⟩), hdiv_v]
    rw [hconst, hcomp, hdiv_u]
    ring
  have hsum_le :
      ∑ a : {x : V // G.Adj u x ∧ x ≠ v},
          ω ⟨(a.1, (e a).1), adj_neighborDiffEquiv hG huv a⟩ ≤
        k * W := by
    calc
      ∑ a : {x : V // G.Adj u x ∧ x ≠ v},
          ω ⟨(a.1, (e a).1), adj_neighborDiffEquiv hG huv a⟩
        ≤ ∑ _a : {x : V // G.Adj u x ∧ x ≠ v}, W :=
          Finset.sum_le_sum fun a _ ↦ hle_W ⟨(a.1, (e a).1), adj_neighborDiffEquiv hG huv a⟩
      _ = k * W := by simp [k]
  linarith

/-- Every square-closed real edge-label `α` on a finite `(0,2)`-graph is the discrete gradient
`edgeGrad G F` of a vertex function `F : V → ℝ`. -/
theorem exists_edgeGrad_eq_of_isSquareClosed [Finite V] (hG : IsZeroTwoGraph G)
    {α : EdgeLabel G} (hα : α.IsSquareClosed) :
    ∃ F : V → ℝ, α = edgeGrad G F := by
  obtain ⟨f₀, hf₀⟩ := exists_isMin_normSq_add_edgeGrad α
  let ω : EdgeLabel G := α + edgeGrad G f₀
  have hω_min : ∀ f : V → ℝ, ω.normSq ≤ (ω + edgeGrad G f).normSq := by
    intro f
    have hadd : ω + edgeGrad G f = α + edgeGrad G (f₀ + f) := by
      simp [ω, map_add, add_assoc]
    rw [hadd]
    exact hf₀ (f₀ + f)
  have hω_div : edgeDiv G ω = 0 := edgeDiv_eq_zero_of_forall_normSq_le_add_edgeGrad hω_min
  have hω_sq : ω.IsSquareClosed := hα.add (isSquareClosed_edgeGrad f₀)
  have hω_zero : α + edgeGrad G f₀ = 0 :=
    eq_zero_of_isSquareClosed_of_edgeDiv_eq_zero hG hω_sq hω_div
  refine ⟨-f₀, ?_⟩
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left hω_zero

/-- On a finite `(0,2)`-graph, a real edge-label is square-closed if and only if it is the discrete
gradient of a vertex function. -/
theorem isSquareClosed_iff_exists_edgeGrad [Finite V] (hG : IsZeroTwoGraph G)
    {α : EdgeLabel G} :
    α.IsSquareClosed ↔ ∃ F : V → ℝ, α = edgeGrad G F :=
  ⟨exists_edgeGrad_eq_of_isSquareClosed hG, fun ⟨F, hF⟩ ↦ hF ▸ isSquareClosed_edgeGrad F⟩

end LeastSquares

/-! ### 6. Hypothesis-Sharpness Witnesses -/

section Sharpness

private lemma cliqueFree_three_boxProd_top_bool :
    ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)).CliqueFree 3 := by
  refine (isZeroTwoGraph_top_bool.boxProd isZeroTwoGraph_top_bool).cliqueFree_three ?_
  refine colorable_three_iff_nonempty_coloring_zmod_three.mpr ⟨Coloring.mk
    (fun p ↦ if p.1 == p.2 then 0 else 1) ?_⟩
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
  · cases a₁ <;> cases a₂ <;> cases b₁ <;> simp_all
  · cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all

/-- Unit-circulation real edge-label around the `4`-cycle `(⊤ : SimpleGraph Bool) □
(⊤ : SimpleGraph Bool)`, assigning `+1` to each step of
`(false, false) → (true, false) → (true, true) → (false, true) → (false, false)`. -/
def boxSquareCirculation : EdgeLabel ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)) where
  toFun d :=
    ((if d.fst.1 then 1 else 0) + (if d.snd.1 then 1 else 0) - 1) *
        ((if d.snd.2 then 1 else 0) - (if d.fst.2 then 1 else 0)) -
      ((if d.fst.2 then 1 else 0) + (if d.snd.2 then 1 else 0) - 1) *
        ((if d.snd.1 then 1 else 0) - (if d.fst.1 then 1 else 0))
  map_symm' d := by
    have hfst : d.symm.fst = d.snd := rfl
    have hsnd : d.symm.snd = d.fst := rfl
    rw [hfst, hsnd]
    ring

/-- Sharpness of `IsSquareClosed` in `exists_edgeGrad_eq_of_isSquareClosed`: on the finite
triangle-free `(0,2)`-graph `K₂ □ K₂`, `boxSquareCirculation` is not square-closed. -/
theorem not_isSquareClosed_boxSquareCirculation : ¬ boxSquareCirculation.IsSquareClosed := by
  intro hsq
  have h1 : ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)).Adj (false, false) (true, false) :=
    Or.inl ⟨by decide, rfl⟩
  have h2 : ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)).Adj (true, false) (true, true) :=
    Or.inr ⟨by decide, rfl⟩
  have h3 : ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)).Adj (true, true) (false, true) :=
    Or.inl ⟨by decide, rfl⟩
  have h4 : ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)).Adj (false, true) (false, false) :=
    Or.inr ⟨by decide, rfl⟩
  have h0 := (boxSquareCirculation.isSquareClosed_iff_four_cycle.mp hsq)
    h1 h2 h3 h4 (by decide) (by decide)
  norm_num [boxSquareCirculation] at h0

/-- Sharpness of `IsSquareClosed` in `exists_edgeGrad_eq_of_isSquareClosed`: on the finite
triangle-free `(0,2)`-graph `K₂ □ K₂`, `boxSquareCirculation` is not in the image of `edgeGrad`. -/
theorem not_exists_edgeGrad_eq_boxSquareCirculation :
    ¬ ∃ F : Bool × Bool → ℝ,
      boxSquareCirculation = edgeGrad ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)) F := by
  rintro ⟨F, hF⟩
  exact not_isSquareClosed_boxSquareCirculation (hF ▸ isSquareClosed_edgeGrad F)

/-- Combined sharpness witness for `IsSquareClosed` in `exists_edgeGrad_eq_of_isSquareClosed`:
`K₂ □ K₂` is a finite triangle-free `(0,2)`-graph on which `boxSquareCirculation` is not
square-closed and not a discrete gradient. -/
theorem boxSquareCirculation_sharpness :
    IsZeroTwoGraph ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)) ∧
      ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)).CliqueFree 3 ∧
      ¬ boxSquareCirculation.IsSquareClosed ∧
      ¬ ∃ F : Bool × Bool → ℝ,
        boxSquareCirculation = edgeGrad ((⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool)) F :=
  ⟨isZeroTwoGraph_top_bool.boxProd isZeroTwoGraph_top_bool,
    cliqueFree_three_boxProd_top_bool,
    not_isSquareClosed_boxSquareCirculation,
    not_exists_edgeGrad_eq_boxSquareCirculation⟩

/-- Unit-circulation real edge-label around the `3`-cycle `0 → 1 → 2 → 0` of `K₃` on `Fin 3`. -/
def triangleCirculation : EdgeLabel (⊤ : SimpleGraph (Fin 3)) where
  toFun d :=
    if d.snd = d.fst + 1 then 1 else -1
  map_symm' d := by
    have hne : d.fst ≠ d.snd := d.adj
    have hcases :
        ∀ a b : Fin 3, a ≠ b →
          (if a = b + 1 then (1 : ℝ) else -1) = -(if b = a + 1 then (1 : ℝ) else -1) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    exact hcases d.fst d.snd hne

/-- `triangleCirculation` is vacuously square-closed on `K₃` because `K₃` has only `3` vertices
and hence no `4`-cycle. -/
theorem isSquareClosed_triangleCirculation : triangleCirculation.IsSquareClosed := by
  rw [EdgeLabel.isSquareClosed_iff_four_cycle]
  intro a u v b hau huv hvb hba hav hub
  have hfalse : False := by
    have h1 : a ≠ u := hau
    have h2 : u ≠ v := huv
    have h3 : v ≠ b := hvb
    have h4 : b ≠ a := hba
    fin_cases a <;> fin_cases u <;> fin_cases v <;> fin_cases b <;> simp_all
  exact False.elim hfalse

/-- Sharpness of `IsZeroTwoGraph` in `exists_edgeGrad_eq_of_isSquareClosed`: on `K₃` (which is
finite but not a `(0,2)`-graph), `triangleCirculation` is square-closed yet not a discrete
gradient. -/
theorem not_exists_edgeGrad_eq_triangleCirculation :
    ¬ ∃ F : Fin 3 → ℝ, triangleCirculation = edgeGrad (⊤ : SimpleGraph (Fin 3)) F := by
  rintro ⟨F, hF⟩
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  let C : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have hgrad : triangleCirculation.walkSum C = 0 := by
    rw [hF]
    exact edgeGrad_walkSum_closed F C
  have hsum : triangleCirculation.walkSum C = 3 := by
    simp only [C, EdgeLabel.walkSum_cons, EdgeLabel.walkSum_nil, triangleCirculation,
      EdgeLabel.coe_mk]
    norm_num
  linarith

end Sharpness

end Papers.arxiv_2607_10125
