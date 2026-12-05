module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Liu, Jan Kronqvist, Fabricio Oliveira,
   "Input convex neural networks as surrogates in mathematical optimisation", arXiv:2608.09707,
   https://arxiv.org/abs/2608.09707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.Optimization.InputConvexNetwork.Epigraph

/-!
# Core Definitions for ICNN Surrogate Optimization (`arxiv-2608.09707`)

Foundational definitions and structural APIs for embedded input convex neural network (ICNN)
surrogates, MILP/LP Big-$M$ relaxations, epigraph validity, box concave envelopes,
envelope-based branch-and-bound (`ICNN-BB`), and the three Section 5 optimization formulations
matching Yu Liu, Jan Kronqvist, and Fabricio Oliveira,
*"Input convex neural networks as surrogates in mathematical optimisation"*.

## Main declarations

- **Boxes, vertices, and multilinear convex weights**: `Optimization.boxSet`,
  `Optimization.boxVertex`, `Optimization.boxMaxWidth`, `Optimization.coordWeight`,
  `Optimization.boxAlpha`, `Optimization.leftChildBox`, `Optimization.rightChildBox`.
- **Concave majorants and LP concave envelope**: `Optimization.IsConcaveMajorantOn`,
  `Optimization.IsConcaveEnvelopeOn`, `Optimization.concaveEnvAlpha`,
  `Optimization.concaveEnvVal`, `Optimization.concaveEnvLp`.
- **Downstream optimization and epigraph embedding**: `Optimization.origFeasible`,
  `Optimization.epigraphEmbFeasible`, `Optimization.IsEpigraphValid`,
  `Optimization.IsEpigraphValidWeak`.
- **Big-$M$ MILP and LP relaxations**: `Optimization.IsReluBigMLpNeuron`,
  `Optimization.IsFnnMipFeasible`, `Optimization.IsFnnLpRelaxFeasible`,
  `Optimization.Ficnn.IsMipFeasible`, `Optimization.Ficnn.IsLpRelaxFeasible`,
  `Optimization.Ficnn.PreActInBounds`, `Optimization.lpRelaxValue`.
- **Augmented envelope relaxation and multi-surrogate stacking**:
  `Optimization.IsEnvelopeRelaxFeasible`, `Optimization.projectedEnvelopeSet`,
  `Optimization.sandwichGraphRegion`, `Optimization.graphOnBox`,
  `Optimization.multiBoxSet`, `Optimization.MultiEnvelopeRelaxFeasible`.
- **Branch-and-bound operators and case-study specifications**:
  `Optimization.selectBranchVar`, `Optimization.BBNode`, `Optimization.bbGapRel`,
  `Optimization.bbGapNorm`, `Optimization.FoodAidSpec`, `Optimization.OilRoutingSpec`,
  `Optimization.WineBlendingSpec`.
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. Box Domains, Vertices, Widths, and Bisection -/

section BoxDomain

variable {n : ℕ}

/-- Coordinate box domain `{x : Fin n → ℝ | ∀ j, l j ≤ x j ∧ x j ≤ u j}` (`Set.Icc l u`). -/
def boxSet (l u : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc l u

theorem boxSet_def (l u : Fin n → ℝ) : boxSet l u = Set.Icc l u :=
  rfl

@[simp, grind =]
theorem mem_boxSet_iff {l u x : Fin n → ℝ} :
    x ∈ boxSet l u ↔ ∀ j, l j ≤ x j ∧ x j ≤ u j := by
  simp [boxSet_def, Set.mem_Icc, Pi.le_def, forall_and]

/-- Identification of `boxSet l u` with the product of closed intervals `Set.Icc (l j) (u j)`. -/
theorem boxSet_eq_pi (l u : Fin n → ℝ) :
    boxSet l u = Set.univ.pi (fun j ↦ Set.Icc (l j) (u j)) := by
  ext x
  simp [mem_boxSet_iff, Pi.le_def, forall_and]

/-- Every coordinate box is convex. -/
theorem convex_boxSet (l u : Fin n → ℝ) : Convex ℝ (boxSet l u) :=
  convex_Icc l u

/-- Every coordinate box is closed. -/
theorem isClosed_boxSet (l u : Fin n → ℝ) : IsClosed (boxSet l u) :=
  isClosed_Icc

/-- Every coordinate box is compact in `Fin n → ℝ`. -/
theorem isCompact_boxSet (l u : Fin n → ℝ) : IsCompact (boxSet l u) := by
  rw [boxSet_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Nonemptiness characterization of a coordinate box `boxSet l u`. -/
theorem nonempty_boxSet_iff {l u : Fin n → ℝ} :
    (boxSet l u).Nonempty ↔ ∀ j, l j ≤ u j := by
  rw [boxSet_def, Set.nonempty_Icc, Pi.le_def]

/-- Lower bound `l j ≤ u j` holds in every coordinate when `x ∈ boxSet l u`. -/
theorem le_of_mem_boxSet {l u x : Fin n → ℝ} (hx : x ∈ boxSet l u) (j : Fin n) :
    l j ≤ u j :=
  ((mem_boxSet_iff.mp hx) j).1.trans ((mem_boxSet_iff.mp hx) j).2

/-- Vertices of the box `[l, u]` indexed by Boolean vectors `b : Fin n → Bool`, selecting `u j`
when `b j = true` and `l j` when `b j = false`. -/
def boxVertex (l u : Fin n → ℝ) (b : Fin n → Bool) : Fin n → ℝ :=
  fun j ↦ if b j then u j else l j

theorem boxVertex_def (l u : Fin n → ℝ) (b : Fin n → Bool) :
    boxVertex l u b = fun j ↦ if b j then u j else l j :=
  rfl

@[simp, grind =]
theorem boxVertex_apply (l u : Fin n → ℝ) (b : Fin n → Bool) (j : Fin n) :
    boxVertex l u b j = if b j then u j else l j :=
  rfl

/-- Every vertex of a nonempty box belongs to the box. -/
theorem boxVertex_mem_boxSet {l u : Fin n → ℝ} (hlu : ∀ j, l j ≤ u j) (b : Fin n → Bool) :
    boxVertex l u b ∈ boxSet l u := by
  rw [mem_boxSet_iff]
  intro j
  cases hb : b j <;> simp [boxVertex_apply, hb, hlu j]

/-- Maximum coordinate width `max_j max(u j - l j, 0)` of a box `[l, u]` (`0` when `n = 0`). -/
noncomputable def boxMaxWidth (l u : Fin n → ℝ) : ℝ :=
  ((Finset.univ.sup fun j : Fin n ↦ (⟨max (u j - l j) 0, le_max_right _ _⟩ : NNReal) : NNReal) :
    ℝ)

theorem boxMaxWidth_def (l u : Fin n → ℝ) :
    boxMaxWidth l u =
      ((Finset.univ.sup fun j : Fin n ↦ (⟨max (u j - l j) 0, le_max_right _ _⟩ : NNReal) :
        NNReal) : ℝ) :=
  rfl

theorem boxMaxWidth_nonneg (l u : Fin n → ℝ) : 0 ≤ boxMaxWidth l u :=
  NNReal.coe_nonneg _

theorem sub_le_boxMaxWidth (l u : Fin n → ℝ) (j : Fin n) : u j - l j ≤ boxMaxWidth l u := by
  let w : Fin n → NNReal := fun i ↦ ⟨max (u i - l i) 0, le_max_right _ _⟩
  exact (le_max_left _ 0).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := w) (Finset.mem_univ j)))

theorem boxMaxWidth_le_iff {l u : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    boxMaxWidth l u ≤ c ↔ ∀ j, u j - l j ≤ c := by
  let w : Fin n → NNReal := fun j ↦ ⟨max (u j - l j) 0, le_max_right _ _⟩
  let cNN : NNReal := ⟨c, hc⟩
  change ((Finset.univ.sup w : NNReal) : ℝ) ≤ (cNN : ℝ) ↔ ∀ j, u j - l j ≤ c
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hw : ((w j : NNReal) : ℝ) ≤ (cNN : ℝ) := NNReal.coe_le_coe.mpr (h j (Finset.mem_univ j))
    exact (le_max_left _ 0).trans hw
  · change max (u j - l j) 0 ≤ c
    exact max_le (h j) hc

/-- For any two points in `[l, u]`, coordinatewise differences are bounded by `boxMaxWidth l u`. -/
theorem abs_sub_le_boxMaxWidth_of_mem {l u x y : Fin n → ℝ}
    (hx : x ∈ boxSet l u) (hy : y ∈ boxSet l u) (j : Fin n) :
    |x j - y j| ≤ boxMaxWidth l u := by
  have hx' := mem_boxSet_iff.mp hx j
  have hy' := mem_boxSet_iff.mp hy j
  exact abs_le.mpr ⟨by linarith [sub_le_boxMaxWidth l u j], by linarith [sub_le_boxMaxWidth l u j]⟩

/-- Normalized coordinate weight `(x j - l j) / (u j - l j)`, guarded to `0` on degenerate axes
`l j = u j`. -/
noncomputable def coordWeight (l u x : Fin n → ℝ) (j : Fin n) : ℝ :=
  if l j = u j then 0 else (x j - l j) / (u j - l j)

theorem coordWeight_def (l u x : Fin n → ℝ) (j : Fin n) :
    coordWeight l u x j = if l j = u j then 0 else (x j - l j) / (u j - l j) :=
  rfl

/-- Product multilinear convex weight over the `2 ^ n` vertices of `[l, u]`. -/
noncomputable def boxAlpha (l u x : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, if b j then coordWeight l u x j else 1 - coordWeight l u x j

theorem boxAlpha_def (l u x : Fin n → ℝ) (b : Fin n → Bool) :
    boxAlpha l u x b =
      ∏ j : Fin n, if b j then coordWeight l u x j else 1 - coordWeight l u x j :=
  rfl

/-- Left half of bisecting box `[l, u]` at coordinate `j` using midpoint `(l j + u j) / 2`. -/
noncomputable def leftChildBox (l u : Fin n → ℝ) (j : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (l, fun i ↦ if i = j then (l j + u j) / 2 else u i)

/-- Right half of bisecting box `[l, u]` at coordinate `j` using midpoint `(l j + u j) / 2`. -/
noncomputable def rightChildBox (l u : Fin n → ℝ) (j : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ if i = j then (l j + u j) / 2 else l i, u)

theorem leftChildBox_def (l u : Fin n → ℝ) (j : Fin n) :
    leftChildBox l u j = (l, fun i ↦ if i = j then (l j + u j) / 2 else u i) :=
  rfl

theorem rightChildBox_def (l u : Fin n → ℝ) (j : Fin n) :
    rightChildBox l u j = (fun i ↦ if i = j then (l j + u j) / 2 else l i, u) :=
  rfl

end BoxDomain

/-! ### 2. Concave Majorants and LP Concave Envelope -/

section ConcaveEnvelopeDefs

section AbstractConcave

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- `g` is a concave majorant of `f` on `C` if `g` is concave on `C` and `f x ≤ g x` on `C`. -/
def IsConcaveMajorantOn (C : Set E) (f g : E → ℝ) : Prop :=
  ConcaveOn ℝ C g ∧ ∀ x ∈ C, f x ≤ g x

theorem isConcaveMajorantOn_def (C : Set E) (f g : E → ℝ) :
    IsConcaveMajorantOn C f g = (ConcaveOn ℝ C g ∧ ∀ x ∈ C, f x ≤ g x) :=
  rfl

@[simp, grind =]
theorem isConcaveMajorantOn_iff (C : Set E) (f g : E → ℝ) :
    IsConcaveMajorantOn C f g ↔ ConcaveOn ℝ C g ∧ ∀ x ∈ C, f x ≤ g x :=
  Iff.rfl

/-- `g` is the concave envelope (least concave majorant) of `f` on `C`. -/
def IsConcaveEnvelopeOn (C : Set E) (f g : E → ℝ) : Prop :=
  IsConcaveMajorantOn C f g ∧ ∀ φ, IsConcaveMajorantOn C f φ → ∀ x ∈ C, g x ≤ φ x

theorem isConcaveEnvelopeOn_def (C : Set E) (f g : E → ℝ) :
    IsConcaveEnvelopeOn C f g =
      (IsConcaveMajorantOn C f g ∧ ∀ φ, IsConcaveMajorantOn C f φ → ∀ x ∈ C, g x ≤ φ x) :=
  rfl

@[simp, grind =]
theorem isConcaveEnvelopeOn_iff (C : Set E) (f g : E → ℝ) :
    IsConcaveEnvelopeOn C f g ↔
      IsConcaveMajorantOn C f g ∧ ∀ φ, IsConcaveMajorantOn C f φ → ∀ x ∈ C, g x ≤ φ x :=
  Iff.rfl

end AbstractConcave

section ConcaveConvexBridge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Concave majorants of `f` correspond by negation to `Convex.IsConvexMinorantOn` of `-f`. -/
theorem isConcaveMajorantOn_iff_isConvexMinorantOn_neg {C : Set E} {f g : E → ℝ} :
    IsConcaveMajorantOn C f g ↔ Convex.IsConvexMinorantOn C (fun x ↦ -f x) (fun x ↦ -g x) := by
  rw [isConcaveMajorantOn_iff, Convex.isConvexMinorantOn_def]
  refine and_congr ?_ ⟨fun h x hx ↦ neg_le_neg (h x hx), fun h x hx ↦ ?_⟩
  · simpa [Pi.neg_def] using (neg_convexOn_iff (f := g)).symm
  · simpa using neg_le_neg (h x hx)

/-- Concave envelopes of `f` correspond by negation to `Convex.IsConvexEnvelopeOn` of `-f`. -/
theorem isConcaveEnvelopeOn_iff_isConvexEnvelopeOn_neg {C : Set E} {f g : E → ℝ} :
    IsConcaveEnvelopeOn C f g ↔ Convex.IsConvexEnvelopeOn C (fun x ↦ -f x) (fun x ↦ -g x) := by
  rw [isConcaveEnvelopeOn_iff, Convex.isConvexEnvelopeOn_def,
    isConcaveMajorantOn_iff_isConvexMinorantOn_neg]
  refine and_congr Iff.rfl ⟨fun h ψ hψ x hx ↦ ?_, fun h φ hφ x hx ↦ ?_⟩
  · have hφ : IsConcaveMajorantOn C f (fun y ↦ -ψ y) :=
      isConcaveMajorantOn_iff_isConvexMinorantOn_neg.mpr (by simpa using hψ)
    simpa only [neg_neg] using neg_le_neg (h (fun y ↦ -ψ y) hφ x hx)
  · have hψ := isConcaveMajorantOn_iff_isConvexMinorantOn_neg.mp hφ
    simpa using neg_le_neg (h (fun y ↦ -φ y) hψ x hx)

end ConcaveConvexBridge

variable {n : ℕ}

/-- Feasible simplex weight vectors `α` representing `x` as a convex combination of the vertices
of `[l, u]`. -/
def concaveEnvAlpha (l u x : Fin n → ℝ) : Set ((Fin n → Bool) → ℝ) :=
  {α | (∀ b, 0 ≤ α b) ∧ (∑ b : Fin n → Bool, α b = 1) ∧
    ∑ b : Fin n → Bool, α b • boxVertex l u b = x}

theorem concaveEnvAlpha_def (l u x : Fin n → ℝ) :
    concaveEnvAlpha l u x =
      {α | (∀ b, 0 ≤ α b) ∧ (∑ b : Fin n → Bool, α b = 1) ∧
        ∑ b : Fin n → Bool, α b • boxVertex l u b = x} :=
  rfl

@[simp, grind =]
theorem mem_concaveEnvAlpha_iff {l u x : Fin n → ℝ} {α : (Fin n → Bool) → ℝ} :
    α ∈ concaveEnvAlpha l u x ↔
      (∀ b, 0 ≤ α b) ∧ (∑ b : Fin n → Bool, α b = 1) ∧
        ∑ b : Fin n → Bool, α b • boxVertex l u b = x :=
  Iff.rfl

/-- Objective value `∑ b, α b * f (boxVertex l u b)` of the concave-envelope LP. -/
def concaveEnvVal (l u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (α : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, α b * f (boxVertex l u b)

theorem concaveEnvVal_def (l u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (α : (Fin n → Bool) → ℝ) :
    concaveEnvVal l u f α = ∑ b : Fin n → Bool, α b * f (boxVertex l u b) :=
  rfl

/-- Value function `sSup` of the vertex-combination LP defining the concave envelope over `[l, u]`.
Note: intended for `x ∈ boxSet l u` with `∀ j, l j ≤ u j`. -/
noncomputable def concaveEnvLp (l u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sSup (concaveEnvVal l u f '' concaveEnvAlpha l u x)

theorem concaveEnvLp_def (l u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    concaveEnvLp l u f x = sSup (concaveEnvVal l u f '' concaveEnvAlpha l u x) :=
  rfl

end ConcaveEnvelopeDefs

/-! ### 3. Embedded Optimization Problems and Epigraph Validity -/

section EmbeddedOptimization

variable {k n m : ℕ} {width : Fin (k + 1) → ℕ}

/-- Feasible set of the surrogate-embedded optimization problem `min h(x, y)` subject to
`g(x, y) ≤ 0`, `y = f(x)`, and `x ∈ [l, u]`. -/
def origFeasible (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (l u : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ p.2 = f p.1}

theorem origFeasible_def (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (l u : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    origFeasible g l u f =
      {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ p.2 = f p.1} :=
  rfl

@[simp, grind =]
theorem mem_origFeasible_iff {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) × ℝ} :
    p ∈ origFeasible g l u f ↔
      p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ p.2 = f p.1 :=
  Iff.rfl

/-- Feasible set of the LP epigraph embedding of a single-output `Ficnn` inside an outer
optimization problem over `boxSet l u`. -/
def epigraphEmbFeasible (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (l u : Fin n → ℝ)
    (net : Ficnn n 1 width) : Set ((Fin n → ℝ) × Ficnn.HiddenState width × ℝ) :=
  {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2.2 j ≤ 0) ∧
    net.IsEpigraphHidden p.1 p.2.1 ∧ net.epigraphOutput p.1 p.2.1 0 ≤ p.2.2}

theorem epigraphEmbFeasible_def (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (l u : Fin n → ℝ)
    (net : Ficnn n 1 width) :
    epigraphEmbFeasible g l u net =
      {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2.2 j ≤ 0) ∧
        net.IsEpigraphHidden p.1 p.2.1 ∧ net.epigraphOutput p.1 p.2.1 0 ≤ p.2.2} :=
  rfl

@[simp, grind =]
theorem mem_epigraphEmbFeasible_iff {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ}
    {net : Ficnn n 1 width} {p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ} :
    p ∈ epigraphEmbFeasible g l u net ↔
      p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2.2 j ≤ 0) ∧
        net.IsEpigraphHidden p.1 p.2.1 ∧ net.epigraphOutput p.1 p.2.1 0 ≤ p.2.2 :=
  Iff.rfl

/-- Strict validity of the LP epigraph embedding: (i) the epigraph and original problems agree on
feasibility (`Nonempty`), objective lower-boundedness (`BddBelow`), and optimal infimum (`sInf`),
and (ii) every optimal solution `(x*, h*, y*)` of the epigraph embedding satisfies
`y* = net.evalScalar Real.relu x*`. -/
def IsEpigraphValid (h : (Fin n → ℝ) → ℝ → ℝ) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (l u : Fin n → ℝ) (net : Ficnn n 1 width) : Prop :=
  ((epigraphEmbFeasible g l u net).Nonempty ↔
    (origFeasible g l u (net.evalScalar Real.relu)).Nonempty) ∧
  (BddBelow ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u net) ↔
    BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (net.evalScalar Real.relu))) ∧
  sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u net) =
    sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (net.evalScalar Real.relu)) ∧
  ∀ p ∈ epigraphEmbFeasible g l u net,
    IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
      (epigraphEmbFeasible g l u net) p → p.2.2 = net.evalScalar Real.relu p.1

theorem isEpigraphValid_def (h : (Fin n → ℝ) → ℝ → ℝ) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (l u : Fin n → ℝ) (net : Ficnn n 1 width) :
    IsEpigraphValid h g l u net =
      (((epigraphEmbFeasible g l u net).Nonempty ↔
        (origFeasible g l u (net.evalScalar Real.relu)).Nonempty) ∧
      (BddBelow ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
          epigraphEmbFeasible g l u net) ↔
        BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu))) ∧
      sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
          epigraphEmbFeasible g l u net) =
        sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu)) ∧
      ∀ p ∈ epigraphEmbFeasible g l u net,
        IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
          (epigraphEmbFeasible g l u net) p → p.2.2 = net.evalScalar Real.relu p.1) :=
  rfl

/-- Weak (optimizer-tightening) validity of the LP epigraph embedding: (i) matching feasibility
(`Nonempty`), objective lower-boundedness (`BddBelow`), and optimal infimum (`sInf`), and
(ii) tightening any optimal solution `(x*, h*, y*)` to the exact forward pass preserves feasibility
and optimality. -/
def IsEpigraphValidWeak (h : (Fin n → ℝ) → ℝ → ℝ) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (l u : Fin n → ℝ) (net : Ficnn n 1 width) : Prop :=
  ((epigraphEmbFeasible g l u net).Nonempty ↔
    (origFeasible g l u (net.evalScalar Real.relu)).Nonempty) ∧
  (BddBelow ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u net) ↔
    BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (net.evalScalar Real.relu))) ∧
  sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u net) =
    sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (net.evalScalar Real.relu)) ∧
  ∀ p ∈ epigraphEmbFeasible g l u net,
    IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
      (epigraphEmbFeasible g l u net) p →
      (p.1, net.evalHidden Real.relu p.1, net.evalScalar Real.relu p.1) ∈
        epigraphEmbFeasible g l u net ∧
      IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
        (epigraphEmbFeasible g l u net)
        (p.1, net.evalHidden Real.relu p.1, net.evalScalar Real.relu p.1)

theorem isEpigraphValidWeak_def (h : (Fin n → ℝ) → ℝ → ℝ) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (l u : Fin n → ℝ) (net : Ficnn n 1 width) :
    IsEpigraphValidWeak h g l u net =
      (((epigraphEmbFeasible g l u net).Nonempty ↔
        (origFeasible g l u (net.evalScalar Real.relu)).Nonempty) ∧
      (BddBelow ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
          epigraphEmbFeasible g l u net) ↔
        BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu))) ∧
      sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
          epigraphEmbFeasible g l u net) =
        sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu)) ∧
      ∀ p ∈ epigraphEmbFeasible g l u net,
        IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
          (epigraphEmbFeasible g l u net) p →
          (p.1, net.evalHidden Real.relu p.1, net.evalScalar Real.relu p.1) ∈
            epigraphEmbFeasible g l u net ∧
          IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
            (epigraphEmbFeasible g l u net)
            (p.1, net.evalHidden Real.relu p.1, net.evalScalar Real.relu p.1)) :=
  rfl

end EmbeddedOptimization

/-! ### 4. Big-$M$ MILP and LP Relaxation Formulations -/

section BigMFormulations

/-- Continuous LP relaxation of `Optimization.IsReluBigMNeuron`, replacing `z = 0 ∨ z = 1` with
`0 ≤ z ∧ z ≤ 1`. -/
def IsReluBigMLpNeuron (L U a h s z : ℝ) : Prop :=
  h - s = a ∧ 0 ≤ h ∧ h ≤ U * z ∧ 0 ≤ s ∧ s ≤ -L * (1 - z) ∧ 0 ≤ z ∧ z ≤ 1

theorem isReluBigMLpNeuron_def (L U a h s z : ℝ) :
    IsReluBigMLpNeuron L U a h s z =
      (h - s = a ∧ 0 ≤ h ∧ h ≤ U * z ∧ 0 ≤ s ∧ s ≤ -L * (1 - z) ∧ 0 ≤ z ∧ z ≤ 1) :=
  rfl

@[simp, grind =]
theorem isReluBigMLpNeuron_iff (L U a h s z : ℝ) :
    IsReluBigMLpNeuron L U a h s z ↔
      h - s = a ∧ 0 ≤ h ∧ h ≤ U * z ∧ 0 ≤ s ∧ s ≤ -L * (1 - z) ∧ 0 ≤ z ∧ z ≤ 1 :=
  Iff.rfl

/-- Every integer Big-$M$ ReLU neuron tuple satisfies the continuous LP relaxation. -/
theorem IsReluBigMNeuron.toLp {L U a h s z : ℝ} (hbm : IsReluBigMNeuron L U a h s z) :
    IsReluBigMLpNeuron L U a h s z := by
  rcases hbm with ⟨heq, hh0, hhU, hs0, hsL, rfl | rfl⟩
  · exact ⟨heq, hh0, hhU, hs0, hsL, le_rfl, zero_le_one⟩
  · exact ⟨heq, hh0, hhU, hs0, hsL, zero_le_one, le_rfl⟩

/-- Big-$M$ MILP feasibility of an FNN `A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)` over input
box `[l₀, u₀]`. -/
def IsFnnMipFeasible {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (θ : A.Parameters)
    (l₀ u₀ : Fin (A.width 0) → ℝ)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) : Prop :=
  x ∈ boxSet l₀ u₀ ∧
  h 0 = x ∧
  (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
    IsReluBigMNeuron (lBound l j) (uBound l j)
      (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
      (h l.succ j) (s l j) (z l j)) ∧
  y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2

theorem isFnnMipFeasible_def {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (l₀ u₀ : Fin (A.width 0) → ℝ)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y =
      (x ∈ boxSet l₀ u₀ ∧
        h 0 = x ∧
        (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
          IsReluBigMNeuron (lBound l j) (uBound l j)
            (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
            (h l.succ j) (s l j) (z l j)) ∧
        y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2) :=
  rfl

@[simp, grind =]
theorem isFnnMipFeasible_iff {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (l₀ u₀ : Fin (A.width 0) → ℝ)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsFnnMipFeasible A θ l₀ u₀ lBound uBound x h s z y ↔
      x ∈ boxSet l₀ u₀ ∧
      h 0 = x ∧
      (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
        IsReluBigMNeuron (lBound l j) (uBound l j)
          (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
          (h l.succ j) (s l j) (z l j)) ∧
      y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2 :=
  Iff.rfl

/-- Continuous LP relaxation feasibility of an FNN `MLPSpec` over box `[l₀, u₀]`. -/
def IsFnnLpRelaxFeasible {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (θ : A.Parameters)
    (l₀ u₀ : Fin (A.width 0) → ℝ)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) : Prop :=
  x ∈ boxSet l₀ u₀ ∧
  h 0 = x ∧
  (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
    IsReluBigMLpNeuron (lBound l j) (uBound l j)
      (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
      (h l.succ j) (s l j) (z l j)) ∧
  y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2

theorem isFnnLpRelaxFeasible_def {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (l₀ u₀ : Fin (A.width 0) → ℝ)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y =
      (x ∈ boxSet l₀ u₀ ∧
        h 0 = x ∧
        (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
          IsReluBigMLpNeuron (lBound l j) (uBound l j)
            (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
            (h l.succ j) (s l j) (z l j)) ∧
        y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2) :=
  rfl

@[simp, grind =]
theorem isFnnLpRelaxFeasible_iff {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (l₀ u₀ : Fin (A.width 0) → ℝ)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsFnnLpRelaxFeasible A θ l₀ u₀ lBound uBound x h s z y ↔
      x ∈ boxSet l₀ u₀ ∧
      h 0 = x ∧
      (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
        IsReluBigMLpNeuron (lBound l j) (uBound l j)
          (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
          (h l.succ j) (s l j) (z l j)) ∧
      y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2 :=
  Iff.rfl

namespace Ficnn

variable {k nIn : ℕ} {width : Fin (k + 1) → ℕ}

/-- Big-$M$ MILP feasible set for a single-output ReLU `Ficnn` over input box `[l₀, u₀]` with
skip connections at every layer. -/
def IsMipFeasible (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ)
    (x : Fin nIn → ℝ) (h s z : HiddenState width) (y : ℝ) : Prop :=
  x ∈ boxSet l₀ u₀ ∧
  (∀ i, IsReluBigMNeuron (lBound 0 i) (uBound 0 i)
    ((net.firstSkip *ᵥ x + net.firstBias) i) (h 0 i) (s 0 i) (z 0 i)) ∧
  (∀ (l : Fin k) (i : Fin (width l.succ)),
    IsReluBigMNeuron (lBound l.succ i) (uBound l.succ i)
      ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i)
      (h l.succ i) (s l.succ i) (z l.succ i)) ∧
  y = net.epigraphOutput x h 0

theorem isMipFeasible_def (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ)
    (x : Fin nIn → ℝ) (h s z : HiddenState width) (y : ℝ) :
    net.IsMipFeasible l₀ u₀ lBound uBound x h s z y =
      (x ∈ boxSet l₀ u₀ ∧
        (∀ i, IsReluBigMNeuron (lBound 0 i) (uBound 0 i)
          ((net.firstSkip *ᵥ x + net.firstBias) i) (h 0 i) (s 0 i) (z 0 i)) ∧
        (∀ (l : Fin k) (i : Fin (width l.succ)),
          IsReluBigMNeuron (lBound l.succ i) (uBound l.succ i)
            ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i)
            (h l.succ i) (s l.succ i) (z l.succ i)) ∧
        y = net.epigraphOutput x h 0) :=
  rfl

@[simp, grind =]
theorem isMipFeasible_iff (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ)
    (x : Fin nIn → ℝ) (h s z : HiddenState width) (y : ℝ) :
    net.IsMipFeasible l₀ u₀ lBound uBound x h s z y ↔
      x ∈ boxSet l₀ u₀ ∧
      (∀ i, IsReluBigMNeuron (lBound 0 i) (uBound 0 i)
        ((net.firstSkip *ᵥ x + net.firstBias) i) (h 0 i) (s 0 i) (z 0 i)) ∧
      (∀ (l : Fin k) (i : Fin (width l.succ)),
        IsReluBigMNeuron (lBound l.succ i) (uBound l.succ i)
          ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i)
          (h l.succ i) (s l.succ i) (z l.succ i)) ∧
      y = net.epigraphOutput x h 0 :=
  Iff.rfl

/-- Continuous LP relaxation feasible set of a single-output `Ficnn` Big-$M$ formulation. -/
def IsLpRelaxFeasible (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ)
    (x : Fin nIn → ℝ) (h s z : HiddenState width) (y : ℝ) : Prop :=
  x ∈ boxSet l₀ u₀ ∧
  (∀ i, IsReluBigMLpNeuron (lBound 0 i) (uBound 0 i)
    ((net.firstSkip *ᵥ x + net.firstBias) i) (h 0 i) (s 0 i) (z 0 i)) ∧
  (∀ (l : Fin k) (i : Fin (width l.succ)),
    IsReluBigMLpNeuron (lBound l.succ i) (uBound l.succ i)
      ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i)
      (h l.succ i) (s l.succ i) (z l.succ i)) ∧
  y = net.epigraphOutput x h 0

theorem isLpRelaxFeasible_def (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ)
    (x : Fin nIn → ℝ) (h s z : HiddenState width) (y : ℝ) :
    net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y =
      (x ∈ boxSet l₀ u₀ ∧
        (∀ i, IsReluBigMLpNeuron (lBound 0 i) (uBound 0 i)
          ((net.firstSkip *ᵥ x + net.firstBias) i) (h 0 i) (s 0 i) (z 0 i)) ∧
        (∀ (l : Fin k) (i : Fin (width l.succ)),
          IsReluBigMLpNeuron (lBound l.succ i) (uBound l.succ i)
            ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i)
            (h l.succ i) (s l.succ i) (z l.succ i)) ∧
        y = net.epigraphOutput x h 0) :=
  rfl

@[simp, grind =]
theorem isLpRelaxFeasible_iff (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ)
    (x : Fin nIn → ℝ) (h s z : HiddenState width) (y : ℝ) :
    net.IsLpRelaxFeasible l₀ u₀ lBound uBound x h s z y ↔
      x ∈ boxSet l₀ u₀ ∧
      (∀ i, IsReluBigMLpNeuron (lBound 0 i) (uBound 0 i)
        ((net.firstSkip *ᵥ x + net.firstBias) i) (h 0 i) (s 0 i) (z 0 i)) ∧
      (∀ (l : Fin k) (i : Fin (width l.succ)),
        IsReluBigMLpNeuron (lBound l.succ i) (uBound l.succ i)
          ((net.interWeight l *ᵥ h l.castSucc + net.interSkip l *ᵥ x + net.interBias l) i)
          (h l.succ i) (s l.succ i) (z l.succ i)) ∧
      y = net.epigraphOutput x h 0 :=
  Iff.rfl

/-- Pre-activation bounds `(lBound, uBound)` contain the forward-pass pre-activations of `net` at
input `x`. -/
def PreActInBounds (net : Ficnn nIn 1 width) (x : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ) : Prop :=
  ∀ l i, lBound l i ≤ net.preAct Real.relu x l i ∧ net.preAct Real.relu x l i ≤ uBound l i

theorem preActInBounds_def (net : Ficnn nIn 1 width) (x : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ) :
    net.PreActInBounds x lBound uBound =
      ∀ l i, lBound l i ≤ net.preAct Real.relu x l i ∧ net.preAct Real.relu x l i ≤ uBound l i :=
  rfl

@[simp, grind =]
theorem preActInBounds_iff (net : Ficnn nIn 1 width) (x : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ) :
    net.PreActInBounds x lBound uBound ↔
      ∀ l i, lBound l i ≤ net.preAct Real.relu x l i ∧ net.preAct Real.relu x l i ≤ uBound l i :=
  Iff.rfl

end Ficnn

/-- Pointwise value function induced by minimizing the output variable over the LP relaxation of
the ICNN-MIP formulation at fixed input `xBar`. -/
noncomputable def lpRelaxValue {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ) (xBar : Fin nIn → ℝ) : ℝ :=
  sInf {y | ∃ h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound xBar h s z y}

theorem lpRelaxValue_def {k nIn : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn 1 width) (l₀ u₀ : Fin nIn → ℝ)
    (lBound uBound : (l : Fin (k + 1)) → Fin (width l) → ℝ) (xBar : Fin nIn → ℝ) :
    lpRelaxValue net l₀ u₀ lBound uBound xBar =
      sInf {y | ∃ h s z, net.IsLpRelaxFeasible l₀ u₀ lBound uBound xBar h s z y} :=
  rfl

end BigMFormulations

/-! ### 5. Augmented Envelope Relaxation and Multi-Surrogate Stacking -/

section EnvelopeRelaxation

variable {k n : ℕ} {width : Fin (k + 1) → ℕ}

/-- Augmented epigraph-plus-concave-envelope feasibility of `(x, h, α, y)` over box `[l, u]`. -/
def IsEnvelopeRelaxFeasible (net : Ficnn n 1 width) (l u : Fin n → ℝ) (x : Fin n → ℝ)
    (h : Ficnn.HiddenState width) (α : (Fin n → Bool) → ℝ) (y : ℝ) : Prop :=
  x ∈ boxSet l u ∧
  net.IsEpigraphHidden x h ∧
  net.epigraphOutput x h 0 ≤ y ∧
  α ∈ concaveEnvAlpha l u x ∧
  y ≤ concaveEnvVal l u (net.evalScalar Real.relu) α

theorem isEnvelopeRelaxFeasible_def (net : Ficnn n 1 width) (l u : Fin n → ℝ) (x : Fin n → ℝ)
    (h : Ficnn.HiddenState width) (α : (Fin n → Bool) → ℝ) (y : ℝ) :
    IsEnvelopeRelaxFeasible net l u x h α y =
      (x ∈ boxSet l u ∧ net.IsEpigraphHidden x h ∧ net.epigraphOutput x h 0 ≤ y ∧
        α ∈ concaveEnvAlpha l u x ∧ y ≤ concaveEnvVal l u (net.evalScalar Real.relu) α) :=
  rfl

@[simp, grind =]
theorem isEnvelopeRelaxFeasible_iff (net : Ficnn n 1 width) (l u : Fin n → ℝ) (x : Fin n → ℝ)
    (h : Ficnn.HiddenState width) (α : (Fin n → Bool) → ℝ) (y : ℝ) :
    IsEnvelopeRelaxFeasible net l u x h α y ↔
      x ∈ boxSet l u ∧ net.IsEpigraphHidden x h ∧ net.epigraphOutput x h 0 ≤ y ∧
        α ∈ concaveEnvAlpha l u x ∧ y ≤ concaveEnvVal l u (net.evalScalar Real.relu) α :=
  Iff.rfl

/-- Projection onto `(x, y)` of the augmented epigraph and concave-envelope feasible set. -/
def projectedEnvelopeSet (net : Ficnn n 1 width) (l u : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | ∃ h α, IsEnvelopeRelaxFeasible net l u p.1 h α p.2}

theorem projectedEnvelopeSet_def (net : Ficnn n 1 width) (l u : Fin n → ℝ) :
    projectedEnvelopeSet net l u = {p | ∃ h α, IsEnvelopeRelaxFeasible net l u p.1 h α p.2} :=
  rfl

@[simp, grind =]
theorem mem_projectedEnvelopeSet_iff {net : Ficnn n 1 width} {l u : Fin n → ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ projectedEnvelopeSet net l u ↔ ∃ h α, IsEnvelopeRelaxFeasible net l u p.1 h α p.2 :=
  Iff.rfl

/-- Sandwich region `{(x, y) | x ∈ boxSet l u ∧ f x ≤ y ≤ concaveEnvLp l u f x}`. -/
def sandwichGraphRegion (f : (Fin n → ℝ) → ℝ) (l u : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ boxSet l u ∧ f p.1 ≤ p.2 ∧ p.2 ≤ concaveEnvLp l u f p.1}

theorem sandwichGraphRegion_def (f : (Fin n → ℝ) → ℝ) (l u : Fin n → ℝ) :
    sandwichGraphRegion f l u =
      {p | p.1 ∈ boxSet l u ∧ f p.1 ≤ p.2 ∧ p.2 ≤ concaveEnvLp l u f p.1} :=
  rfl

@[simp, grind =]
theorem mem_sandwichGraphRegion_iff {f : (Fin n → ℝ) → ℝ} {l u : Fin n → ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ sandwichGraphRegion f l u ↔
      p.1 ∈ boxSet l u ∧ f p.1 ≤ p.2 ∧ p.2 ≤ concaveEnvLp l u f p.1 :=
  Iff.rfl

/-- Graph of `f` restricted to the coordinate box `[l, u]`. -/
def graphOnBox (f : (Fin n → ℝ) → ℝ) (l u : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ boxSet l u ∧ p.2 = f p.1}

theorem graphOnBox_def (f : (Fin n → ℝ) → ℝ) (l u : Fin n → ℝ) :
    graphOnBox f l u = {p | p.1 ∈ boxSet l u ∧ p.2 = f p.1} :=
  rfl

@[simp, grind =]
theorem mem_graphOnBox_iff {f : (Fin n → ℝ) → ℝ} {l u : Fin n → ℝ} {p : (Fin n → ℝ) × ℝ} :
    p ∈ graphOnBox f l u ↔ p.1 ∈ boxSet l u ∧ p.2 = f p.1 :=
  Iff.rfl

section MultiSurrogate

variable {κ : Type*} {dim : κ → ℕ} {depth : κ → ℕ} {widths : (s : κ) → Fin (depth s + 1) → ℕ}

/-- Product box domain for stacked disjoint-input ICNN surrogates. -/
def multiBoxSet (l u : (s : κ) → Fin (dim s) → ℝ) : Set ((s : κ) → Fin (dim s) → ℝ) :=
  {x | ∀ s, x s ∈ boxSet (l s) (u s)}

theorem multiBoxSet_def (l u : (s : κ) → Fin (dim s) → ℝ) :
    multiBoxSet l u = {x | ∀ s, x s ∈ boxSet (l s) (u s)} :=
  rfl

@[simp, grind =]
theorem mem_multiBoxSet_iff {l u x : (s : κ) → Fin (dim s) → ℝ} :
    x ∈ multiBoxSet l u ↔ ∀ s, x s ∈ boxSet (l s) (u s) :=
  Iff.rfl

/-- Per-surrogate augmented epigraph-envelope feasibility over a stacked product domain. -/
def MultiEnvelopeRelaxFeasible (nets : (s : κ) → Ficnn (dim s) 1 (widths s))
    (l u : (s : κ) → Fin (dim s) → ℝ)
    (x : (s : κ) → Fin (dim s) → ℝ)
    (h : (s : κ) → Ficnn.HiddenState (widths s))
    (α : (s : κ) → (Fin (dim s) → Bool) → ℝ)
    (y : κ → ℝ) : Prop :=
  ∀ s, IsEnvelopeRelaxFeasible (nets s) (l s) (u s) (x s) (h s) (α s) (y s)

theorem multiEnvelopeRelaxFeasible_def (nets : (s : κ) → Ficnn (dim s) 1 (widths s))
    (l u : (s : κ) → Fin (dim s) → ℝ)
    (x : (s : κ) → Fin (dim s) → ℝ)
    (h : (s : κ) → Ficnn.HiddenState (widths s))
    (α : (s : κ) → (Fin (dim s) → Bool) → ℝ)
    (y : κ → ℝ) :
    MultiEnvelopeRelaxFeasible nets l u x h α y =
      ∀ s, IsEnvelopeRelaxFeasible (nets s) (l s) (u s) (x s) (h s) (α s) (y s) :=
  rfl

@[simp, grind =]
theorem multiEnvelopeRelaxFeasible_iff (nets : (s : κ) → Ficnn (dim s) 1 (widths s))
    (l u : (s : κ) → Fin (dim s) → ℝ)
    (x : (s : κ) → Fin (dim s) → ℝ)
    (h : (s : κ) → Ficnn.HiddenState (widths s))
    (α : (s : κ) → (Fin (dim s) → Bool) → ℝ)
    (y : κ → ℝ) :
    MultiEnvelopeRelaxFeasible nets l u x h α y ↔
      ∀ s, IsEnvelopeRelaxFeasible (nets s) (l s) (u s) (x s) (h s) (α s) (y s) :=
  Iff.rfl

end MultiSurrogate

end EnvelopeRelaxation

/-! ### 6. Branch-and-Bound Operators and Search Nodes -/

section BranchAndBoundDefs

/-- For any nonempty finite dimension (`[NeZero n]`), there exists a coordinate maximizing
interval width `u j - l j` and minimizing midpoint distance `|xStar j - (l j + u j) / 2|` among
maximum-width coordinates. -/
theorem exists_widest_branch_coord {n : ℕ} [NeZero n] (l u xStar : Fin n → ℝ) :
    ∃ j : Fin n,
      (∀ i, u i - l i ≤ u j - l j) ∧
      (∀ i, u i - l i = u j - l j →
        |xStar j - (l j + u j) / 2| ≤ |xStar i - (l i + u i) / 2|) := by
  classical
  let w : Fin n → ℝ := fun i ↦ u i - l i
  let d : Fin n → ℝ := fun i ↦ |xStar i - (l i + u i) / 2|
  obtain ⟨j₀, -, hj₀⟩ :=
    (Finset.univ : Finset (Fin n)).exists_max_image w ⟨0, Finset.mem_univ 0⟩
  let maxSet : Finset (Fin n) := Finset.univ.filter (fun i ↦ w j₀ ≤ w i)
  have hj₀_mem : j₀ ∈ maxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, le_rfl⟩
  obtain ⟨j, hj_mem, hj_min⟩ := maxSet.exists_min_image d ⟨j₀, hj₀_mem⟩
  have hmax : ∀ i, u i - l i ≤ u j - l j := fun i ↦
    (hj₀ i (Finset.mem_univ i)).trans (Finset.mem_filter.mp hj_mem).2
  refine ⟨j, hmax, fun i hi ↦ ?_⟩
  have hi_le : w j₀ ≤ w i := by
    have hjw : w j₀ ≤ w j := (Finset.mem_filter.mp hj_mem).2
    have hji : w j = w i := hi.symm
    exact hji ▸ hjw
  exact hj_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_le⟩)

/-- Canonical branch-variable selection rule: pick a coordinate of maximal box width `u j - l j`,
breaking ties by minimizing distance `|xStar j - (l j + u j) / 2|` to the interval midpoint. -/
noncomputable def selectBranchVar {n : ℕ} [NeZero n] (l u xStar : Fin n → ℝ) : Fin n :=
  Classical.choose (exists_widest_branch_coord l u xStar)

theorem selectBranchVar_le {n : ℕ} [NeZero n] (l u xStar : Fin n → ℝ) (i : Fin n) :
    u i - l i ≤ u (selectBranchVar l u xStar) - l (selectBranchVar l u xStar) :=
  (Classical.choose_spec (exists_widest_branch_coord l u xStar)).1 i

theorem selectBranchVar_tiebreak {n : ℕ} [NeZero n] (l u xStar : Fin n → ℝ) {i : Fin n}
    (hi : u i - l i = u (selectBranchVar l u xStar) - l (selectBranchVar l u xStar)) :
    |xStar (selectBranchVar l u xStar) - (l (selectBranchVar l u xStar) +
        u (selectBranchVar l u xStar)) / 2| ≤ |xStar i - (l i + u i) / 2| :=
  (Classical.choose_spec (exists_widest_branch_coord l u xStar)).2 i hi

/-- Node in the `ICNN-BB` search tree: depth (`0` for root epigraph relaxation, `d + 1` for
descendant concave-envelope relaxations) and box bounds `[l, u]`. -/
@[ext]
structure BBNode (n : ℕ) where
  /-- Tree depth (`0` at the root subproblem, `≥ 1` at descendant subproblems). -/
  depth : ℕ
  /-- Lower coordinate bounds of the node sub-box. -/
  lower : Fin n → ℝ
  /-- Upper coordinate bounds of the node sub-box. -/
  upper : Fin n → ℝ

/-- Relative optimality gap in `WithTop ℝ` for envelope branch-and-bound: returns `⊤` when
`fVal = 0`, and `↑(|zK - fVal| / |fVal|)` otherwise. -/
noncomputable def bbGapRel (zK fVal : ℝ) : WithTop ℝ :=
  if fVal = 0 then ⊤ else ↑(|zK - fVal| / |fVal|)

theorem bbGapRel_def (zK fVal : ℝ) :
    bbGapRel zK fVal = if fVal = 0 then ⊤ else ↑(|zK - fVal| / |fVal|) :=
  rfl

@[simp]
theorem bbGapRel_zero_right (zK : ℝ) : bbGapRel zK 0 = ⊤ := by
  simp [bbGapRel_def]

theorem bbGapRel_of_ne_zero {zK fVal : ℝ} (hf : fVal ≠ 0) :
    bbGapRel zK fVal = ↑(|zK - fVal| / |fVal|) := by
  simp [bbGapRel_def, hf]

theorem bbGapRel_self_of_ne_zero {fVal : ℝ} (hf : fVal ≠ 0) : bbGapRel fVal fVal = 0 := by
  rw [bbGapRel_of_ne_zero hf, sub_self, abs_zero, zero_div]
  rfl

theorem bbGapRel_lt_coe_iff {zK fVal τ : ℝ} (hf : fVal ≠ 0) :
    bbGapRel zK fVal < (τ : WithTop ℝ) ↔ |zK - fVal| / |fVal| < τ := by
  rw [bbGapRel_of_ne_zero hf, WithTop.coe_lt_coe]

theorem bbGapRel_le_coe_iff {zK fVal τ : ℝ} (hf : fVal ≠ 0) :
    bbGapRel zK fVal ≤ (τ : WithTop ℝ) ↔ |zK - fVal| / |fVal| ≤ τ := by
  rw [bbGapRel_of_ne_zero hf, WithTop.coe_le_coe]

/-- Normalized optimality gap `|zK - fVal| / max 1 |fVal|`, well-defined even at roots `fVal = 0`.
-/
noncomputable def bbGapNorm (zK fVal : ℝ) : ℝ :=
  |zK - fVal| / max 1 |fVal|

theorem bbGapNorm_def (zK fVal : ℝ) : bbGapNorm zK fVal = |zK - fVal| / max 1 |fVal| :=
  rfl

/-- Feasible set of the node relaxation subproblem at `node : BBNode n`: the epigraph embedding
projected to `(x, y)` at `depth = 0`, and the augmented epigraph-envelope relaxation at `depth ≥ 1`.
-/
def bbNodeRelaxFeasible {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (net : Ficnn n 1 width)
    (node : BBNode n) : Set ((Fin n → ℝ) × ℝ) :=
  if node.depth = 0 then
    {p | ∃ h, (p.1, h, p.2) ∈ epigraphEmbFeasible g node.lower node.upper net}
  else
    {p | (∀ j, g p.1 p.2 j ≤ 0) ∧ p ∈ projectedEnvelopeSet net node.lower node.upper}

theorem bbNodeRelaxFeasible_zero {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (net : Ficnn n 1 width) (l u : Fin n → ℝ) :
    bbNodeRelaxFeasible g net ⟨0, l, u⟩ =
      {p | ∃ h, (p.1, h, p.2) ∈ epigraphEmbFeasible g l u net} :=
  rfl

theorem bbNodeRelaxFeasible_succ {k n m : ℕ} {width : Fin (k + 1) → ℕ}
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (net : Ficnn n 1 width) (d : ℕ) (l u : Fin n → ℝ) :
    bbNodeRelaxFeasible g net ⟨d + 1, l, u⟩ =
      {p | (∀ j, g p.1 p.2 j ≤ 0) ∧ p ∈ projectedEnvelopeSet net l u} :=
  rfl

end BranchAndBoundDefs

/-! ### 7. Section 5 Case Study Formulations -/

section CaseStudySpecs

/-- Optimization instance specification for humanitarian food aid: procurement and transshipment
network with commodity indices, nutrient constraints, dietary salt/sugar equalities, and a trained
palatability surrogate threshold. -/
@[ext]
structure FoodAidSpec (NS NT ND K L : Type*) where
  /-- Procurement cost (`$/ton`) for commodity `k` at source `i`. -/
  procCost : NS → K → ℝ
  /-- Transportation cost (`$/ton`) for shipping commodity `k` from `i` to `j`. -/
  transCost : NS ⊕ NT → NT ⊕ ND → K → ℝ
  /-- Beneficiary count at destination `i`. -/
  demand : ND → ℝ
  /-- Number of feeding days `T_days`. -/
  days : ℝ
  /-- Conversion factor `η` from metric tons to grams. -/
  tonToGram : ℝ
  /-- Amount of nutrient `l` per unit of commodity `k`. -/
  nutrientContent : K → L → ℝ
  /-- Minimum required daily intake of nutrient `l`. -/
  minNutrient : L → ℝ
  /-- Distinguished salt commodity index. -/
  salt : K
  /-- Distinguished sugar commodity index. -/
  sugar : K
  /-- Minimum acceptable palatability threshold `t`. -/
  palatabilityMin : ℝ

/-- Optimization instance specification for oil well routing: directed acyclic graph of wells `NW`,
manifolds `NM`, separators `NS`, three-phase flows (`Fin 3`), node pressure limits, well flow
bounds, gas-oil and water-oil ratios, and fixed separator pressures. -/
@[ext]
structure OilRoutingSpec (NW NM NS : Type*) where
  /-- Well-to-manifold pipe connectivity (`e ∈ E^d`). -/
  pipeAdj : NW → NM → Prop
  /-- Unique separator assigned to each manifold (`e ∈ E^r`). -/
  riserTarget : NM → NS
  /-- Well pressure lower and upper bounds. -/
  wellPLow : NW → ℝ
  /-- Well pressure upper bounds. -/
  wellPHigh : NW → ℝ
  /-- Manifold pressure lower bounds. -/
  manPLow : NM → ℝ
  /-- Manifold pressure upper bounds. -/
  manPHigh : NM → ℝ
  /-- Separator pressure lower bounds. -/
  sepPLow : NS → ℝ
  /-- Separator pressure upper bounds. -/
  sepPHigh : NS → ℝ
  /-- Fixed separator operating pressure `p_i^s`. -/
  sepFixedP : NS → ℝ
  /-- Lower bound `q^L_{e,c}` on three-phase pipe flows (`c : Fin 3` = oil/gas/water). -/
  flowLow : NW → NM → Fin 3 → ℝ
  /-- Upper bound `q^U_{e,c}` on three-phase pipe flows. -/
  flowHigh : NW → NM → Fin 3 → ℝ
  /-- Gas-oil ratio `c_{i,gor}` for well `i`. -/
  gor : NW → ℝ
  /-- Water-oil ratio `c_{i,wor}` for well `i`. -/
  wor : NW → ℝ

/-- Optimization instance specification for wine blending: `nBlends` blends built from
`nSuppliers` grape suppliers with 11-dimensional physicochemical feature vectors, available grape
quantities, unit costs, and minimum acceptable quality score `q`. -/
@[ext]
structure WineBlendingSpec (nBlends nSuppliers : ℕ) where
  /-- Physicochemical feature vector `w_j ∈ ℝ^{11}` of supplier `j`. -/
  supplierFeatures : Fin nSuppliers → Fin 11 → ℝ
  /-- Available grape supply `β_j ≥ 0` from supplier `j`. -/
  supplyCap : Fin nSuppliers → ℝ
  /-- Unit grape cost `c_j ≥ 0` from supplier `j`. -/
  unitCost : Fin nSuppliers → ℝ
  /-- Minimum required blend quality score `q`. -/
  minQuality : ℝ

end CaseStudySpecs

end Optimization
