module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lujia Wang, Huan Zhou, "A planar signed
   graph with circular chromatic number five", arXiv:2610.34118,
   https://arxiv.org/abs/2610.34118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.CircularColoring
public import PaperLib.Combinatorics.SignedGraph.Simple

/-!
# Core Definitions for Circular Coloring of Signed Simple Graphs

This module defines the paper's circular $r$-coloring convention (Chen--Naserasr--Sarti, opposite
in edge signs to Naserasr--Wang--Zhu) on canonical `SimpleGraph.SignedGraph` carriers, proves its
exact equivalence with `PaperLib`'s `SignedGraph.circChromaticNum` on the sign-reversed
multigraph, establishes switching invariance, defines short and long edges for $4 \le r < 5$,
develops the counterclockwise arc length and switching-invariant circular order of negative
triangles, and proves the two basic Section 2.1 observations (a negative triangle has at most one
long edge, and an all-negative $K_4$ forces $r \ge 4$).

## Main declarations

* `Papers.arxiv_2610_34118.IsCircularColoring`, `HasCircularColoring`, `IsCircularColorable`,
  `circChromaticNum`, `toSignedMultigraph`, `circChromaticNum_eq_paperLib`.
* `Papers.arxiv_2610_34118.switchColor`, `IsCircularColoring.switchBy`,
  `hasCircularColoring_switchBy_iff`, `circChromaticNum_switchBy`.
* `Papers.arxiv_2610_34118.IsShortEdge`, `IsLongEdge`, `isShortEdge_switchBy_iff`.
* `Papers.arxiv_2610_34118.ccwArcLen`, `CircularOrder`, `tripleOrder`, `triOrder`,
  `triOrder_eq_tripleOrder_of_switch`, `triOrder_cycle`, `triOrder_swap`, `triOrder_switchBy`.
* `Papers.arxiv_2610_34118.negTriangle_not_both_long`, `four_le_of_allNeg_K4`.
-/

public section

namespace Papers.arxiv_2610_34118

/-! ### 1. Circular $r$-coloring (CNS2026 convention) and Bridge to `PaperLib` -/

section CircularColoring

variable {V W : Type*}

/-- A circular $r$-coloring of a signed simple graph `S` in the paper's sign convention
(Chen--Naserasr--Sarti): $r \ge 2$, every negative edge has circular distance at least $1$, and
every positive edge has circular distance at most $r/2 - 1$. -/
def IsCircularColoring (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r) : Prop :=
  2 ≤ r ∧ ∀ ⦃u v : V⦄ (h : S.ground.Adj u v),
    (S.edgeSign h = -1 → 1 ≤ dist (φ u) (φ v)) ∧
    (S.edgeSign h = 1 → dist (φ u) (φ v) ≤ r / 2 - 1)

theorem isCircularColoring_def (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r) :
    IsCircularColoring S r φ ↔
      2 ≤ r ∧ ∀ ⦃u v : V⦄ (h : S.ground.Adj u v),
        (S.edgeSign h = -1 → 1 ≤ dist (φ u) (φ v)) ∧
        (S.edgeSign h = 1 → dist (φ u) (φ v) ≤ r / 2 - 1) := by rfl

/-- `S` admits a circular $r$-coloring. -/
def HasCircularColoring (S : SimpleGraph.SignedGraph V) (r : ℝ) : Prop :=
  ∃ φ : V → AddCircle r, IsCircularColoring S r φ

theorem hasCircularColoring_def (S : SimpleGraph.SignedGraph V) (r : ℝ) :
    HasCircularColoring S r ↔ ∃ φ : V → AddCircle r, IsCircularColoring S r φ := by rfl

/-- `S` is circular colorable if it admits a circular $r$-coloring for some real $r$. -/
def IsCircularColorable (S : SimpleGraph.SignedGraph V) : Prop :=
  ∃ r : ℝ, HasCircularColoring S r

theorem isCircularColorable_def (S : SimpleGraph.SignedGraph V) :
    IsCircularColorable S ↔ ∃ r : ℝ, HasCircularColoring S r := by rfl

/-- The circular chromatic number $\chi_c(S)$ of a signed simple graph `S`. -/
noncomputable def circChromaticNum (S : SimpleGraph.SignedGraph V) : ℝ :=
  sInf {r : ℝ | HasCircularColoring S r}

theorem circChromaticNum_def (S : SimpleGraph.SignedGraph V) :
    circChromaticNum S = sInf {r : ℝ | HasCircularColoring S r} := by rfl

/-- Any $r$ admitting a circular $r$-coloring satisfies $2 \le r$. -/
theorem HasCircularColoring.two_le {S : SimpleGraph.SignedGraph V} {r : ℝ}
    (h : HasCircularColoring S r) : 2 ≤ r :=
  h.choose_spec.1

/-- The set of circular-coloring circumferences is bounded below by $2$. -/
theorem bddBelow_hasCircularColoring (S : SimpleGraph.SignedGraph V) :
    BddBelow {r : ℝ | HasCircularColoring S r} :=
  ⟨2, fun _ hr ↦ hr.two_le⟩

/-- Upper bound on $\chi_c(S)$ from a single circular $r$-coloring. -/
theorem circChromaticNum_le_of_hasCircularColoring {S : SimpleGraph.SignedGraph V} {r : ℝ}
    (h : HasCircularColoring S r) : circChromaticNum S ≤ r :=
  csInf_le (bddBelow_hasCircularColoring S) h

/-- Lower bound on $\chi_c(S)$ from non-existence of circular $r$-colorings for $r < t$. -/
theorem le_circChromaticNum_of_forall_not_hasCircularColoring {S : SimpleGraph.SignedGraph V}
    {t : ℝ} (hcol : IsCircularColorable S) (h : ∀ r < t, ¬ HasCircularColoring S r) :
    t ≤ circChromaticNum S :=
  le_csInf hcol fun _ hr ↦ not_lt.mp fun hlt ↦ h _ hlt hr

/-- Pullback of a circular $r$-coloring along a signed-graph homomorphism `f : V → W`. -/
theorem IsCircularColoring.comp {S₁ : SimpleGraph.SignedGraph V} {S₂ : SimpleGraph.SignedGraph W}
    {r : ℝ} {φ : W → AddCircle r} (hφ : IsCircularColoring S₂ r φ) (f : V → W)
    (hadj : ∀ ⦃u v : V⦄, S₁.ground.Adj u v → S₂.ground.Adj (f u) (f v))
    (hsign : ∀ ⦃u v : V⦄ (h : S₁.ground.Adj u v), S₂.edgeSign (hadj h) = S₁.edgeSign h) :
    IsCircularColoring S₁ r (φ ∘ f) := by
  refine ⟨hφ.1, fun u v h ↦ ?_⟩
  have h2 := hφ.2 (hadj h)
  rw [hsign h] at h2
  exact h2

/-- Reflecting all colors (`x ↦ -x`) preserves circular $r$-colorings. -/
theorem IsCircularColoring.neg {S : SimpleGraph.SignedGraph V} {r : ℝ} {φ : V → AddCircle r}
    (hφ : IsCircularColoring S r φ) : IsCircularColoring S r (fun v ↦ -φ v) := by
  refine ⟨hφ.1, fun u v h ↦ ?_⟩
  have hd : dist (-φ u) (-φ v) = dist (φ u) (φ v) := by
    rw [dist_eq_norm, dist_eq_norm, show -φ u - -φ v = -(φ u - φ v) by abel, norm_neg]
  simpa only [hd] using hφ.2 h

/-- Translating all colors by a constant `c` preserves circular $r$-colorings. -/
theorem IsCircularColoring.add_const {S : SimpleGraph.SignedGraph V} {r : ℝ} {φ : V → AddCircle r}
    (hφ : IsCircularColoring S r φ) (c : AddCircle r) :
    IsCircularColoring S r (fun v ↦ φ v + c) := by
  refine ⟨hφ.1, fun u v h ↦ ?_⟩
  have hd : dist (φ u + c) (φ v + c) = dist (φ u) (φ v) := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
  simpa only [hd] using hφ.2 h

/-- Convert a `SimpleGraph.SignedGraph V` to a `PaperLib` signed multigraph
`SignedGraph V (Sym2 V)` preserving edge signs (`1 ↦ .pos`, `-1 ↦ .neg`). -/
noncomputable def toSignedMultigraph (S : SimpleGraph.SignedGraph V) : SignedGraph V (Sym2 V) where
  graph := Graph.ofSimpleGraph S.ground
  sign e := by
    classical
    exact if h : e ∈ S.ground.edgeSet then
      if S.sign ⟨e, h⟩ = 1 then Graph.Sign.pos else Graph.Sign.neg
    else Graph.Sign.pos

theorem toSignedMultigraph_def (S : SimpleGraph.SignedGraph V) :
    (toSignedMultigraph S).graph = Graph.ofSimpleGraph S.ground := by rfl

/-- The paper's circular $r$-coloring on `S` coincides with `PaperLib`'s
`SignedGraph.IsCircularColoring` on `toSignedMultigraph (-S)` (reversing all edge signs). -/
theorem isCircularColoring_iff_paperLib (S : SimpleGraph.SignedGraph V) (r : ℝ)
    (φ : V → AddCircle r) :
    IsCircularColoring S r φ ↔ (toSignedMultigraph (-S)).IsCircularColoring r φ := by
  classical
  rw [isCircularColoring_def, _root_.SignedGraph.isCircularColoring_def]
  refine and_congr_right fun hr2 ↦ ?_
  have hr0 : 0 < r := by linarith
  constructor
  · intro h e x y hxy
    have hlink : e = s(x, y) ∧ e ∈ S.ground.edgeSet := by
      simpa [toSignedMultigraph, Graph.ofSimpleGraph_isLink] using hxy
    rcases hlink with ⟨rfl, hmem⟩
    have hadj : S.ground.Adj x y := S.ground.mem_edgeSet.mp hmem
    have hspec := h hadj
    have hsign_val : (toSignedMultigraph (-S)).sign s(x, y) =
        if (-S).edgeSign hadj = 1 then Graph.Sign.pos else Graph.Sign.neg := by
      change (if h : s(x, y) ∈ (-S).ground.edgeSet then
        if (-S).sign ⟨s(x, y), h⟩ = 1 then Graph.Sign.pos else Graph.Sign.neg
        else Graph.Sign.pos) = _
      simp only [SimpleGraph.SignedGraph.ground_neg, hmem, dite_true]
      rfl
    rw [hsign_val]
    rcases Int.units_eq_one_or (S.edgeSign hadj) with hs | hs
    · have hns : (-S).edgeSign hadj = -1 := by rw [SimpleGraph.SignedGraph.edgeSign_neg, hs]
      have hne : (-S).edgeSign hadj ≠ 1 := by rw [hns]; decide
      simp only [hne, ite_false]
      refine ⟨fun hp ↦ absurd hp Graph.Sign.neg_ne_pos, fun _ ↦ ?_⟩
      rw [AddCircle.dist_antipode_right hr0]
      linarith [hspec.2 hs]
    · have hns : (-S).edgeSign hadj = 1 := by
        rw [SimpleGraph.SignedGraph.edgeSign_neg, hs, neg_neg]
      simp only [hns, ite_true]
      exact ⟨fun _ ↦ hspec.1 hs, fun hn ↦ absurd hn Graph.Sign.pos_ne_neg⟩
  · intro h u v hadj
    have hmem : s(u, v) ∈ S.ground.edgeSet := S.ground.mem_edgeSet.mpr hadj
    have hlink : (toSignedMultigraph (-S)).graph.IsLink s(u, v) u v := by
      simpa [toSignedMultigraph, Graph.ofSimpleGraph_isLink] using hmem
    have hspec := h hlink
    have hsign_val : (toSignedMultigraph (-S)).sign s(u, v) =
        if (-S).edgeSign hadj = 1 then Graph.Sign.pos else Graph.Sign.neg := by
      change (if h : s(u, v) ∈ (-S).ground.edgeSet then
        if (-S).sign ⟨s(u, v), h⟩ = 1 then Graph.Sign.pos else Graph.Sign.neg
        else Graph.Sign.pos) = _
      simp only [SimpleGraph.SignedGraph.ground_neg, hmem, dite_true]
      rfl
    rw [hsign_val] at hspec
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have hns : (-S).edgeSign hadj = 1 := by
        rw [SimpleGraph.SignedGraph.edgeSign_neg, hs, neg_neg]
      simp only [hns, ite_true] at hspec
      exact hspec.1 trivial
    · have hns : (-S).edgeSign hadj = -1 := by rw [SimpleGraph.SignedGraph.edgeSign_neg, hs]
      have hne : (-S).edgeSign hadj ≠ 1 := by rw [hns]; decide
      simp only [hne, ite_false] at hspec
      have h1 := hspec.2 trivial
      rw [AddCircle.dist_antipode_right hr0] at h1
      linarith

/-- The circular chromatic number in the paper's convention equals `PaperLib`'s
`SignedGraph.circChromaticNum` on the sign-reversed signed multigraph `toSignedMultigraph (-S)`. -/
theorem circChromaticNum_eq_paperLib (S : SimpleGraph.SignedGraph V) :
    circChromaticNum S = (toSignedMultigraph (-S)).circChromaticNum := by
  rw [circChromaticNum_def, _root_.SignedGraph.circChromaticNum_def]
  congr 1; ext r
  exact exists_congr fun φ ↦ isCircularColoring_iff_paperLib S r φ

/-! ### 2. Switching Invariance and Short/Long Edges -/

/-- Apply a vertex switching sign `η : ℤˣ` to a color `c : AddCircle r`, shifting by `r / 2`
(i.e. `AddCircle.antipode r`) when `η = -1` and leaving `c` unchanged when `η = 1`. -/
noncomputable def switchColor (r : ℝ) (η : ℤˣ) (c : AddCircle r) : AddCircle r :=
  if η = -1 then AddCircle.antipode r c else c

theorem switchColor_def (r : ℝ) (η : ℤˣ) (c : AddCircle r) :
    switchColor r η c = if η = -1 then AddCircle.antipode r c else c := by rfl

@[simp]
theorem switchColor_one (r : ℝ) (c : AddCircle r) : switchColor r 1 c = c := by
  rw [switchColor_def]
  have h : (1 : ℤˣ) ≠ -1 := by decide
  simp [h]

@[simp]
theorem switchColor_neg_one (r : ℝ) (c : AddCircle r) :
    switchColor r (-1) c = AddCircle.antipode r c := by
  rw [switchColor_def]; simp

@[simp]
theorem switchColor_mul (r : ℝ) (η₁ η₂ : ℤˣ) (c : AddCircle r) :
    switchColor r (η₁ * η₂) c = switchColor r η₁ (switchColor r η₂ c) := by
  rcases Int.units_eq_one_or η₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or η₂ with rfl | rfl <;> simp

@[simp]
theorem switchColor_self (r : ℝ) (η : ℤˣ) (c : AddCircle r) :
    switchColor r η (switchColor r η c) = c := by
  rw [← switchColor_mul, Int.units_mul_self, switchColor_one]

/-- Distance between switched colors: equal if `η₁ = η₂`, and `r / 2 - dist` if `η₁ ≠ η₂`. -/
theorem dist_switchColor {r : ℝ} (hr : 0 < r) (η₁ η₂ : ℤˣ) (x y : AddCircle r) :
    dist (switchColor r η₁ x) (switchColor r η₂ y) =
      if η₁ * η₂ = 1 then dist x y else r / 2 - dist x y := by
  rcases Int.units_eq_one_or η₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or η₂ with rfl | rfl
  · simp
  · simp [AddCircle.dist_antipode_right hr]
  · simp [AddCircle.dist_antipode_left hr]
  · simp

/-- Switching a signed simple graph `S` by `η : V → ℤˣ` and shifting colors at vertices with
`η v = -1` by `r / 2` preserves circular $r$-colorings. -/
theorem IsCircularColoring.switchBy {S : SimpleGraph.SignedGraph V} {r : ℝ} {φ : V → AddCircle r}
    (hφ : IsCircularColoring S r φ) (η : V → ℤˣ) :
    IsCircularColoring (S.switchBy η) r (fun v ↦ switchColor r (η v) (φ v)) := by
  have hr0 : 0 < r := by linarith [hφ.1]
  refine ⟨hφ.1, fun u v h ↦ ?_⟩
  have hspec := hφ.2 h
  rw [S.edgeSign_switchBy η h, dist_switchColor hr0]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hne' : (1 : ℤˣ) ≠ -1 := by decide
  rcases Int.units_eq_one_or (η u) with hu | hu <;>
    rcases Int.units_eq_one_or (η v) with hv | hv <;>
    rcases Int.units_eq_one_or (S.edgeSign h) with hs | hs <;>
    simp only [hu, hv, hs, mul_one, mul_neg, neg_neg, hne, hne', ite_true, ite_false]
  · exact ⟨False.elim, fun _ ↦ hspec.2 hs⟩
  · exact ⟨fun _ ↦ hspec.1 hs, False.elim⟩
  · exact ⟨fun _ ↦ by linarith [hspec.2 hs], False.elim⟩
  · exact ⟨False.elim, fun _ ↦ by linarith [hspec.1 hs]⟩
  · exact ⟨fun _ ↦ by linarith [hspec.2 hs], False.elim⟩
  · exact ⟨False.elim, fun _ ↦ by linarith [hspec.1 hs]⟩
  · exact ⟨False.elim, fun _ ↦ hspec.2 hs⟩
  · exact ⟨fun _ ↦ hspec.1 hs, False.elim⟩

/-- Switching preserves existence of a circular $r$-coloring. -/
@[simp]
theorem hasCircularColoring_switchBy_iff (S : SimpleGraph.SignedGraph V) (η : V → ℤˣ) (r : ℝ) :
    HasCircularColoring (S.switchBy η) r ↔ HasCircularColoring S r := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ⟨_, hφ.switchBy η⟩⟩
  have h := hφ.switchBy η
  rw [SimpleGraph.SignedGraph.switchBy_self_eq] at h
  exact ⟨_, h⟩

/-- Switching preserves the circular chromatic number. -/
@[simp]
theorem circChromaticNum_switchBy (S : SimpleGraph.SignedGraph V) (η : V → ℤˣ) :
    circChromaticNum (S.switchBy η) = circChromaticNum S := by
  simp only [circChromaticNum_def, hasCircularColoring_switchBy_iff]

/-- In a fixed circular $r$-coloring `φ`, a negative edge `uv` is *short* if `dist (φ u) (φ v) < 2`,
and a positive edge `uv` is *short* if `r / 2 - 2 < dist (φ u) (φ v)`. -/
def IsShortEdge (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r) {u v : V}
    (h : S.ground.Adj u v) : Prop :=
  (S.edgeSign h = -1 ∧ dist (φ u) (φ v) < 2) ∨
  (S.edgeSign h = 1 ∧ r / 2 - 2 < dist (φ u) (φ v))

theorem isShortEdge_def (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r) {u v : V}
    (h : S.ground.Adj u v) :
    IsShortEdge S r φ h ↔
      (S.edgeSign h = -1 ∧ dist (φ u) (φ v) < 2) ∨
      (S.edgeSign h = 1 ∧ r / 2 - 2 < dist (φ u) (φ v)) := by rfl

/-- An edge is *long* if it is not short. -/
def IsLongEdge (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r) {u v : V}
    (h : S.ground.Adj u v) : Prop :=
  ¬ IsShortEdge S r φ h

theorem isLongEdge_def (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r) {u v : V}
    (h : S.ground.Adj u v) : IsLongEdge S r φ h ↔ ¬ IsShortEdge S r φ h := by rfl

theorem isShortEdge_of_neg_iff (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r)
    {u v : V} (h : S.ground.Adj u v) (hs : S.edgeSign h = -1) :
    IsShortEdge S r φ h ↔ dist (φ u) (φ v) < 2 := by
  rw [isShortEdge_def, hs]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [hne]

theorem isShortEdge_of_pos_iff (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r)
    {u v : V} (h : S.ground.Adj u v) (hs : S.edgeSign h = 1) :
    IsShortEdge S r φ h ↔ r / 2 - 2 < dist (φ u) (φ v) := by
  rw [isShortEdge_def, hs]
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  simp [hne]

theorem isLongEdge_of_neg_iff (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r)
    {u v : V} (h : S.ground.Adj u v) (hs : S.edgeSign h = -1) :
    IsLongEdge S r φ h ↔ 2 ≤ dist (φ u) (φ v) := by
  rw [isLongEdge_def, isShortEdge_of_neg_iff S r φ h hs, not_lt]

theorem isLongEdge_of_pos_iff (S : SimpleGraph.SignedGraph V) (r : ℝ) (φ : V → AddCircle r)
    {u v : V} (h : S.ground.Adj u v) (hs : S.edgeSign h = 1) :
    IsLongEdge S r φ h ↔ dist (φ u) (φ v) ≤ r / 2 - 2 := by
  rw [isLongEdge_def, isShortEdge_of_pos_iff S r φ h hs, not_lt]

/-- Shortness is symmetric in the edge endpoints. -/
theorem isShortEdge_symm {S : SimpleGraph.SignedGraph V} {r : ℝ} {φ : V → AddCircle r}
    {u v : V} (h : S.ground.Adj u v) :
    IsShortEdge S r φ h.symm ↔ IsShortEdge S r φ h := by
  simp only [isShortEdge_def, S.edgeSign_symm h, dist_comm]

/-- Longness is symmetric in the edge endpoints. -/
theorem isLongEdge_symm {S : SimpleGraph.SignedGraph V} {r : ℝ} {φ : V → AddCircle r}
    {u v : V} (h : S.ground.Adj u v) :
    IsLongEdge S r φ h.symm ↔ IsLongEdge S r φ h :=
  not_congr (isShortEdge_symm h)

/-- Switching preserves short edges (for $r > 0$). -/
theorem isShortEdge_switchBy_iff {S : SimpleGraph.SignedGraph V} {r : ℝ} (hr : 0 < r)
    (φ : V → AddCircle r) (η : V → ℤˣ) {u v : V} (h : S.ground.Adj u v) :
    IsShortEdge (S.switchBy η) r (fun x ↦ switchColor r (η x) (φ x)) h ↔
      IsShortEdge S r φ h := by
  rw [isShortEdge_def (S.switchBy η) r _ h, isShortEdge_def S r φ h,
    S.edgeSign_switchBy η h, dist_switchColor hr]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hne' : (1 : ℤˣ) ≠ -1 := by decide
  rcases Int.units_eq_one_or (η u) with hu | hu <;>
    rcases Int.units_eq_one_or (η v) with hv | hv <;>
    rcases Int.units_eq_one_or (S.edgeSign h) with hs | hs <;>
    simp only [hu, hv, hs, mul_one, mul_neg, neg_neg, hne, hne',
      ite_true, ite_false, true_and, false_and, or_false, false_or] <;>
    constructor <;> intro hd <;> linarith

/-- Switching preserves long edges (for $r > 0$). -/
theorem isLongEdge_switchBy_iff {S : SimpleGraph.SignedGraph V} {r : ℝ} (hr : 0 < r)
    (φ : V → AddCircle r) (η : V → ℤˣ) {u v : V} (h : S.ground.Adj u v) :
    IsLongEdge (S.switchBy η) r (fun x ↦ switchColor r (η x) (φ x)) h ↔
      IsLongEdge S r φ h :=
  not_congr (isShortEdge_switchBy_iff hr φ η h)

/-- Pulling back along a signed embedding preserves short edges. -/
theorem isShortEdge_comp {S₁ : SimpleGraph.SignedGraph V} {S₂ : SimpleGraph.SignedGraph W}
    {r : ℝ} {φ : W → AddCircle r} (f : V → W)
    {u v : V} (h : S₁.ground.Adj u v) (h2 : S₂.ground.Adj (f u) (f v))
    (hsign : S₂.edgeSign h2 = S₁.edgeSign h) :
    IsShortEdge S₁ r (φ ∘ f) h ↔ IsShortEdge S₂ r φ h2 := by
  simp only [isShortEdge_def, Function.comp_apply, hsign]

/-- Reflecting all colors (`x ↦ -x`) preserves short edges. -/
theorem isShortEdge_neg_iff {S : SimpleGraph.SignedGraph V} {r : ℝ} {φ : V → AddCircle r}
    {u v : V} (h : S.ground.Adj u v) :
    IsShortEdge S r (fun x ↦ -φ x) h ↔ IsShortEdge S r φ h := by
  have hd : dist (-φ u) (-φ v) = dist (φ u) (φ v) := by
    rw [dist_eq_norm, dist_eq_norm, show -φ u - -φ v = -(φ u - φ v) by abel, norm_neg]
  simp only [isShortEdge_def, hd]

end CircularColoring

/-! ### 3. Counterclockwise Arc Length and Circular Order on `AddCircle r` -/

section CircularGeometry

/-- Counterclockwise arc length from `x` to `y` on `AddCircle r` ($r > 0$), taking values in
$[0, r)$. -/
noncomputable def ccwArcLen {r : ℝ} (hr : 0 < r) (x y : AddCircle r) : ℝ :=
  AddCircle.repIco r hr (y - x)

theorem ccwArcLen_def {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    ccwArcLen hr x y = AddCircle.repIco r hr (y - x) := by rfl

theorem ccwArcLen_nonneg {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    0 ≤ ccwArcLen hr x y :=
  AddCircle.repIco_nonneg r hr (y - x)

theorem ccwArcLen_lt {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    ccwArcLen hr x y < r :=
  AddCircle.repIco_lt r hr (y - x)

@[simp]
theorem coe_ccwArcLen {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    (ccwArcLen hr x y : AddCircle r) = y - x :=
  AddCircle.coe_repIco r hr (y - x)

theorem ccwArcLen_coe_sub {r a b : ℝ} (hr : 0 < r) (h0 : 0 ≤ b - a) (hlt : b - a < r) :
    ccwArcLen hr (a : AddCircle r) (b : AddCircle r) = b - a := by
  rw [ccwArcLen_def, ← AddCircle.coe_sub]
  exact AddCircle.repIco_coe_of_mem hr h0 hlt

@[simp]
theorem ccwArcLen_self {r : ℝ} (hr : 0 < r) (x : AddCircle r) :
    ccwArcLen hr x x = 0 := by
  rw [ccwArcLen_def, sub_self, show (0 : AddCircle r) = ((0 : ℝ) : AddCircle r) from rfl]
  exact AddCircle.repIco_coe_of_mem hr le_rfl hr

theorem ccwArcLen_eq_zero_iff {r : ℝ} (hr : 0 < r) {x y : AddCircle r} :
    ccwArcLen hr x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact ccwArcLen_self hr x⟩
  have hcoe : (0 : AddCircle r) = y - x := by
    rw [← coe_ccwArcLen hr x y, h]; rfl
  exact (sub_eq_zero.mp hcoe.symm).symm

theorem ccwArcLen_pos_of_ne {r : ℝ} (hr : 0 < r) {x y : AddCircle r} (h : x ≠ y) :
    0 < ccwArcLen hr x y :=
  lt_of_le_of_ne (ccwArcLen_nonneg hr x y) (Ne.symm fun hz ↦ h ((ccwArcLen_eq_zero_iff hr).mp hz))

@[simp]
theorem ccwArcLen_add_right {r : ℝ} (hr : 0 < r) (x y t : AddCircle r) :
    ccwArcLen hr (x + t) (y + t) = ccwArcLen hr x y := by
  rw [ccwArcLen_def, ccwArcLen_def, add_sub_add_right_eq_sub]

@[simp]
theorem ccwArcLen_antipode_antipode {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    ccwArcLen hr (AddCircle.antipode r x) (AddCircle.antipode r y) = ccwArcLen hr x y := by
  rw [AddCircle.antipode_def, AddCircle.antipode_def, ccwArcLen_add_right]

/-- For distinct `x, y : AddCircle r`, the two complementary arc lengths sum to `r`. -/
theorem ccwArcLen_add_symm {r : ℝ} (hr : 0 < r) {x y : AddCircle r} (h : x ≠ y) :
    ccwArcLen hr x y + ccwArcLen hr y x = r := by
  have hpos : 0 < ccwArcLen hr x y := ccwArcLen_pos_of_ne hr h
  have hlt : ccwArcLen hr x y < r := ccwArcLen_lt hr x y
  have hcoe : ((r - ccwArcLen hr x y : ℝ) : AddCircle r) = x - y := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, coe_ccwArcLen, neg_sub]
  have hval : ccwArcLen hr y x = r - ccwArcLen hr x y := by
    rw [ccwArcLen_def, ← hcoe]
    exact AddCircle.repIco_coe_of_mem hr (by linarith) (by linarith)
  linarith

/-- Negating both endpoints reverses the counterclockwise arc length. -/
theorem ccwArcLen_neg {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    ccwArcLen hr (-x) (-y) = ccwArcLen hr y x := by
  rw [ccwArcLen_def, ccwArcLen_def]
  congr 1; abel

/-- Circular distance is the minimum of the two complementary counterclockwise arc lengths. -/
theorem dist_eq_min_ccwArcLen {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    dist x y = min (ccwArcLen hr x y) (r - ccwArcLen hr x y) := by
  rw [dist_comm, dist_eq_norm, ← coe_ccwArcLen hr x y]
  have h0 := ccwArcLen_nonneg hr x y
  have hlt := ccwArcLen_lt hr x y
  have h := AddCircle.norm_coe_eq_min_of_abs_le hr (x := ccwArcLen hr x y)
    (by rw [abs_of_nonneg h0]; exact hlt.le)
  rwa [abs_of_nonneg h0] at h

theorem dist_le_ccwArcLen {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    dist x y ≤ ccwArcLen hr x y := by
  rw [dist_eq_min_ccwArcLen hr x y]; exact min_le_left _ _

theorem ccwArcLen_le_sub_dist {r : ℝ} (hr : 0 < r) (x y : AddCircle r) :
    ccwArcLen hr x y ≤ r - dist x y := by
  rw [dist_eq_min_ccwArcLen hr x y]
  have := min_le_right (ccwArcLen hr x y) (r - ccwArcLen hr x y)
  linarith

/-- If `ccwArcLen hr a b ≤ ccwArcLen hr a c`, then
`ccwArcLen hr b c = ccwArcLen hr a c - ccwArcLen hr a b`. -/
theorem ccwArcLen_split_of_le {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hle : ccwArcLen hr a b ≤ ccwArcLen hr a c) :
    ccwArcLen hr b c = ccwArcLen hr a c - ccwArcLen hr a b := by
  have h0 : 0 ≤ ccwArcLen hr a c - ccwArcLen hr a b := sub_nonneg.mpr hle
  have hlt : ccwArcLen hr a c - ccwArcLen hr a b < r := by
    linarith [ccwArcLen_nonneg hr a b, ccwArcLen_lt hr a c]
  have hcoe : ((ccwArcLen hr a c - ccwArcLen hr a b : ℝ) : AddCircle r) = c - b := by
    rw [AddCircle.coe_sub, coe_ccwArcLen, coe_ccwArcLen]; abel
  rw [ccwArcLen_def, ← hcoe]
  exact AddCircle.repIco_coe_of_mem hr h0 hlt

/-- If `ccwArcLen hr a c < ccwArcLen hr a b`, then
`ccwArcLen hr b c = r + ccwArcLen hr a c - ccwArcLen hr a b`. -/
theorem ccwArcLen_split_of_lt {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hlt : ccwArcLen hr a c < ccwArcLen hr a b) :
    ccwArcLen hr b c = r + ccwArcLen hr a c - ccwArcLen hr a b := by
  have h0 : 0 ≤ r + ccwArcLen hr a c - ccwArcLen hr a b := by
    linarith [ccwArcLen_nonneg hr a c, ccwArcLen_lt hr a b]
  have hlt' : r + ccwArcLen hr a c - ccwArcLen hr a b < r := by linarith
  have hcoe : ((r + ccwArcLen hr a c - ccwArcLen hr a b : ℝ) : AddCircle r) = c - b := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, zero_add,
      coe_ccwArcLen, coe_ccwArcLen]
    abel
  rw [ccwArcLen_def, ← hcoe]
  exact AddCircle.repIco_coe_of_mem hr h0 hlt'

/-- For pairwise distinct `a, b, c : AddCircle r`, the sum of counterclockwise arcs
`ccwArcLen hr a b + ccwArcLen hr b c + ccwArcLen hr c a` equals `r` iff
`ccwArcLen hr a b < ccwArcLen hr a c`. -/
theorem ccwArcLen_tri_sum_eq_r_iff {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hbc : b ≠ c) (hca : c ≠ a) :
    ccwArcLen hr a b + ccwArcLen hr b c + ccwArcLen hr c a = r ↔
      ccwArcLen hr a b < ccwArcLen hr a c := by
  have hca_sum := ccwArcLen_add_symm hr hca.symm
  have hne : ccwArcLen hr a b ≠ ccwArcLen hr a c := by
    intro heq
    have hcoe : b - a = c - a := by
      rw [← coe_ccwArcLen hr a b, ← coe_ccwArcLen hr a c, heq]
    exact hbc (sub_left_injective hcoe)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbc_eq := ccwArcLen_split_of_le hr hlt.le
    constructor
    · intro _; exact hlt
    · intro _; linarith
  · have hbc_eq := ccwArcLen_split_of_lt hr hgt
    constructor
    · intro hsum; linarith
    · intro hlt; linarith

/-- For pairwise distinct `a, b, c : AddCircle r`, the sum of counterclockwise arcs equals `2 * r`
iff `ccwArcLen hr a c < ccwArcLen hr a b`. -/
theorem ccwArcLen_tri_sum_eq_two_r_iff {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hbc : b ≠ c) (hca : c ≠ a) :
    ccwArcLen hr a b + ccwArcLen hr b c + ccwArcLen hr c a = 2 * r ↔
      ccwArcLen hr a c < ccwArcLen hr a b := by
  have hca_sum := ccwArcLen_add_symm hr hca.symm
  have hne : ccwArcLen hr a b ≠ ccwArcLen hr a c := by
    intro heq
    have hcoe : b - a = c - a := by
      rw [← coe_ccwArcLen hr a b, ← coe_ccwArcLen hr a c, heq]
    exact hbc (sub_left_injective hcoe)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbc_eq := ccwArcLen_split_of_le hr hlt.le
    constructor
    · intro hsum; linarith
    · intro hgt; linarith
  · have hbc_eq := ccwArcLen_split_of_lt hr hgt
    constructor
    · intro _; exact hgt
    · intro _; linarith

/-- Circular order of three distinct colors on the circle: counterclockwise (`ccw`) or clockwise
(`cw`). -/
inductive CircularOrder : Type
  | ccw
  | cw
  deriving DecidableEq, Repr

namespace CircularOrder

/-- Reverse circular order (`ccw ↔ cw`). -/
def flip : CircularOrder → CircularOrder
  | .ccw => .cw
  | .cw => .ccw

@[simp] theorem flip_ccw : flip .ccw = .cw := by rfl
@[simp] theorem flip_cw : flip .cw = .ccw := by rfl

@[simp]
theorem flip_flip (o : CircularOrder) : o.flip.flip = o := by
  cases o <;> rfl

theorem flip_ne_self (o : CircularOrder) : o.flip ≠ o := by
  cases o <;> decide

theorem ne_iff_eq_flip {o₁ o₂ : CircularOrder} : o₁ ≠ o₂ ↔ o₁ = o₂.flip := by
  cases o₁ <;> cases o₂ <;> decide

theorem flip_injective : Function.Injective flip := by
  intro o₁ o₂ h; cases o₁ <;> cases o₂ <;> simp_all

end CircularOrder

/-- Circular order of an ordered triple `(a, b, c)` on `AddCircle r` ($r > 0$): `.ccw` if `b`
precedes `c` going counterclockwise from `a`, and `.cw` otherwise. -/
noncomputable def tripleOrder {r : ℝ} (hr : 0 < r) (a b c : AddCircle r) : CircularOrder :=
  if ccwArcLen hr a b < ccwArcLen hr a c then .ccw else .cw

theorem tripleOrder_def {r : ℝ} (hr : 0 < r) (a b c : AddCircle r) :
    tripleOrder hr a b c = if ccwArcLen hr a b < ccwArcLen hr a c then .ccw else .cw := by rfl

theorem tripleOrder_eq_ccw_iff {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hbc : b ≠ c) (hca : c ≠ a) :
    tripleOrder hr a b c = .ccw ↔
      ccwArcLen hr a b + ccwArcLen hr b c + ccwArcLen hr c a = r := by
  rw [tripleOrder_def, ccwArcLen_tri_sum_eq_r_iff hr hbc hca]
  split_ifs with h <;> simp [h]

theorem tripleOrder_eq_cw_iff {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hbc : b ≠ c) (hca : c ≠ a) :
    tripleOrder hr a b c = .cw ↔
      ccwArcLen hr a b + ccwArcLen hr b c + ccwArcLen hr c a = 2 * r := by
  rw [tripleOrder_def, ccwArcLen_tri_sum_eq_two_r_iff hr hbc hca]
  have hne : ccwArcLen hr a b ≠ ccwArcLen hr a c := by
    intro heq
    have hcoe : b - a = c - a := by
      rw [← coe_ccwArcLen hr a b, ← coe_ccwArcLen hr a c, heq]
    exact hbc (sub_left_injective hcoe)
  split_ifs with h
  · constructor
    · intro hc; exact absurd hc (by decide)
    · intro hgt; linarith
  · constructor
    · intro _; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    · intro _; rfl

/-- Cyclic permutation preserves `tripleOrder` on pairwise distinct points. -/
theorem tripleOrder_cycle {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    tripleOrder hr b c a = tripleOrder hr a b c := by
  cases h : tripleOrder hr a b c
  · rw [tripleOrder_eq_ccw_iff hr hca hab]
    have hs := (tripleOrder_eq_ccw_iff hr hbc hca).mp h
    linarith
  · rw [tripleOrder_eq_cw_iff hr hca hab]
    have hs := (tripleOrder_eq_cw_iff hr hbc hca).mp h
    linarith

/-- Swapping two entries flips `tripleOrder` on pairwise distinct points. -/
theorem tripleOrder_swap {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    tripleOrder hr b a c = (tripleOrder hr a b c).flip := by
  have h1 := ccwArcLen_add_symm hr hab
  have h2 := ccwArcLen_add_symm hr hbc
  have h3 := ccwArcLen_add_symm hr hca
  cases h : tripleOrder hr a b c
  · rw [CircularOrder.flip_ccw, tripleOrder_eq_cw_iff hr hca.symm hbc.symm]
    have hs := (tripleOrder_eq_ccw_iff hr hbc hca).mp h
    linarith
  · rw [CircularOrder.flip_cw, tripleOrder_eq_ccw_iff hr hca.symm hbc.symm]
    have hs := (tripleOrder_eq_cw_iff hr hbc hca).mp h
    linarith

/-- Translating all three points preserves `tripleOrder`. -/
@[simp]
theorem tripleOrder_add_right {r : ℝ} (hr : 0 < r) (a b c t : AddCircle r) :
    tripleOrder hr (a + t) (b + t) (c + t) = tripleOrder hr a b c := by
  simp only [tripleOrder_def, ccwArcLen_add_right]

/-- Applying `AddCircle.antipode` to all three points preserves `tripleOrder`. -/
@[simp]
theorem tripleOrder_antipode {r : ℝ} (hr : 0 < r) (a b c : AddCircle r) :
    tripleOrder hr (AddCircle.antipode r a) (AddCircle.antipode r b) (AddCircle.antipode r c) =
      tripleOrder hr a b c := by
  simp only [tripleOrder_def, ccwArcLen_antipode_antipode]

/-- Negating (reflecting) all three distinct points flips `tripleOrder`. -/
theorem tripleOrder_neg {r : ℝ} (hr : 0 < r) {a b c : AddCircle r}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    tripleOrder hr (-a) (-b) (-c) = (tripleOrder hr a b c).flip := by
  have h1 := ccwArcLen_add_symm hr hab
  have h2 := ccwArcLen_add_symm hr hbc
  have h3 := ccwArcLen_add_symm hr hca
  cases h : tripleOrder hr a b c
  · rw [CircularOrder.flip_ccw,
      tripleOrder_eq_cw_iff hr (neg_injective.ne hbc) (neg_injective.ne hca),
      ccwArcLen_neg, ccwArcLen_neg, ccwArcLen_neg]
    have hs := (tripleOrder_eq_ccw_iff hr hbc hca).mp h
    linarith
  · rw [CircularOrder.flip_cw,
      tripleOrder_eq_ccw_iff hr (neg_injective.ne hbc) (neg_injective.ne hca),
      ccwArcLen_neg, ccwArcLen_neg, ccwArcLen_neg]
    have hs := (tripleOrder_eq_cw_iff hr hbc hca).mp h
    linarith

/-! ### 4. Switching-Invariant Circular Order of Negative Triangles -/

variable {V : Type*}

/-- Canonical circular order of an oriented negative triangle `(u, v, w)` in `S` under a circular
$r$-coloring `φ` ($r > 0$): switch `v` iff `σ(uv) = 1` and `w` iff `σ(uw) = 1` to make the
triangle all-negative, then read the circular order of `(φ u, φ' v, φ' w)`. -/
noncomputable def triOrder (S : SimpleGraph.SignedGraph V) {r : ℝ} (hr : 0 < r)
    (φ : V → AddCircle r) {u v w : V} (huv : S.ground.Adj u v) (hwu : S.ground.Adj w u) :
    CircularOrder :=
  tripleOrder hr (φ u) (switchColor r (-S.edgeSign huv) (φ v))
    (switchColor r (-S.edgeSign hwu) (φ w))

theorem triOrder_def (S : SimpleGraph.SignedGraph V) {r : ℝ} (hr : 0 < r)
    (φ : V → AddCircle r) {u v w : V} (huv : S.ground.Adj u v) (hwu : S.ground.Adj w u) :
    triOrder S hr φ huv hwu =
      tripleOrder hr (φ u) (switchColor r (-S.edgeSign huv) (φ v))
        (switchColor r (-S.edgeSign hwu) (φ w)) := by rfl

/-- Well-definedness of `triOrder`: any switching signs `ηu, ηv, ηw : ℤˣ` making `uv` and `wu`
negative produce the exact same circular order. -/
theorem triOrder_eq_tripleOrder_of_switch (S : SimpleGraph.SignedGraph V) {r : ℝ} (hr : 0 < r)
    (φ : V → AddCircle r) {u v w : V} (huv : S.ground.Adj u v) (hwu : S.ground.Adj w u)
    {ηu ηv ηw : ℤˣ} (h1 : ηu * S.edgeSign huv * ηv = -1) (h3 : ηw * S.edgeSign hwu * ηu = -1) :
    triOrder S hr φ huv hwu =
      tripleOrder hr (switchColor r ηu (φ u)) (switchColor r ηv (φ v))
        (switchColor r ηw (φ w)) := by
  rw [triOrder_def]
  rcases Int.units_eq_one_or ηu with rfl | rfl
  · have hv : ηv = -S.edgeSign huv := by
      rcases Int.units_eq_one_or ηv with rfl | rfl <;>
        rcases Int.units_eq_one_or (S.edgeSign huv) with h | h <;> simp_all
    have hw : ηw = -S.edgeSign hwu := by
      rcases Int.units_eq_one_or ηw with rfl | rfl <;>
        rcases Int.units_eq_one_or (S.edgeSign hwu) with h | h <;> simp_all
    rw [hv, hw, switchColor_one]
  · have hv : ηv = S.edgeSign huv := by
      rcases Int.units_eq_one_or ηv with rfl | rfl <;>
        rcases Int.units_eq_one_or (S.edgeSign huv) with h | h <;> simp_all
    have hw : ηw = S.edgeSign hwu := by
      rcases Int.units_eq_one_or ηw with rfl | rfl <;>
        rcases Int.units_eq_one_or (S.edgeSign hwu) with h | h <;> simp_all
    rw [hv, hw, switchColor_neg_one]
    have hsw : ∀ (s : ℤˣ) (c : AddCircle r),
        switchColor r s c = AddCircle.antipode r (switchColor r (-s) c) := by
      intro s c; rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [hsw (S.edgeSign huv), hsw (S.edgeSign hwu), tripleOrder_antipode]

/-- In an all-negative triangle, `triOrder` is simply `tripleOrder` of the raw colors. -/
theorem triOrder_of_allNeg (S : SimpleGraph.SignedGraph V) {r : ℝ} (hr : 0 < r)
    (φ : V → AddCircle r) {u v w : V} (huv : S.ground.Adj u v) (hwu : S.ground.Adj w u)
    (h1 : S.edgeSign huv = -1) (h3 : S.edgeSign hwu = -1) :
    triOrder S hr φ huv hwu = tripleOrder hr (φ u) (φ v) (φ w) := by
  rw [triOrder_def, h1, h3, neg_neg, switchColor_one, switchColor_one]

/-- Switching `S` and `φ` by any potential `η` leaves `triOrder` invariant. -/
theorem triOrder_switchBy (S : SimpleGraph.SignedGraph V) {r : ℝ} (hr : 0 < r)
    (φ : V → AddCircle r) (η : V → ℤˣ) {u v w : V}
    (huv : S.ground.Adj u v) (hwu : S.ground.Adj w u) :
    triOrder (S.switchBy η) hr (fun x ↦ switchColor r (η x) (φ x)) huv hwu =
      triOrder S hr φ huv hwu := by
  have h1 : η u * S.edgeSign huv * (η v * (-((S.switchBy η).edgeSign huv))) = -1 := by
    rw [S.edgeSign_switchBy η huv]
    rcases Int.units_eq_one_or (η u) with hu | hu <;>
      rcases Int.units_eq_one_or (η v) with hv | hv <;>
      rcases Int.units_eq_one_or (S.edgeSign huv) with hs | hs <;> simp [hu, hv, hs]
  have h3 : (η w * (-((S.switchBy η).edgeSign hwu))) * S.edgeSign hwu * η u = -1 := by
    rw [S.edgeSign_switchBy η hwu]
    rcases Int.units_eq_one_or (η u) with hu | hu <;>
      rcases Int.units_eq_one_or (η w) with hw | hw <;>
      rcases Int.units_eq_one_or (S.edgeSign hwu) with hs | hs <;> simp [hu, hw, hs]
  rw [triOrder_eq_tripleOrder_of_switch S hr φ huv hwu h1 h3]
  rw [triOrder_def (S.switchBy η) hr (fun x ↦ switchColor r (η x) (φ x)) huv hwu]
  congr 1
  · rw [← switchColor_mul, mul_comm]
  · rw [← switchColor_mul, mul_comm]

/-- In a circular $r$-coloring of `S`, the three switched colors of a negative triangle are
pairwise at distance at least $1$, hence pairwise distinct. -/
theorem negTriangle_switched_dist_ge_one {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ)
    {u v w : V} (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hneg : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    let a := φ u
    let b := switchColor r (-S.edgeSign huv) (φ v)
    let c := switchColor r (-S.edgeSign hwu) (φ w)
    1 ≤ dist a b ∧ 1 ≤ dist b c ∧ 1 ≤ dist c a := by
  let η : V → ℤˣ := fun x ↦ by
    classical exact if x = v then -S.edgeSign huv else if x = w then -S.edgeSign hwu else 1
  have hφ' := hφ.switchBy η
  have hu : η u = 1 := by simp only [η, huv.ne, hwu.ne.symm, ite_false]
  have hv : η v = -S.edgeSign huv := by simp only [η, ite_true]
  have hw : η w = -S.edgeSign hwu := by simp only [η, hvw.ne.symm, ite_false, ite_true]
  have h1 : (S.switchBy η).edgeSign huv = -1 := by
    rw [S.edgeSign_switchBy η huv, hu, hv, one_mul, mul_neg, Int.units_mul_self]
  have h3 : (S.switchBy η).edgeSign hwu = -1 := by
    rw [S.edgeSign_switchBy η hwu, hw, hu, mul_one, neg_mul, Int.units_mul_self]
  have h2 : (S.switchBy η).edgeSign hvw = -1 := by
    rw [S.edgeSign_switchBy η hvw, hv, hw]
    rcases Int.units_eq_one_or (S.edgeSign huv) with h1' | h1' <;>
      rcases Int.units_eq_one_or (S.edgeSign hvw) with h2' | h2' <;>
      rcases Int.units_eq_one_or (S.edgeSign hwu) with h3' | h3' <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hu, hv, switchColor_one] using (hφ'.2 huv).1 h1
  · simpa only [hv, hw] using (hφ'.2 hvw).1 h2
  · simpa only [hw, hu, switchColor_one] using (hφ'.2 hwu).1 h3

private lemma negTriangle_switched_ne {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ)
    {u v w : V} (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hneg : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    φ u ≠ switchColor r (-S.edgeSign huv) (φ v) ∧
      switchColor r (-S.edgeSign huv) (φ v) ≠ switchColor r (-S.edgeSign hwu) (φ w) ∧
      switchColor r (-S.edgeSign hwu) (φ w) ≠ φ u := by
  obtain ⟨d1, d2, d3⟩ := negTriangle_switched_dist_ge_one hφ huv hvw hwu hneg
  exact ⟨fun heq ↦ by rw [heq, dist_self] at d1; linarith,
    fun heq ↦ by rw [heq, dist_self] at d2; linarith,
    fun heq ↦ by rw [heq, dist_self] at d3; linarith⟩

/-- Cyclic invariance of `triOrder` on a negative triangle in a circular $r$-coloring. -/
theorem triOrder_cycle {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ)
    {u v w : V} (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hneg : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    triOrder S (by linarith [hφ.1]) φ hvw huv = triOrder S (by linarith [hφ.1]) φ huv hwu := by
  have hr : 0 < r := by linarith [hφ.1]
  obtain ⟨hab, hbc, hca⟩ := negTriangle_switched_ne hφ huv hvw hwu hneg
  have hs1 : (-S.edgeSign huv) * S.edgeSign hvw * (-S.edgeSign hwu) = -1 := by
    rcases Int.units_eq_one_or (S.edgeSign huv) with h1 | h1 <;>
      rcases Int.units_eq_one_or (S.edgeSign hvw) with h2 | h2 <;>
      rcases Int.units_eq_one_or (S.edgeSign hwu) with h3 | h3 <;> simp_all
  have hs2 : (1 : ℤˣ) * S.edgeSign huv * (-S.edgeSign huv) = -1 := by
    rw [one_mul, mul_neg, Int.units_mul_self]
  rw [triOrder_eq_tripleOrder_of_switch S hr φ hvw huv hs1 hs2, switchColor_one,
    tripleOrder_cycle hr hab hbc hca, triOrder_def]

/-- Reversing the orientation of a negative triangle flips `triOrder`. -/
theorem triOrder_swap {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ)
    {u v w : V} (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hneg : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    triOrder S (by linarith [hφ.1]) φ huv.symm hvw.symm =
      (triOrder S (by linarith [hφ.1]) φ huv hwu).flip := by
  have hr : 0 < r := by linarith [hφ.1]
  obtain ⟨hab, hbc, hca⟩ := negTriangle_switched_ne hφ huv hvw hwu hneg
  have hs1 : (-S.edgeSign huv) * S.edgeSign huv.symm * (1 : ℤˣ) = -1 := by
    rw [S.edgeSign_symm huv, mul_one, neg_mul, Int.units_mul_self]
  have hs2 : (-S.edgeSign hwu) * S.edgeSign hvw.symm * (-S.edgeSign huv) = -1 := by
    rw [S.edgeSign_symm hvw]
    rcases Int.units_eq_one_or (S.edgeSign huv) with h1 | h1 <;>
      rcases Int.units_eq_one_or (S.edgeSign hvw) with h2 | h2 <;>
      rcases Int.units_eq_one_or (S.edgeSign hwu) with h3 | h3 <;> simp_all
  rw [triOrder_eq_tripleOrder_of_switch S hr φ huv.symm hvw.symm hs1 hs2, switchColor_one,
    tripleOrder_swap hr hab hbc hca, triOrder_def]

/-- Reflecting all colors flips `triOrder` of any negative triangle. -/
theorem triOrder_neg {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ)
    {u v w : V} (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hneg : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    triOrder S (by linarith [hφ.1]) (fun x ↦ -φ x) huv hwu =
      (triOrder S (by linarith [hφ.1]) φ huv hwu).flip := by
  have hr : 0 < r := by linarith [hφ.1]
  obtain ⟨hab, hbc, hca⟩ := negTriangle_switched_ne hφ huv hvw hwu hneg
  have hsw_neg : ∀ (s : ℤˣ) (c : AddCircle r), switchColor r s (-c) = -switchColor r s c := by
    intro s c
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp only [switchColor_neg_one, AddCircle.antipode_def, neg_add,
        AddCircle.neg_half_period_coe]
  rw [triOrder_def, triOrder_def, hsw_neg, hsw_neg, tripleOrder_neg hr hab hbc hca]

/-! ### 5. Basic Section 2.1 Observations -/

/-- **Section 2.1 Observation**: In any circular $r$-coloring with $r < 5$, a negative triangle
cannot have two long edges. -/
theorem negTriangle_not_both_long {S : SimpleGraph.SignedGraph V} {r : ℝ}
    {φ : V → AddCircle r} (hφ : IsCircularColoring S r φ) (hr5 : r < 5)
    {u v w : V} (huv : S.ground.Adj u v) (hvw : S.ground.Adj v w) (hwu : S.ground.Adj w u)
    (hneg : S.edgeSign huv * S.edgeSign hvw * S.edgeSign hwu = -1) :
    ¬ (IsLongEdge S r φ huv ∧ IsLongEdge S r φ hvw) := by
  have hr0 : 0 < r := by linarith [hφ.1]
  let η : V → ℤˣ := fun x ↦ by
    classical exact if x = v then -S.edgeSign huv else if x = w then -S.edgeSign hwu else 1
  have hφ' := hφ.switchBy η
  have hu : η u = 1 := by simp only [η, huv.ne, hwu.ne.symm, ite_false]
  have hv : η v = -S.edgeSign huv := by simp only [η, ite_true]
  have hw : η w = -S.edgeSign hwu := by simp only [η, hvw.ne.symm, ite_false, ite_true]
  have h1 : (S.switchBy η).edgeSign huv = -1 := by
    rw [S.edgeSign_switchBy η huv, hu, hv, one_mul, mul_neg, Int.units_mul_self]
  have h3 : (S.switchBy η).edgeSign hwu = -1 := by
    rw [S.edgeSign_switchBy η hwu, hw, hu, mul_one, neg_mul, Int.units_mul_self]
  have h2 : (S.switchBy η).edgeSign hvw = -1 := by
    rw [S.edgeSign_switchBy η hvw, hv, hw]
    rcases Int.units_eq_one_or (S.edgeSign huv) with h1' | h1' <;>
      rcases Int.units_eq_one_or (S.edgeSign hvw) with h2' | h2' <;>
      rcases Int.units_eq_one_or (S.edgeSign hwu) with h3' | h3' <;> simp_all
  rintro ⟨hl1, hl2⟩
  rw [← isLongEdge_switchBy_iff hr0 φ η huv,
    isLongEdge_of_neg_iff (S.switchBy η) r _ huv h1] at hl1
  rw [← isLongEdge_switchBy_iff hr0 φ η hvw,
    isLongEdge_of_neg_iff (S.switchBy η) r _ hvw h2] at hl2
  have hd3 : 1 ≤ dist (switchColor r (η w) (φ w)) (switchColor r (η u) (φ u)) := (hφ'.2 hwu).1 h3
  set a := switchColor r (η u) (φ u)
  set b := switchColor r (η v) (φ v)
  set c := switchColor r (η w) (φ w)
  have hbc : b ≠ c := fun h ↦ by rw [h, dist_self] at hl2; linarith
  have hca : c ≠ a := fun h ↦ by rw [h, dist_self] at hd3; linarith
  have hle1 : 2 ≤ ccwArcLen hr0 a b := hl1.trans (dist_le_ccwArcLen hr0 a b)
  have hle2 : 2 ≤ ccwArcLen hr0 b c := hl2.trans (dist_le_ccwArcLen hr0 b c)
  have hle3 : 1 ≤ ccwArcLen hr0 c a := hd3.trans (dist_le_ccwArcLen hr0 c a)
  have hge1 : ccwArcLen hr0 a b ≤ r - 2 := by
    linarith [ccwArcLen_le_sub_dist hr0 a b, hl1]
  have hge2 : ccwArcLen hr0 b c ≤ r - 2 := by
    linarith [ccwArcLen_le_sub_dist hr0 b c, hl2]
  have hge3 : ccwArcLen hr0 c a ≤ r - 1 := by
    linarith [ccwArcLen_le_sub_dist hr0 c a, hd3]
  cases ht : tripleOrder hr0 a b c
  · have hsum := (tripleOrder_eq_ccw_iff hr0 hbc hca).mp ht
    linarith
  · have hsum := (tripleOrder_eq_cw_iff hr0 hbc hca).mp ht
    linarith

/-- Any circular $r$-coloring of a signed graph containing an all-negative $K_4$ requires
$4 \le r$. -/
theorem four_le_of_allNeg_K4 {S : SimpleGraph.SignedGraph V} {r : ℝ} {φ : V → AddCircle r}
    (hφ : IsCircularColoring S r φ) (q : Fin 4 → V)
    (hadj : ∀ i j : Fin 4, i ≠ j → S.ground.Adj (q i) (q j))
    (hneg : ∀ (i j : Fin 4) (hij : i ≠ j), S.edgeSign (hadj i j hij) = -1) :
    4 ≤ r := by
  have hr0 : 0 < r := by linarith [hφ.1]
  have hpair : ∀ i j : Fin 4, i ≠ j → (1 : ℝ) ≤ dist (φ (q i)) (φ (q j)) := fun i j hij ↦
    (hφ.2 (hadj i j hij)).1 (hneg i j hij)
  have h := AddCircle.two_mul_le_of_pairwise_dist (n := 4) (by decide) hr0 (by norm_num)
    (fun i ↦ φ (q i)) hpair
  norm_num at h
  exact h

end CircularGeometry

end Papers.arxiv_2610_34118
