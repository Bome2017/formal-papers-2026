module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.MetricGraph.Sobolev
public import PaperLib.NumericalAnalysis.FiniteElement.PiecewiseLinear

import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Metric-Graph Uniform Edge Mesh and Global $P_1$ Hat Basis

Formalization of Section 3.1 (Phase 1: Initialization) and the continuous $P_1$ finite element
space of Section 2.4 of `arXiv:2605.02670` (*Efficient generation of Gaussian random fields on
metric graphs via domain decomposition and mass matrix lumping*):

1. **Uniform edge mesh and global node indexing**: subdivision counts `edgeSubdivCount`, local mesh
   sizes `localMeshStep`, edge node counts `edgeNodeCount`, global nodal index `GraphMeshNode`,
   cardinality identity, and local-to-global connectivity `edgeLocalToGlobal`.
2. **Global $P_1$ hat basis in `MetricGraph.FormDomain`**: weak-derivative lifting of `p1HatFun`
   to `EdgeH1`, global continuous $P_1$ hat basis `globalHatForm` in `G.FormDomain ∅`, nodal
   evaluation, partition of unity, linear independence, and $L^2$ injectivity on its span.

## Main declarations

* `FiniteElement.edgeSubdivCount`, `FiniteElement.edgeSubdivCount_pos`,
  `FiniteElement.localMeshStep`, `FiniteElement.localMeshStep_pos`,
  `FiniteElement.edgeNodeCount`, `FiniteElement.GraphMeshNode`,
  `FiniteElement.card_graphMeshNode`, `FiniteElement.edgeLocalToGlobal`.
* `FiniteElement.p1HatReal`, `FiniteElement.p1HatSlope`, `FiniteElement.p1HatEdgeH1`,
  `FiniteElement.globalHatForm`, `FiniteElement.edgeRep_globalHatForm`,
  `FiniteElement.vertexVal_globalHatForm`, `FiniteElement.sum_edgeRep_globalHatForm_eq_one`,
  `FiniteElement.linearIndependent_globalHatForm`,
  `FiniteElement.injective_toL2_span_globalHatForm`.

## Source correspondence

* `main.tex`:
  * Section 2.4 (Eqs. (5)–(7), lines 173–200),
    Section 3.1 (Phase 1: Initialization, line 220).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.FEM

open MeasureTheory Set MetricGraph FiniteElement
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Phase 1: Uniform Edge Mesh and Global Nodal Connectivity -/

section UniformMesh

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Number of uniform subintervals $n_e = \lceil \ell_e / h \rceil$ on bounded edge `e` for a
target resolution `h`. -/
@[expose, nolint defsWithUnderscore] def edgeSubdivCount (h : ℝ) (e : BEdge) : ℕ :=
  Nat.ceil (G.edgeLen e / h)

/-- Definitional unfolding of `FiniteElement.edgeSubdivCount`. -/
theorem edgeSubdivCount_def (h : ℝ) (e : BEdge) :
    edgeSubdivCount G h e = Nat.ceil (G.edgeLen e / h) := rfl

/-- For any positive target resolution `h > 0`, `edgeSubdivCount G h e` is at least `1`. -/
theorem edgeSubdivCount_pos {h : ℝ} (hh : 0 < h) (e : BEdge) :
    0 < edgeSubdivCount G h e := by
  rw [edgeSubdivCount_def]
  exact Nat.ceil_pos.mpr (div_pos (G.edgeLen_pos e) hh)

/-- Local mesh size $h_e = \ell_e / n_e$ on bounded edge `e` under subdivision count `n e`. -/
@[expose, nolint defsWithUnderscore] def localMeshStep (n : BEdge → ℕ) (e : BEdge) : ℝ :=
  G.edgeLen e / n e

/-- Definitional unfolding of `FiniteElement.localMeshStep`. -/
theorem localMeshStep_def (n : BEdge → ℕ) (e : BEdge) :
    localMeshStep G n e = G.edgeLen e / n e := rfl

/-- Identification of `localMeshStep G n e` with `p1Step 0 (G.edgeLen e) (n e)`. -/
theorem localMeshStep_eq_p1Step (n : BEdge → ℕ) (e : BEdge) :
    localMeshStep G n e = p1Step 0 (G.edgeLen e) (n e) := by
  rw [localMeshStep_def, p1Step_def, sub_zero]

/-- Strict positivity of `localMeshStep G n e` when `0 < n e`. -/
theorem localMeshStep_pos {n : BEdge → ℕ} {e : BEdge} (hn : 0 < n e) :
    0 < localMeshStep G n e :=
  div_pos (G.edgeLen_pos e) (Nat.cast_pos.mpr hn)

/-- Nonnegativity of `localMeshStep G n e`. -/
theorem localMeshStep_nonneg (n : BEdge → ℕ) (e : BEdge) :
    0 ≤ localMeshStep G n e :=
  div_nonneg (G.edgeLen_nonneg e) (Nat.cast_nonneg _)

/-- Resolving `edgeSubdivCount G h e` achieves `localMeshStep ≤ h` for `h > 0`. -/
theorem localMeshStep_edgeSubdivCount_le {h : ℝ} (hh : 0 < h) (e : BEdge) :
    localMeshStep G (edgeSubdivCount G h) e ≤ h := by
  rw [localMeshStep_def, div_le_iff₀ (Nat.cast_pos.mpr (edgeSubdivCount_pos G hh e)), mul_comm]
  exact (div_le_iff₀ hh).mp (Nat.le_ceil _)

/-- Total number of mesh nodes $N_e = n_e + 1$ (including endpoints) on bounded edge `e`. -/
@[expose, nolint defsWithUnderscore] def edgeNodeCount (n : BEdge → ℕ) (e : BEdge) : ℕ :=
  n e + 1

/-- Definitional unfolding of `FiniteElement.edgeNodeCount`. -/
theorem edgeNodeCount_def (n : BEdge → ℕ) (e : BEdge) :
    edgeNodeCount n e = n e + 1 := rfl

/-- Global finite-element mesh node index type `V ⊕ (Σ e : BEdge, Fin (n e - 1))`, uniting
topological vertices and strictly interior edge nodes. -/
@[nolint defsWithUnderscore] abbrev GraphMeshNode (V BEdge : Type*) (n : BEdge → ℕ) : Type _ :=
  V ⊕ (Σ e : BEdge, Fin (n e - 1))

/-- Global mesh node cardinality $N = |V| + \sum_{e \in E} (N_e - 2)$ when every edge has at
least one subinterval (`∀ e, 1 ≤ n e`). -/
theorem card_graphMeshNode [Fintype V] [Fintype BEdge] (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) :
    Fintype.card (GraphMeshNode V BEdge n) =
      Fintype.card V + ∑ e : BEdge, (edgeNodeCount n e - 2) := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.card_fin, edgeNodeCount_def]
  have := hn e
  omega

/-- Local-to-global node map sending boundary nodes `0` and `Fin.last (n e)` to `Sum.inl (G.src e)`
and `Sum.inl (G.tgt e)`, and strictly interior nodes `i + 1` to `Sum.inr ⟨e, i⟩`. -/
@[expose, nolint defsWithUnderscore]
def edgeLocalToGlobal (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge)
    (j : Fin (n e + 1)) : GraphMeshNode V BEdge n :=
  if hj0 : j.1 = 0 then Sum.inl (G.src e)
  else if hjn : j.1 = n e then Sum.inl (G.tgt e)
  else Sum.inr ⟨e, ⟨j.1 - 1, by have := hn e; have := j.isLt; omega⟩⟩

/-- Definitional unfolding of `FiniteElement.edgeLocalToGlobal`. -/
theorem edgeLocalToGlobal_def (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge)
    (j : Fin (n e + 1)) :
    edgeLocalToGlobal G n hn e j =
      if hj0 : j.1 = 0 then Sum.inl (G.src e)
      else if hjn : j.1 = n e then Sum.inl (G.tgt e)
      else Sum.inr ⟨e, ⟨j.1 - 1, by have := hn e; have := j.isLt; omega⟩⟩ := rfl

@[simp, grind =]
theorem edgeLocalToGlobal_zero (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge) :
    edgeLocalToGlobal G n hn e 0 = Sum.inl (G.src e) := by
  rw [edgeLocalToGlobal_def]
  simp

@[simp, grind =]
theorem edgeLocalToGlobal_last (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge) :
    edgeLocalToGlobal G n hn e (Fin.last (n e)) = Sum.inl (G.tgt e) := by
  rw [edgeLocalToGlobal_def]
  have hne : n e ≠ 0 := Nat.ne_of_gt (hn e)
  simp [hne]

@[simp, grind =]
theorem edgeLocalToGlobal_interior (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge)
    (i : Fin (n e - 1)) :
    edgeLocalToGlobal G n hn e ⟨i.1 + 1, by have := i.isLt; omega⟩ = Sum.inr ⟨e, i⟩ := by
  rw [edgeLocalToGlobal_def]
  have h1 : (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ≠ 0 := Nat.succ_ne_zero _
  have h2 : (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin (n e + 1)).1 ≠ n e := by
    have := i.isLt; exact by dsimp; omega
  rw [dite_eq_right h1, dite_eq_right h2]
  exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by simp))))

/-- Characterization of when a local node maps to a given interior global node `Sum.inr ⟨e, i⟩`. -/
theorem edgeLocalToGlobal_eq_inr_iff {n : BEdge → ℕ} {hn : ∀ e, 1 ≤ n e} {e e' : BEdge}
    {j : Fin (n e' + 1)} {i : Fin (n e - 1)} :
    edgeLocalToGlobal G n hn e' j = Sum.inr ⟨e, i⟩ ↔
      ∃ h : e' = e, j = ⟨i.1 + 1, by subst h; have := i.isLt; omega⟩ := by
  constructor
  · intro h
    rw [edgeLocalToGlobal_def] at h
    by_cases h1 : j.1 = 0
    · rw [dite_eq_left h1] at h; cases h
    · rw [dite_eq_right h1] at h
      by_cases h2 : j.1 = n e'
      · rw [dite_eq_left h2] at h; cases h
      · rw [dite_eq_right h2] at h
        have hs : (⟨e', ⟨j.1 - 1, by have := hn e'; have := j.isLt; omega⟩⟩ :
            Σ e₀ : BEdge, Fin (n e₀ - 1)) = ⟨e, i⟩ := Sum.inr.inj h
        have he : e' = e := congrArg Sigma.fst hs
        subst he
        have hi : (⟨j.1 - 1, by have := hn e'; have := j.isLt; omega⟩ : Fin (n e' - 1)) = i :=
          eq_of_heq (Sigma.ext_iff.mp hs).2
        have hval := congrArg Fin.val hi
        change j.1 - 1 = i.1 at hval
        have hpos : 0 < j.1 := Nat.pos_of_ne_zero h1
        exact ⟨rfl, Fin.ext (by dsimp; omega)⟩
  · rintro ⟨rfl, rfl⟩
    exact edgeLocalToGlobal_interior G n hn e' i

/-- Characterization of when a local node maps to a given vertex global node `Sum.inl v`. -/
theorem edgeLocalToGlobal_eq_inl_iff {n : BEdge → ℕ} {hn : ∀ e, 1 ≤ n e} {e : BEdge}
    {j : Fin (n e + 1)} {v : V} :
    edgeLocalToGlobal G n hn e j = Sum.inl v ↔
      (j = 0 ∧ G.src e = v) ∨ (j = Fin.last (n e) ∧ G.tgt e = v) := by
  have h0ne : (0 : Fin (n e + 1)) ≠ Fin.last (n e) := fun h ↦ by
    have hval := congrArg Fin.val h
    have := hn e
    simp at hval
    omega
  rw [edgeLocalToGlobal_def]
  by_cases h1 : j.1 = 0
  · rw [dite_eq_left h1]
    have hj : j = 0 := Fin.ext h1
    subst hj
    simp [h0ne]
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 = n e
    · rw [dite_eq_left h2]
      have hj : j = Fin.last (n e) := Fin.ext h2
      subst hj
      simp [h0ne.symm]
    · rw [dite_eq_right h2]
      have hne0 : j ≠ 0 := fun h ↦ h1 (congrArg Fin.val h)
      have hneL : j ≠ Fin.last (n e) := fun h ↦ h2 (congrArg Fin.val h)
      simp [hne0, hneL]

/-- If `G.src e ≠ G.tgt e`, then `edgeLocalToGlobal G n hn e` is injective on `Fin (n e + 1)`. -/
theorem edgeLocalToGlobal_injective_of_src_ne_tgt {n : BEdge → ℕ} (hn : ∀ e, 1 ≤ n e)
    {e : BEdge} (hst : G.src e ≠ G.tgt e) :
    Function.Injective (edgeLocalToGlobal G n hn e) := by
  intro j₁ j₂ heq
  rw [edgeLocalToGlobal_def, edgeLocalToGlobal_def] at heq
  by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
  · exact Fin.ext (h10.trans h20.symm)
  · rw [dite_eq_left h10, dite_eq_right h20] at heq
    by_cases h2n : j₂.1 = n e
    · rw [dite_eq_left h2n] at heq
      exact absurd (Sum.inl.inj heq) hst
    · rw [dite_eq_right h2n] at heq; cases heq
  · rw [dite_eq_right h10, dite_eq_left h20] at heq
    by_cases h1n : j₁.1 = n e
    · rw [dite_eq_left h1n] at heq
      exact absurd (Sum.inl.inj heq).symm hst
    · rw [dite_eq_right h1n] at heq; cases heq
  · rw [dite_eq_right h10, dite_eq_right h20] at heq
    by_cases h1n : j₁.1 = n e <;> by_cases h2n : j₂.1 = n e
    · exact Fin.ext (h1n.trans h2n.symm)
    · rw [dite_eq_left h1n, dite_eq_right h2n] at heq; cases heq
    · rw [dite_eq_right h1n, dite_eq_left h2n] at heq; cases heq
    · rw [dite_eq_right h1n, dite_eq_right h2n] at heq
      have hs : (⟨e, ⟨j₁.1 - 1, by have := hn e; have := j₁.isLt; omega⟩⟩ :
          Σ e₀ : BEdge, Fin (n e₀ - 1)) =
          ⟨e, ⟨j₂.1 - 1, by have := hn e; have := j₂.isLt; omega⟩⟩ := Sum.inr.inj heq
      have hi := eq_of_heq (Sigma.ext_iff.mp hs).2
      have hval := congrArg Fin.val hi
      change j₁.1 - 1 = j₂.1 - 1 at hval
      exact Fin.ext (by omega)

end UniformMesh

/-! ### 2. Global $P_1$ Hat Basis in `MetricGraph.FormDomain` -/

section GlobalHatBasis

/-- Global real extension `x ↦ max 0 (1 - |x - x_j| / h)` of `p1HatFun`. -/
@[expose, nolint defsWithUnderscore] def p1HatReal (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m)
    (j : Fin (m + 1)) (x : ℝ) : ℝ :=
  max 0 (1 - |x - (p1Node a b hab m hm j).1| / p1Step a b m)

/-- Definitional unfolding of `FiniteElement.p1HatReal`. -/
theorem p1HatReal_def (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m)
    (j : Fin (m + 1)) (x : ℝ) :
    p1HatReal a b hab m hm j x =
      max 0 (1 - |x - (p1Node a b hab m hm j).1| / p1Step a b m) :=
  rfl

/-- On `[a, b]`, `p1HatReal` agrees pointwise with `p1HatFun`. -/
theorem p1HatReal_eq_p1HatFun {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (j : Fin (m + 1)) {x : ℝ} (hx : x ∈ Icc a b) :
    p1HatReal a b hab m hm j x = p1HatFun a b hab m hm j ⟨x, hx⟩ := by
  rw [p1HatReal, p1HatFun_apply]

/-- Piecewise-constant classical derivative of `p1HatReal` away from the three kink points
`{x_j - h, x_j, x_j + h}`. -/
@[expose, nolint defsWithUnderscore] def p1HatSlope (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m)
    (j : Fin (m + 1)) (x : ℝ) : ℝ :=
  let xj : ℝ := (p1Node a b hab m hm j).1
  let h : ℝ := p1Step a b m
  if xj - h < x ∧ x < xj then 1 / h
  else if xj < x ∧ x < xj + h then -(1 / h)
  else 0

/-- Definitional unfolding of `FiniteElement.p1HatSlope`. -/
theorem p1HatSlope_def (a b : ℝ) (hab : a < b) (m : ℕ) (hm : 0 < m)
    (j : Fin (m + 1)) (x : ℝ) :
    p1HatSlope a b hab m hm j x =
      if (p1Node a b hab m hm j).1 - p1Step a b m < x ∧ x < (p1Node a b hab m hm j).1 then
        1 / p1Step a b m
      else if (p1Node a b hab m hm j).1 < x ∧ x < (p1Node a b hab m hm j).1 + p1Step a b m then
        -(1 / p1Step a b m)
      else 0 := rfl

theorem lipschitzWith_p1HatReal {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (j : Fin (m + 1)) :
    LipschitzWith ⟨(p1Step a b m)⁻¹, inv_nonneg.mpr (p1Step_pos hab hm).le⟩
      (p1HatReal a b hab m hm j) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hh : 0 < p1Step a b m := p1Step_pos hab hm
  set xj : ℝ := (p1Node a b hab m hm j).1
  rw [Real.dist_eq, Real.dist_eq, p1HatReal, p1HatReal]
  calc |max (0 : ℝ) (1 - |x - xj| / p1Step a b m) -
          max (0 : ℝ) (1 - |y - xj| / p1Step a b m)|
      ≤ |(1 - |x - xj| / p1Step a b m) - (1 - |y - xj| / p1Step a b m)| := by
          rw [max_comm (0 : ℝ), max_comm (0 : ℝ), ← Real.dist_eq, ← Real.dist_eq]
          exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
    _ = |(|y - xj| - |x - xj|)| / p1Step a b m := by
          rw [show (1 - |x - xj| / p1Step a b m) - (1 - |y - xj| / p1Step a b m) =
            (|y - xj| - |x - xj|) / p1Step a b m by ring, abs_div, abs_of_pos hh]
    _ ≤ |x - y| / p1Step a b m :=
          div_le_div_of_nonneg_right
            ((abs_abs_sub_abs_le_abs_sub (y - xj) (x - xj)).trans_eq
              (by rw [sub_sub_sub_cancel_right, abs_sub_comm]))
            hh.le
    _ = (p1Step a b m)⁻¹ * |x - y| := by rw [div_eq_inv_mul]

private lemma p1HatReal_hasDerivAt_of_notMem {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (j : Fin (m + 1)) {x : ℝ}
    (hx : x ∉ ({(p1Node a b hab m hm j).1 - p1Step a b m,
      (p1Node a b hab m hm j).1,
      (p1Node a b hab m hm j).1 + p1Step a b m} : Set ℝ)) :
    HasDerivAt (p1HatReal a b hab m hm j) (p1HatSlope a b hab m hm j x) x := by
  have hh : 0 < p1Step a b m := p1Step_pos hab hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hne_lo, hne_mid, hne_hi⟩
  rcases lt_or_gt_of_ne hne_mid with hlt_mid | hgt_mid
  · rcases lt_or_gt_of_ne hne_lo with hlt_lo | hgt_lo
    · have hev : p1HatReal a b hab m hm j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt_lo] with t ht
        have ht' : t < (p1Node a b hab m hm j).1 - p1Step a b m := ht
        rw [p1HatReal, max_eq_left]
        rw [sub_nonpos, one_le_div hh, abs_of_neg (sub_neg.mpr (by linarith))]
        linarith
      have hs : p1HatSlope a b hab m hm j x = 0 := by
        dsimp only [p1HatSlope]
        split_ifs with hs1 hs2
        · linarith [hs1.1, hlt_lo]
        · linarith [hs2.1, hlt_mid]
        · rfl
      rw [hs]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : p1HatReal a b hab m hm j =ᶠ[𝓝 x]
          fun t ↦ 1 - ((p1Node a b hab m hm j).1 - t) / p1Step a b m := by
        filter_upwards [Ioo_mem_nhds hgt_lo hlt_mid] with t ht
        have ht1 : (p1Node a b hab m hm j).1 - p1Step a b m < t := ht.1
        have ht2 : t < (p1Node a b hab m hm j).1 := ht.2
        rw [p1HatReal, abs_of_neg (sub_neg.mpr ht2), neg_sub, max_eq_right]
        rw [sub_nonneg, div_le_one hh]
        linarith
      have hs : p1HatSlope a b hab m hm j x = 1 / p1Step a b m := by
        dsimp only [p1HatSlope]
        split_ifs with hs1 hs2
        · rfl
        · exact absurd ⟨hgt_lo, hlt_mid⟩ hs1
        · exact absurd ⟨hgt_lo, hlt_mid⟩ hs1
      rw [hs]
      have hd : HasDerivAt (fun t ↦ 1 - ((p1Node a b hab m hm j).1 - t) / p1Step a b m)
          (1 / p1Step a b m) x := by
        have h1 : HasDerivAt (fun t ↦ ((p1Node a b hab m hm j).1 - t) / p1Step a b m)
            (-(1 / p1Step a b m)) x := by
          convert (((hasDerivAt_const x (p1Node a b hab m hm j).1).sub
            (hasDerivAt_id' x)).div_const (p1Step a b m)) using 1
          ring
        convert (hasDerivAt_const x (1 : ℝ)).sub h1 using 1
        ring
      exact hd.congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hne_hi with hlt_hi | hgt_hi
    · have hev : p1HatReal a b hab m hm j =ᶠ[𝓝 x]
          fun t ↦ 1 - (t - (p1Node a b hab m hm j).1) / p1Step a b m := by
        filter_upwards [Ioo_mem_nhds hgt_mid hlt_hi] with t ht
        have ht1 : (p1Node a b hab m hm j).1 < t := ht.1
        have ht2 : t < (p1Node a b hab m hm j).1 + p1Step a b m := ht.2
        rw [p1HatReal, abs_of_pos (sub_pos.mpr ht1), max_eq_right]
        rw [sub_nonneg, div_le_one hh]
        linarith
      have hs : p1HatSlope a b hab m hm j x = -(1 / p1Step a b m) := by
        dsimp only [p1HatSlope]
        split_ifs with hs1 hs2
        · linarith [hs1.2, hgt_mid]
        · rfl
        · exact absurd ⟨hgt_mid, hlt_hi⟩ hs2
      rw [hs]
      have hd : HasDerivAt (fun t ↦ 1 - (t - (p1Node a b hab m hm j).1) / p1Step a b m)
          (-(1 / p1Step a b m)) x := by
        have h1 : HasDerivAt (fun t ↦ (t - (p1Node a b hab m hm j).1) / p1Step a b m)
            (1 / p1Step a b m) x := by
          convert (((hasDerivAt_id' x).sub_const (p1Node a b hab m hm j).1).div_const
            (p1Step a b m)) using 1
        convert (hasDerivAt_const x (1 : ℝ)).sub h1 using 1
        ring
      exact hd.congr_of_eventuallyEq hev
    · have hev : p1HatReal a b hab m hm j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt_hi] with t ht
        have ht' : (p1Node a b hab m hm j).1 + p1Step a b m < t := ht
        rw [p1HatReal, max_eq_left]
        rw [sub_nonpos, one_le_div hh, abs_of_pos (sub_pos.mpr (by linarith))]
        linarith
      have hs : p1HatSlope a b hab m hm j x = 0 := by
        dsimp only [p1HatSlope]
        split_ifs with hs1 hs2
        · linarith [hs1.2, hgt_mid]
        · linarith [hs2.2, hgt_hi]
        · rfl
      rw [hs]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- Weak Fréchet derivative of `p1HatReal` on `(a, b)` with gradient `p1HatSlope`. -/
theorem hasWeakFDerivOn_p1HatReal {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (j : Fin (m + 1)) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (p1HatReal a b hab m hm j) (fun x ↦ innerSL ℝ (p1HatSlope a b hab m hm j x)) := by
  have hfin : ({(p1Node a b hab m hm j).1 - p1Step a b m,
      (p1Node a b hab m hm j).1,
      (p1Node a b hab m hm j).1 + p1Step a b m} : Set ℝ).Finite := by
    simp
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) →
      HasFDerivAt (p1HatReal a b hab m hm j) (innerSL ℝ (p1HatSlope a b hab m hm j x)) x := by
    filter_upwards [compl_mem_ae_iff.mpr (hfin.measure_zero (volume : Measure ℝ))] with x hx _
    have hd := p1HatReal_hasDerivAt_of_notMem hab hm j hx
    convert hd.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  exact LocallyLipschitzOn.hasWeakFDerivOn
    (lipschitzWith_p1HatReal hab hm j).locallyLipschitz.locallyLipschitzOn hae

/-- `L²(a, b)` membership of `p1HatReal`. -/
theorem memLp_p1HatReal {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) (j : Fin (m + 1)) :
    MemLp (p1HatReal a b hab m hm j) 2 (volume.restrict (Ioo a b)) := by
  have hmeas : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  refine MemLp.of_bound (lipschitzWith_p1HatReal hab hm j).continuous.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, p1HatReal_eq_p1HatFun hab hm j (Ioo_subset_Icc_self hx),
    abs_of_nonneg (p1HatFun_nonneg a b hab m hm j ⟨x, Ioo_subset_Icc_self hx⟩)]
  exact p1HatFun_le_one a b hab m hm j ⟨x, Ioo_subset_Icc_self hx⟩

/-- `L²(a, b)` membership of `p1HatSlope`. -/
theorem memLp_p1HatSlope {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) (j : Fin (m + 1)) :
    MemLp (p1HatSlope a b hab m hm j) 2 (volume.restrict (Ioo a b)) := by
  have hmeas : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hm_meas : Measurable (p1HatSlope a b hab m hm j) := by
    rw [show p1HatSlope a b hab m hm j = fun x ↦
      if (p1Node a b hab m hm j).1 - p1Step a b m < x ∧ x < (p1Node a b hab m hm j).1 then
        1 / p1Step a b m
      else if (p1Node a b hab m hm j).1 < x ∧ x < (p1Node a b hab m hm j).1 + p1Step a b m then
        -(1 / p1Step a b m)
      else 0 from rfl]
    refine Measurable.ite measurableSet_Ioo measurable_const ?_
    exact Measurable.ite measurableSet_Ioo measurable_const measurable_const
  refine MemLp.of_bound hm_meas.aestronglyMeasurable (1 / p1Step a b m) ?_
  filter_upwards with x
  have hh : 0 < p1Step a b m := p1Step_pos hab hm
  rw [show p1HatSlope a b hab m hm j x =
    if (p1Node a b hab m hm j).1 - p1Step a b m < x ∧ x < (p1Node a b hab m hm j).1 then
      1 / p1Step a b m
    else if (p1Node a b hab m hm j).1 < x ∧ x < (p1Node a b hab m hm j).1 + p1Step a b m then
      -(1 / p1Step a b m)
    else 0 from rfl]
  rw [Real.norm_eq_abs]
  split_ifs
  · simp [abs_of_pos hh]
  · simp [abs_of_pos hh]
  · simp [hh.le]

/-- Lifting of the `j`-th `P₁` hat basis function on bounded edge `e` into `G.EdgeH1 e`. -/
@[expose, nolint defsWithUnderscore]
def p1HatEdgeH1 {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge) (j : Fin (n e + 1)) : G.EdgeH1 e :=
  let hv := memLp_p1HatReal (G.edgeLen_pos e) (hn e) j
  let hg := memLp_p1HatSlope (G.edgeLen_pos e) (hn e) j
  TauCeti.W1p.mk (hv.toLp _) (hg.toLp _)
    (((hasWeakFDerivOn_p1HatReal (G.edgeLen_pos e) (hn e) j).congr_ae
      hv.coeFn_toLp.symm).congr_ae_deriv (by
        filter_upwards [hg.coeFn_toLp] with x hx
        rw [hx]))

/-- The continuous representative of `p1HatEdgeH1 G n hn e j` equals
`FiniteElement.p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) j`. -/
theorem edgeH1RepMap_p1HatEdgeH1 {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge) (j : Fin (n e + 1)) :
    G.edgeH1RepMap e (p1HatEdgeH1 G n hn e j) =
      p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) j := by
  have hlen := G.edgeLen_pos e
  have hne := hn e
  rw [G.edgeH1RepMap_def]
  refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hlen _ _).mpr ?_
  have hval : TauCeti.W1p.value (p1HatEdgeH1 G n hn e j) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      p1HatReal 0 (G.edgeLen e) hlen (n e) hne j := by
    rw [p1HatEdgeH1, TauCeti.W1p.value_mk]
    exact (memLp_p1HatReal hlen hne j).coeFn_toLp
  refine hval.trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxIcc : x ∈ Icc 0 (G.edgeLen e) := Ioo_subset_Icc_self hx
  rw [projIcc_of_mem hlen.le hxIcc, p1HatReal_eq_p1HatFun hlen hne j hxIcc]

/-- The `L²` value component of `p1HatEdgeH1 G n hn e j` agrees almost everywhere on `(0, ℓ_e)`
with `p1HatReal`. -/
theorem value_p1HatEdgeH1 {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge) (j : Fin (n e + 1)) :
    (TauCeti.W1p.value (p1HatEdgeH1 G n hn e j) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e))]
      p1HatReal 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) j := by
  rw [p1HatEdgeH1, TauCeti.W1p.value_mk]
  exact (memLp_p1HatReal (G.edgeLen_pos e) (hn e) j).coeFn_toLp

/-- The weak gradient of `p1HatEdgeH1 G n hn e j` agrees almost everywhere on `(0, ℓ_e)` with
`p1HatSlope`. -/
theorem gradient_p1HatEdgeH1 {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) (e : BEdge) (j : Fin (n e + 1)) :
    (TauCeti.W1p.gradient (p1HatEdgeH1 G n hn e j) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e))]
      p1HatSlope 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) j := by
  rw [p1HatEdgeH1, TauCeti.W1p.gradient_mk]
  exact (memLp_p1HatSlope (G.edgeLen_pos e) (hn e) j).coeFn_toLp

private lemma halfEdgeTraceL_hatGraphH1 {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (a : GraphMeshNode V BEdge n) {v : V} (h : G.IncidHalfEdge v) :
    G.halfEdgeTraceL h (WithLp.toLp 2 fun e ↦
      ∑ j : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) •
          p1HatEdgeH1 G n hn e j) = if a = Sum.inl v then 1 else 0 := by
  cases h with
  | outEdge e he =>
      rw [G.halfEdgeTraceL_outEdge]
      have hcomp : (WithLp.toLp 2 (fun e' ↦ ∑ j : Fin (n e' + 1),
          (if edgeLocalToGlobal G n hn e' j = a then (1 : ℝ) else 0) •
            p1HatEdgeH1 G n hn e' j) : G.GraphH1) e =
          ∑ j : Fin (n e + 1),
            (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) •
              p1HatEdgeH1 G n hn e j := rfl
      rw [hcomp, map_sum]
      simp_rw [map_smul, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, edgeH1RepMap_p1HatEdgeH1]
      have h0node : (⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ : Icc 0 (G.edgeLen e)) =
          p1Node 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) 0 := by
        ext; exact (coe_p1Node_zero 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e)).symm
      rw [h0node, Finset.sum_eq_single (0 : Fin (n e + 1))]
      · rw [(isCardinalLagrangeBasis_p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e)
          (hn e)).apply_self 0, mul_one, edgeLocalToGlobal_zero, he]
        by_cases ha : a = Sum.inl v <;> simp [ha, eq_comm]
      · intro j _ hj0
        rw [(isCardinalLagrangeBasis_p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e)
          (hn e)).apply_of_ne hj0.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | inEdge e he =>
      rw [G.halfEdgeTraceL_inEdge]
      have hcomp : (WithLp.toLp 2 (fun e' ↦ ∑ j : Fin (n e' + 1),
          (if edgeLocalToGlobal G n hn e' j = a then (1 : ℝ) else 0) •
            p1HatEdgeH1 G n hn e' j) : G.GraphH1) e =
          ∑ j : Fin (n e + 1),
            (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) •
              p1HatEdgeH1 G n hn e j := rfl
      rw [hcomp, map_sum]
      simp_rw [map_smul, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, edgeH1RepMap_p1HatEdgeH1]
      have hlnode : (⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ :
            Icc 0 (G.edgeLen e)) =
          p1Node 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) (Fin.last (n e)) := by
        ext; exact (coe_p1Node_last 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e)).symm
      rw [hlnode, Finset.sum_eq_single (Fin.last (n e))]
      · rw [(isCardinalLagrangeBasis_p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e)
          (hn e)).apply_self (Fin.last (n e)), mul_one, edgeLocalToGlobal_last, he]
        by_cases ha : a = Sum.inl v <;> simp [ha, eq_comm]
      · intro j _ hjL
        rw [(isCardinalLagrangeBasis_p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e)
          (hn e)).apply_of_ne hjL.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | ray r _ => exact r.elim

/-- Global continuous $P_1$ nodal hat basis function $\phi_a \in \mathcal{Q}_\emptyset(\Gamma)$
for global mesh node `a : GraphMeshNode V BEdge n`, obtained by summing the edgewise $H^1$ hat
functions `p1HatEdgeH1` over local nodes mapping to `a`. -/
@[expose, nolint defsWithUnderscore]
def globalHatForm {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (a : GraphMeshNode V BEdge n) : G.FormDomain ∅ :=
  ⟨WithLp.toLp 2 fun e ↦
    ∑ j : Fin (n e + 1),
      (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) •
        p1HatEdgeH1 G n hn e j, by
    rw [G.mem_formDomainSubmodule_iff]
    refine ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
    rw [halfEdgeTraceL_hatGraphH1 G n hn a h₁, halfEdgeTraceL_hatGraphH1 G n hn a h₂]⟩

/-- Definitional edgewise formula for `(globalHatForm G n hn a : G.GraphH1) e`. -/
theorem globalHatForm_coe_apply {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (a : GraphMeshNode V BEdge n) (e : BEdge) :
    (globalHatForm G n hn a : G.GraphH1) e =
      ∑ j : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) •
          p1HatEdgeH1 G n hn e j := rfl

/-- Edgewise evaluation of `FormDomain.edgeRep (globalHatForm G n hn a) e x`. -/
theorem edgeRep_globalHatForm {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (a : GraphMeshNode V BEdge n) (e : BEdge) (x : ℝ) :
    FormDomain.edgeRep (globalHatForm G n hn a) e x =
      ∑ j : Fin (n e + 1),
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) j
            (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x) := by
  rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, globalHatForm_coe_apply, map_sum]
  simp_rw [map_smul, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, edgeH1RepMap_p1HatEdgeH1]

/-- Vertex evaluation of `globalHatForm G n hn a` at any non-isolated vertex `v`. -/
theorem vertexVal_globalHatForm {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e)
    (a : GraphMeshNode V BEdge n) {v : V} (hv : Nonempty (G.IncidHalfEdge v)) :
    FormDomain.vertexVal (globalHatForm G n hn a) v = if a = Sum.inl v then 1 else 0 := by
  obtain ⟨h⟩ := hv
  rw [FormDomain.vertexVal_eq_halfEdgeTraceL _ h]
  exact halfEdgeTraceL_hatGraphH1 G n hn a h

/-- Partition of unity for the global $P_1$ hat basis along every bounded edge `e`. -/
theorem sum_edgeRep_globalHatForm_eq_one {V BEdge : Type*} [Fintype V] [DecidableEq V]
    [Fintype BEdge] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (e : BEdge) (x : ℝ) :
    ∑ a : GraphMeshNode V BEdge n, FormDomain.edgeRep (globalHatForm G n hn a) e x = 1 := by
  simp_rw [edgeRep_globalHatForm]
  rw [Finset.sum_comm]
  have h1 : ∀ j : Fin (n e + 1),
      (∑ a : GraphMeshNode V BEdge n,
        (if edgeLocalToGlobal G n hn e j = a then (1 : ℝ) else 0) *
          p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) j
            (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x)) =
        p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) j
          (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x) := fun j ↦ by
    rw [← Finset.sum_mul, Finset.sum_ite_eq Finset.univ (edgeLocalToGlobal G n hn e j)
      (fun _ ↦ (1 : ℝ))]
    simp
  simp_rw [h1]
  exact sum_p1HatFun_eq_one 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) _

/-- Linear independence of the global $P_1$ hat basis `globalHatForm G n hn` in `G.FormDomain ∅`
when every vertex has at least one incident half-edge. -/
theorem linearIndependent_globalHatForm {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)
    (hn : ∀ e, 1 ≤ n e) (hinc : ∀ v : V, Nonempty (G.IncidHalfEdge v)) :
    LinearIndependent ℝ (globalHatForm G n hn) := by
  rw [linearIndependent_iff']
  intro s c hc a ha
  rcases a with v | ⟨e, i⟩
  · have hv := congrArg (fun u ↦ (FormDomain.vertexValL (G := G) (D := ∅) v).toLinearMap u) hc
    rw [map_sum, map_zero] at hv
    simp_rw [map_smul, smul_eq_mul, ContinuousLinearMap.coe_coe, FormDomain.vertexValL_apply,
      vertexVal_globalHatForm G n hn _ (hinc v)] at hv
    simpa [ha] using hv
  · let k : Fin (n e + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
    let xk : Icc 0 (G.edgeLen e) := p1Node 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) k
    have hx := congrArg (fun u ↦ (FormDomain.edgeRepMap e).toLinearMap u xk) hc
    rw [map_sum, map_zero, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.zero_apply] at hx
    have hterm : ∀ b : GraphMeshNode V BEdge n,
        (FormDomain.edgeRepMap e).toLinearMap (c b • globalHatForm G n hn b) xk =
          if b = Sum.inr ⟨e, i⟩ then c b else 0 := fun b ↦ by
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
      have hrep : FormDomain.edgeRepMap e (globalHatForm G n hn b) xk =
          FormDomain.edgeRep (globalHatForm G n hn b) e xk.1 := by
        rw [FormDomain.edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) xk.2]
      rw [hrep, edgeRep_globalHatForm, projIcc_of_mem (G.edgeLen_nonneg e) xk.2]
      have hxk : (⟨xk.1, xk.2⟩ : Icc 0 (G.edgeLen e)) =
          p1Node 0 (G.edgeLen e) (G.edgeLen_pos e) (n e) (hn e) k := rfl
      rw [hxk, Finset.sum_eq_single k]
      · rw [(isCardinalLagrangeBasis_p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e)
          (hn e)).apply_self k, mul_one, edgeLocalToGlobal_interior]
        by_cases hb : b = Sum.inr ⟨e, i⟩ <;> simp [hb, eq_comm]
      · intro j _ hjk
        rw [(isCardinalLagrangeBasis_p1HatFun 0 (G.edgeLen e) (G.edgeLen_pos e) (n e)
          (hn e)).apply_of_ne hjk.symm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hterm] at hx
    simp only [Finset.sum_ite_eq', ha, ↓reduceIte] at hx
    exact hx

/-- Injectivity of `FormDomain.toL2` restricted to the span of `globalHatForm G n hn`. -/
theorem injective_toL2_span_globalHatForm {V BEdge : Type*} [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (hn : ∀ e, 1 ≤ n e) :
    Function.Injective
      ((FormDomain.toL2 (G := G) (D := ∅)).toLinearMap.domRestrict
        (Submodule.span ℝ (Set.range (globalHatForm G n hn)))) := by
  intro x y hxy
  exact Subtype.ext (FormDomain.injective_toL2 hxy)

end GlobalHatBasis

end Papers.arxiv_2605_02670.FEM
