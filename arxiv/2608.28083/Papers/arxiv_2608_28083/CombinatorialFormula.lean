module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2608_28083.Cycles

import Mathlib.Data.Finsupp.WellFounded

/-!
# Exact Combinatorial Formula for Diagonal $F$-Thresholds via Chip Transfer

This module develops in Lean with standard axioms component chip-transfer, greedy concentration,
and the exact combinatorial formula for $v_G(k)$ and $c_G(\mathfrak{m})$:
- Invariance of `BinomStep` and `BinomEquiv` under restriction to unions of connected components
  of the induced support graph $G_{V(u)}$, and invariance of componentwise $x$-degree and
  $y$-degree sums.
- Greedy chip concentration along shortest paths on each connected component $C$ of $G_{V(u)}$,
  yielding an equivalent multidegree attaining
  $\min(\alpha_{v_0} + \beta_{v_0}, \sum_{v \in C} \alpha_v)$
  in the $x$-coordinate at $v_0$ (and symmetrically in the $y$-coordinate).
- The exact combinatorial formula $v_G(k) = \mathrm{combThreshold}(G) \cdot (k - 1)$ for all
  $k \ge 1$, establishing $c_G(\mathfrak{m}) = \mathrm{combThreshold}(G)$ and integrality of
  $c_G(\mathfrak{m})$ for every finite simple graph $G$.

## Main declarations

- `Papers.arxiv_2608_28083.restrictVerts`,
  `Papers.arxiv_2608_28083.BinomEquiv.restrictVerts`,
  `Papers.arxiv_2608_28083.BinomEquiv.comp_xSum_eq`,
  `Papers.arxiv_2608_28083.BinomEquiv.comp_ySum_eq`.
- `Papers.arxiv_2608_28083.exists_binomEquiv_comp_inl_eq_min`,
  `Papers.arxiv_2608_28083.exists_binomEquiv_comp_inr_eq_min`.
- `Papers.arxiv_2608_28083.combThreshold`,
  `Papers.arxiv_2608_28083.diagNu_eq_combThreshold_mul_pred`,
  `Papers.arxiv_2608_28083.diagFThreshold_eq_combThreshold`,
  `Papers.arxiv_2608_28083.exists_nat_diagFThreshold`.

## Source correspondence

- `Preliminaries.tex` (lines 28–40): `BinomEquiv.restrictVerts`, `BinomEquiv.comp_xSum_eq`,
  `BinomEquiv.comp_ySum_eq`, `exists_binomEquiv_comp_inl_eq_min`,
  `exists_binomEquiv_comp_inr_eq_min`, `combThreshold`, `diagNu_eq_combThreshold_mul_pred`,
  `diagFThreshold_eq_combThreshold`, `exists_nat_diagFThreshold`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28083

open MvPolynomial

/-! ### 1. Component Chip-Transfer, Greedy Concentration, and Combinatorial Formula -/

section ComponentChipTransfer

/-- Restricts a multidegree `d : (V ⊕ V) →₀ ℕ` to variables indexed by a vertex set `U : Set V`. -/
noncomputable def restrictVerts {V : Type*} (U : Set V) (d : (V ⊕ V) →₀ ℕ) : (V ⊕ V) →₀ ℕ :=
  let _ : DecidablePred (fun z : V ⊕ V ↦ Sum.elim (· ∈ U) (· ∈ U) z) := Classical.decPred _
  d.filter (fun z : V ⊕ V ↦ Sum.elim (· ∈ U) (· ∈ U) z)

/-- Definitional formula for `restrictVerts`. -/
theorem restrictVerts_def {V : Type*} (U : Set V) (d : (V ⊕ V) →₀ ℕ) :
    restrictVerts U d =
      let _ : DecidablePred (fun z : V ⊕ V ↦ Sum.elim (· ∈ U) (· ∈ U) z) := Classical.decPred _
      d.filter (fun z : V ⊕ V ↦ Sum.elim (· ∈ U) (· ∈ U) z) := rfl

/-- Evaluating `restrictVerts U d` at `Sum.inl v`. -/
@[simp, grind =]
theorem restrictVerts_inl {V : Type*} (U : Set V) [DecidablePred (· ∈ U)] (d : (V ⊕ V) →₀ ℕ)
    (v : V) :
    restrictVerts U d (Sum.inl v) = if v ∈ U then d (Sum.inl v) else 0 := by
  classical
  rw [restrictVerts_def, Finsupp.filter_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1)
  · exact False.elim (h1 h2)
  · rfl

/-- Evaluating `restrictVerts U d` at `Sum.inr v`. -/
@[simp, grind =]
theorem restrictVerts_inr {V : Type*} (U : Set V) [DecidablePred (· ∈ U)] (d : (V ⊕ V) →₀ ℕ)
    (v : V) :
    restrictVerts U d (Sum.inr v) = if v ∈ U then d (Sum.inr v) else 0 := by
  classical
  rw [restrictVerts_def, Finsupp.filter_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1)
  · exact False.elim (h1 h2)
  · rfl

/-- `restrictVerts U` is bounded above by the original multidegree. -/
theorem restrictVerts_le {V : Type*} (U : Set V) (d : (V ⊕ V) →₀ ℕ) :
    restrictVerts U d ≤ d := by
  classical
  intro z
  rcases z with v | v
  · simp only [restrictVerts_inl]; split_ifs <;> omega
  · simp only [restrictVerts_inr]; split_ifs <;> omega

/-- `restrictVerts U` is additive in the multidegree. -/
@[simp, grind =]
theorem restrictVerts_add {V : Type*} (U : Set V) (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    restrictVerts U (d₁ + d₂) = restrictVerts U d₁ + restrictVerts U d₂ := by
  classical
  ext (v | v) <;> simp only [Finsupp.add_apply, restrictVerts_inl, restrictVerts_inr] <;>
    split_ifs <;> omega

/-- Vertex support of `restrictVerts U d` is `monomialVerts d ∩ U`. -/
@[simp, grind =]
theorem monomialVerts_restrictVerts {V : Type*} (U : Set V) (d : (V ⊕ V) →₀ ℕ) :
    monomialVerts (restrictVerts U d) = monomialVerts d ∩ U := by
  classical
  ext v
  simp only [mem_monomialVerts_iff_add_pos, Set.mem_inter_iff, restrictVerts_inl, restrictVerts_inr]
  split_ifs with hv <;> simp [hv]

private theorem restrictVerts_single_inl {V : Type*} (U : Set V) [DecidablePred (· ∈ U)]
    (v : V) (n : ℕ) :
    restrictVerts U (Finsupp.single (Sum.inl v) n) =
      if v ∈ U then Finsupp.single (Sum.inl v) n else 0 := by
  classical
  ext (w | w)
  · rw [restrictVerts_inl]
    by_cases hw : w ∈ U <;> by_cases hv : v ∈ U <;> by_cases hvw : v = w <;> subst_vars <;>
      simp [*]
  · rw [restrictVerts_inr]
    by_cases hw : w ∈ U <;> by_cases hv : v ∈ U <;> simp [*]

private theorem restrictVerts_single_inr {V : Type*} (U : Set V) [DecidablePred (· ∈ U)]
    (v : V) (n : ℕ) :
    restrictVerts U (Finsupp.single (Sum.inr v) n) =
      if v ∈ U then Finsupp.single (Sum.inr v) n else 0 := by
  classical
  ext (w | w)
  · rw [restrictVerts_inl]
    by_cases hw : w ∈ U <;> by_cases hv : v ∈ U <;> simp [*]
  · rw [restrictVerts_inr]
    by_cases hw : w ∈ U <;> by_cases hv : v ∈ U <;> by_cases hvw : v = w <;> subst_vars <;>
      simp [*]

/-- A single `BinomStep` restricts to either a `BinomStep` or equality on any vertex set `U`
closed under adjacency within `monomialVerts d`. -/
theorem BinomStep.restrictVerts_or_eq {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomStep G d d') {U : Set V}
    (hU : ∀ ⦃u v : V⦄, u ∈ monomialVerts d → v ∈ monomialVerts d → G.Adj u v → (u ∈ U ↔ v ∈ U)) :
    BinomStep G (restrictVerts U d) (restrictVerts U d') ∨
      restrictVerts U d = restrictVerts U d' := by
  classical
  rcases h with ⟨i, j, m, hadj, rfl, rfl⟩
  have hi : i ∈ monomialVerts
      (m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) := by
    rw [mem_monomialVerts_iff]
    left
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
    omega
  have hj : j ∈ monomialVerts
      (m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) := by
    rw [mem_monomialVerts_iff]
    right
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte]
    omega
  have hijU : i ∈ U ↔ j ∈ U := hU hi hj hadj
  by_cases hiU : i ∈ U
  · have hjU : j ∈ U := hijU.mp hiU
    left
    refine ⟨i, j, restrictVerts U m, hadj, ?_, ?_⟩
    · simp [restrictVerts_add, restrictVerts_single_inl, restrictVerts_single_inr, hiU, hjU]
    · simp [restrictVerts_add, restrictVerts_single_inl, restrictVerts_single_inr, hiU, hjU]
  · have hjU : j ∉ U := fun hj' ↦ hiU (hijU.mpr hj')
    right
    simp [restrictVerts_add, restrictVerts_single_inl, restrictVerts_single_inr, hiU, hjU]

/-- **Component Invariance of `BinomEquiv`**: restricting to any vertex subset `U` closed under
`G`-adjacency inside `monomialVerts d` preserves `BinomEquiv G`. -/
theorem BinomEquiv.restrictVerts {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') {U : Set V}
    (hU : ∀ ⦃u v : V⦄, u ∈ monomialVerts d → v ∈ monomialVerts d → G.Adj u v → (u ∈ U ↔ v ∈ U)) :
    BinomEquiv G (Papers.arxiv_2608_28083.restrictVerts U d)
      (Papers.arxiv_2608_28083.restrictVerts U d') := by
  let W := monomialVerts d
  suffices ∀ {a b : (V ⊕ V) →₀ ℕ}, BinomEquiv G a b → monomialVerts a = W →
      BinomEquiv G (Papers.arxiv_2608_28083.restrictVerts U a)
        (Papers.arxiv_2608_28083.restrictVerts U b) from
    this h rfl
  intro a b hab
  induction hab with
  | rel x y hxy =>
    intro hx
    rcases hxy.restrictVerts_or_eq (U := U) (hx.symm ▸ hU) with hstep | heq
    · exact hstep.binomEquiv
    · rw [heq]
  | refl x => intro _; exact BinomEquiv.refl G _
  | symm x y hxy ih =>
    intro hy
    have hx : monomialVerts x = W := (BinomEquiv.monomialVerts_eq hxy).trans hy
    exact (ih hx).symm
  | trans x y z hxy hyz ih₁ ih₂ =>
    intro hx
    have hy : monomialVerts y = W := (BinomEquiv.monomialVerts_eq hxy).symm.trans hx
    exact (ih₁ hx).trans (ih₂ hy)

/-- If `monomialVerts d` is an independent set in `G`, then `BinomEquiv G d d'` forces `d = d'`. -/
theorem BinomEquiv.eq_of_indep {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d')
    (hind : ∀ ⦃u v : V⦄, u ∈ monomialVerts d → v ∈ monomialVerts d → ¬ G.Adj u v) :
    d = d' := by
  let W := monomialVerts d
  suffices ∀ {a b : (V ⊕ V) →₀ ℕ}, BinomEquiv G a b → monomialVerts a = W → a = b from
    this h rfl
  intro a b hab
  induction hab with
  | rel x y hxy =>
    intro hx
    rcases hxy with ⟨i, j, m, hadj, rfl, rfl⟩
    have hi : i ∈ W := hx ▸ (mem_monomialVerts_iff.mpr <| Or.inl <| by
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      omega)
    have hj : j ∈ W := hx ▸ (mem_monomialVerts_iff.mpr <| Or.inr <| by
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      omega)
    exact False.elim (hind hi hj hadj)
  | refl _ => intro _; rfl
  | symm x y hxy ih =>
    intro hy
    exact (ih ((BinomEquiv.monomialVerts_eq hxy).trans hy)).symm
  | trans x y z hxy _ ih₁ ih₂ =>
    intro hx
    exact (ih₁ hx).trans (ih₂ ((BinomEquiv.monomialVerts_eq hxy).symm.trans hx))

/-- Isolated vertices of `G.induce (monomialVerts d)` have invariant `x`- and `y`-degrees under
`BinomEquiv G`. -/
theorem BinomEquiv.apply_eq_of_isolated {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') {v : V} (hiso : ∀ w ∈ monomialVerts d, ¬ G.Adj v w) :
    d' (Sum.inl v) = d (Sum.inl v) ∧ d' (Sum.inr v) = d (Sum.inr v) := by
  classical
  have hclosed : ∀ ⦃u w : V⦄, u ∈ monomialVerts d → w ∈ monomialVerts d → G.Adj u w →
      (u ∈ ({v} : Set V) ↔ w ∈ ({v} : Set V)) := by
    intro u w hu hw hadj
    simp only [Set.mem_singleton_iff]
    refine ⟨fun huv ↦ False.elim (hiso w hw (huv ▸ hadj)),
      fun hwv ↦ False.elim (hiso u hu (hwv ▸ hadj.symm))⟩
  have hrest := h.restrictVerts hclosed
  have heq : Papers.arxiv_2608_28083.restrictVerts ({v} : Set V) d =
      Papers.arxiv_2608_28083.restrictVerts ({v} : Set V) d' := by
    refine hrest.eq_of_indep fun u w hu hw hadj ↦ ?_
    rw [monomialVerts_restrictVerts] at hu hw
    have huv : u = v := Set.mem_singleton_iff.mp hu.2
    have hwv : w = v := Set.mem_singleton_iff.mp hw.2
    exact G.ne_of_adj hadj (huv.trans hwv.symm)
  have hinl := DFunLike.congr_fun heq (Sum.inl v)
  have hinr := DFunLike.congr_fun heq (Sum.inr v)
  simp only [restrictVerts_inl, restrictVerts_inr, Set.mem_singleton_iff, ↓reduceIte] at hinl hinr
  exact ⟨hinl.symm, hinr.symm⟩

private theorem comp_supp_adj_closed {V : Type*} {G : SimpleGraph V} {d : (V ⊕ V) →₀ ℕ}
    (C : (G.induce (monomialVerts d)).ConnectedComponent) :
    ∀ ⦃u v : V⦄, u ∈ monomialVerts d → v ∈ monomialVerts d → G.Adj u v →
      (u ∈ Subtype.val '' C.supp ↔ v ∈ Subtype.val '' C.supp) := by
  intro u v hu hv hadj
  have hadj' : (G.induce (monomialVerts d)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
  simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hCu⟩ ↦ ⟨hv, (C.mem_supp_congr_adj hadj').mp hCu⟩,
    fun ⟨_, hCv⟩ ↦ ⟨hu, (C.mem_supp_congr_adj hadj').mpr hCv⟩⟩

private theorem xDegree_eq_sum_univ {V : Type*} [Fintype V] (d : (V ⊕ V) →₀ ℕ) :
    xDegree d = ∑ v : V, d (Sum.inl v) := by
  classical
  rw [xDegree_def, Finsupp.sum_fintype _ _ (fun z ↦ by cases z <;> rfl), Fintype.sum_sum_type]
  simp

private theorem yDegree_eq_sum_univ {V : Type*} [Fintype V] (d : (V ⊕ V) →₀ ℕ) :
    yDegree d = ∑ v : V, d (Sum.inr v) := by
  classical
  rw [yDegree_def, Finsupp.sum_fintype _ _ (fun z ↦ by cases z <;> rfl), Fintype.sum_sum_type]
  simp

private theorem sum_comp_eq_sum_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : (V ⊕ V) →₀ ℕ} (C : (G.induce (monomialVerts d)).ConnectedComponent)
    [Fintype C.supp] [DecidablePred (· ∈ Subtype.val '' C.supp)] (f : V → ℕ) :
    (∑ u : C.supp, f u.1.1) = ∑ v : V, if v ∈ Subtype.val '' C.supp then f v else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (u : C.supp) _ ↦ u.1.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨u.1, u.2, rfl⟩⟩
  · intro u₁ _ u₂ _ heq
    exact Subtype.ext (Subtype.ext heq)
  · intro v hv
    rw [Finset.mem_filter] at hv
    rcases hv.2 with ⟨x, hxC, rfl⟩
    exact ⟨⟨x, hxC⟩, Finset.mem_univ _, rfl⟩

/-- Componentwise $x$-degree invariance under `BinomEquiv G`: on every connected component `C` of
`G.induce (monomialVerts d)`, the sum of `x`-exponents is preserved by `BinomEquiv G`. -/
theorem BinomEquiv.comp_xSum_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {d d' : (V ⊕ V) →₀ ℕ} (h : BinomEquiv G d d')
    (C : (G.induce (monomialVerts d)).ConnectedComponent) [Fintype C.supp] :
    (∑ u : C.supp, d (Sum.inl u.1.1)) = ∑ u : C.supp, d' (Sum.inl u.1.1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hrest := (h.restrictVerts (comp_supp_adj_closed C)).xDegree_eq
  rw [xDegree_eq_sum_univ, xDegree_eq_sum_univ] at hrest
  simp only [restrictVerts_inl] at hrest
  rw [sum_comp_eq_sum_filter C (fun v ↦ d (Sum.inl v)),
    sum_comp_eq_sum_filter C (fun v ↦ d' (Sum.inl v))]
  exact hrest

/-- Componentwise $y$-degree invariance under `BinomEquiv G`: on every connected component `C` of
`G.induce (monomialVerts d)`, the sum of `y`-exponents is preserved by `BinomEquiv G`. -/
theorem BinomEquiv.comp_ySum_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {d d' : (V ⊕ V) →₀ ℕ} (h : BinomEquiv G d d')
    (C : (G.induce (monomialVerts d)).ConnectedComponent) [Fintype C.supp] :
    (∑ u : C.supp, d (Sum.inr u.1.1)) = ∑ u : C.supp, d' (Sum.inr u.1.1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hrest := (h.restrictVerts (comp_supp_adj_closed C)).yDegree_eq
  rw [yDegree_eq_sum_univ, yDegree_eq_sum_univ] at hrest
  simp only [restrictVerts_inr] at hrest
  rw [sum_comp_eq_sum_filter C (fun v ↦ d (Sum.inr v)),
    sum_comp_eq_sum_filter C (fun v ↦ d' (Sum.inr v))]
  exact hrest

/-- **Greedy $x$-Concentration on a Connected Component**: for any connected component `C` of
`G.induce (monomialVerts d)` and any vertex `v₀` in `C`, there exists `d'` with
`BinomEquiv G d d'` such that either `d' (Sum.inr v₀) = 0` or every other vertex of `C` has
zero `x`-degree in `d'`; consequently
`d' (Sum.inl v₀) = min (d (Sum.inl v₀) + d (Sum.inr v₀)) (∑ u : C.supp, d (Sum.inl u.1.1))`. -/
theorem exists_binomEquiv_comp_inl_eq_min {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : (V ⊕ V) →₀ ℕ) (C : (G.induce (monomialVerts d)).ConnectedComponent) [Fintype C.supp]
    {v₀ : V} (hv₀ : v₀ ∈ monomialVerts d) (hv₀C : ⟨v₀, hv₀⟩ ∈ C.supp) :
    ∃ d' : (V ⊕ V) →₀ ℕ, BinomEquiv G d d' ∧
      (d' (Sum.inr v₀) = 0 ∨ ∀ w : C.supp, w.1.1 ≠ v₀ → d' (Sum.inl w.1.1) = 0) ∧
      d' (Sum.inl v₀) =
        min (d (Sum.inl v₀) + d (Sum.inr v₀)) (∑ u : C.supp, d (Sum.inl u.1.1)) := by
  classical
  let H := G.induce (monomialVerts d)
  let x₀ : ↥(monomialVerts d) := ⟨v₀, hv₀⟩
  let u₀ : C.supp := ⟨x₀, hv₀C⟩
  let Ψ : ((V ⊕ V) →₀ ℕ) → ℕ := fun e ↦ ∑ u : C.supp, H.dist u.1 x₀ * e (Sum.inl u.1.1)
  let S : Set ((V ⊕ V) →₀ ℕ) := {e | BinomEquiv G d e}
  obtain ⟨d', hd'S, hd'min⟩ :=
    WellFounded.has_min (InvImage.wf Ψ wellFounded_lt) S ⟨d, BinomEquiv.refl G d⟩
  have hdd' : BinomEquiv G d d' := hd'S
  have hdichot : d' (Sum.inr v₀) = 0 ∨ ∀ w : C.supp, w.1.1 ≠ v₀ → d' (Sum.inl w.1.1) = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hinr_pos, w₀, hw₀_ne, hw₀_pos⟩ := hnot
    let T : Set C.supp := {w | w.1.1 ≠ v₀ ∧ 1 ≤ d' (Sum.inl w.1.1)}
    have hTne : T.Nonempty := ⟨w₀, hw₀_ne, Nat.pos_of_ne_zero hw₀_pos⟩
    obtain ⟨w, ⟨hw_ne, hw_inl⟩, hw_min⟩ :=
      WellFounded.has_min (InvImage.wf (fun u : C.supp ↦ H.dist u.1 x₀) wellFounded_lt) T hTne
    have hw_ne_x₀ : w.1 ≠ x₀ := fun heq ↦ hw_ne (congrArg Subtype.val heq)
    have hreach : H.Reachable w.1 x₀ := C.reachable_of_mem_supp w.2 hv₀C
    have hdist_pos : 0 < H.dist w.1 x₀ := hreach.pos_dist_of_ne hw_ne_x₀
    obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
    have hnotNil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hw_ne_x₀
    let u₁ := p.snd
    have hadj : H.Adj w.1 u₁ := p.adj_snd hnotNil
    have hu₁C : u₁ ∈ C.supp := C.mem_supp_of_adj_mem_supp w.2 hadj
    let u : C.supp := ⟨u₁, hu₁C⟩
    have hdist_lt : H.dist u.1 x₀ < H.dist w.1 x₀ := by
      have hq : H.dist u₁ x₀ ≤ p.tail.length := SimpleGraph.dist_le p.tail
      have hlen : p.tail.length + 1 = p.length := SimpleGraph.Walk.length_tail_add_one hnotNil
      change H.dist u₁ x₀ < H.dist w.1 x₀
      omega
    have hu_inr : 1 ≤ d' (Sum.inr u.1.1) := by
      by_cases huv₀ : u.1.1 = v₀
      · rw [huv₀]; exact Nat.pos_of_ne_zero hinr_pos
      · have hu_notT : u ∉ T := fun huT ↦ hw_min u huT hdist_lt
        have hu_inl_zero : d' (Sum.inl u.1.1) = 0 := by
          simp only [T, Set.mem_ofPred_eq, not_and] at hu_notT
          have := hu_notT huv₀
          omega
        have hu_col : 0 < d (Sum.inl u.1.1) + d (Sum.inr u.1.1) :=
          mem_monomialVerts_iff_add_pos.mp u.1.2
        have hcol := hdd'.colSum_eq u.1.1
        omega
    have hwu_ne : w.1.1 ≠ u.1.1 := G.ne_of_adj hadj
    let m : (V ⊕ V) →₀ ℕ :=
      d' - (Finsupp.single (Sum.inl w.1.1) 1 + Finsupp.single (Sum.inr u.1.1) 1)
    have hd'_eq : d' =
        m + Finsupp.single (Sum.inl w.1.1) 1 + Finsupp.single (Sum.inr u.1.1) 1 := by
      ext (v | v)
      · simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
        split_ifs with hv
        · subst hv; omega
        · omega
      · simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
        split_ifs with hv
        · subst hv; omega
        · omega
    let d'' : (V ⊕ V) →₀ ℕ :=
      m + Finsupp.single (Sum.inl u.1.1) 1 + Finsupp.single (Sum.inr w.1.1) 1
    have hstep : BinomStep G d' d'' := ⟨w.1.1, u.1.1, m, hadj, hd'_eq, rfl⟩
    have hd''S : d'' ∈ S := hdd'.trans hstep.binomEquiv
    have hval : ∀ z : C.supp,
        d' (Sum.inl z.1.1) + (if z = u then 1 else 0) =
          d'' (Sum.inl z.1.1) + (if z = w then 1 else 0) := by
      intro z
      have hz_eq_u : (z.1.1 = u.1.1) ↔ (z = u) :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ congrArg (fun x : C.supp ↦ x.1.1) h⟩
      have hz_eq_w : (z.1.1 = w.1.1) ↔ (z = w) :=
        ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ congrArg (fun x : C.supp ↦ x.1.1) h⟩
      have hd'_z : d' (Sum.inl z.1.1) = m (Sum.inl z.1.1) + if z = w then 1 else 0 := by
        conv_lhs => rw [hd'_eq]
        simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq,
          ↓reduceIte, add_zero, eq_comm (a := w.1.1), hz_eq_w]
      have hd''_z : d'' (Sum.inl z.1.1) = m (Sum.inl z.1.1) + if z = u then 1 else 0 := by
        simp only [d'', Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq,
          ↓reduceIte, add_zero, eq_comm (a := u.1.1), hz_eq_u]
      omega
    have hsum_eq : Ψ d' + H.dist u.1 x₀ = Ψ d'' + H.dist w.1 x₀ := by
      have h1 : (∑ z : C.supp, H.dist z.1 x₀ * (d' (Sum.inl z.1.1) + if z = u then 1 else 0)) =
          ∑ z : C.supp, H.dist z.1 x₀ * (d'' (Sum.inl z.1.1) + if z = w then 1 else 0) :=
        Finset.sum_congr rfl fun z _ ↦ by rw [hval z]
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      exact h1
    have hΨ_lt : Ψ d'' < Ψ d' := by omega
    exact hd'min d'' hd''S hΨ_lt
  refine ⟨d', hdd', hdichot, ?_⟩
  have hcol := hdd'.colSum_eq v₀
  have hxsum := hdd'.comp_xSum_eq C
  rcases hdichot with hinr0 | hall0
  · have hinl_eq : d' (Sum.inl v₀) = d (Sum.inl v₀) + d (Sum.inr v₀) := by omega
    have hle_sum : d' (Sum.inl v₀) ≤ ∑ u : C.supp, d (Sum.inl u.1.1) := by
      rw [hxsum]
      exact Finset.single_le_sum (f := fun u : C.supp ↦ d' (Sum.inl u.1.1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₀)
    omega
  · have hsum_single : (∑ u : C.supp, d' (Sum.inl u.1.1)) = d' (Sum.inl v₀) := by
      rw [Finset.sum_eq_single u₀]
      · intro w _ hne
        exact hall0 w fun hv ↦ hne (Subtype.ext (Subtype.ext hv))
      · intro hnotMem; exact False.elim (hnotMem (Finset.mem_univ u₀))
    omega

private noncomputable def swapExp {V : Type*} (d : (V ⊕ V) →₀ ℕ) : (V ⊕ V) →₀ ℕ :=
  Finsupp.domCongr (Equiv.sumComm V V) d

@[simp]
private theorem swapExp_inl {V : Type*} (d : (V ⊕ V) →₀ ℕ) (v : V) :
    swapExp d (Sum.inl v) = d (Sum.inr v) := by
  change (Finsupp.domCongr (Equiv.sumComm V V) d) (Sum.inl v) = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

@[simp]
private theorem swapExp_inr {V : Type*} (d : (V ⊕ V) →₀ ℕ) (v : V) :
    swapExp d (Sum.inr v) = d (Sum.inl v) := by
  change (Finsupp.domCongr (Equiv.sumComm V V) d) (Sum.inr v) = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

@[simp]
private theorem swapExp_single_inl {V : Type*} (v : V) (n : ℕ) :
    swapExp (Finsupp.single (Sum.inl v) n) = Finsupp.single (Sum.inr v) n := by
  classical
  ext (w | w)
  · rw [swapExp_inl, Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_of_ne (by simp)]
  · rw [swapExp_inr]
    simp only [Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq]

@[simp]
private theorem swapExp_single_inr {V : Type*} (v : V) (n : ℕ) :
    swapExp (Finsupp.single (Sum.inr v) n) = Finsupp.single (Sum.inl v) n := by
  classical
  ext (w | w)
  · rw [swapExp_inl]
    simp only [Finsupp.single_apply, Sum.inr.injEq, Sum.inl.injEq]
  · rw [swapExp_inr, Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_of_ne (by simp)]

@[simp]
private theorem swapExp_swapExp {V : Type*} (d : (V ⊕ V) →₀ ℕ) :
    swapExp (swapExp d) = d := by
  ext (v | v) <;> simp

private theorem swapExp_add {V : Type*} (d₁ d₂ : (V ⊕ V) →₀ ℕ) :
    swapExp (d₁ + d₂) = swapExp d₁ + swapExp d₂ := by
  ext (v | v) <;> simp

private theorem monomialVerts_swapExp {V : Type*} (d : (V ⊕ V) →₀ ℕ) :
    monomialVerts (swapExp d) = monomialVerts d := by
  ext v; simp [mem_monomialVerts_iff, or_comm]

private theorem BinomEquiv.swapExp {V : Type*} {G : SimpleGraph V} {d d' : (V ⊕ V) →₀ ℕ}
    (h : BinomEquiv G d d') :
    BinomEquiv G (Papers.arxiv_2608_28083.swapExp d)
      (Papers.arxiv_2608_28083.swapExp d') := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨i, j, m, hadj, rfl, rfl⟩
    refine BinomStep.binomEquiv ⟨j, i, Papers.arxiv_2608_28083.swapExp m, hadj.symm, ?_, ?_⟩
    · simp only [swapExp_add, swapExp_single_inl, swapExp_single_inr]; ac_rfl
    · simp only [swapExp_add, swapExp_single_inl, swapExp_single_inr]; ac_rfl
  | refl _ => exact BinomEquiv.refl G _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Greedy $y$-Concentration on a Connected Component**: symmetric counterpart of
`exists_binomEquiv_comp_inl_eq_min` concentrating $y$-chips at `v₀`. -/
theorem exists_binomEquiv_comp_inr_eq_min {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : (V ⊕ V) →₀ ℕ) (C : (G.induce (monomialVerts d)).ConnectedComponent) [Fintype C.supp]
    {v₀ : V} (hv₀ : v₀ ∈ monomialVerts d) (hv₀C : ⟨v₀, hv₀⟩ ∈ C.supp) :
    ∃ d' : (V ⊕ V) →₀ ℕ, BinomEquiv G d d' ∧
      (d' (Sum.inl v₀) = 0 ∨ ∀ w : C.supp, w.1.1 ≠ v₀ → d' (Sum.inr w.1.1) = 0) ∧
      d' (Sum.inr v₀) =
        min (d (Sum.inl v₀) + d (Sum.inr v₀)) (∑ u : C.supp, d (Sum.inr u.1.1)) := by
  classical
  have hmv : monomialVerts (swapExp d) = monomialVerts d := monomialVerts_swapExp d
  let eIso : G.induce (monomialVerts (swapExp d)) ≃g G.induce (monomialVerts d) :=
    { toEquiv := Equiv.subtypeEquivRight (fun x ↦ by rw [hmv])
      map_rel_iff' := Iff.rfl }
  let C' : (G.induce (monomialVerts (swapExp d))).ConnectedComponent :=
    eIso.symm.connectedComponentEquiv C
  have _ : Fintype C'.supp := Fintype.ofFinite C'.supp
  have hv₀' : v₀ ∈ monomialVerts (swapExp d) := hmv.symm ▸ hv₀
  have hv₀C' : ⟨v₀, hv₀'⟩ ∈ C'.supp := by
    have heq : (G.induce (monomialVerts d)).connectedComponentMk ⟨v₀, hv₀⟩ = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨v₀, hv₀⟩).mp hv₀C
    have hmem : (⟨v₀, hv₀'⟩ : ↥(monomialVerts (swapExp d))) = eIso.symm ⟨v₀, hv₀⟩ := rfl
    rw [hmem, SimpleGraph.ConnectedComponent.mem_supp_iff]
    dsimp only [C', SimpleGraph.Iso.connectedComponentEquiv_apply]
    change (G.induce (monomialVerts (swapExp d))).connectedComponentMk (eIso.symm ⟨v₀, hv₀⟩) =
      C.map eIso.symm.toHom
    rw [← heq, SimpleGraph.ConnectedComponent.map_mk]
    rfl
  obtain ⟨e', hde', hdichot', hmin'⟩ :=
    exists_binomEquiv_comp_inl_eq_min G (swapExp d) C' hv₀' hv₀C'
  refine ⟨swapExp e', ?_, ?_, ?_⟩
  · simpa only [swapExp_swapExp] using hde'.swapExp
  · simp only [swapExp_inl, swapExp_inr] at hdichot' ⊢
    rcases hdichot' with h0 | hall
    · exact Or.inl h0
    · right
      intro w hw
      let w' : C'.supp := (C.isoEquivSupp eIso.symm) w
      have hw'_eq : w'.1.1 = w.1.1 := rfl
      exact hall w' (hw'_eq.symm ▸ hw)
  · have hsum_eq : (∑ u' : C'.supp, swapExp d (Sum.inl u'.1.1)) =
        ∑ u : C.supp, d (Sum.inr u.1.1) := by
      symm
      refine Fintype.sum_equiv (C.isoEquivSupp eIso.symm)
        (fun u : C.supp ↦ d (Sum.inr u.1.1))
        (fun u' : C'.supp ↦ swapExp d (Sum.inl u'.1.1)) fun u ↦ ?_
      change d (Sum.inr u.1.1) = swapExp d (Sum.inl u.1.1)
      exact (swapExp_inl d u.1.1).symm
    rw [swapExp_inr, hmin', swapExp_inl, swapExp_inr, add_comm (d (Sum.inr v₀)), hsum_eq]

/-- Combinatorial diagonal $F$-threshold invariant of a finite simple graph `G`: the maximum over
`S : Finset V` of the sum over connected components `C` of `G.induce (S : Set V)` of
`max 2 (Fintype.card C.supp)`. -/
noncomputable def combThreshold {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ : Finset V).powerset.sup fun S ↦
    let _ : Fintype (G.induce (S : Set V)).ConnectedComponent := Fintype.ofFinite _
    ∑ C : (G.induce (S : Set V)).ConnectedComponent,
      let _ : Fintype C.supp := Fintype.ofFinite _
      max 2 (Fintype.card C.supp)

/-- Definitional formula for `combThreshold`. -/
theorem combThreshold_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    combThreshold G =
      (Finset.univ : Finset V).powerset.sup fun S ↦
        let _ : Fintype (G.induce (S : Set V)).ConnectedComponent := Fintype.ofFinite _
        ∑ C : (G.induce (S : Set V)).ConnectedComponent,
          let _ : Fintype C.supp := Fintype.ofFinite _
          max 2 (Fintype.card C.supp) := rfl

private theorem sum_comp_max_le_combThreshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) [Fintype (G.induce (S : Set V)).ConnectedComponent]
    (hF : ∀ C : (G.induce (S : Set V)).ConnectedComponent, Fintype C.supp) :
    (∑ C : (G.induce (S : Set V)).ConnectedComponent, max 2 (@Fintype.card C.supp (hF C))) ≤
      combThreshold G := by
  have hmem : S ∈ (Finset.univ : Finset V).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ S)
  refine le_trans ?_ (Finset.le_sup (f := fun T : Finset V ↦
    let _ : Fintype (G.induce (T : Set V)).ConnectedComponent := Fintype.ofFinite _
    ∑ C : (G.induce (T : Set V)).ConnectedComponent,
      let _ : Fintype C.supp := Fintype.ofFinite _
      max 2 (Fintype.card C.supp)) hmem)
  apply le_of_eq
  dsimp only
  let f₁ : Fintype (G.induce (S : Set V)).ConnectedComponent := inferInstance
  let f₂ : Fintype (G.induce (S : Set V)).ConnectedComponent := Fintype.ofFinite _
  have hf : f₁ = f₂ := Subsingleton.elim f₁ f₂
  subst hf
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  congr 2
  exact Subsingleton.elim (hF C) (Fintype.ofFinite C.supp)

/-- **Exact Combinatorial Formula for `diagNu`**: for every finite simple graph `G`, nontrivial
commutative ring `K`, and `1 ≤ k`, `diagNu G K k = combThreshold G * (k - 1)`. -/
theorem diagNu_eq_combThreshold_mul_pred {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k = combThreshold G * (k - 1) := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, mul_zero]
    rw [← Nat.le_zero, diagNu_le_iff G K le_rfl, zero_add, pow_one, varsBracketPow_one]
    exact le_sup_left
  · refine le_antisymm ?_ ?_
    · rw [diagNu_le_iff G K hk, varsMaximalIdeal_pow_le_iff]
      intro d hd
      by_contra hnotMem
      rw [monomial_mem_sup_binomialEdgeIdeal_iff] at hnotMem
      push Not at hnotMem
      let S : Finset V := Finset.univ.filter (· ∈ monomialVerts d)
      have hS_coe : (S : Set V) = monomialVerts d := by
        ext v; simp [S]
      let H := G.induce (monomialVerts d)
      have hdeg_eq : d.degree =
          ∑ C : H.ConnectedComponent, ∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) := by
        have h1 : d.degree = ∑ v : V, (d (Sum.inl v) + d (Sum.inr v)) := by
          rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Finset.sum_add_distrib]
        have h2 : (∑ v : V, (d (Sum.inl v) + d (Sum.inr v))) =
            ∑ x : ↥(monomialVerts d), (d (Sum.inl x.1) + d (Sum.inr x.1)) := by
          rw [← Finset.sum_filter_of_ne (p := (· ∈ monomialVerts d)) fun v _ hne ↦
              mem_monomialVerts_iff_add_pos.mpr (Nat.pos_of_ne_zero hne)]
          refine Finset.sum_bij (fun (v : V) hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        have h3 : (∑ x : ↥(monomialVerts d), (d (Sum.inl x.1) + d (Sum.inr x.1))) =
            ∑ C : H.ConnectedComponent, ∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) := by
          calc
            (∑ x : ↥(monomialVerts d), (d (Sum.inl x.1) + d (Sum.inr x.1))) =
                ∑ p : (Σ C : H.ConnectedComponent, C),
                  (d (Sum.inl p.2.1.1) + d (Sum.inr p.2.1.1)) :=
              Fintype.sum_equiv H.verticesEquivSigmaConnectedComponent _ _ (fun _ ↦ rfl)
            _ = ∑ C : H.ConnectedComponent, ∑ u : C, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) :=
              Fintype.sum_sigma (fun p : (Σ C : H.ConnectedComponent, C) ↦
                d (Sum.inl p.2.1.1) + d (Sum.inr p.2.1.1))
            _ = ∑ C : H.ConnectedComponent,
                ∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) := by
              refine Finset.sum_congr rfl fun C _ ↦ ?_
              exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ ↦ rfl)
        exact h1.trans (h2.trans h3)
      have hcomp_bound : ∀ C : H.ConnectedComponent,
          (∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1))) ≤
            max 2 (Fintype.card C.supp) * (k - 1) := by
        intro C
        by_cases hcard : Fintype.card C.supp ≤ 1
        · have hmax : max 2 (Fintype.card C.supp) = 2 := Nat.max_eq_left (by omega)
          rw [hmax]
          have hle_each : ∀ u : C.supp, d (Sum.inl u.1.1) + d (Sum.inr u.1.1) ≤ 2 * (k - 1) := by
            intro u
            have h1 := hnotMem d (BinomEquiv.refl G d) (Sum.inl u.1.1)
            have h2 := hnotMem d (BinomEquiv.refl G d) (Sum.inr u.1.1)
            omega
          calc
            (∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1))) ≤
                ∑ _u : C.supp, (2 * (k - 1)) := Finset.sum_le_sum fun u _ ↦ hle_each u
            _ = Fintype.card C.supp * (2 * (k - 1)) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ ≤ 1 * (2 * (k - 1)) := Nat.mul_le_mul_right _ hcard
            _ = 2 * (k - 1) := one_mul _
        · have hcard2 : 2 ≤ Fintype.card C.supp := by omega
          have hmax : max 2 (Fintype.card C.supp) = Fintype.card C.supp := Nat.max_eq_right hcard2
          rw [hmax]
          by_contra hgt
          have hlt_sum : (∑ _u : C.supp, (k - 1)) <
              ∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
          obtain ⟨u₀, -, hu₀_col⟩ := Finset.exists_lt_of_sum_lt hlt_sum
          have hv₀_col : k ≤ d (Sum.inl u₀.1.1) + d (Sum.inr u₀.1.1) := by omega
          have htot_ge : 2 * (k - 1) + 1 ≤
              (∑ u : C.supp, d (Sum.inl u.1.1)) + ∑ u : C.supp, d (Sum.inr u.1.1) := by
            rw [← Finset.sum_add_distrib]
            have hmul2 : 2 * (k - 1) ≤ Fintype.card C.supp * (k - 1) :=
              Nat.mul_le_mul_right (k - 1) hcard2
            omega
          by_cases hx_ge : k ≤ ∑ u : C.supp, d (Sum.inl u.1.1)
          · obtain ⟨d', hdd', -, hmin⟩ :=
              exists_binomEquiv_comp_inl_eq_min G d C u₀.1.2 u₀.2
            have hk_le : k ≤ d' (Sum.inl u₀.1.1) := by rw [hmin]; omega
            exact absurd hk_le (not_le.mpr (hnotMem d' hdd' (Sum.inl u₀.1.1)))
          · have hy_ge : k ≤ ∑ u : C.supp, d (Sum.inr u.1.1) := by omega
            obtain ⟨d', hdd', -, hmin⟩ :=
              exists_binomEquiv_comp_inr_eq_min G d C u₀.1.2 u₀.2
            have hk_le : k ≤ d' (Sum.inr u₀.1.1) := by rw [hmin]; omega
            exact absurd hk_le (not_le.mpr (hnotMem d' hdd' (Sum.inr u₀.1.1)))
      have hsum_le : d.degree ≤ (∑ C : H.ConnectedComponent, max 2 (Fintype.card C.supp)) *
          (k - 1) := by
        rw [hdeg_eq, Finset.sum_mul]
        exact Finset.sum_le_sum fun C _ ↦ hcomp_bound C
      let eIso : G.induce (S : Set V) ≃g H :=
        { toEquiv := Equiv.subtypeEquivRight (fun x ↦ by rw [hS_coe])
          map_rel_iff' := Iff.rfl }
      have hiso_sum : (∑ C : H.ConnectedComponent, max 2 (Fintype.card C.supp)) =
          ∑ C' : (G.induce (S : Set V)).ConnectedComponent, max 2 (Fintype.card C'.supp) := by
        symm
        refine Fintype.sum_equiv eIso.connectedComponentEquiv _ _ fun C' ↦ ?_
        exact congrArg (max 2) (Fintype.card_congr (C'.isoEquivSupp eIso))
      have hct_le : (∑ C : H.ConnectedComponent, max 2 (Fintype.card C.supp)) ≤
          combThreshold G := by
        rw [hiso_sum]
        exact sum_comp_max_le_combThreshold G S (fun _ ↦ inferInstance)
      have hdeg_le : d.degree ≤ combThreshold G * (k - 1) :=
        hsum_le.trans (Nat.mul_le_mul_right (k - 1) hct_le)
      omega
    · rw [combThreshold_def]
      suffices ∀ S ∈ (Finset.univ : Finset V).powerset,
          (let _ : Fintype (G.induce (S : Set V)).ConnectedComponent := Fintype.ofFinite _
           ∑ C : (G.induce (S : Set V)).ConnectedComponent,
             let _ : Fintype C.supp := Fintype.ofFinite _
             max 2 (Fintype.card C.supp)) * (k - 1) ≤ diagNu G K k by
        have hsup : ((Finset.univ : Finset V).powerset.sup fun S ↦
            let _ : Fintype (G.induce (S : Set V)).ConnectedComponent := Fintype.ofFinite _
            ∑ C : (G.induce (S : Set V)).ConnectedComponent,
              let _ : Fintype C.supp := Fintype.ofFinite _
              max 2 (Fintype.card C.supp)) ≤ diagNu G K k / (k - 1) := by
          refine Finset.sup_le fun S hS ↦ ?_
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (this S hS)
        exact (Nat.le_div_iff_mul_le (by omega)).mp hsup
      intro S _
      let H := G.induce (S : Set V)
      have hsum_eq_inst :
          (let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
           ∑ C : H.ConnectedComponent,
             let _ : Fintype C.supp := Fintype.ofFinite _
             max 2 (Fintype.card C.supp)) =
            ∑ C : H.ConnectedComponent, max 2 (Fintype.card C.supp) := by
        dsimp only
        let f₁ : Fintype H.ConnectedComponent := inferInstance
        let f₂ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hsum1 : (@Finset.sum H.ConnectedComponent ℕ _
              (@Finset.univ H.ConnectedComponent f₂)
              (fun C ↦ max 2 (@Fintype.card C.supp (Fintype.ofFinite C.supp)))) =
            (@Finset.sum H.ConnectedComponent ℕ _
              (@Finset.univ H.ConnectedComponent f₂)
              (fun C ↦ max 2 (Fintype.card C.supp))) := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          exact congrArg (max 2) (@Fintype.card_congr C.supp C.supp
            (Fintype.ofFinite C.supp) inferInstance (Equiv.refl C.supp))
        have hsum2 : (@Finset.sum H.ConnectedComponent ℕ _
              (@Finset.univ H.ConnectedComponent f₂)
              (fun C ↦ max 2 (Fintype.card C.supp))) =
            (@Finset.sum H.ConnectedComponent ℕ _
              (@Finset.univ H.ConnectedComponent f₁)
              (fun C ↦ max 2 (Fintype.card C.supp))) :=
          @Fintype.sum_equiv H.ConnectedComponent H.ConnectedComponent ℕ f₂ f₁ _
            (Equiv.refl H.ConnectedComponent) _ _ (fun _ ↦ rfl)
        exact hsum1.trans hsum2
      rw [hsum_eq_inst]
      let isoPred : V → Prop := fun v ↦ v ∈ S ∧ ∀ w ∈ S, ¬ G.Adj v w
      let d : (V ⊕ V) →₀ ℕ := exponentOfMatrix (Matrix.of
        ![fun v ↦ if v ∈ S then k - 1 else 0,
          fun v ↦ if isoPred v then k - 1 else 0])
      have hd_inl : ∀ v : V, d (Sum.inl v) = if v ∈ S then k - 1 else 0 := fun _ ↦ rfl
      have hd_inr : ∀ v : V, d (Sum.inr v) = if isoPred v then k - 1 else 0 := fun _ ↦ rfl
      have hk1 : 1 ≤ k - 1 := by omega
      have hmv_d : monomialVerts d = (S : Set V) := by
        ext v
        simp only [mem_monomialVerts_iff_add_pos, hd_inl, hd_inr, isoPred, Finset.mem_coe]
        by_cases hv : v ∈ S
        · by_cases hiso : ∀ w ∈ S, ¬ G.Adj v w
          · simp only [hv, ↓reduceIte, iff_true]; omega
          · simp only [hv, hiso, and_false, ↓reduceIte, add_zero, iff_true]; omega
        · simp [hv]
      have hdeg_d : d.degree =
          (∑ C : H.ConnectedComponent, max 2 (Fintype.card C.supp)) * (k - 1) := by
        have h1 : d.degree = ∑ v : V, (d (Sum.inl v) + d (Sum.inr v)) := by
          rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Finset.sum_add_distrib]
        have h2 : (∑ v : V, (d (Sum.inl v) + d (Sum.inr v))) =
            ∑ x : ↥(S : Set V), (d (Sum.inl x.1) + d (Sum.inr x.1)) := by
          rw [← Finset.sum_filter_of_ne (p := (· ∈ S)) fun v _ hne ↦ by
              by_contra hvS
              have hniso : ¬ isoPred v := fun h ↦ hvS h.1
              simp [hd_inl, hd_inr, hvS, hniso] at hne,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_bij (fun (v : V) hv ↦ ⟨v, Finset.mem_coe.mpr hv⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun x _ ↦ ⟨x.1, Finset.mem_coe.mp x.2, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        have h3 : (∑ x : ↥(S : Set V), (d (Sum.inl x.1) + d (Sum.inr x.1))) =
            ∑ C : H.ConnectedComponent, ∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) := by
          calc
            (∑ x : ↥(S : Set V), (d (Sum.inl x.1) + d (Sum.inr x.1))) =
                ∑ p : (Σ C : H.ConnectedComponent, C),
                  (d (Sum.inl p.2.1.1) + d (Sum.inr p.2.1.1)) :=
              Fintype.sum_equiv H.verticesEquivSigmaConnectedComponent _ _ (fun _ ↦ rfl)
            _ = ∑ C : H.ConnectedComponent, ∑ u : C, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) :=
              Fintype.sum_sigma (fun p : (Σ C : H.ConnectedComponent, C) ↦
                d (Sum.inl p.2.1.1) + d (Sum.inr p.2.1.1))
            _ = ∑ C : H.ConnectedComponent,
                ∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1)) := by
              refine Finset.sum_congr rfl fun C _ ↦ ?_
              exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ ↦ rfl)
        rw [h1, h2, h3, Finset.sum_mul]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
        by_cases hcard : Fintype.card C.supp ≤ 1
        · have hsub : Subsingleton C.supp := Fintype.card_le_one_iff_subsingleton.mp hcard
          have hiso_x₀ : isoPred x₀.1 := by
            refine ⟨x₀.2, fun w hw hadj ↦ ?_⟩
            have hwC : (⟨w, hw⟩ : ↥(S : Set V)) ∈ C.supp :=
              C.mem_supp_of_adj_mem_supp hx₀ hadj
            have heq : (⟨⟨w, hw⟩, hwC⟩ : C.supp) = ⟨x₀, hx₀⟩ := Subsingleton.elim _ _
            have hval : w = x₀.1 := congrArg (fun u : C.supp ↦ u.1.1) heq
            exact G.ne_of_adj hadj hval.symm
          rw [Nat.max_eq_left (by omega : Fintype.card C.supp ≤ 2),
            Finset.sum_eq_single ⟨x₀, hx₀⟩]
          · simp only [hd_inl, hd_inr, Finset.mem_coe.mp x₀.2, hiso_x₀, ↓reduceIte]
            ring
          · intro u _ hne; exact False.elim (hne (Subsingleton.elim u ⟨x₀, hx₀⟩))
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · have hcard2 : 2 ≤ Fintype.card C.supp := by omega
          rw [Nat.max_eq_right hcard2]
          have hnoniso : ∀ u : C.supp, ¬ isoPred u.1.1 := by
            intro u ⟨_, hno⟩
            have hnt : Nontrivial C.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            obtain ⟨v, hvu⟩ := exists_ne u
            have hreach : C.toSimpleGraph.Reachable u v :=
              C.connected_toSimpleGraph.preconnected u v
            obtain ⟨p⟩ := hreach
            have hnotNil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hvu.symm
            have hadj : C.toSimpleGraph.Adj u p.snd := p.adj_snd hnotNil
            exact hno p.snd.1.1 p.snd.1.2 hadj
          calc
            (∑ u : C.supp, (d (Sum.inl u.1.1) + d (Sum.inr u.1.1))) =
                ∑ _u : C.supp, (k - 1) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              simp [hd_inl, hd_inr, Finset.mem_coe.mp u.1.2, hnoniso u]
            _ = Fintype.card C.supp * (k - 1) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [le_diagNu_iff G K hk, varsMaximalIdeal_pow_le_iff]
      push Not
      refine ⟨d, hdeg_d.ge, ?_⟩
      rw [monomial_mem_sup_binomialEdgeIdeal_iff]
      rintro ⟨d', hdd', z, hz⟩
      rcases z with v | v
      · by_cases hvS : v ∈ S
        · by_cases hiso : isoPred v
          · have hiso_mv : ∀ w ∈ monomialVerts d, ¬ G.Adj v w := by
              rw [hmv_d]; exact hiso.2
            have heq := (hdd'.apply_eq_of_isolated hiso_mv).1
            rw [heq, hd_inl, ite_eq_left hvS] at hz
            omega
          · have hcol := hdd'.colSum_eq v
            simp only [hd_inl, hd_inr, hvS, hiso, ↓reduceIte] at hcol
            omega
        · have hcol := hdd'.colSum_eq v
          have hniso : ¬ isoPred v := fun h ↦ hvS h.1
          simp only [hd_inl, hd_inr, hvS, hniso, ↓reduceIte] at hcol
          omega
      · by_cases hvS : v ∈ S
        · by_cases hiso : isoPred v
          · have hiso_mv : ∀ w ∈ monomialVerts d, ¬ G.Adj v w := by
              rw [hmv_d]; exact hiso.2
            have heq := (hdd'.apply_eq_of_isolated hiso_mv).2
            rw [heq, hd_inr, ite_eq_left hiso] at hz
            omega
          · have hcol := hdd'.colSum_eq v
            simp only [hd_inl, hd_inr, hvS, hiso, ↓reduceIte] at hcol
            omega
        · have hcol := hdd'.colSum_eq v
          have hniso : ¬ isoPred v := fun h ↦ hvS h.1
          simp only [hd_inl, hd_inr, hvS, hniso, ↓reduceIte] at hcol
          omega

/-- **Exact Combinatorial Formula for `diagFThreshold`**: for every finite simple graph `G` and
every nontrivial commutative ring `K`, `diagFThreshold G K = combThreshold G`. -/
theorem diagFThreshold_eq_combThreshold {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] :
    diagFThreshold G K = (combThreshold G : ℝ) :=
  diagFThreshold_eq_of_diagNu_eq G K (fun hk ↦ diagNu_eq_combThreshold_mul_pred G K hk)

/-- **Integrality of `diagFThreshold`**: for every finite simple graph `G` and nontrivial
commutative ring `K`, `diagFThreshold G K` is a natural number. -/
theorem exists_nat_diagFThreshold {V : Type*} [Finite V] (G : SimpleGraph V) (K : Type*)
    [CommRing K] [Nontrivial K] :
    ∃ c : ℕ, diagFThreshold G K = (c : ℝ) := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨combThreshold G, diagFThreshold_eq_combThreshold G K⟩

end ComponentChipTransfer

end Papers.arxiv_2608_28083
