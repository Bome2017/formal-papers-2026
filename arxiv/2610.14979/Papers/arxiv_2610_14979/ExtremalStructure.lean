module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junran Yu, Gregory Gutin, Hong-Jian Lai,
   Xiaoyan Zhang, "Sharp bounds and extremal structure of minimally strongly $k$-connected
   digraphs", arXiv:2610.14979, https://arxiv.org/abs/2610.14979v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14979.Preliminaries
public import Papers.arxiv_2610_14979.Sharpness
public import Papers.arxiv_2610_14979.SizeBound

/-!
# Extremal Uniqueness Characterization for $n \ge 3k$

This module formalizes the extremal uniqueness characterization and sharpness of the order threshold
$3k$ from Section 4 of Yu, Gutin, Lai, and Zhang (`arXiv:2610.14979v1`):

1. **Structural reconstruction (`iso_completeBipartiteGraph_of_core_eq`)**: whenever a loopless
   minimally $k$-vertex-strong digraph $D$ satisfies
   $r = s = p = k$ and $h = q = 0$, the heavy sets coincide ($R = C$), the minimum-degree sets
   coincide ($X = Y$), both $R$ and $X$ are independent, every vertex in $X$ has out-neighborhood
   and in-neighborhood equal to $R$, and $D \cong \overleftrightarrow{K}_{k, n - k}$.
2. **Case analysis for $k \ge 3$**: using the master arc-counting identity, Mader's heavy
   bipartite forest bound, the global charging inequality $\lambda h \le \delta_+ + \delta_-$,
   same-endpoint fragment disjointness, and a vertex-cut separation argument, we rule out
   $r + s > 2k + 2$, $r < k$ or $s < k$, and $(r, s) \in \{(k, k + 1), (k + 1, k), (k, k + 2),
   (k + 2, k), (k + 1, k + 1)\}$, leaving only $(r, s) = (k, k)$.
3. **Case analysis for $k = 2$**: using an outdegree sum bound to force $r, s \ge 2$ and the
   degree-$2$ fragment bounds $h \le \delta_-, \delta_+$, we deduce $r = s = p = 2$ and $h = q = 0$.
4. **Sharpness at order $3k - 1$**: $J_{k, 2k}$ has order $3k - 1$ and $2k(2k - 1)$ arcs while not
   being isomorphic to $\overleftrightarrow{K}_{k, 2k - 1}$.

## Main declarations

- `iso_completeBipartiteGraph_of_core_eq`
- `iso_completeBipartiteGraph_of_arcCount_eq`
- `arcCount_eq_iff_iso_completeBipartiteGraph`
- `exists_minimallyStrong_eq_bound_not_iso_completeBipartiteGraph`
- `theorem_sharp_equality`
- `mader_conjecture`

## Source correspondence

- `mader_revise.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14979

open Finset Function Relation

section ReconstructionAndDuality

private lemma nonempty_iso_completeBipartiteGraph_of_reverse {V : Type*} [Fintype V] {D : Digraph V}
    {k : ℕ}
    (h : Nonempty
      (D.reverse.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))) :
    Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
  rcases h with ⟨φ⟩
  refine ⟨{ toEquiv := φ.toEquiv, map_rel_iff' := ?_ }⟩
  intro x y
  have hrev : (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))).Adj
      (φ y) (φ x) ↔ D.Adj x y := φ.map_rel_iff
  have hsymm : ∀ a b : Fin k ⊕ Fin (Fintype.card V - k),
      (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))).Adj a b ↔
        (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))).Adj b a := by
    rintro (a | b) (c | d) <;> simp
  exact (hsymm (φ x) (φ y)).trans hrev

private lemma master_eq_of_arcCount_eq {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hmin : D.IsMinimallyStrong k)
    (hn : 3 * k ≤ Fintype.card V) (harc : D.arcCount = 2 * k * (Fintype.card V - k)) :
    k * (outHeavyCount D k + inHeavyCount D k) + lightArcCount D k =
      2 * k * k + heavyArcCount D k := by
  have hm := master_arcCount_eq_nat hloop hmin.1
  rw [harc] at hm
  have hkn : k ≤ Fintype.card V := by omega
  have hsplit : 2 * k * (Fintype.card V - k) + 2 * k * k = 2 * k * Fintype.card V := by
    calc 2 * k * (Fintype.card V - k) + 2 * k * k
        = 2 * k * ((Fintype.card V - k) + k) := by ring
      _ = 2 * k * Fintype.card V := by rw [Nat.sub_add_cancel hkn]
  omega

/-- Structural reconstruction: if `D` is loopless and minimally `k`-vertex-strong with
`r = s = p = k` and `h = q = 0`, then `D` is isomorphic to the complete bidirected bipartite
digraph `Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`. -/
theorem iso_completeBipartiteGraph_of_core_eq {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hmin : D.IsMinimallyStrong k)
    (hr : outHeavyCount D k = k) (hs : inHeavyCount D k = k)
    (hp : biHeavyCount D k = k) (hh : heavyArcCount D k = 0) (hq : lightArcCount D k = 0) :
    Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
  classical
  let R := outHeavySet D k
  let C := inHeavySet D k
  let X := outMinSet D k
  let Y := inMinSet D k
  have hRC_R : R ∩ C = R :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by dsimp only [R, C]; rw [← biHeavyCount_def, ← outHeavyCount_def]; omega)
      (Set.toFinite _)
  have hRC_C : R ∩ C = C :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by dsimp only [R, C]; rw [← biHeavyCount_def, ← inHeavyCount_def]; omega)
      (Set.toFinite _)
  have hRC : R = C := hRC_R.symm.trans hRC_C
  have hXR_un : X ∪ R = Set.univ := outMinSet_union_outHeavySet_of_isVertexStrong hloop hmin.1
  have hYC_un : Y ∪ C = Set.univ := inMinSet_union_inHeavySet_of_isVertexStrong hloop hmin.1
  have hdisj_XR : Disjoint X R := disjoint_outMinSet_outHeavySet D k
  have hdisj_YC : Disjoint Y C := disjoint_inMinSet_inHeavySet D k
  have hXY : X = Y := by
    ext v
    have hv1 : v ∈ X ∪ R := hXR_un ▸ Set.mem_univ v
    have hv2 : v ∈ Y ∪ C := hYC_un ▸ Set.mem_univ v
    simp only [Set.mem_union] at hv1 hv2
    have hd1 : v ∈ X → v ∈ R → False := fun hx hr' ↦ Set.disjoint_left.mp hdisj_XR hx hr'
    have hd2 : v ∈ Y → v ∈ C → False := fun hy hc' ↦ Set.disjoint_left.mp hdisj_YC hy hc'
    rw [hRC] at hv1 hd1
    tauto
  have hheavy_empty : D.heavyArcSet k = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (by rw [← heavyArcCount_def, hh])
  have hno_RR : ∀ u ∈ R, ∀ v ∈ R, ¬ D.Adj u v := by
    intro u hu v hv hadj
    have hvC : v ∈ C := hRC ▸ hv
    have hm : (u, v) ∈ D.heavyArcSet k := ⟨hadj, hu, hvC⟩
    rw [hheavy_empty] at hm; exact hm
  have hlight_empty : D.arcSetBetween X Y = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (by
      dsimp only [X, Y]
      rw [← Digraph.setArcCountBetween_def, ← lightArcCount_def, hq])
  have hno_XX : ∀ x ∈ X, ∀ y ∈ X, ¬ D.Adj x y := by
    intro x hx y hy hadj
    have hyY : y ∈ Y := hXY ▸ hy
    have hm : (x, y) ∈ D.arcSetBetween X Y := ⟨hx, hyY, hadj⟩
    rw [hlight_empty] at hm; exact hm
  have hout_eq_R : ∀ x ∈ X, D.outNeighborSet x = R := by
    intro x hx
    have hsub : D.outNeighborSet x ⊆ R := fun w hxw ↦ by
      rcases (hXR_un ▸ Set.mem_univ w : w ∈ X ∪ R) with hwX | hwR
      · exact (hno_XX x hx w hwX hxw).elim
      · exact hwR
    exact Set.eq_of_subset_of_ncard_le hsub
      (by dsimp only [R]; rw [← Digraph.outDegree_def, hx, ← outHeavyCount_def, hr])
      (Set.toFinite _)
  have hin_eq_R : ∀ x ∈ X, D.inNeighborSet x = R := by
    intro x hx
    have hsub : D.inNeighborSet x ⊆ R := fun w hwx ↦ by
      rcases (hXR_un ▸ Set.mem_univ w : w ∈ X ∪ R) with hwX | hwR
      · exact (hno_XX w hwX x hx hwx).elim
      · exact hwR
    have hxY : x ∈ Y := hXY ▸ hx
    exact Set.eq_of_subset_of_ncard_le hsub
      (by dsimp only [R]; rw [← Digraph.inDegree_def, hxY, ← outHeavyCount_def, hr])
      (Set.toFinite _)
  have hX_ncard : X.ncard = Fintype.card V - k := by
    have hsum := ncard_outMinSet_add_outHeavyCount hloop hmin.1
    change X.ncard + outHeavyCount D k = Fintype.card V at hsum
    omega
  let eR : ↑R ≃ Fin k := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    dsimp only [R]; rw [← outHeavyCount_def, hr])
  let eX : ↑X ≃ Fin (Fintype.card V - k) := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hX_ncard)
  have hnotR_memX : ∀ {v : V}, v ∉ R → v ∈ X := fun {v} hvR ↦
    (hXR_un ▸ Set.mem_univ v : v ∈ X ∪ R).resolve_right hvR
  refine ⟨{
    toFun := fun v ↦ if hv : v ∈ R then .inl (eR ⟨v, hv⟩) else .inr (eX ⟨v, hnotR_memX hv⟩)
    invFun := fun z ↦ match z with
      | .inl i => (eR.symm i).1
      | .inr j => (eX.symm j).1
    left_inv := fun v ↦ by
      by_cases hv : v ∈ R <;> simp [hv]
    right_inv := fun z ↦ by
      rcases z with i | j
      · simp [(eR.symm i).2]
      · have hnotR : (eX.symm j).1 ∉ R := Set.disjoint_left.mp hdisj_XR (eX.symm j).2
        simp [hnotR]
    map_rel_iff' := by
      intro u v
      dsimp only [Equiv.coe_fn_mk]
      by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
      · simp only [hu, hv, ↓reduceDIte, Digraph.completeBipartiteGraph, Sum.isLeft_inl,
          Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self, false_iff]
        exact hno_RR u hu v hv
      · simp only [hu, hv, ↓reduceDIte, Digraph.completeBipartiteGraph, Sum.isLeft_inl,
          Sum.isRight_inr, and_self, true_or, true_iff]
        exact (hin_eq_R v (hnotR_memX hv)).symm.subset hu
      · simp only [hu, hv, ↓reduceDIte, Digraph.completeBipartiteGraph, Sum.isLeft_inr,
          Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl, Bool.false_eq_true, and_self,
          false_or, true_iff]
        exact (hout_eq_R u (hnotR_memX hu)).symm.subset hv
      · simp only [hu, hv, ↓reduceDIte, Digraph.completeBipartiteGraph, Sum.isLeft_inr,
          Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, false_iff]
        exact hno_XX u (hnotR_memX hu) v (hnotR_memX hv)
  }⟩

end ReconstructionAndDuality

section PureArithmeticBounds

private lemma arith_case1 {k n r s p h q δp δm : ℤ}
    (hk : 3 ≤ k) (hn : 3 * k ≤ n) (hs : s < k) (hrs : r ≤ s)
    (hp0 : 0 ≤ p) (hpr : p ≤ r) (hδm : 0 ≤ δm)
    (hmast : k * (r + s) + q = 2 * k * k + h)
    (hpos : δp = q + (n - r) * (s - k) - (s - p))
    (hneg : δm = q + (n - s) * (r - k) - (r - p))
    (hcharge : (n - k + 1 - r - s + p) * h ≤ δp + δm) : False := by
  let a : ℤ := k - r
  let b : ℤ := k - s
  let x : ℤ := a - b
  let d : ℤ := n - (3 * k - 2)
  let G : ℤ := a * (n - s) + (r - p) - k * (a + b)
  let lam : ℤ := n - k + 1 - r - s + p
  have hid_G : k * (r + s) + q - 2 * k * k =
      ((k - r) * (n - s) + (r - p) - k * ((k - r) + (k - s))) +
        (q + (n - s) * (r - k) - (r - p)) := by ring
  have hG_eq : h = G + δm := by dsimp [G, a, b]; linarith [hmast, hneg, hid_G]
  have hG_id : G = b * (b + d - 3) + x * (b + d + k - 3) + (k - p) := by
    dsimp [G, x, a, b, d]; ring
  have hb1 : 1 ≤ b * (b + d - 2) := by
    have : 0 ≤ (b - 1) * (b + d - 2) := mul_nonneg (by dsimp [b]; omega) (by dsimp [b, d]; omega)
    dsimp [b, d] at this ⊢; linarith
  have hx1 : k * x ≤ x * (b + d + k - 2) := by
    have : x * k ≤ x * (b + d + k - 2) :=
      mul_le_mul_of_nonneg_left (by dsimp [b, d]; omega) (by dsimp [x, a, b]; omega)
    linarith
  have hG_ge : k * x + 1 ≤ G := by
    have hkp : b + x ≤ k - p := by dsimp [x, a, b]; omega
    linarith [hG_id, hb1, hx1, hkp]
  have hdef : δp + δm = 2 * δm + x * (n - k - 1) := by
    have hid : (q + (n - r) * (s - k) - (s - p)) - (q + (n - s) * (r - k) - (r - p)) =
        ((k - r) - (k - s)) * (n - k - 1) := by ring
    dsimp [x, a, b]; linarith [hpos, hneg, hid]
  have hlam3 : 3 ≤ lam := by dsimp [lam]; omega
  have hklam : n - k - 1 < k * lam := by
    have hpos_kd : 0 < (k - 1) * (d - 1) + 2 := by
      have := mul_nonneg (show 0 ≤ k - 1 by omega) (show 0 ≤ d - 1 by dsimp [d]; omega)
      linarith
    have hmul_lam : k * (d + 1) ≤ k * lam :=
      mul_le_mul_of_nonneg_left (by dsimp [lam, d]; omega) (by omega)
    have hid_kd : k * (d + 1) - (n - k - 1) = (k - 1) * (d - 1) + 2 := by dsimp [d]; ring
    linarith
  have h1 : lam * (k * x + 1 + δm) ≤ lam * h :=
    mul_le_mul_of_nonneg_left (by linarith [hG_eq, hG_ge]) (by omega)
  have h2 : x * (n - k - 1) ≤ lam * (k * x) := by
    have : x * (n - k - 1) ≤ x * (k * lam) :=
      mul_le_mul_of_nonneg_left (le_of_lt hklam) (by dsimp [x, a, b]; omega)
    linarith
  have h3 : 2 * δm ≤ lam * δm := mul_le_mul_of_nonneg_right (by omega) hδm
  have h4 : lam * (k * x + 1 + δm) = lam * (k * x) + lam + lam * δm := by ring
  linarith

private lemma arith_case2_a_eq_one {k n r s p h q δm : ℤ}
    (hk : 3 ≤ k) (hn : 3 * k ≤ n) (hr0 : 0 < r) (hr : r < k) (hs : k ≤ s)
    (hsum : r + s ≤ 2 * k + 2) (hpr : p ≤ r) (hδm : 0 ≤ δm)
    (hmast : k * (r + s) + q = 2 * k * k + h)
    (hneg : δm = q + (n - s) * (r - k) - (r - p))
    (hforest : h + 1 ≤ r + s) : r = k - 1 ∧ (s = k ∨ s = k + 1) := by
  let a : ℤ := k - r
  let c : ℤ := s - k
  have hq_id : q = δm + a * (n - s) + (r - p) := by dsimp [a]; rw [hneg]; ring
  have hq_mul : a * (2 * k - c) ≤ a * (n - s) :=
    mul_le_mul_of_nonneg_left (by dsimp [c]; omega) (by dsimp [a]; omega)
  have hq_ge : a * (2 * k - c) ≤ q := by linarith
  have hh_id : a * (2 * k - c) + k * (r + s - 2 * k) = a * k + c * (k - a) := by
    dsimp [a, c]; ring
  have hh_ge : a * k + c * (k - a) ≤ h := by linarith [hmast, hq_ge, hh_id]
  have hac_id : a * k + c * (k - a - 1) + a - (2 * k - 1) =
      (a * k + c * (k - a) + 1) - (r + s) := by dsimp [a, c]; ring
  have hac : a * k + c * (k - a - 1) + a ≤ 2 * k - 1 := by linarith
  have ha_eq1 : a = 1 := by
    by_contra hne
    have h1 : 2 * k ≤ a * k := mul_le_mul_of_nonneg_right (by dsimp [a]; omega) (by omega)
    have h2 : 0 ≤ c * (k - a - 1) := mul_nonneg (by dsimp [c]; omega) (by dsimp [a]; omega)
    dsimp [a] at h1 hac ⊢; linarith
  have hc_le1 : c ≤ 1 := by
    by_contra hc2
    have hmul : 2 * (k - 2) ≤ c * (k - 2) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hid : a * k + c * (k - a - 1) + a = k + 1 + c * (k - 2) := by rw [ha_eq1]; ring
    linarith
  dsimp [a, c] at ha_eq1 hc_le1; omega

private lemma arith_case2_not {k n r s p h q δp δm : ℤ}
    (hk : 3 ≤ k) (hn : 3 * k ≤ n) (hr0 : 0 < r) (hr : r < k) (hs : k ≤ s)
    (hsum : r + s ≤ 2 * k + 2) (hpr : p ≤ r) (hδm : 0 ≤ δm)
    (hmast : k * (r + s) + q = 2 * k * k + h)
    (hpos : δp = q + (n - r) * (s - k) - (s - p))
    (hneg : δm = q + (n - s) * (r - k) - (r - p))
    (hforest : h + 1 ≤ r + s)
    (hcharge : (n - k + 1 - r - s + p) * h ≤ δp + δm) : False := by
  rcases arith_case2_a_eq_one hk hn hr0 hr hs hsum hpr hδm hmast hneg hforest with
    ⟨hr1, hs0 | hs1⟩
  · rw [hr1, hs0] at hmast hpos hneg
    ring_nf at hmast hpos hneg
    have hlam_eq : n - k + 1 - r - s + p = n - 3 * k + 2 + p := by rw [hr1, hs0]; omega
    rw [hlam_eq] at hcharge
    have hlam2 : 2 ≤ n - 3 * k + 2 + p := by omega
    have hh_pos : 0 < h := by omega
    have hdef_lt : δp + δm < 2 * h := by omega
    have hmul : 2 * h ≤ (n - 3 * k + 2 + p) * h :=
      mul_le_mul_of_nonneg_right hlam2 (by omega)
    linarith
  · rw [hr1, hs1] at hmast hpos hneg hforest
    ring_nf at hmast hpos hneg hforest
    have hk_eq : n - k + 1 - r - s + p = k := by rw [hr1, hs1]; omega
    have hh_eq : h = 2 * k - 1 := by omega
    have hdef_eq : δp + δm = 4 * k - 2 := by omega
    rw [hk_eq, hh_eq, hdef_eq] at hcharge
    have hnonneg : 0 ≤ (k - 3) * (2 * k - 1) := mul_nonneg (by omega) (by omega)
    have hid : k * (2 * k - 1) - (4 * k - 2) = (k - 3) * (2 * k - 1) + (2 * k - 1) := by ring
    linarith

private lemma arith_subcase_3_1_ne {k n p h q δp δm : ℤ}
    (hk : 3 ≤ k) (hn : 3 * k ≤ n) (hp0 : 0 ≤ p) (hpk : p ≤ k) (hδm : 0 ≤ δm)
    (hmast : k * (k + k) + q = 2 * k * k + h)
    (hpos : δp = q + (n - k) * (k - k) - (k - p))
    (hneg : δm = q + (n - k) * (k - k) - (k - p))
    (hforest_or : p = k ∨ h + 1 ≤ k + k)
    (hcharge : (n - k + 1 - k - k + p) * h ≤ δp + δm) : p = k ∧ h = 0 ∧ q = 0 := by
  ring_nf at hmast hpos hneg hcharge
  by_cases htp0 : n - 3 * k + p = 0
  · exfalso
    have hn_eq : n = 3 * k := by omega
    have hp_eq : p = 0 := by omega
    rw [hn_eq] at hcharge
    rw [hp_eq] at hcharge hneg hpos
    ring_nf at hcharge hneg hpos
    rcases hforest_or with rfl | hf
    · omega
    · omega
  · have htp1 : 1 ≤ n - 3 * k + p := by omega
    have h1 : 0 ≤ (n - 3 * k + 1 + p) * (k - p) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (n - 3 * k - 1 + p) * δm := mul_nonneg (by omega) hδm
    have hid : (n - 3 * k + 1 + p) * h - (δp + δm) =
        (n - 3 * k + 1 + p) * (k - p) + (n - 3 * k - 1 + p) * δm := by
      have hq : h = k - p + δm := by omega
      rw [hq, hpos, hneg]; ring
    have hkp0 : (n - 3 * k + 1 + p) * (k - p) = 0 := by linarith
    have hpk' : p = k := by
      rcases mul_eq_zero.mp hkp0 with h0 | h0 <;> omega
    have hδ0 : δm = 0 := by
      have hδm_mul : (n - 3 * k - 1 + p) * δm = 0 := by linarith
      rcases mul_eq_zero.mp hδm_mul with h0 | h0 <;> omega
    refine ⟨hpk', by omega, by omega⟩

private lemma arith_subcase_3_2_small {k n p h q δp δm : ℤ}
    (hk : 3 ≤ k) (hn : 3 * k ≤ n) (hp0 : 0 ≤ p) (hpk : p ≤ k) (hδm : 0 ≤ δm)
    (hmast : k * (k + (k + 1)) + q = 2 * k * k + h)
    (hpos : δp = q + (n - k) * (k + 1 - k) - (k + 1 - p))
    (hneg : δm = q + (n - (k + 1)) * (k - k) - (k - p))
    (hforest : h + 1 ≤ k + (k + 1))
    (hcharge : (n - k + 1 - k - (k + 1) + p) * h ≤ δp + δm) :
    (n = 3 * k ∧ p = 0 ∧ h = 2 * k ∧ δp + δm = 2 * k - 1) ∨
    (n = 3 * k + 1 ∧ p = 0 ∧ h = 2 * k ∧ δp + δm = 2 * k) ∨
    (n = 3 * k ∧ p = 1 ∧ 0 ≤ δm ∧ δm ≤ 1 ∧ h = 2 * k - 1 + δm ∧ δp + δm = h + δm) := by
  ring_nf at hmast hpos hneg hforest hcharge
  have htp : n - 3 * k + p ≤ 1 := by
    by_contra hgt
    have h1 : 0 < (2 * k - p - 1) * (n - 3 * k + p - 1) := by
      have : 1 * 1 ≤ (2 * k - p - 1) * (n - 3 * k + p - 1) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      linarith
    have h2 : 0 ≤ (n - 3 * k + p - 2) * δm := mul_nonneg (by omega) hδm
    have hid : (n - 3 * k + p) * h - (δp + δm) =
        (2 * k - p - 1) * (n - 3 * k + p - 1) + (n - 3 * k + p - 2) * δm := by
      have hh : h = 2 * k - p + δm := by omega
      rw [hh, hpos, hneg]; ring
    linarith
  rcases (show (n = 3 * k ∧ p = 0) ∨ (n = 3 * k + 1 ∧ p = 0) ∨ (n = 3 * k ∧ p = 1) by omega) with
    ⟨hn0, hp0'⟩ | ⟨hn1, hp0'⟩ | ⟨hn0, hp1'⟩
  · left; refine ⟨hn0, hp0', by omega, by omega⟩
  · right; left; refine ⟨hn1, hp0', by omega, by omega⟩
  · right; right; refine ⟨hn0, hp1', hδm, by omega, by omega, by omega⟩

private lemma arith_subcase_3_3 {k n p h q δp δm : ℤ}
    (hk : 3 ≤ k) (hn : 3 * k ≤ n) (hq0 : 0 ≤ q) (hδm : 0 ≤ δm)
    (hmast : k * (k + (k + 2)) + q = 2 * k * k + h)
    (hpos : δp = q + (n - k) * (k + 2 - k) - (k + 2 - p))
    (hneg : δm = q + (n - (k + 2)) * (k - k) - (k - p))
    (hforest : h + 1 ≤ k + (k + 2))
    (hcharge : (n - k + 1 - k - (k + 2) + p) * h ≤ δp + δm) :
    k = 3 ∧ n = 9 ∧ p = 2 ∧ q = 1 ∧ h = 7 ∧ δp = 10 ∧ δm = 0 := by
  ring_nf at hmast hpos hneg hforest
  let lam : ℤ := n - k + 1 - k - (k + 2) + p
  have hlam1 : 1 ≤ lam := by dsimp [lam]; omega
  have hlam_le1 : lam ≤ 1 := by
    by_contra hlam2
    have hmul : 2 * (2 * k + q - 2) ≤ lam * (2 * k + q - 2) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hlt : 2 * k + 2 * q < lam * (2 * k + q - 2) := by linarith
    have hid : lam * h - (δp + δm) = lam * (2 * k + q - 2) - (2 * k + 2 * q) := by
      have hh : h = 2 * k + q := by omega
      rw [hh, hpos, hneg]; dsimp [lam]; ring
    change lam * h ≤ δp + δm at hcharge
    linarith
  have hk3 : k = 3 := by dsimp [lam] at hlam_le1 ⊢; omega
  refine ⟨hk3, by dsimp [lam] at hlam_le1 ⊢; omega, by dsimp [lam] at hlam_le1 ⊢; omega,
    by dsimp [lam] at hlam_le1 ⊢; omega, by dsimp [lam] at hlam_le1 ⊢; omega,
    by dsimp [lam] at hlam_le1 ⊢; omega, by dsimp [lam] at hlam_le1 ⊢; omega⟩

private lemma arith_subcase_3_4_step1 {k n p h q δp δm : ℤ}
    (hk : 3 ≤ k) (hq0 : 0 ≤ q)
    (hmast : k * (k + 1 + (k + 1)) + q = 2 * k * k + h)
    (hpos : δp = q + (n - (k + 1)) * (k + 1 - k) - (k + 1 - p))
    (hneg : δm = q + (n - (k + 1)) * (k + 1 - k) - (k + 1 - p))
    (hforest : h + 1 ≤ k + 1 + (k + 1))
    (hcharge : (n - k + 1 - (k + 1) - (k + 1) + p) * h ≤ δp + δm) :
    n - 3 * k + p ≤ 2 ∧ q ≤ 1 := by
  ring_nf at hmast hpos hneg hforest
  let lam : ℤ := n - k + 1 - (k + 1) - (k + 1) + p
  have hlam_le1 : lam ≤ 1 := by
    by_contra hlam2
    have h1 : 4 ≤ 2 * (k - 1) * (lam - 1) := by
      have : 2 * 1 ≤ (k - 1) * (lam - 1) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      linarith
    have h2 : 0 ≤ q * (lam - 2) := mul_nonneg hq0 (by omega)
    have hid : lam * h - (δp + δm) = 2 * (k - 1) * (lam - 1) + q * (lam - 2) := by
      have hh : h = 2 * k + q := by omega
      rw [hh, hpos, hneg]; dsimp [lam]; ring
    change lam * h ≤ δp + δm at hcharge
    linarith
  dsimp [lam] at hlam_le1; exact ⟨by omega, by omega⟩

private lemma arith_k2_a0 {n s p h q δm : ℤ}
    (hpk : p ≤ 2) (hs2 : 2 ≤ s) (hle_neg : h ≤ δm)
    (hmast : 2 * (2 + s) + q = 2 * 2 * 2 + h)
    (hneg : δm = q + (n - s) * (2 - 2) - (2 - p)) : s = 2 ∧ p = 2 := by
  omega

private lemma arith_k2_not_both_gt {n r s p h q δp δm : ℤ}
    (hn : 6 ≤ n) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hr3 : 3 ≤ r) (hs3 : 3 ≤ s) (hrs : r ≤ s)
    (hle_neg : h ≤ δm)
    (hmast : 2 * (r + s) + q = 2 * 2 * 2 + h)
    (hpos : δp = q + (n - r) * (s - 2) - (s - p))
    (hneg : δm = q + (n - s) * (r - 2) - (r - p))
    (hforest : h + 1 ≤ r + s)
    (hcharge : (n - 2 + 1 - r - s + p) * h ≤ δp + δm) : False := by
  rcases (show (r = 3 ∧ s = 3) ∨ (r = 3 ∧ s = 4) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ring_nf at hmast hpos hneg hforest
    have hlam_eq : n - 2 + 1 - 3 - 3 + p = n - 7 + p := by omega
    rw [hlam_eq] at hcharge
    have hq_le1 : q ≤ 1 := by omega
    have hh_eq : h = q + 4 := by omega
    have hlam3 : 3 ≤ n - 7 + p := by omega
    have hnonneg : 0 ≤ (n - 7 + p - 2) * q := mul_nonneg (by omega) hq0
    have hid : (n - 7 + p) * h - (δp + δm) =
        (n - 7 + p - 2) * q + 2 * (n - 7 + p) - 2 := by
      rw [hh_eq, hpos, hneg]; ring
    linarith
  · ring_nf at hmast hpos hneg hforest
    have hh6 : h = 6 := by omega
    have hlam_eq : n - 2 + 1 - 3 - 4 + p = n - 8 + p := by omega
    rw [hh6, hlam_eq] at hcharge
    omega

private lemma arith_k2_q0 {n h q δp δm : ℤ}
    (hn : 6 ≤ n) (hq0 : 0 ≤ q)
    (hmast : 2 * (2 + 2) + q = 2 * 2 * 2 + h)
    (hpos : δp = q + (n - 2) * (2 - 2) - (2 - 2))
    (hneg : δm = q + (n - 2) * (2 - 2) - (2 - 2))
    (hcharge : (n - 2 + 1 - 2 - 2 + 2) * h ≤ δp + δm) : h = 0 ∧ q = 0 := by
  ring_nf at hmast hpos hneg
  have hlam_eq : n - 2 + 1 - 2 - 2 + 2 = n - 3 := by omega
  rw [hlam_eq] at hcharge
  have hmul : 3 * h ≤ (n - 3) * h := mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

end PureArithmeticBounds

section HeavyArcPigeonhole

private lemma heavyArcCount_le_of_unit_charge_bound {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k)
    (w : ↑(heavyArcFinset D k) → ℕ) (hw1 : ∀ e, 1 ≤ w e) {B : ℕ} (hsum : ∑ e, w e ≤ B)
    {W : Set V} (hW : W.Nonempty)
    (hsub : ∀ e : ↑(heavyArcFinset D k), w e = 1 →
      W ⊆ negFrag hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩) :
    2 * heavyArcCount D k ≤ B + outHeavyCount D k := by
  classical
  let E₁ : Finset ↑(heavyArcFinset D k) := Finset.univ.filter fun e ↦ w e = 1
  have hsplit : ∑ e : ↑(heavyArcFinset D k), w e =
      (∑ e ∈ E₁, w e) + (∑ e ∈ Finset.univ \ E₁, w e) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ E₁), add_comm]
  have hsum1 : ∑ e ∈ E₁, w e = #E₁ := by
    calc ∑ e ∈ E₁, w e = ∑ _e ∈ E₁, 1 :=
          Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
      _ = #E₁ := by simp
  have hsum2 : 2 * #(Finset.univ \ E₁) ≤ ∑ e ∈ Finset.univ \ E₁, w e := by
    calc 2 * #(Finset.univ \ E₁) = ∑ _e ∈ Finset.univ \ E₁, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ Finset.univ \ E₁, w e := Finset.sum_le_sum fun e he ↦ by
          have hne1 : w e ≠ 1 := fun h1 ↦
            (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩)
          have := hw1 e; omega
  have hcard_un : #E₁ + #(Finset.univ \ E₁) = heavyArcCount D k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E₁), Finset.card_univ, Fintype.card_coe,
      card_heavyArcFinset]
    have hle : #E₁ ≤ heavyArcCount D k :=
      (Finset.card_le_univ E₁).trans_eq (by rw [Fintype.card_coe, card_heavyArcFinset])
    omega
  let f : ↑E₁ → ↑(outHeavySet D k) := fun e ↦ ⟨e.1.1.1, (mem_heavyArcFinset_iff.mp e.1.2).2.1⟩
  have hinj : Injective f := by
    intro e₁ e₂ heq
    have hu : e₁.1.1.1 = e₂.1.1.1 := congrArg Subtype.val heq
    by_contra hne
    have hne' : (⟨e₁.1.1, mem_heavyArcFinset_iff.mp e₁.1.2⟩ : ↑(D.heavyArcSet k)) ≠
        ⟨e₂.1.1, mem_heavyArcFinset_iff.mp e₂.1.2⟩ :=
      fun h ↦ hne (Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : ↑(D.heavyArcSet k) → V × V) h)))
    obtain ⟨z, hz⟩ := hW
    exact Set.disjoint_left.mp (negFrag_disjoint_of_same_tail hloop hk hmin hu hne')
      (hsub e₁.1 (Finset.mem_filter.mp e₁.2).2 hz)
      (hsub e₂.1 (Finset.mem_filter.mp e₂.2).2 hz)
  have hE₁_le : #E₁ ≤ outHeavyCount D k := by
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← outHeavyCount_def] at hcard
    exact hcard
  omega

private lemma sdiff_inHeavySet_subset_negFrag_of_arcCharge_one {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hrc : (outHeavySet D k ∪ inHeavySet D k).ncard = Fintype.card V - k)
    (e : ↑(D.heavyArcSet k)) (hw1 : arcCharge hk hmin e = 1) :
    inHeavySet D k \ outHeavySet D k ⊆ negFrag hk hmin e := by
  have hdec := arcCharge_add_heavy_inter_eq hloop hk hmin e
  rw [hw1] at hdec
  have ht := chosenSepTriple_isArcSepTriple hk hmin e
  have hdisj : Disjoint (posFrag hk hmin e ∩ outHeavySet D k)
      (negFrag hk hmin e ∩ inHeavySet D k) :=
    ht.disjoint_pos_neg.mono Set.inter_subset_left Set.inter_subset_left
  have hsubU : (posFrag hk hmin e ∩ outHeavySet D k) ∪ (negFrag hk hmin e ∩ inHeavySet D k) ⊆
      outHeavySet D k ∪ inHeavySet D k :=
    Set.union_subset_union Set.inter_subset_right Set.inter_subset_right
  have heqU : (posFrag hk hmin e ∩ outHeavySet D k) ∪ (negFrag hk hmin e ∩ inHeavySet D k) =
      outHeavySet D k ∪ inHeavySet D k :=
    Set.eq_of_subset_of_ncard_le hsubU
      (by rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hrc]; omega)
      (Set.toFinite _)
  intro y ⟨hyC, hyNotR⟩
  rcases (heqU ▸ Set.mem_union_right _ hyC :
    y ∈ (posFrag hk hmin e ∩ outHeavySet D k) ∪ (negFrag hk hmin e ∩ inHeavySet D k)) with
    ⟨_, hyR⟩ | ⟨hyN, _⟩
  · exact (hyNotR hyR).elim
  · exact hyN

private lemma sdiff_inHeavySet_nonempty {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ)
    (hlt : biHeavyCount D k < inHeavyCount D k) :
    (inHeavySet D k \ outHeavySet D k).Nonempty := by
  have hsd := ncard_inHeavySet_sdiff_outHeavySet_add_biHeavyCount D k
  exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)

end HeavyArcPigeonhole

section CaseKGeThree

private lemma outHeavyCount_add_inHeavyCount_le_of_three_le {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hn : 3 * k ≤ Fintype.card V) (harc : D.arcCount = 2 * k * (Fintype.card V - k)) :
    outHeavyCount D k + inHeavyCount D k ≤ 2 * k + 2 := by
  by_contra! hgt
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
    (show 2 * k + 3 ≤ outHeavyCount D k + inHeavyCount D k by omega)
  have hmast := master_eq_of_arcCount_eq hloop hmin hn harc
  have hk_mul : k * (2 * k + 3 + m) = 2 * k * k + k * (m + 3) := by ring
  rw [hm, hk_mul] at hmast
  have hm_add : k * (m + 3) + lightArcCount D k = heavyArcCount D k := by linarith
  have hh_pos : 0 < heavyArcCount D k := by
    have : 0 < k * (m + 3) := Nat.mul_pos (by omega) (by omega)
    omega
  have hforest := heavyArcCount_add_one_le_of_pos hloop (by omega) hmin hh_pos
  rw [hm] at hforest
  have hkm : 3 * m ≤ k * m := Nat.mul_le_mul_right m hk
  have hid : k * (m + 3) = k * m + 3 * k := by ring
  omega

private lemma exists_arcCharge_eq_zero_of_sum_lt {V : Type*} [Fintype V] {D : Digraph V}
    {k : ℕ} (hk : 1 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hlt : ∑ e : ↑(heavyArcFinset D k),
      arcCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ < heavyArcCount D k) :
    ∃ e : ↑(D.heavyArcSet k), arcCharge hk hmin e = 0 := by
  by_contra! hall
  have hsum1 : heavyArcCount D k ≤ ∑ e : ↑(heavyArcFinset D k),
      arcCharge hk hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := by
    calc heavyArcCount D k = ∑ _e : ↑(heavyArcFinset D k), 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_heavyArcFinset,
            smul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun e _ ↦
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hall ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩))
  omega

private lemma eq_core_setup {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k ≤ Fintype.card V)
    (harc : D.arcCount = 2 * k * (Fintype.card V - k)) :
    ((k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) +
      (lightArcCount D k : ℤ) = 2 * (k : ℤ) * (k : ℤ) + (heavyArcCount D k : ℤ)) ∧
    ((posDefect D k : ℤ) = (lightArcCount D k : ℤ) +
      ((Fintype.card V : ℤ) - (outHeavyCount D k : ℤ)) *
        ((inHeavyCount D k : ℤ) - (k : ℤ)) -
      ((inHeavyCount D k : ℤ) - (biHeavyCount D k : ℤ))) ∧
    ((negDefect D k : ℤ) = (lightArcCount D k : ℤ) +
      ((Fintype.card V : ℤ) - (inHeavyCount D k : ℤ)) *
        ((outHeavyCount D k : ℤ) - (k : ℤ)) -
      ((outHeavyCount D k : ℤ) - (biHeavyCount D k : ℤ))) ∧
    (((Fintype.card V : ℤ) - (k : ℤ) + 1 - (outHeavyCount D k : ℤ) -
      (inHeavyCount D k : ℤ) + (biHeavyCount D k : ℤ)) * (heavyArcCount D k : ℤ) ≤
      (posDefect D k : ℤ) + (negDefect D k : ℤ)) ∧
    (0 < heavyArcCount D k →
      heavyArcCount D k + 1 ≤ outHeavyCount D k + inHeavyCount D k) := by
  refine ⟨by exact_mod_cast master_eq_of_arcCount_eq hloop hmin hn harc,
    posDefect_eq_int hloop hmin.1, negDefect_eq_int hloop hmin.1, ?_,
    fun hh ↦ heavyArcCount_add_one_le_of_pos hloop (by omega) hmin hh⟩
  have hc := excessParam_mul_heavyArcCount_le_defect_sum hloop (by omega) hmin
  rwa [excessParam_def] at hc

private lemma subcase_3_2_not {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k ≤ Fintype.card V)
    (harc : D.arcCount = 2 * k * (Fintype.card V - k))
    (hr : outHeavyCount D k = k) (hs : inHeavyCount D k = k + 1) : False := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm, hpos, hneg, hcharge, hfor⟩ := eq_core_setup hloop hk hmin hn harc
  rw [hr, hs] at hm hpos hneg hcharge hfor
  push_cast at hm hpos hneg hcharge
  have hm' : (k : ℤ) + (lightArcCount D k : ℤ) = (heavyArcCount D k : ℤ) := by
    linarith [hm, show (k : ℤ) * ((k : ℤ) + ((k : ℤ) + 1)) = 2 * (k : ℤ) * (k : ℤ) + (k : ℤ)
      by ring]
  have hh_pos : 0 < heavyArcCount D k := by
    have hh_z : (0 : ℤ) < (heavyArcCount D k : ℤ) := by linarith
    exact_mod_cast hh_z
  have hforest := hfor hh_pos
  have hp_le : (biHeavyCount D k : ℤ) ≤ (k : ℤ) :=
    by exact_mod_cast (biHeavyCount_le_outHeavyCount D k).trans_eq hr
  rcases arith_subcase_3_2_small (by omega) (by omega) (Int.natCast_nonneg _) hp_le
      (Int.natCast_nonneg _) hm hpos hneg (by exact_mod_cast hforest) hcharge with
    ⟨hn0, hp0, hh2k, hdef⟩ | ⟨hn1, hp0, hh2k, hdef⟩ | ⟨hn0, hp1, _, hδ1, hh_eq, hdef⟩
  · -- Subcase 3.2.1: n = 3 * k, p = 0
    have hsum_lt : ∑ e : ↑(heavyArcFinset D k),
        arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ < heavyArcCount D k := by
      have hsum_w := sum_arcCharge_le_defect_sum hloop hk1 hmin
      omega
    obtain ⟨e, hw0⟩ := exists_arcCharge_eq_zero_of_sum_lt hk1 hmin hsum_lt
    have ht := chosenSepTriple_isArcSepTriple hk1 hmin e
    rw [arcCharge_def] at hw0
    have hFpos_sub := subset_outHeavySet_of_alphaCharge_eq_zero hloop
      (by omega : alphaCharge hk1 hmin e = 0)
    have hFneg_sub := subset_inHeavySet_of_etaCharge_eq_zero hloop
      (by omega : etaCharge hk1 hmin e = 0)
    have htot := ht.ncard_pos_add_neg
    have hle1 : (posFrag hk1 hmin e).ncard ≤ outHeavyCount D k := by
      rw [outHeavyCount_def]; exact Set.ncard_le_ncard hFpos_sub (Set.toFinite _)
    have hle2 : (negFrag hk1 hmin e).ncard ≤ inHeavyCount D k := by
      rw [inHeavyCount_def]; exact Set.ncard_le_ncard hFneg_sub (Set.toFinite _)
    have hFpos_eq : posFrag hk1 hmin e = outHeavySet D k :=
      Set.eq_of_subset_of_ncard_le hFpos_sub
        (by rw [← outHeavyCount_def]; omega) (Set.toFinite _)
    have hFneg_eq : negFrag hk1 hmin e = inHeavySet D k :=
      Set.eq_of_subset_of_ncard_le hFneg_sub
        (by rw [← inHeavyCount_def]; omega) (Set.toFinite _)
    have hh1 := heavyArcCount_eq_one_of_frag_eq hFpos_eq hFneg_eq
    omega
  · -- Subcase 3.2.2: n = 3 * k + 1, p = 0
    have hlam1 : excessParam D k = 1 := by rw [excessParam_def]; omega
    have hw_ge1 : ∀ e : ↑(heavyArcFinset D k),
        1 ≤ arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := fun e ↦ by
      have hex := excessParam_le_arcCharge hloop hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
      omega
    have hrc : (outHeavySet D k ∪ inHeavySet D k).ncard = Fintype.card V - k := by
      have hun := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D k; omega
    have hpig := heavyArcCount_le_of_unit_charge_bound hloop hk1 hmin
      (fun e ↦ arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩) hw_ge1
      (by have := sum_arcCharge_le_defect_sum hloop hk1 hmin; omega)
      (sdiff_inHeavySet_nonempty D k (by omega))
      (fun e hw1 ↦ sdiff_inHeavySet_subset_negFrag_of_arcCharge_one hloop hk1 hmin hrc _ hw1)
    omega
  · -- Subcase 3.2.3: n = 3 * k, p = 1
    have hlam1 : excessParam D k = 1 := by rw [excessParam_def]; omega
    have hw_ge1 : ∀ e : ↑(heavyArcFinset D k),
        1 ≤ arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := fun e ↦ by
      have hex := excessParam_le_arcCharge hloop hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
      omega
    have hrc : (outHeavySet D k ∪ inHeavySet D k).ncard = Fintype.card V - k := by
      have hun := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D k; omega
    have hpig := heavyArcCount_le_of_unit_charge_bound hloop hk1 hmin
      (fun e ↦ arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩) hw_ge1
      (by have := sum_arcCharge_le_defect_sum hloop hk1 hmin; omega)
      (sdiff_inHeavySet_nonempty D k (by omega))
      (fun e hw1 ↦ sdiff_inHeavySet_subset_negFrag_of_arcCharge_one hloop hk1 hmin hrc _ hw1)
    omega

private lemma subcase_3_3_not {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k ≤ Fintype.card V)
    (harc : D.arcCount = 2 * k * (Fintype.card V - k))
    (hr : outHeavyCount D k = k) (hs : inHeavyCount D k = k + 2) : False := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm, hpos, hneg, hcharge, hfor⟩ := eq_core_setup hloop hk hmin hn harc
  rw [hr, hs] at hm hpos hneg hcharge hfor
  push_cast at hm hpos hneg hcharge
  have hm' : 2 * (k : ℤ) + (lightArcCount D k : ℤ) = (heavyArcCount D k : ℤ) := by
    linarith [hm, show (k : ℤ) * ((k : ℤ) + ((k : ℤ) + 2)) =
      2 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) by ring]
  have hh_pos : 0 < heavyArcCount D k := by
    have hh_z : (0 : ℤ) < (heavyArcCount D k : ℤ) := by linarith
    exact_mod_cast hh_z
  have hforest := hfor hh_pos
  rcases arith_subcase_3_3 (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    hm hpos hneg (by exact_mod_cast hforest) hcharge with
    ⟨hk3, hn9, hp2, hq1, hh7, hδp10, hδm0⟩
  have hlam1 : excessParam D k = 1 := by rw [excessParam_def]; omega
  have hsum_α := sum_alphaCharge_le_posDefect hloop hk1 hmin
  have hsum_η := sum_etaCharge_le_negDefect hloop hk1 hmin
  have hη0 : ∀ e : ↑(heavyArcFinset D k),
      etaCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ = 0 := fun e ↦ by
    have hle := Finset.single_le_sum (f := fun x : ↑(heavyArcFinset D k) ↦
      etaCharge hk1 hmin ⟨x.1, mem_heavyArcFinset_iff.mp x.2⟩) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ e)
    omega
  have hα_ge1 : ∀ e : ↑(heavyArcFinset D k),
      1 ≤ alphaCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := fun e ↦ by
    have hex := excessParam_le_arcCharge hloop hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
    have hη := hη0 e
    rw [arcCharge_def] at hex; omega
  have hrc : (outHeavySet D k ∪ inHeavySet D k).ncard = Fintype.card V - k := by
    have hun := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D k; omega
  have hpig := heavyArcCount_le_of_unit_charge_bound hloop hk1 hmin
    (fun e ↦ alphaCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩) hα_ge1
    (by omega) (sdiff_inHeavySet_nonempty D k (by omega))
    (fun e hα1 ↦ by
      have hw1 : arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ = 1 := by
        rw [arcCharge_def, hα1, hη0 e]
      exact sdiff_inHeavySet_subset_negFrag_of_arcCharge_one hloop hk1 hmin hrc _ hw1)
  omega

private lemma subcase_3_4_not {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k ≤ Fintype.card V)
    (harc : D.arcCount = 2 * k * (Fintype.card V - k))
    (hr : outHeavyCount D k = k + 1) (hs : inHeavyCount D k = k + 1) : False := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm, hpos, hneg, hcharge, hfor⟩ := eq_core_setup hloop hk hmin hn harc
  rw [hr, hs] at hm hpos hneg hcharge hfor
  push_cast at hm hpos hneg hcharge
  have hm' : 2 * (k : ℤ) + (lightArcCount D k : ℤ) = (heavyArcCount D k : ℤ) := by
    linarith [hm, show (k : ℤ) * ((k : ℤ) + 1 + ((k : ℤ) + 1)) =
      2 * (k : ℤ) * (k : ℤ) + 2 * (k : ℤ) by ring]
  have hh_pos : 0 < heavyArcCount D k := by
    have hh_z : (0 : ℤ) < (heavyArcCount D k : ℤ) := by linarith
    exact_mod_cast hh_z
  have hforest := hfor hh_pos
  obtain ⟨htp_le2, hq_le1⟩ := arith_subcase_3_4_step1 (by omega) (Int.natCast_nonneg _)
    hm hpos hneg (by exact_mod_cast hforest) hcharge
  have hpq_ge : k ≤ biHeavyCount D k + lightArcCount D k := by
    by_contra hpq_lt
    let R := outHeavySet D k
    let C := inHeavySet D k
    let X := outMinSet D k
    let Y := inMinSet D k
    let B : Set V := C \ R
    let T : Set V := {y | y ∈ Y ∧ ∃ b ∈ B, D.Adj b y}
    have hB_sub_X : B ⊆ X := fun v ⟨_, hvR⟩ ↦
      (outMinSet_union_outHeavySet_of_isVertexStrong hloop hmin.1 ▸ Set.mem_univ v :
        v ∈ X ∪ R).resolve_right hvR
    have hT_le_q : T.ncard ≤ lightArcCount D k := by
      have hex : ∀ y : ↑T, ∃ b ∈ B, D.Adj b y.1 := fun y ↦ y.2.2
      choose f hfB hfAdj using hex
      let g : ↑T → V × V := fun y ↦ (f y, y.1)
      have hinj : Injective g := fun _ _ heq ↦ Subtype.ext (congrArg Prod.snd heq)
      have hrange : Set.range g ⊆ D.arcSetBetween X Y := by
        rintro _ ⟨y, rfl⟩; exact ⟨hB_sub_X (hfB y), y.2.1, hfAdj y⟩
      rw [← Nat.card_coe_set_eq, ← Set.ncard_range_of_injective hinj, lightArcCount_def,
        Digraph.setArcCountBetween_def]
      exact Set.ncard_le_ncard hrange (Set.toFinite _)
    let S : Set V := (R ∩ C) ∪ T
    have hS_lt : S.ncard < k := by
      have hun := Set.ncard_union_le (R ∩ C) T
      have hrc_p : (R ∩ C).ncard = biHeavyCount D k := by
        dsimp only [R, C]; rw [← biHeavyCount_def]
      dsimp only [S]
      omega
    have hsc := (Digraph.isVertexStrong_iff_card_and_induce_compl.mp hmin.1).2 S hS_lt
    have hB_sub_Sc : B ⊆ Sᶜ := by
      rintro v ⟨hvC, hvR⟩ (hvRC | hvT)
      · exact hvR hvRC.1
      · exact Set.disjoint_left.mp (disjoint_inMinSet_inHeavySet D k) hvT.1 hvC
    have hB_ncard : B.ncard + biHeavyCount D k = k + 1 := by
      dsimp only [B, C, R]
      have hsd := ncard_inHeavySet_sdiff_outHeavySet_add_biHeavyCount D k
      omega
    obtain ⟨b₀, hb₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < B.ncard)
    have hY_ncard : Y.ncard + (k + 1) = Fintype.card V := by
      have hsum := ncard_inMinSet_add_inHeavyCount hloop hmin.1
      change Y.ncard + inHeavyCount D k = Fintype.card V at hsum; omega
    have hYT_pos : 0 < (Y \ T).ncard := by
      have hsd : (Y \ T).ncard + (Y ∩ T).ncard = Y.ncard := by
        rw [← Set.ncard_union_eq (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
          (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]
      have hle := Set.ncard_le_ncard (Set.inter_subset_right (s := Y) (t := T)) (Set.toFinite _)
      omega
    obtain ⟨y₀, hy₀Y, hy₀T⟩ := (Set.ncard_pos (Set.toFinite _)).mp hYT_pos
    have hy₀S : y₀ ∈ Sᶜ := by
      rintro (hyRC | hyT)
      · exact Set.disjoint_left.mp (disjoint_inMinSet_inHeavySet D k) hy₀Y hyRC.2
      · exact hy₀T hyT
    let U : Set ↑Sᶜ := {v | v.1 ∈ B}
    have hUne : U.Nonempty := ⟨⟨b₀, hB_sub_Sc hb₀⟩, hb₀⟩
    have hUnu : U ≠ Set.univ := fun heq ↦ by
      have hy₀U : (⟨y₀, hy₀S⟩ : ↑Sᶜ) ∈ U := Set.eq_univ_iff_forall.mp heq _
      exact Set.disjoint_left.mp (disjoint_inMinSet_inHeavySet D k) hy₀Y hy₀U.1
    obtain ⟨u, huU, w, hwU, huw⟩ := hsc.exists_adj_mem_notMem hUne hUnu
    have hwC : w.1 ∉ C := fun hwC ↦ by
      by_cases hwR : w.1 ∈ R
      · exact w.2 (.inl ⟨hwR, hwC⟩)
      · exact hwU ⟨hwC, hwR⟩
    have hwY : w.1 ∈ Y :=
      (inMinSet_union_inHeavySet_of_isVertexStrong hloop hmin.1 ▸ Set.mem_univ w.1 :
        w.1 ∈ Y ∪ C).resolve_right hwC
    exact w.2 (.inr ⟨hwY, u.1, huU, Digraph.induce_adj.mp huw⟩)
  have hk3 : k = 3 := by omega
  have hp2 : biHeavyCount D k = 2 := by omega
  have hq1 : lightArcCount D k = 1 := by omega
  have hn9 : Fintype.card V = 9 := by omega
  have hh7 : heavyArcCount D k = 7 := by omega
  have hlam1 : excessParam D k = 1 := by rw [excessParam_def]; omega
  have hw_ge1 : ∀ e : ↑(heavyArcFinset D k),
      1 ≤ arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩ := fun e ↦ by
    have hex := excessParam_le_arcCharge hloop hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩
    omega
  have hrc : (outHeavySet D k ∪ inHeavySet D k).ncard = Fintype.card V - k := by
    have hun := ncard_outHeavySet_union_inHeavySet_add_biHeavyCount D k; omega
  have hpig := heavyArcCount_le_of_unit_charge_bound hloop hk1 hmin
    (fun e ↦ arcCharge hk1 hmin ⟨e.1, mem_heavyArcFinset_iff.mp e.2⟩) hw_ge1
    (by have := sum_arcCharge_le_defect_sum hloop hk1 hmin; omega)
    (sdiff_inHeavySet_nonempty D k (by omega))
    (fun e hw1 ↦ sdiff_inHeavySet_subset_negFrag_of_arcCharge_one hloop hk1 hmin hrc _ hw1)
  omega

private lemma subcase_3_1_iso {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k) (hn : 3 * k ≤ Fintype.card V)
    (harc : D.arcCount = 2 * k * (Fintype.card V - k))
    (hr : outHeavyCount D k = k) (hs : inHeavyCount D k = k) :
    Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
  obtain ⟨hm, hpos, hneg, hcharge, hfor⟩ := eq_core_setup hloop hk hmin hn harc
  rw [hr, hs] at hm hpos hneg hcharge hfor
  have hp_le : biHeavyCount D k ≤ k := (biHeavyCount_le_outHeavyCount D k).trans_eq hr
  have hfor_or : (biHeavyCount D k : ℤ) = (k : ℤ) ∨
      (heavyArcCount D k : ℤ) + 1 ≤ (k : ℤ) + (k : ℤ) := by
    by_cases hpk : biHeavyCount D k = k
    · exact .inl (by exact_mod_cast hpk)
    · right
      have hh_pos : 0 < heavyArcCount D k := by
        have hk_id : (k : ℤ) * ((k : ℤ) + (k : ℤ)) = 2 * (k : ℤ) * (k : ℤ) := by ring
        have hp_lt : (biHeavyCount D k : ℤ) < (k : ℤ) :=
          by exact_mod_cast (by omega : biHeavyCount D k < k)
        have hδ_nn : (0 : ℤ) ≤ (negDefect D k : ℤ) := Int.natCast_nonneg _
        have hh_z : (0 : ℤ) < (heavyArcCount D k : ℤ) := by linarith
        exact_mod_cast hh_z
      exact_mod_cast hfor hh_pos
  have hres : (biHeavyCount D k : ℤ) = (k : ℤ) ∧
      (heavyArcCount D k : ℤ) = 0 ∧ (lightArcCount D k : ℤ) = 0 :=
    arith_subcase_3_1_ne (k := (k : ℤ)) (n := (Fintype.card V : ℤ))
      (by exact_mod_cast hk) (by exact_mod_cast hn)
      (Int.natCast_nonneg _) (by exact_mod_cast hp_le) (Int.natCast_nonneg _) hm
      hpos hneg hfor_or hcharge
  obtain ⟨hp_eq, hh0, hq0⟩ := hres
  exact iso_completeBipartiteGraph_of_core_eq hloop hmin hr hs (by omega) (by omega)
    (by omega)

private lemma iso_completeBipartiteGraph_of_three_le {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 3 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hn : 3 * k ≤ Fintype.card V) (harc : D.arcCount = 2 * k * (Fintype.card V - k)) :
    Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
  have hloopR := Digraph.isLoopless_reverse_iff.mpr hloop
  have hminR := Digraph.isMinimallyStrong_reverse_iff.mpr hmin
  have harcR : D.reverse.arcCount = 2 * k * (Fintype.card V - k) := by simpa using harc
  have hsmall := outHeavyCount_add_inHeavyCount_le_of_three_le hloop hk hmin hn harc
  have hnot_both : ∀ (E : Digraph V), E.IsLoopless → E.IsMinimallyStrong k →
      E.arcCount = 2 * k * (Fintype.card V - k) →
      outHeavyCount E k ≤ inHeavyCount E k → inHeavyCount E k < k → False := by
    intro E hEl hEm hEa hErs hEs
    have hm : (k : ℤ) * ((outHeavyCount E k : ℤ) + (inHeavyCount E k : ℤ)) +
        (lightArcCount E k : ℤ) = 2 * (k : ℤ) * (k : ℤ) + (heavyArcCount E k : ℤ) := by
      exact_mod_cast master_eq_of_arcCount_eq hEl hEm hn hEa
    have hcharge := excessParam_mul_heavyArcCount_le_defect_sum hEl (by omega) hEm
    rw [excessParam_def] at hcharge
    exact arith_case1 (by omega) (by omega) (by omega) (by omega)
      (Int.natCast_nonneg _) (by exact_mod_cast biHeavyCount_le_outHeavyCount E k)
      (Int.natCast_nonneg _)
      hm (posDefect_eq_int hEl hEm.1) (negDefect_eq_int hEl hEm.1) hcharge
  have hnot_one : ∀ (E : Digraph V), E.IsLoopless → E.IsMinimallyStrong k →
      E.arcCount = 2 * k * (Fintype.card V - k) →
      outHeavyCount E k < k → k ≤ inHeavyCount E k → False := by
    intro E hEl hEm hEa hEr hEs
    have hsumE := outHeavyCount_add_inHeavyCount_le_of_three_le hEl hk hEm hn hEa
    have hm : (k : ℤ) * ((outHeavyCount E k : ℤ) + (inHeavyCount E k : ℤ)) +
        (lightArcCount E k : ℤ) = 2 * (k : ℤ) * (k : ℤ) + (heavyArcCount E k : ℤ) := by
      exact_mod_cast master_eq_of_arcCount_eq hEl hEm hn hEa
    have hcharge := excessParam_mul_heavyArcCount_le_defect_sum hEl (by omega) hEm
    rw [excessParam_def] at hcharge
    have hr_ne0 : outHeavyCount E k ≠ 0 := fun hr0 ↦ by
      have hh0 := heavyArcCount_eq_zero_of_outHeavyCount_eq_zero (D := E) (k := k) hr0
      have hp0 : biHeavyCount E k = 0 :=
        Nat.eq_zero_of_le_zero (hr0 ▸ biHeavyCount_le_outHeavyCount E k)
      have hneg := negDefect_eq_int hEl hEm.1
      rw [hr0, hh0] at hm
      rw [hr0, hp0] at hneg
      ring_nf at hm hneg
      have hkn : (k : ℤ) * (Fintype.card V : ℤ) ≤ 2 * (k : ℤ) ^ 2 := by
        linarith [hm, hneg, Int.natCast_nonneg (negDefect E k)]
      have hn_cast : 3 * (k : ℤ) ≤ (Fintype.card V : ℤ) := by omega
      have hmul : (k : ℤ) * (3 * (k : ℤ)) ≤ (k : ℤ) * (Fintype.card V : ℤ) :=
        mul_le_mul_of_nonneg_left hn_cast (by omega)
      have hid : (k : ℤ) * (3 * (k : ℤ)) - 2 * (k : ℤ) ^ 2 = (k : ℤ) ^ 2 := by ring
      have hk_sq : (9 : ℤ) ≤ (k : ℤ) ^ 2 := by
        have : (3 : ℤ) * 3 ≤ (k : ℤ) * (k : ℤ) :=
          mul_le_mul (by omega) (by omega) (by omega) (by omega)
        linarith [show (k : ℤ) ^ 2 = (k : ℤ) * (k : ℤ) by ring]
      linarith
    have hh_pos : 0 < heavyArcCount E k := by
      have hneg := negDefect_eq_int hEl hEm.1
      have hp_le : (biHeavyCount E k : ℤ) ≤ (outHeavyCount E k : ℤ) :=
        by exact_mod_cast biHeavyCount_le_outHeavyCount E k
      have hδ_nn : (0 : ℤ) ≤ (negDefect E k : ℤ) := Int.natCast_nonneg _
      have hq_ge1 : ((k : ℤ) - (outHeavyCount E k : ℤ)) *
          ((Fintype.card V : ℤ) - (inHeavyCount E k : ℤ)) ≤ (lightArcCount E k : ℤ) := by
        have hid : (lightArcCount E k : ℤ) -
            ((k : ℤ) - (outHeavyCount E k : ℤ)) *
              ((Fintype.card V : ℤ) - (inHeavyCount E k : ℤ)) =
            (negDefect E k : ℤ) + ((outHeavyCount E k : ℤ) - (biHeavyCount E k : ℤ)) := by
          rw [hneg]; ring
        linarith
      have hq_ge2 : ((k : ℤ) - (outHeavyCount E k : ℤ)) * (3 * (k : ℤ) - (inHeavyCount E k : ℤ)) ≤
          ((k : ℤ) - (outHeavyCount E k : ℤ)) * ((Fintype.card V : ℤ) - (inHeavyCount E k : ℤ)) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hid : ((k : ℤ) - (outHeavyCount E k : ℤ)) * (3 * (k : ℤ) - (inHeavyCount E k : ℤ)) +
          (k : ℤ) * ((outHeavyCount E k : ℤ) + (inHeavyCount E k : ℤ)) - 2 * (k : ℤ) * (k : ℤ) =
          ((k : ℤ) - (outHeavyCount E k : ℤ)) * (k : ℤ) +
            ((inHeavyCount E k : ℤ) - (k : ℤ)) * (outHeavyCount E k : ℤ) := by ring
      have ht1 : (3 : ℤ) ≤ ((k : ℤ) - (outHeavyCount E k : ℤ)) * (k : ℤ) := by
        have : (1 : ℤ) * 3 ≤ ((k : ℤ) - (outHeavyCount E k : ℤ)) * (k : ℤ) :=
          mul_le_mul (by omega) (by omega) (by omega) (by omega)
        linarith
      have ht2 : (0 : ℤ) ≤ ((inHeavyCount E k : ℤ) - (k : ℤ)) * (outHeavyCount E k : ℤ) :=
        mul_nonneg (by omega) (Int.natCast_nonneg _)
      have hh_z : (0 : ℤ) < (heavyArcCount E k : ℤ) := by linarith
      exact_mod_cast hh_z
    have hf := heavyArcCount_add_one_le_of_pos hEl (by omega) hEm hh_pos
    exact arith_case2_not (by omega) (by omega) (by omega) (by omega) (by omega)
      (by exact_mod_cast hsumE) (by exact_mod_cast biHeavyCount_le_outHeavyCount E k)
      (Int.natCast_nonneg _)
      hm (posDefect_eq_int hEl hEm.1) (negDefect_eq_int hEl hEm.1) (by exact_mod_cast hf) hcharge
  have hr_ge : k ≤ outHeavyCount D k := by
    by_contra! hr_lt
    by_cases hs_lt : inHeavyCount D k < k
    · by_cases hrs : outHeavyCount D k ≤ inHeavyCount D k
      · exact hnot_both D hloop hmin harc hrs hs_lt
      · exact hnot_both D.reverse hloopR hminR harcR
          (by rw [outHeavyCount_reverse, inHeavyCount_reverse]; omega)
          (by rw [inHeavyCount_reverse]; exact hr_lt)
    · exact hnot_one D hloop hmin harc hr_lt (by omega)
  have hs_ge : k ≤ inHeavyCount D k := by
    by_contra! hs_lt
    exact hnot_one D.reverse hloopR hminR harcR
      (by rw [outHeavyCount_reverse]; exact hs_lt)
      (by rw [inHeavyCount_reverse]; exact hr_ge)
  have hordered : ∀ (E : Digraph V), E.IsLoopless → E.IsMinimallyStrong k →
      E.arcCount = 2 * k * (Fintype.card V - k) →
      k ≤ outHeavyCount E k → outHeavyCount E k ≤ inHeavyCount E k →
      outHeavyCount E k + inHeavyCount E k ≤ 2 * k + 2 →
      Nonempty (E.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
    intro E hEl hEm hEa hEr hErs hEsum
    rcases (show (outHeavyCount E k = k ∧ inHeavyCount E k = k) ∨
        (outHeavyCount E k = k ∧ inHeavyCount E k = k + 1) ∨
        (outHeavyCount E k = k + 1 ∧ inHeavyCount E k = k) ∨
        (outHeavyCount E k = k ∧ inHeavyCount E k = k + 2) ∨
        (outHeavyCount E k = k + 2 ∧ inHeavyCount E k = k) ∨
        (outHeavyCount E k = k + 1 ∧ inHeavyCount E k = k + 1) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact subcase_3_1_iso hEl hk hEm hn hEa h1 h2
    · exact (subcase_3_2_not hEl hk hEm hn hEa h1 h2).elim
    · exact (subcase_3_2_not (Digraph.isLoopless_reverse_iff.mpr hEl) hk
        (Digraph.isMinimallyStrong_reverse_iff.mpr hEm) (by simpa using hn)
        (by simpa using hEa) (by rw [outHeavyCount_reverse]; exact h2)
        (by rw [inHeavyCount_reverse]; exact h1)).elim
    · exact (subcase_3_3_not hEl hk hEm hn hEa h1 h2).elim
    · exact (subcase_3_3_not (Digraph.isLoopless_reverse_iff.mpr hEl) hk
        (Digraph.isMinimallyStrong_reverse_iff.mpr hEm) (by simpa using hn)
        (by simpa using hEa) (by rw [outHeavyCount_reverse]; exact h2)
        (by rw [inHeavyCount_reverse]; exact h1)).elim
    · exact (subcase_3_4_not hEl hk hEm hn hEa h1 h2).elim
  by_cases hrs : outHeavyCount D k ≤ inHeavyCount D k
  · exact hordered D hloop hmin harc hr_ge hrs hsmall
  · exact nonempty_iso_completeBipartiteGraph_of_reverse
      (hordered D.reverse hloopR hminR harcR
        (by rw [outHeavyCount_reverse]; exact hs_ge)
        (by rw [outHeavyCount_reverse, inHeavyCount_reverse]; omega)
        (by rw [outHeavyCount_reverse, inHeavyCount_reverse]; omega))

end CaseKGeThree

section CaseKEqTwo

private lemma two_le_outHeavyCount_of_k2 {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hmin : D.IsMinimallyStrong 2) (hn : 6 ≤ Fintype.card V)
    (harc : D.arcCount = 4 * (Fintype.card V - 2)) : 2 ≤ outHeavyCount D 2 := by
  classical
  by_contra! hr_lt2
  let R := outHeavySet D 2
  let X := outMinSet D 2
  have hsum_deg := D.sum_outDegree_eq_arcCount
  have hun : X.toFinset ∪ R.toFinset = Finset.univ := by
    ext v
    have hv : v ∈ X ∪ R :=
      outMinSet_union_outHeavySet_of_isVertexStrong hloop hmin.1 ▸ Set.mem_univ v
    simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
    exact hv
  have hdisj : Disjoint X.toFinset R.toFinset :=
    Finset.disjoint_left.mpr fun _ hx hr ↦
      Set.disjoint_left.mp (disjoint_outMinSet_outHeavySet D 2) (Set.mem_toFinset.mp hx)
        (Set.mem_toFinset.mp hr)
  rw [← hun, Finset.sum_union hdisj] at hsum_deg
  have hsumX : ∑ v ∈ X.toFinset, D.outDegree v = 2 * #X.toFinset := by
    calc ∑ v ∈ X.toFinset, D.outDegree v = ∑ _v ∈ X.toFinset, 2 :=
          Finset.sum_congr rfl fun v hv ↦ (Set.mem_toFinset.mp hv).out
      _ = 2 * #X.toFinset := by simp [mul_comm]
  have hsumR : ∑ v ∈ R.toFinset, D.outDegree v ≤ #R.toFinset * (Fintype.card V - 1) := by
    calc ∑ v ∈ R.toFinset, D.outDegree v ≤ ∑ _v ∈ R.toFinset, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ by
            have hsub : D.outNeighborSet v ⊆ {v}ᶜ := fun w hvw hw ↦ hloop v (hw ▸ hvw)
            have hun_v : ({v} : Set V) ∪ {v}ᶜ = Set.univ := Set.union_compl_self _
            have hcard_v : ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by
              have h1 := Set.ncard_union_eq disjoint_compl_right (Set.toFinite ({v} : Set V))
                (Set.toFinite ({v}ᶜ : Set V))
              rw [hun_v, Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton] at h1
              omega
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [← Digraph.outDegree_def, hcard_v] at hle
            exact hle
      _ = #R.toFinset * (Fintype.card V - 1) := by simp
  have hcard_un : #X.toFinset + #R.toFinset = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
  have hr_card : #R.toFinset = outHeavyCount D 2 := by
    dsimp only [R]; rw [outHeavyCount_def, Set.ncard_eq_toFinset_card']
  have hbound : D.arcCount ≤ 2 * (Fintype.card V - outHeavyCount D 2) +
      outHeavyCount D 2 * (Fintype.card V - 1) := by
    rw [hr_card] at hsumR hcard_un
    omega
  rcases (show outHeavyCount D 2 = 0 ∨ outHeavyCount D 2 = 1 by omega) with hr0 | hr1
  · rw [hr0] at hbound; omega
  · rw [hr1] at hbound; omega

private lemma core_eq_of_outHeavyCount_eq_two {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hmin : D.IsMinimallyStrong 2) (hn : 6 ≤ Fintype.card V)
    (harc : D.arcCount = 4 * (Fintype.card V - 2)) (hr : outHeavyCount D 2 = 2) :
    inHeavyCount D 2 = 2 ∧ biHeavyCount D 2 = 2 := by
  have hm : (2 : ℤ) * (2 + (inHeavyCount D 2 : ℤ)) + (lightArcCount D 2 : ℤ) =
      2 * 2 * 2 + (heavyArcCount D 2 : ℤ) := by
    have h1 := master_eq_of_arcCount_eq hloop hmin hn (by omega)
    rw [hr] at h1; exact_mod_cast h1
  have hneg := negDefect_eq_int hloop hmin.1
  rw [hr] at hneg
  have hs_ge : 2 ≤ inHeavyCount D 2 := by
    simpa using two_le_outHeavyCount_of_k2 (Digraph.isLoopless_reverse_iff.mpr hloop)
      (Digraph.isMinimallyStrong_reverse_iff.mpr hmin) hn (by simpa using harc)
  obtain ⟨hs2, hp2⟩ := arith_k2_a0
    (by exact_mod_cast (biHeavyCount_le_outHeavyCount D 2).trans_eq hr) (by exact_mod_cast hs_ge)
    (by exact_mod_cast heavyArcCount_le_negDefect_of_k2 hloop hmin) hm hneg
  exact ⟨by exact_mod_cast hs2, by exact_mod_cast hp2⟩

private lemma iso_completeBipartiteGraph_of_k2 {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hmin : D.IsMinimallyStrong 2) (hn : 6 ≤ Fintype.card V)
    (harc : D.arcCount = 4 * (Fintype.card V - 2)) :
    Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2)))) := by
  have hloopR := Digraph.isLoopless_reverse_iff.mpr hloop
  have hminR := Digraph.isMinimallyStrong_reverse_iff.mpr hmin
  have harcR : D.reverse.arcCount = 4 * (Fintype.card V - 2) := by simpa using harc
  have hr_ge := two_le_outHeavyCount_of_k2 hloop hmin hn harc
  have hs_ge : 2 ≤ inHeavyCount D 2 := by
    simpa using two_le_outHeavyCount_of_k2 hloopR hminR hn harcR
  have hnot_both_gt : ¬ (3 ≤ outHeavyCount D 2 ∧ 3 ≤ inHeavyCount D 2) := by
    rintro ⟨hr3, hs3⟩
    have hordered : ∀ (E : Digraph V), E.IsLoopless → E.IsMinimallyStrong 2 →
        E.arcCount = 4 * (Fintype.card V - 2) →
        3 ≤ outHeavyCount E 2 → outHeavyCount E 2 ≤ inHeavyCount E 2 → False := by
      intro E hEl hEm hEa hEr hErs
      have hm : (2 : ℤ) * ((outHeavyCount E 2 : ℤ) + (inHeavyCount E 2 : ℤ)) +
          (lightArcCount E 2 : ℤ) = 2 * 2 * 2 + (heavyArcCount E 2 : ℤ) := by
        exact_mod_cast master_eq_of_arcCount_eq hEl hEm hn (by omega)
      have hcharge := excessParam_mul_heavyArcCount_le_defect_sum hEl (by omega) hEm
      rw [excessParam_def] at hcharge
      have hh_pos : 0 < heavyArcCount E 2 := by
        have hge : 6 ≤ (outHeavyCount E 2 : ℤ) + (inHeavyCount E 2 : ℤ) := by omega
        have hh_z : (0 : ℤ) < (heavyArcCount E 2 : ℤ) := by linarith
        exact_mod_cast hh_z
      have hf := heavyArcCount_add_one_le_of_pos hEl (by omega) hEm hh_pos
      exact arith_k2_not_both_gt (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast hEr) (by omega) (by exact_mod_cast hErs)
        (by exact_mod_cast heavyArcCount_le_negDefect_of_k2 hEl hEm)
        hm (posDefect_eq_int hEl hEm.1) (negDefect_eq_int hEl hEm.1) (by exact_mod_cast hf) hcharge
    by_cases hrs : outHeavyCount D 2 ≤ inHeavyCount D 2
    · exact hordered D hloop hmin harc hr3 hrs
    · exact hordered D.reverse hloopR hminR harcR
        (by rw [outHeavyCount_reverse]; exact hs3)
        (by rw [outHeavyCount_reverse, inHeavyCount_reverse]; omega)
  have hcore : outHeavyCount D 2 = 2 ∧ inHeavyCount D 2 = 2 ∧ biHeavyCount D 2 = 2 := by
    by_cases hr2 : outHeavyCount D 2 = 2
    · obtain ⟨hs2, hp2⟩ := core_eq_of_outHeavyCount_eq_two hloop hmin hn harc hr2
      exact ⟨hr2, hs2, hp2⟩
    · have hs2 : inHeavyCount D 2 = 2 := by omega
      obtain ⟨hr2', hp2⟩ := core_eq_of_outHeavyCount_eq_two hloopR hminR hn harcR
        (by rw [outHeavyCount_reverse]; exact hs2)
      rw [inHeavyCount_reverse] at hr2'
      rw [biHeavyCount_reverse] at hp2
      exact ⟨hr2', hs2, hp2⟩
  rcases hcore with ⟨hr2, hs2, hp2⟩
  have hm : (2 : ℤ) * (2 + 2) + (lightArcCount D 2 : ℤ) = 2 * 2 * 2 + (heavyArcCount D 2 : ℤ) := by
    have h1 := master_eq_of_arcCount_eq hloop hmin hn (by omega)
    rw [hr2, hs2] at h1; exact_mod_cast h1
  have hpos := posDefect_eq_int hloop hmin.1
  have hneg := negDefect_eq_int hloop hmin.1
  rw [hr2, hs2, hp2] at hpos hneg
  have hcharge := excessParam_mul_heavyArcCount_le_defect_sum hloop (by omega) hmin
  rw [excessParam_def, hr2, hs2, hp2] at hcharge
  obtain ⟨hh0, hq0⟩ := arith_k2_q0 (by omega) (Int.natCast_nonneg _) hm hpos hneg hcharge
  exact iso_completeBipartiteGraph_of_core_eq hloop hmin hr2 hs2 hp2 (by omega)
    (by omega)

end CaseKEqTwo

section MainTheorems

/-- Extremal uniqueness for `n ≥ 3 * k`: every loopless minimally `k`-vertex-strong digraph `D`
(`2 ≤ k`) of order `n ≥ 3 * k` with `2 * k * (n - k)` arcs is isomorphic to
`Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`. -/
theorem iso_completeBipartiteGraph_of_arcCount_eq {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hn : 3 * k ≤ Fintype.card V) (harc : D.arcCount = 2 * k * (Fintype.card V - k)) :
    Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact iso_completeBipartiteGraph_of_k2 hloop hmin hn (by omega)
  · exact iso_completeBipartiteGraph_of_three_le hloop hk3 hmin hn harc

/-- Equivalence characterization at order `n ≥ 3 * k`: a loopless minimally `k`-vertex-strong
digraph `D` (`2 ≤ k`) of order `n ≥ 3 * k` has `2 * k * (n - k)` arcs if and only if it is
isomorphic to `Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`. -/
theorem arcCount_eq_iff_iso_completeBipartiteGraph {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hn : 3 * k ≤ Fintype.card V) :
    D.arcCount = 2 * k * (Fintype.card V - k) ↔
      Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
  refine ⟨iso_completeBipartiteGraph_of_arcCount_eq hloop hk hmin hn, fun ⟨φ⟩ ↦ ?_⟩
  rw [← φ.arcCount_eq, arcCount_completeBipartiteGraph]

/-- Sharpness of the order threshold `3 * k`: for every `k ≥ 2`, there exists a loopless minimally
`k`-vertex-strong digraph of order `3 * k - 1` attaining `2 * k * (n - k)` arcs that is not
isomorphic to `Digraph.completeBipartiteGraph (Fin k) (Fin (2 * k - 1))`. -/
theorem exists_minimallyStrong_eq_bound_not_iso_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      D.IsLoopless ∧ D.IsMinimallyStrong k ∧ Fintype.card V = 3 * k - 1 ∧
        D.arcCount = 2 * k * (Fintype.card V - k) ∧
        IsEmpty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (2 * k - 1)))) :=
  ⟨Fin (2 * k) ⊕ Fin (k - 1), inferInstance, sharpDigraph k (2 * k),
    isLoopless_sharpDigraph k (2 * k), isMinimallyStrong_sharpDigraph hk (by omega),
    (arcCount_sharpDigraph_threshold hk).1, (arcCount_sharpDigraph_threshold hk).2,
    isEmpty_iso_sharpDigraph_completeBipartiteGraph hk⟩

/-- Extremal uniqueness and threshold sharpness for minimally `k`-vertex-strong digraphs:
for every `k ≥ 2`, equality `|A(D)| = 2 * k * (n - k)` at order `n ≥ 3 * k` forces
`D ≅ Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`, and the threshold `3 * k` is
best possible. -/
theorem theorem_sharp_equality {k : ℕ} (hk : 2 ≤ k) :
    (∀ {V : Type*} [Fintype V] {D : Digraph V},
      D.IsLoopless → D.IsMinimallyStrong k → 3 * k ≤ Fintype.card V →
        D.arcCount = 2 * k * (Fintype.card V - k) →
        Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))) ∧
    (∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      D.IsLoopless ∧ D.IsMinimallyStrong k ∧ Fintype.card V = 3 * k - 1 ∧
        D.arcCount = 2 * k * (Fintype.card V - k) ∧
        IsEmpty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (2 * k - 1))))) :=
  ⟨fun hloop hmin hn harc ↦ iso_completeBipartiteGraph_of_arcCount_eq hloop hk hmin hn harc,
    exists_minimallyStrong_eq_bound_not_iso_completeBipartiteGraph hk⟩

/-- Resolution of Mader's 1985 conjecture: for every `k ≥ 2`, every loopless minimally
`k`-vertex-strong digraph `D` of order `n ≥ 3 * k` satisfies `|A(D)| ≤ 2 * k * (n - k)`, with
equality only if `D ≅ Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`. -/
theorem mader_conjecture {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hn : 3 * k ≤ Fintype.card V) :
    D.arcCount ≤ 2 * k * (Fintype.card V - k) ∧
      (D.arcCount = 2 * k * (Fintype.card V - k) →
        Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))) :=
  ⟨arcCount_le_two_mul_mul_sub hloop hk hmin (by omega),
    iso_completeBipartiteGraph_of_arcCount_eq hloop hk hmin hn⟩

end MainTheorems

end Papers.arxiv_2610_14979
