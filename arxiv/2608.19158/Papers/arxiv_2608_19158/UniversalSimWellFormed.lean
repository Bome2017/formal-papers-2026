module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.UniversalSimulator

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Data.List.GetD

/-!
# Wire-Region Geometry and Well-Formedness of `universalLayeredSimFromW`

This module establishes the wire-region separation lemmas, constructive grid-wire decoders, and
layer-by-layer well-formedness (`wellFormed_universalLayeredSimFromW`) for the universal layered
quantum simulator `universalLayeredSimFromW` of `UniversalSimulator.lean`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2608_19158.wellFormed_universalLayeredSimFromW`.
* `Papers.arxiv_2608_19158.execSlot_nodup_lt`, `execSlot_disj`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Wire-Region Separation & Constructive Grid Coordinates -/

lemma univRowCtrlW_lt_inputLen {W D ℓ i off : ℕ} (hℓ : ℓ < D) (hi : i < W)
    (hoff : off < 4 * W) : univRowCtrlW W ℓ i + off < univInputLenW W D := by
  have hiu : (i + 1) * (4 * W) ≤ W * (4 * W) := Nat.mul_le_mul_right _ hi
  have hℓu : (ℓ + 1) * univStrideW W ≤ D * univStrideW W := Nat.mul_le_mul_right _ hℓ
  simp only [univRowCtrlW_eq, univLayerCtrlW_eq, univInputLenW_eq, univStrideW_eq] at *; nlinarith

lemma univColCtrlW_lt_inputLen {W D ℓ k off : ℕ} (hℓ : ℓ < D) (hk : k < 4 * W)
    (hoff : off < W) : univColCtrlW W ℓ k + off < univInputLenW W D := by
  have hku : (k + 1) * W ≤ (4 * W) * W := Nat.mul_le_mul_right _ hk
  have hℓu : (ℓ + 1) * univStrideW W ≤ D * univStrideW W := Nat.mul_le_mul_right _ hℓ
  simp only [univColCtrlW_eq, univLayerCtrlW_eq, univInputLenW_eq, univStrideW_eq] at *; nlinarith

lemma univGateCtrlW_lt_inputLen {W D ℓ g off : ℕ} (hℓ : ℓ < D) (hg : g < W)
    (hoff : off < 4) : univGateCtrlW W ℓ g + off < univInputLenW W D := by
  have hℓu : (ℓ + 1) * univStrideW W ≤ D * univStrideW W := Nat.mul_le_mul_right _ hℓ
  simp only [univGateCtrlW_eq, univLayerCtrlW_eq, univInputLenW_eq, univStrideW_eq] at *; nlinarith

lemma univRowCtrlW_disj {W ℓ i₁ i₂ off₁ off₂ : ℕ} (hne : i₁ ≠ i₂)
    (h₁ : off₁ < 4 * W) (h₂ : off₂ < 4 * W) :
    univRowCtrlW W ℓ i₁ + off₁ ≠ univRowCtrlW W ℓ i₂ + off₂ := by
  simp only [univRowCtrlW_eq]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (i₁ + 1) * (4 * W) ≤ i₂ * (4 * W) := Nat.mul_le_mul_right _ hlt
    exact ne_of_lt (by nlinarith)
  · have : (i₂ + 1) * (4 * W) ≤ i₁ * (4 * W) := Nat.mul_le_mul_right _ hlt
    exact ne_of_gt (by nlinarith)

lemma univColCtrlW_disj {W ℓ k₁ k₂ off₁ off₂ : ℕ} (hne : k₁ ≠ k₂)
    (h₁ : off₁ < W) (h₂ : off₂ < W) :
    univColCtrlW W ℓ k₁ + off₁ ≠ univColCtrlW W ℓ k₂ + off₂ := by
  simp only [univColCtrlW_eq]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (k₁ + 1) * W ≤ k₂ * W := Nat.mul_le_mul_right _ hlt
    exact ne_of_lt (by nlinarith)
  · have : (k₂ + 1) * W ≤ k₁ * W := Nat.mul_le_mul_right _ hlt
    exact ne_of_gt (by nlinarith)

lemma univGridWireW_lt_port {W D i k : ℕ} (hi : i < W) (hk : k < 4 * W) :
    univGridWireW W D i k < univPortWireW W D 0 := by
  have hiu : (i + 1) * (4 * W) ≤ W * (4 * W) := Nat.mul_le_mul_right _ hi
  simp only [univGridWireW_eq, univPortWireW_eq]; nlinarith

lemma univGridWireW_inj {W D i₁ k₁ i₂ k₂ : ℕ} (hk₁ : k₁ < 4 * W) (hk₂ : k₂ < 4 * W)
    (he : univGridWireW W D i₁ k₁ = univGridWireW W D i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  simp only [univGridWireW_eq] at he
  have h1 : i₁ * (4 * W) + k₁ = i₂ * (4 * W) + k₂ := by omega
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (i₁ + 1) * (4 * W) ≤ i₂ * (4 * W) := Nat.mul_le_mul_right _ hlt; nlinarith
    · have : (i₂ + 1) * (4 * W) ≤ i₁ * (4 * W) := Nat.mul_le_mul_right _ hlt; nlinarith
  subst hi; exact ⟨rfl, by omega⟩

lemma univPortWireW_lt_width {W D k : ℕ} (hk : k < 4 * W) :
    univPortWireW W D k < univWidthW W D := by
  simp only [univPortWireW_eq, univWidthW_eq]; omega

lemma univGridWireW_lt_width {W D i k : ℕ} (hi : i < W) (hk : k < 4 * W) :
    univGridWireW W D i k < univWidthW W D :=
  (univGridWireW_lt_port hi hk).trans (by simp only [univPortWireW_eq, univWidthW_eq]; omega)

lemma univInputLenW_le_width (W D : ℕ) : univInputLenW W D ≤ univWidthW W D := by
  simp only [univWidthW_eq]; omega

/-- Predicate asserting that wire `q` belongs to the routing grid region. -/
@[expose] def isGridWire (W D q : ℕ) : Prop :=
  univInputLenW W D ≤ q ∧ q < univPortWireW W D 0

lemma isGridWire_iff (W D q : ℕ) :
    isGridWire W D q ↔ univInputLenW W D ≤ q ∧ q < univPortWireW W D 0 := Iff.rfl

instance instDecidableIsGridWire (W D q : ℕ) : Decidable (isGridWire W D q) := by
  unfold isGridWire; infer_instance

/-- Row coordinate decoded from a routing grid wire `q`. -/
@[expose] def gridRow (W D q : ℕ) : ℕ := (q - univInputLenW W D) / (4 * W)

/-- Column coordinate decoded from a routing grid wire `q`. -/
@[expose] def gridCol (W D q : ℕ) : ℕ := (q - univInputLenW W D) % (4 * W)

lemma isGridWire_univGridWireW {W D i k : ℕ} (hi : i < W) (hk : k < 4 * W) :
    isGridWire W D (univGridWireW W D i k) :=
  ⟨by simp only [univGridWireW_eq]; omega, univGridWireW_lt_port hi hk⟩

lemma gridRow_univGridWireW {W D i k : ℕ} (hk : k < 4 * W) :
    gridRow W D (univGridWireW W D i k) = i := by
  simp only [gridRow, univGridWireW_eq]
  have hsub : univInputLenW W D + i * (4 * W) + k - univInputLenW W D = k + (4 * W) * i := by
    rw [mul_comm]; omega
  rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]

lemma gridCol_univGridWireW {W D i k : ℕ} (hk : k < 4 * W) :
    gridCol W D (univGridWireW W D i k) = k := by
  simp only [gridCol, univGridWireW_eq]
  have hsub : univInputLenW W D + i * (4 * W) + k - univInputLenW W D = k + (4 * W) * i := by
    rw [mul_comm]; omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

lemma gridRow_lt {W D q : ℕ} (hW : 0 < W) (hq : isGridWire W D q) :
    gridRow W D q < W := by
  simp only [gridRow, isGridWire, univPortWireW_eq] at *
  have hsub : q - univInputLenW W D < 4 * W * W := by omega
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  nlinarith

lemma gridCol_lt {W D q : ℕ} (hW : 0 < W) : gridCol W D q < 4 * W :=
  Nat.mod_lt _ (by omega)

lemma univGridWireW_gridRow_gridCol {W D q : ℕ} (hq : isGridWire W D q) :
    univGridWireW W D (gridRow W D q) (gridCol W D q) = q := by
  simp only [univGridWireW_eq, gridRow, gridCol, isGridWire] at *
  have h := Nat.div_add_mod (q - univInputLenW W D) (4 * W)
  rw [mul_comm] at h; omega

/-! ### Part 2: Well-Formedness Helpers & `wellFormed_universalLayeredSimFromW` -/

lemma wellFormedGateLayer_reverse {W : ℕ} {layer : List GateCode}
    (h : WellFormedGateLayer W layer) : WellFormedGateLayer W layer.reverse := by
  rw [wellFormedGateLayer_iff] at h ⊢
  refine ⟨fun g hg ↦ h.1 g (List.mem_reverse.mp hg), ?_⟩
  have hperm : (layer.reverse.flatMap gateCodeWires).Perm (layer.flatMap gateCodeWires) := by
    clear h
    induction layer with
    | nil => simp
    | cons g gs ih =>
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact (List.perm_append_comm).trans (List.Perm.append_left _ ih)
  exact hperm.nodup_iff.mpr h.2

lemma wellFormedGateLayer_flatMap_range {W n : ℕ} (f : ℕ → List GateCode)
    (hwf : ∀ i < n, WellFormedGateLayer W (f i))
    (hdisj : ∀ i₁ < n, ∀ i₂ < n, i₁ ≠ i₂ →
      ∀ g₁ ∈ f i₁, ∀ g₂ ∈ f i₂, ∀ w ∈ gateCodeWires g₁, w ∉ gateCodeWires g₂) :
    WellFormedGateLayer W ((List.range n).flatMap f) := by
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · obtain ⟨i, hi, hgi⟩ := List.mem_flatMap.mp hg
    exact ((wellFormedGateLayer_iff W _).mp (hwf i (List.mem_range.mp hi))).1 g hgi
  · rw [List.flatMap_assoc, List.nodup_flatMap]
    refine ⟨fun i hi ↦ ((wellFormedGateLayer_iff W _).mp (hwf i (List.mem_range.mp hi))).2, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab w hw₁ hw₂
    simp only [List.length_range] at ha hb
    simp only [List.getElem_range, List.mem_flatMap] at hw₁ hw₂
    obtain ⟨g₁, hg₁, hwg₁⟩ := hw₁
    obtain ⟨g₂, hg₂, hwg₂⟩ := hw₂
    exact hdisj a ha b hb (Nat.ne_of_lt hab) g₁ hg₁ g₂ hg₂ w hwg₁ hwg₂

lemma wellFormedGateLayer_cswap_getD {m c u v s : ℕ}
    (hc : c < m) (hu : u < m) (hv : v < m) (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v) :
    WellFormedGateLayer m ((cswapLayers c u v).getD s []) := by
  rw [wellFormedGateLayer_iff, cswapLayers_eq]
  rcases s with _ | _ | _ | s
  · simp [GateCode.WellFormed, hu, hv, huv]
  · simp [GateCode.WellFormed, hc, hu, hv, hcu, hcv.symm, huv.symm]
  · simp [GateCode.WellFormed, hu, hv, huv]
  · simp

lemma mem_gateCodeWires_cswap_getD {c u v s : ℕ} {g : GateCode}
    (hg : g ∈ (cswapLayers c u v).getD s []) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    w = c ∨ w = u ∨ w = v := by
  rw [cswapLayers_eq] at hg
  rcases s with _ | _ | _ | s
  · simp only [List.getD_cons_zero, List.mem_singleton] at hg
    subst hg; simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hg
    subst hg; simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hg
    subst hg; simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  · simp at hg

lemma mem_gateCodeWires_routeTreeLevel {h leafBase step ctrlBase r s : ℕ} (hr : r < h)
    {g : GateCode} (hg : g ∈ (routeTreeLevel h leafBase step ctrlBase r).getD s [])
    {w : ℕ} (hw : w ∈ gateCodeWires g) :
    (∃ t < 2 ^ h, w = leafBase + t * step) ∨ (∃ c < 2 ^ h - 1, w = ctrlBase + c) := by
  rw [routeTreeLevel_eq] at hg
  have hst : 0 < 2 ^ (h - 1 - r) := pow_pos (by norm_num) _
  have hpow : 2 ^ r * (2 * 2 ^ (h - 1 - r)) = 2 ^ h := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hlt_u : ∀ j < 2 ^ r, j * (2 * 2 ^ (h - 1 - r)) < 2 ^ h := fun j hj ↦ by
    have : (j + 1) * (2 * 2 ^ (h - 1 - r)) ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) :=
      Nat.mul_le_mul_right _ hj
    nlinarith
  have hlt_v : ∀ j < 2 ^ r, j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < 2 ^ h := fun j hj ↦ by
    have : (j + 1) * (2 * 2 ^ (h - 1 - r)) ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) :=
      Nat.mul_le_mul_right _ hj
    nlinarith
  have hlt_c : ∀ j < 2 ^ r, 2 ^ r - 1 + j < 2 ^ h - 1 := fun j hj ↦ by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ, mul_two] at h2; omega
  rcases s with _ | _ | _ | s
  · simp only [List.getD_cons_zero, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl ⟨_, hlt_u j hj, rfl⟩
    · exact Or.inl ⟨_, hlt_v j hj, rfl⟩
  · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl ⟨_, hlt_v j hj, rfl⟩
    · exact Or.inr ⟨_, hlt_c j hj, rfl⟩
    · exact Or.inl ⟨_, hlt_u j hj, rfl⟩
  · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl ⟨_, hlt_u j hj, rfl⟩
    · exact Or.inl ⟨_, hlt_v j hj, rfl⟩
  · simp at hg

lemma wellFormedGateLayer_routeTreeLevel_getD {m h leafBase step ctrlBase r s : ℕ}
    (hstep : 0 < step) (hr : r < h)
    (hleaf : leafBase + 2 ^ h * step ≤ m) (hctrl : ctrlBase + 2 ^ h ≤ m)
    (hdisj : ∀ t < 2 ^ h, ∀ c < 2 ^ h - 1, leafBase + t * step ≠ ctrlBase + c) :
    WellFormedGateLayer m ((routeTreeLevel h leafBase step ctrlBase r).getD s []) := by
  have hcl := isClassical_routeTreeLayers hstep hleaf hctrl hdisj
  rw [wellFormedGateLayer_iff]
  refine ⟨fun g hg ↦ ?_, ?_⟩
  · refine (hcl g ?_).2
    rw [List.mem_flatten]
    refine ⟨(routeTreeLevel h leafBase step ctrlBase r).getD s [], ?_, hg⟩
    rw [routeTreeLayers_eq, List.mem_flatMap]
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    rcases s with _ | _ | _ | s
    · simp [routeTreeLevel_eq]
    · simp [routeTreeLevel_eq]
    · simp [routeTreeLevel_eq]
    · simp [routeTreeLevel_eq] at hg
  · have hst : 0 < 2 ^ (h - 1 - r) := pow_pos (by norm_num) _
    have hpow : 2 ^ r * (2 * 2 ^ (h - 1 - r)) = 2 ^ h := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hlt_u : ∀ j < 2 ^ r, j * (2 * 2 ^ (h - 1 - r)) < 2 ^ h := fun j hj ↦ by
      have : (j + 1) * (2 * 2 ^ (h - 1 - r)) ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) :=
        Nat.mul_le_mul_right _ hj
      nlinarith
    have hlt_v : ∀ j < 2 ^ r, j * (2 * 2 ^ (h - 1 - r)) + 2 ^ (h - 1 - r) < 2 ^ h := fun j hj ↦ by
      have : (j + 1) * (2 * 2 ^ (h - 1 - r)) ≤ 2 ^ r * (2 * 2 ^ (h - 1 - r)) :=
        Nat.mul_le_mul_right _ hj
      nlinarith
    have hlt_c : ∀ j < 2 ^ r, 2 ^ r - 1 + j < 2 ^ h - 1 := fun j hj ↦ by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ, mul_two] at h2; omega
    have hlinj : ∀ t₁ t₂, leafBase + t₁ * step = leafBase + t₂ * step → t₁ = t₂ := fun t₁ t₂ he ↦
      Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel he)
    rcases s with _ | _ | _ | s
    · simp only [routeTreeLevel_eq, List.getD_cons_zero, List.flatMap_map, List.nodup_flatMap]
      refine ⟨fun j _ ↦ by simp [gateCodeWires_eq]; omega, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab w hw₁ hw₂
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range, gateCodeWires_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;> (have := hlinj _ _ h; nlinarith)
    · simp only [routeTreeLevel_eq, List.getD_cons_succ, List.getD_cons_zero, List.flatMap_map,
        List.nodup_flatMap]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hj' := List.mem_range.mp hj
        simp only [gateCodeWires_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hdisj _ (hlt_v j hj') _ (hlt_c j hj'),
          fun he ↦ by have := hlinj _ _ he; omega⟩,
          (hdisj _ (hlt_u j hj') _ (hlt_c j hj')).symm⟩
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab w hw₁ hw₂
        simp only [List.length_range] at ha hb
        simp only [List.getElem_range, gateCodeWires_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hw₁ hw₂
        rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h | h | h
        · have := hlinj _ _ h; nlinarith
        · exact hdisj _ (hlt_v a ha) _ (hlt_c b hb) h
        · have := hlinj _ _ h; nlinarith
        · exact hdisj _ (hlt_v b hb) _ (hlt_c a ha) h.symm
        · omega
        · exact hdisj _ (hlt_u b hb) _ (hlt_c a ha) h.symm
        · have := hlinj _ _ h; nlinarith
        · exact hdisj _ (hlt_u a ha) _ (hlt_c b hb) h
        · have := hlinj _ _ h; nlinarith
    · simp only [routeTreeLevel_eq, List.getD_cons_succ, List.getD_cons_zero, List.flatMap_map,
        List.nodup_flatMap]
      refine ⟨fun j _ ↦ by simp [gateCodeWires_eq]; omega, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab w hw₁ hw₂
      simp only [List.length_range] at ha hb
      simp only [List.getElem_range, gateCodeWires_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;> (have := hlinj _ _ h; nlinarith)
    · simp [routeTreeLevel_eq]

lemma wellFormedGateLayer_execSlot_getD {m p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc s : ℕ}
    (hnd : [p₀, p₁, p₂, isH, isNot, isCnot, isTof, tmp, hAnc].Nodup)
    (hlt : ∀ w ∈ [p₀, p₁, p₂, isH, isNot, isCnot, isTof, tmp, hAnc], w < m) :
    WellFormedGateLayer m
      ((execSlotLayers p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc).getD s []) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  have hp₀ : p₀ < m := hlt p₀ (by simp)
  have hp₁ : p₁ < m := hlt p₁ (by simp)
  have hp₂ : p₂ < m := hlt p₂ (by simp)
  have hH : isH < m := hlt isH (by simp)
  have hN : isNot < m := hlt isNot (by simp)
  have hC : isCnot < m := hlt isCnot (by simp)
  have hT : isTof < m := hlt isTof (by simp)
  have htmp : tmp < m := hlt tmp (by simp)
  have hA : hAnc < m := hlt hAnc (by simp)
  rw [wellFormedGateLayer_iff, execSlotLayers_eq, cswapLayers_eq]
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | s <;>
    simp [GateCode.WellFormed, hp₀, hp₁, hp₂, hH, hN, hC, hT, htmp, hA, hnd, Ne.symm]

lemma mem_gateCodeWires_execSlot_getD {p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc s : ℕ}
    {g : GateCode}
    (hg : g ∈ (execSlotLayers p₀ p₁ p₂ isH isNot isCnot isTof tmp hAnc).getD s [])
    {w : ℕ} (hw : w ∈ gateCodeWires g) :
    w ∈ [p₀, p₁, p₂, isH, isNot, isCnot, isTof, tmp, hAnc] := by
  rw [execSlotLayers_eq, cswapLayers_eq] at hg
  simp only [List.cons_append, List.nil_append] at hg
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | s <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.mem_singleton,
      List.not_mem_nil] at hg
  all_goals
    subst hg
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    tauto

lemma execSlot_nodup_lt {W D ℓ g : ℕ} (_hW : 0 < W) (hℓ : ℓ < D) (hg : g < W) :
    let ws := [univPortWireW W D (3 * g), univPortWireW W D (3 * g + 1),
      univPortWireW W D (3 * g + 2), univGateCtrlW W ℓ g, univGateCtrlW W ℓ g + 1,
      univGateCtrlW W ℓ g + 2, univGateCtrlW W ℓ g + 3, univTmpWireW W D g,
      univHAncWireW W D ℓ g]
    ws.Nodup ∧ ∀ w ∈ ws, w < univWidthW W D := by
  have hgc3 := univGateCtrlW_lt_inputLen hℓ hg (off := 3) (by omega)
  have hℓW : (ℓ + 1) * W ≤ D * W := Nat.mul_le_mul_right _ hℓ
  have hp0_ge : univInputLenW W D ≤ univPortWireW W D (3 * g) := by
    simp only [univPortWireW_eq]; omega
  have hp1_eq : univPortWireW W D (3 * g + 1) = univPortWireW W D (3 * g) + 1 := by
    simp only [univPortWireW_eq]; omega
  have hp2_eq : univPortWireW W D (3 * g + 2) = univPortWireW W D (3 * g) + 2 := by
    simp only [univPortWireW_eq]; omega
  have hp2_lt : univPortWireW W D (3 * g) + 2 < univTmpWireW W D g := by
    simp only [univPortWireW_eq, univTmpWireW_eq]; omega
  have htmp_lt : univTmpWireW W D g < univHAncWireW W D ℓ g := by
    simp only [univTmpWireW_eq, univHAncWireW_eq]; omega
  have hA_lt : univHAncWireW W D ℓ g < univWidthW W D := by
    simp only [univHAncWireW_eq, univWidthW_eq]; nlinarith
  refine ⟨?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    omega
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma execSlot_disj {W D ℓ g₁ g₂ : ℕ} (hℓ : ℓ < D) (hg₁ : g₁ < W) (hg₂ : g₂ < W)
    (hne : g₁ ≠ g₂) {w : ℕ}
    (h1 : w ∈ [univPortWireW W D (3 * g₁), univPortWireW W D (3 * g₁ + 1),
      univPortWireW W D (3 * g₁ + 2), univGateCtrlW W ℓ g₁, univGateCtrlW W ℓ g₁ + 1,
      univGateCtrlW W ℓ g₁ + 2, univGateCtrlW W ℓ g₁ + 3, univTmpWireW W D g₁,
      univHAncWireW W D ℓ g₁])
    (h2 : w ∈ [univPortWireW W D (3 * g₂), univPortWireW W D (3 * g₂ + 1),
      univPortWireW W D (3 * g₂ + 2), univGateCtrlW W ℓ g₂, univGateCtrlW W ℓ g₂ + 1,
      univGateCtrlW W ℓ g₂ + 2, univGateCtrlW W ℓ g₂ + 3, univTmpWireW W D g₂,
      univHAncWireW W D ℓ g₂]) : False := by
  have hg1c := univGateCtrlW_lt_inputLen hℓ hg₁ (off := 3) (by omega)
  have hg2c := univGateCtrlW_lt_inputLen hℓ hg₂ (off := 3) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  simp only [univPortWireW_eq, univTmpWireW_eq, univHAncWireW_eq] at *
  have hg1_eq : univGateCtrlW W ℓ g₁ = univLayerCtrlW W ℓ + 8 * W * W + 4 * g₁ := rfl
  have hg2_eq : univGateCtrlW W ℓ g₂ = univLayerCtrlW W ℓ + 8 * W * W + 4 * g₂ := rfl
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with h | h | h | h | h | h | h | h | h <;> omega

theorem wellFormed_universalLayeredSimFromW (p D : ℕ) :
    (universalLayeredSimFromW p (2 ^ p) D).WellFormed (univInputLenW (2 ^ p) D) := by
  let W := 2 ^ p
  have hWpos : 0 < W := pow_pos (by norm_num) p
  have h4W : 2 ^ (p + 2) = 4 * W := by simp [W, pow_add]; ring
  have hcap1 : 2 ^ (p + 2) ≤ 4 * W := le_of_eq h4W
  have hcap2 : 2 ^ p ≤ 4 * W := by change W ≤ 4 * W; omega
  rw [LayeredCircuit.wellFormed_iff]
  refine ⟨by simp only [universalLayeredSimFromW_eq, univWidthW_eq]; omega,
    by simp only [universalLayeredSimFromW_eq, univWidthW_eq, univInputLenW_eq]; omega, ?_⟩
  intro layer hlayer
  simp only [universalLayeredSimFromW_eq, List.mem_flatMap, List.mem_range] at hlayer
  obtain ⟨ℓ, hℓ, hlayer⟩ := hlayer
  have hWf_rt : ∀ L ∈ univRouteLayers p W D ℓ, WellFormedGateLayer (univWidthW W D) L := by
    intro L hL
    simp only [univRouteLayers_eq, List.mem_append] at hL
    rcases hL with ((hL | hL) | hL) | hL
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
      refine wellFormedGateLayer_flatMap_range _ (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ hne g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_)
      · have hrc := univRowCtrlW_lt_inputLen hℓ hi (off := 0) (by omega)
        have hgw := univGridWireW_lt_width (D := D) hi (k := 0) (by omega)
        have hrc_ge : W ≤ univRowCtrlW W ℓ i := by
          simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
        have hgw_ge : univInputLenW W D ≤ univGridWireW W D i 0 := by
          simp only [univGridWireW_eq]; omega
        have hinp := univInputLenW_le_width W D
        exact wellFormedGateLayer_cswap_getD (by omega) (by omega) hgw
          (by omega) (by omega) (by omega)
      · have h1 := mem_gateCodeWires_cswap_getD hg₁ hw₁
        have h2 := mem_gateCodeWires_cswap_getD hg₂ hw₂
        have hr1 := univRowCtrlW_lt_inputLen hℓ hi₁ (off := 0) (by omega)
        have hr2 := univRowCtrlW_lt_inputLen hℓ hi₂ (off := 0) (by omega)
        have hr1_ge : W ≤ univRowCtrlW W ℓ i₁ := by
          simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
        have hr2_ge : W ≤ univRowCtrlW W ℓ i₂ := by
          simp only [univRowCtrlW_eq, univLayerCtrlW_eq]; omega
        have hg1_ge : univInputLenW W D ≤ univGridWireW W D i₁ 0 := by
          simp only [univGridWireW_eq]; omega
        have hg2_ge : univInputLenW W D ≤ univGridWireW W D i₂ 0 := by
          simp only [univGridWireW_eq]; omega
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
        · exact univRowCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 0) (off₂ := 0) hne
            (by omega) (by omega) (by simpa using h)
        · omega
        · omega
        · omega
        · exact hne h
        · omega
        · omega
        · omega
        · exact hne (univGridWireW_inj (by omega) (by omega) h).1
    · obtain ⟨r, hr, hL⟩ := List.mem_flatMap.mp hL
      have hr' := List.mem_range.mp hr
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
      refine wellFormedGateLayer_flatMap_range _ (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ hne g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_)
      · rw [routeTreeLevelFromW_eq hcap1 hr']
        have hiu : (i + 1) * (4 * W) ≤ W * (4 * W) := Nat.mul_le_mul_right _ hi
        have hrc := univRowCtrlW_lt_inputLen hℓ hi (off := 4 * W - 1) (by omega)
        have hinp : univInputLenW W D + 1 ≤ univWidthW W D := by simp only [univWidthW_eq]; omega
        exact wellFormedGateLayer_routeTreeLevel_getD Nat.one_pos hr'
          (by rw [h4W]; simp only [univGridWireW_eq, univWidthW_eq]; nlinarith)
          (by rw [h4W]; omega)
          (fun t ht c hc ↦ by
            have h1 := univRowCtrlW_lt_inputLen hℓ hi (off := 1 + c) (by rw [h4W] at hc; omega)
            have h2 : univInputLenW W D ≤ univGridWireW W D i 0 + t * 1 := by
              simp only [univGridWireW_eq]; omega
            omega)
      · rw [routeTreeLevelFromW_eq hcap1 hr'] at hg₁ hg₂
        have h1 := mem_gateCodeWires_routeTreeLevel hr' hg₁ hw₁
        have h2 := mem_gateCodeWires_routeTreeLevel hr' hg₂ hw₂
        rcases h1 with ⟨t₁, ht₁, rfl⟩ | ⟨c₁, hc₁, rfl⟩ <;>
          rcases h2 with ⟨t₂, ht₂, he⟩ | ⟨c₂, hc₂, he⟩
        · have he' : univGridWireW W D i₁ t₁ = univGridWireW W D i₂ t₂ := by
            simp only [univGridWireW_eq] at *; omega
          exact hne (univGridWireW_inj (by rw [h4W] at ht₁; omega)
            (by rw [h4W] at ht₂; omega) he').1
        · have hc := univRowCtrlW_lt_inputLen hℓ hi₂ (off := 1 + c₂) (by rw [h4W] at hc₂; omega)
          have hg : univInputLenW W D ≤ univGridWireW W D i₁ 0 + t₁ * 1 := by
            simp only [univGridWireW_eq]; omega
          omega
        · have hc := univRowCtrlW_lt_inputLen hℓ hi₁ (off := 1 + c₁) (by rw [h4W] at hc₁; omega)
          have hg : univInputLenW W D ≤ univGridWireW W D i₂ 0 + t₂ * 1 := by
            simp only [univGridWireW_eq]; omega
          omega
        · exact univRowCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 1 + c₁) (off₂ := 1 + c₂) hne
            (by rw [h4W] at hc₁; omega) (by rw [h4W] at hc₂; omega) (by omega)
    · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
      refine wellFormedGateLayer_reverse ?_
      rw [List.mem_reverse] at hL₀
      obtain ⟨r, hr, hL₀⟩ := List.mem_flatMap.mp hL₀
      have hr' := List.mem_range.mp hr
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL₀
      refine wellFormedGateLayer_flatMap_range _ (fun k hk ↦ ?_)
        (fun k₁ hk₁ k₂ hk₂ hne g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_)
      · rw [routeTreeLevelFromW_eq hcap2 hr']
        have hcc := univColCtrlW_lt_inputLen hℓ hk (off := W - 1) (by omega)
        have hinp : univInputLenW W D + 1 ≤ univWidthW W D := by simp only [univWidthW_eq]; omega
        exact wellFormedGateLayer_routeTreeLevel_getD (by omega) hr'
          (by change univGridWireW W D 0 k + W * (4 * W) ≤ univWidthW W D
              simp only [univGridWireW_eq, univWidthW_eq]; nlinarith)
          (by change univColCtrlW W ℓ k + 1 + W ≤ univWidthW W D; omega)
          (fun t ht c hc ↦ by
            have hc' : c < W - 1 := hc
            have h1 := univColCtrlW_lt_inputLen hℓ hk (off := 1 + c) (by omega)
            have h2 : univInputLenW W D ≤ univGridWireW W D 0 k + t * (4 * W) := by
              simp only [univGridWireW_eq]; omega
            omega)
      · rw [routeTreeLevelFromW_eq hcap2 hr'] at hg₁ hg₂
        have h1 := mem_gateCodeWires_routeTreeLevel hr' hg₁ hw₁
        have h2 := mem_gateCodeWires_routeTreeLevel hr' hg₂ hw₂
        rcases h1 with ⟨t₁, ht₁, rfl⟩ | ⟨c₁, hc₁, rfl⟩ <;>
          rcases h2 with ⟨t₂, ht₂, he⟩ | ⟨c₂, hc₂, he⟩
        · have he' : univGridWireW W D t₁ k₁ = univGridWireW W D t₂ k₂ := by
            simp only [univGridWireW_eq] at *; omega
          exact hne (univGridWireW_inj hk₁ hk₂ he').2
        · have hc₂' : c₂ < W - 1 := hc₂
          have hc := univColCtrlW_lt_inputLen hℓ hk₂ (off := 1 + c₂) (by omega)
          have hg : univInputLenW W D ≤ univGridWireW W D 0 k₁ + t₁ * (4 * W) := by
            simp only [univGridWireW_eq]; omega
          omega
        · have hc₁' : c₁ < W - 1 := hc₁
          have hc := univColCtrlW_lt_inputLen hℓ hk₁ (off := 1 + c₁) (by omega)
          have hg : univInputLenW W D ≤ univGridWireW W D 0 k₂ + t₂ * (4 * W) := by
            simp only [univGridWireW_eq]; omega
          omega
        · have hc₁' : c₁ < W - 1 := hc₁; have hc₂' : c₂ < W - 1 := hc₂
          exact univColCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 1 + c₁) (off₂ := 1 + c₂) hne
            (by omega) (by omega) (by omega)
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
      refine wellFormedGateLayer_flatMap_range _ (fun k hk ↦ ?_)
        (fun k₁ hk₁ k₂ hk₂ hne g₁ hg₁ g₂ hg₂ w hw₁ hw₂ ↦ ?_)
      · have hcc := univColCtrlW_lt_inputLen hℓ hk (off := 0) (by omega)
        have hgp := univGridWireW_lt_port (D := D) hWpos hk
        have hpw := univPortWireW_lt_width (D := D) hk
        have hgw := univGridWireW_lt_width (D := D) hWpos hk
        have hinp := univInputLenW_le_width W D
        have hg_ge : univInputLenW W D ≤ univGridWireW W D 0 k := by
          simp only [univGridWireW_eq]; omega
        have hp_ge : univPortWireW W D 0 ≤ univPortWireW W D k := by
          simp only [univPortWireW_eq]; omega
        exact wellFormedGateLayer_cswap_getD (by omega) hpw hgw
          (by omega) (by omega) (by omega)
      · have h1 := mem_gateCodeWires_cswap_getD hg₁ hw₁
        have h2 := mem_gateCodeWires_cswap_getD hg₂ hw₂
        have hc1 := univColCtrlW_lt_inputLen hℓ hk₁ (off := 0) (by omega)
        have hc2 := univColCtrlW_lt_inputLen hℓ hk₂ (off := 0) (by omega)
        have hg1p := univGridWireW_lt_port (D := D) hWpos hk₁
        have hg2p := univGridWireW_lt_port (D := D) hWpos hk₂
        have hg1_ge : univInputLenW W D ≤ univGridWireW W D 0 k₁ := by
          simp only [univGridWireW_eq]; omega
        have hg2_ge : univInputLenW W D ≤ univGridWireW W D 0 k₂ := by
          simp only [univGridWireW_eq]; omega
        have hp1_ge : univPortWireW W D 0 ≤ univPortWireW W D k₁ := by
          simp only [univPortWireW_eq]; omega
        have hp2_ge : univPortWireW W D 0 ≤ univPortWireW W D k₂ := by
          simp only [univPortWireW_eq]; omega
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
        · exact univColCtrlW_disj (W := W) (ℓ := ℓ) (off₁ := 0) (off₂ := 0) hne
            (by omega) (by omega) (by simpa using h)
        · omega
        · omega
        · omega
        · simp only [univPortWireW_eq] at h; omega
        · omega
        · omega
        · omega
        · simp only [univGridWireW_eq] at h; omega
  simp only [univMacroLayer_eq, List.mem_append, List.mem_map, List.mem_reverse] at hlayer
  rcases hlayer with (hL | hL) | ⟨L₀, hL₀, rfl⟩
  · exact hWf_rt layer hL
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
    refine wellFormedGateLayer_flatMap_range _ (fun g hg ↦ ?_)
      (fun g₁ hg₁ g₂ hg₂ hne c₁ hc₁ c₂ hc₂ w hw₁ hw₂ ↦ ?_)
    · obtain ⟨hnd, hlt⟩ := execSlot_nodup_lt (D := D) hWpos hℓ hg
      exact wellFormedGateLayer_execSlot_getD hnd hlt
    · exact execSlot_disj hℓ hg₁ hg₂ hne (mem_gateCodeWires_execSlot_getD hc₁ hw₁)
        (mem_gateCodeWires_execSlot_getD hc₂ hw₂)
  · exact wellFormedGateLayer_reverse (hWf_rt L₀ hL₀)

end Papers.arxiv_2608_19158
