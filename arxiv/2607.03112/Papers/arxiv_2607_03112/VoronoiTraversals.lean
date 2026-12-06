module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03112.DiscreteTraversals
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orientable Interval Homeomorphisms and Voronoi-Induced Traversals (Section 4.2, Part 1)

This module formalizes orientable homeomorphisms of `[0, 1]`, intrinsic curve Voronoi cells with
lexicographic tie-breaking, and the forward consistency and cardinality barrier of Proposition 5
(Section 4.2, `main.tex:419-442`) of Ebbens, Lu, and Munteanu
(*Dimension Reduction for Curves: Simplified and Generalized*, arXiv:2607.03112).

## Main definitions

* `Papers.arxiv_2607_03112.OrientableIntervalHomeo`: orientation-preserving `[0, 1] ≃ₜ [0, 1]`.
* `Papers.arxiv_2607_03112.curveVoronoiCell`: intrinsic curve Voronoi cell with lexicographic
  tie-breaking on `[0, 1]`.
* `Papers.arxiv_2607_03112.inducedTraversal`: discrete traversal `T_h` induced by `h`.

## Main results

* `Papers.arxiv_2607_03112.inducedTraversal_isTraversalSet`: Proposition 5 forward direction.
* `Papers.arxiv_2607_03112.card_inducedTraversal_le`: universal bound `|T_h| ≤ m' + m'' - 2`.
* `Papers.arxiv_2607_03112.exists_traversal_not_inducedTraversal`: counterexample showing the
  literal converse of Proposition 5 fails for diagonal-free traversals.
-/

public section

open Finset Set

namespace Papers.arxiv_2607_03112

/-! ### Part 2: Orientable homeomorphisms of `[0, 1]` and intrinsic curve Voronoi cells -/

/-- An **orientable homeomorphism of `[0, 1]`** fixing `0` (and hence fixing `1` and strictly
increasing), modeling an orientable homeomorphism between polygonal curves `f, g : [0, 1] → ℝ^d`
satisfying `h(f(0)) = g(0)` (Section 4.2, `main.tex:423-425`). -/
@[ext]
structure OrientableIntervalHomeo where
  /-- The underlying homeomorphism `[0, 1] ≃ₜ [0, 1]`. -/
  toHomeomorph : unitInterval ≃ₜ unitInterval
  /-- Orientation / starting-point preservation `h(0) = 0`. -/
  map_zero : toHomeomorph 0 = 0

attribute [nolint defsWithUnderscore] OrientableIntervalHomeo.toHomeomorph

namespace OrientableIntervalHomeo

/-- Every `OrientableIntervalHomeo` is strictly increasing. -/
theorem strictMono (h : OrientableIntervalHomeo) : StrictMono h.toHomeomorph := by
  intro a b hab
  by_contra hge
  have hlt : h.toHomeomorph b < h.toHomeomorph a :=
    lt_of_le_of_ne (le_of_not_gt hge) fun heq => hab.ne (h.toHomeomorph.injective heq.symm)
  -- Since `h 0 = 0 ≤ h b < h a`, `a ≠ 0` and IVT on `[0, a]` hits `h b` at some `c ∈ [0, a]`,
  -- contradicting injectivity since `c ≤ a < b`.
  have hmem : h.toHomeomorph b ∈ Set.Icc (h.toHomeomorph 0) (h.toHomeomorph a) := by
    rw [h.map_zero]
    exact ⟨(h.toHomeomorph b).2.1, hlt.le⟩
  have ha0 : (0 : unitInterval) ≤ a := a.2.1
  have hivt := intermediate_value_Icc ha0 h.toHomeomorph.continuous.continuousOn hmem
  obtain ⟨c, hcIcc, hcb⟩ := hivt
  have hceq : c = b := h.toHomeomorph.injective hcb
  exact (lt_of_le_of_lt hcIcc.2 hab).ne hceq

/-- Every `OrientableIntervalHomeo` maps `1` to `1`. -/
theorem map_one (h : OrientableIntervalHomeo) : h.toHomeomorph 1 = 1 := by
  obtain ⟨x, hx⟩ := h.toHomeomorph.surjective 1
  have hx1 : x ≤ (1 : unitInterval) := x.2.2
  have hle : h.toHomeomorph x ≤ h.toHomeomorph 1 := h.strictMono.monotone hx1
  rw [hx] at hle
  exact le_antisymm (h.toHomeomorph 1).2.2 hle

theorem symm_strictMono (h : OrientableIntervalHomeo) : StrictMono h.toHomeomorph.symm := by
  intro a b hab
  by_contra hge
  have hle : h.toHomeomorph.symm b ≤ h.toHomeomorph.symm a := le_of_not_gt hge
  have := h.strictMono.monotone hle
  simp only [Homeomorph.apply_symm_apply] at this
  exact not_le_of_gt hab this

theorem symm_map_zero (h : OrientableIntervalHomeo) : h.toHomeomorph.symm 0 = 0 := by
  apply h.toHomeomorph.injective
  simp [h.map_zero]

theorem symm_map_one (h : OrientableIntervalHomeo) : h.toHomeomorph.symm 1 = 1 := by
  apply h.toHomeomorph.injective
  simp [h.map_one]

/-- Inverse of an orientable interval homeomorphism. -/
@[nolint defsWithUnderscore]
def symm (h : OrientableIntervalHomeo) : OrientableIntervalHomeo where
  toHomeomorph := h.toHomeomorph.symm
  map_zero := h.symm_map_zero

/-- Composition of orientable interval homeomorphisms (`h₁` followed by `h₂`). -/
@[nolint defsWithUnderscore]
def comp (h₂ h₁ : OrientableIntervalHomeo) : OrientableIntervalHomeo where
  toHomeomorph := h₁.toHomeomorph.trans h₂.toHomeomorph
  map_zero := by simp [h₁.map_zero, h₂.map_zero]

@[simp]
theorem symm_apply (h : OrientableIntervalHomeo) (r : unitInterval) :
    h.symm.toHomeomorph r = h.toHomeomorph.symm r := by rfl

@[simp]
theorem comp_apply (h₂ h₁ : OrientableIntervalHomeo) (r : unitInterval) :
    (h₂.comp h₁).toHomeomorph r = h₂.toHomeomorph (h₁.toHomeomorph r) := by rfl

private noncomputable def ofKnotsWithSpec {L : ℕ} (hL : 2 ≤ L)
    (x y : Fin L → unitInterval)
    (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : x ⟨0, by omega⟩ = 0) (hx1 : x ⟨L - 1, by omega⟩ = 1)
    (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨L - 1, by omega⟩ = 1) :
    {h : OrientableIntervalHomeo //
      (∀ k : Fin L, h.toHomeomorph (x k) = y k) ∧
      (∀ (i : ℕ) (hi : i + 1 < L) (r : unitInterval),
        x ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r → r ≤ x ⟨i + 1, hi⟩ →
        (h.toHomeomorph r : ℝ) = (y ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) +
          ((r : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) /
            ((x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) *
          ((y ⟨i + 1, hi⟩ : ℝ) - (y ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)))} := by
  classical
  -- For `r ∈ [0, 1]`, find the unique segment index `i ≤ L - 2` with `x i ≤ r ≤ x (i + 1)`.
  let segIdx (r : unitInterval) : ℕ :=
    let S := (Finset.range (L - 1)).filter fun i => ∃ hi : i < L, x ⟨i, hi⟩ ≤ r
    if hS : S.Nonempty then S.max' hS else 0
  have hseg_lt : ∀ r : unitInterval, segIdx r + 1 < L := by
    intro r
    dsimp only [segIdx]
    split_ifs with hS
    · have hmem := Finset.max'_mem _ hS
      have := Finset.mem_range.1 (Finset.mem_filter.1 hmem).1
      omega
    · omega
  have hseg_mem : ∀ r : unitInterval,
      x ⟨segIdx r, Nat.lt_of_succ_lt (hseg_lt r)⟩ ≤ r ∧
      r ≤ x ⟨segIdx r + 1, hseg_lt r⟩ := by
    intro r
    let S := (Finset.range (L - 1)).filter fun i => ∃ hi : i < L, x ⟨i, hi⟩ ≤ r
    have h0S : 0 ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, ?_⟩
      rw [hx0]; exact r.2.1
    have hS : S.Nonempty := ⟨0, h0S⟩
    have hidx : segIdx r = S.max' hS := by simp only [segIdx, S, hS, ↓reduceDIte]
    have hmem := Finset.max'_mem S hS
    obtain ⟨h_lt, h_le⟩ := (Finset.mem_filter.1 hmem).2
    refine ⟨?_, ?_⟩
    · have hfin : (⟨segIdx r, Nat.lt_of_succ_lt (hseg_lt r)⟩ : Fin L) = ⟨S.max' hS, h_lt⟩ :=
        Fin.ext hidx
      rw [hfin]
      exact h_le
    · by_cases htop : S.max' hS + 1 < L - 1
      · by_contra hgt
        push Not at hgt
        have hfin1 : (⟨segIdx r + 1, hseg_lt r⟩ : Fin L) = ⟨S.max' hS + 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hfin1] at hgt
        have hmem1 : S.max' hS + 1 ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 htop, by omega, hgt.le⟩
        have := Finset.le_max' S _ hmem1
        omega
      · have heq : S.max' hS + 1 = L - 1 := by
          have := Finset.mem_range.1 (Finset.mem_filter.1 hmem).1
          omega
        have hxlast : x ⟨segIdx r + 1, hseg_lt r⟩ = 1 := by
          have : (⟨segIdx r + 1, hseg_lt r⟩ : Fin L) = ⟨L - 1, by omega⟩ := by
            ext; dsimp only; omega
          rw [this, hx1]
        rw [hxlast]; exact r.2.2
  -- Define `f : unitInterval → unitInterval` by affine interpolation on `[x i, x (i + 1)]`.
  let segFun (i : ℕ) (hi : i + 1 < L) (r : unitInterval) : ℝ :=
    let xi : ℝ := x ⟨i, Nat.lt_of_succ_lt hi⟩
    let xi1 : ℝ := x ⟨i + 1, hi⟩
    let yi : ℝ := y ⟨i, Nat.lt_of_succ_lt hi⟩
    let yi1 : ℝ := y ⟨i + 1, hi⟩
    yi + ((r : ℝ) - xi) / (xi1 - xi) * (yi1 - yi)
  have hsegFun_bounds : ∀ (i : ℕ) (hi : i + 1 < L) (r : unitInterval),
      x ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r → r ≤ x ⟨i + 1, hi⟩ →
      (y ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) ≤ segFun i hi r ∧
      segFun i hi r ≤ (y ⟨i + 1, hi⟩ : ℝ) := by
    intro i hi r hlo hhi
    have hxd : (0 : ℝ) < (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) :=
      sub_pos.2 (hx (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin L) < ⟨i + 1, hi⟩ by simp))
    have hyd : (0 : ℝ) < (y ⟨i + 1, hi⟩ : ℝ) - (y ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) :=
      sub_pos.2 (hy (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin L) < ⟨i + 1, hi⟩ by simp))
    have hlam0 : 0 ≤ ((r : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) /
        ((x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) :=
      div_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hlo)) hxd.le
    have hlam1 : ((r : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) /
        ((x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) ≤ 1 :=
      (div_le_one hxd).2 (sub_le_sub_right (Subtype.coe_le_coe.2 hhi) _)
    dsimp only [segFun]
    constructor <;> nlinarith
  let f : unitInterval → unitInterval := fun r =>
    let i := segIdx r
    let hi := hseg_lt r
    ⟨segFun i hi r,
      le_trans (y ⟨i, Nat.lt_of_succ_lt hi⟩).2.1
        (hsegFun_bounds i hi r (hseg_mem r).1 (hseg_mem r).2).1,
      le_trans (hsegFun_bounds i hi r (hseg_mem r).1 (hseg_mem r).2).2
        (y ⟨i + 1, hi⟩).2.2⟩
  -- `f` coincides with `segFun i hi` on every closed interval `[x i, x (i + 1)]`.
  have hf_on_seg : ∀ (i : ℕ) (hi : i + 1 < L) (r : unitInterval),
      x ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r → r ≤ x ⟨i + 1, hi⟩ →
      (f r : ℝ) = segFun i hi r := by
    intro i hi r hlo hhi
    set j := segIdx r
    have hj := hseg_lt r
    have hj_mem := hseg_mem r
    rcases lt_trichotomy i j with hij | rfl | hji
    · -- `i < j`, so `i + 1 ≤ j`, hence `x (i + 1) ≤ x j ≤ r ≤ x (i + 1)`, so `r = x j = x (i + 1)`.
      have hle : x ⟨i + 1, hi⟩ ≤ x ⟨j, Nat.lt_of_succ_lt hj⟩ :=
        hx.monotone (show (⟨i + 1, hi⟩ : Fin L) ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ from
          Nat.succ_le_of_lt hij)
      have heq_r : r = x ⟨i + 1, hi⟩ := le_antisymm hhi (le_trans hle hj_mem.1)
      have heq_idx : i + 1 = j := by
        have hxx : x ⟨i + 1, hi⟩ = x ⟨j, Nat.lt_of_succ_lt hj⟩ :=
          le_antisymm hle (heq_r ▸ hj_mem.1)
        exact congrArg Fin.val (hx.injective hxx)
      have hxd_i : (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) ≠ 0 :=
        (sub_pos.2 (Subtype.coe_lt_coe.2
          (hx (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin L) < ⟨i + 1, hi⟩ by simp)))).ne'
      change segFun j hj r = segFun i hi r
      simp only [segFun, heq_r, div_self hxd_i, one_mul, add_sub_cancel]
      have hfin_eq : (⟨i + 1, hi⟩ : Fin L) = ⟨j, Nat.lt_of_succ_lt hj⟩ := Fin.ext heq_idx
      have hx_eq : (x ⟨i + 1, hi⟩ : ℝ) = (x ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) := by rw [hfin_eq]
      have hy_eq : (y ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) = (y ⟨i + 1, hi⟩ : ℝ) := by rw [hfin_eq]
      rw [hx_eq, sub_self, zero_div, zero_mul, add_zero, hy_eq]
    · rfl
    · -- `j < i`, so `j + 1 ≤ i`, hence `r ≤ x (j + 1) ≤ x i ≤ r`, so `r = x i = x (j + 1)`.
      have hle : x ⟨j + 1, hj⟩ ≤ x ⟨i, Nat.lt_of_succ_lt hi⟩ :=
        hx.monotone (show (⟨j + 1, hj⟩ : Fin L) ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ from
          Nat.succ_le_of_lt hji)
      have heq_r : r = x ⟨i, Nat.lt_of_succ_lt hi⟩ := le_antisymm (le_trans hj_mem.2 hle) hlo
      have heq_idx : j + 1 = i := by
        have hxx : x ⟨j + 1, hj⟩ = x ⟨i, Nat.lt_of_succ_lt hi⟩ :=
          le_antisymm hle (heq_r ▸ hj_mem.2)
        exact congrArg Fin.val (hx.injective hxx)
      have hxd_j : (x ⟨j + 1, hj⟩ : ℝ) - (x ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ) ≠ 0 :=
        (sub_pos.2 (Subtype.coe_lt_coe.2
          (hx (show (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin L) < ⟨j + 1, hj⟩ by simp)))).ne'
      change segFun j hj r = segFun i hi r
      simp only [segFun, heq_r, sub_self, zero_div, zero_mul, add_zero]
      have hfin_eq : (⟨j + 1, hj⟩ : Fin L) = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext heq_idx
      have hx_eq : (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) = (x ⟨j + 1, hj⟩ : ℝ) := by rw [hfin_eq]
      have hy_eq : (y ⟨j + 1, hj⟩ : ℝ) = (y ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) := by rw [hfin_eq]
      rw [hx_eq, div_self hxd_j, one_mul, add_sub_cancel, hy_eq]
  -- Continuity of `f` by gluing over the finite closed cover `[x i, x (i + 1)]`.
  have hf_cont : Continuous f := by
    rw [continuous_induced_rng]
    let K : Fin (L - 1) → Set unitInterval := fun k =>
      Set.Icc (x ⟨k.1, by omega⟩) (x ⟨k.1 + 1, by omega⟩)
    have hK_closed : ∀ k : Fin (L - 1), IsClosed (K k) := fun _ => isClosed_Icc
    have hK_cover : ⋃ k : Fin (L - 1), K k = Set.univ := by
      ext r
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, K, Set.mem_Icc]
      exact ⟨⟨segIdx r, by have := hseg_lt r; omega⟩, hseg_mem r⟩
    have hK_cont : ∀ k : Fin (L - 1), ContinuousOn (fun r => (f r : ℝ)) (K k) := fun k => by
      have hk : k.1 + 1 < L := by omega
      have hc : Continuous (segFun k.1 hk) := by
        unfold segFun
        exact continuous_const.add
          (((continuous_subtype_val.sub continuous_const).div_const _).mul continuous_const)
      refine hc.continuousOn.congr fun r hr => ?_
      exact hf_on_seg k.1 hk r hr.1 hr.2
    exact (locallyFinite_of_finite K).continuous hK_cover hK_closed hK_cont
  -- Strict monotonicity of `f`.
  have hf_strictMono : StrictMono f := by
    intro a b hab
    change (f a : ℝ) < (f b : ℝ)
    set ia := segIdx a
    set ib := segIdx b
    have hia := hseg_lt a
    have hib := hseg_lt b
    have hma := hseg_mem a
    have hmb := hseg_mem b
    by_cases heq : ia = ib
    · have hmb1 : x ⟨ia, Nat.lt_of_succ_lt hia⟩ ≤ b := by
        have hfin : (⟨ia, Nat.lt_of_succ_lt hia⟩ : Fin L) = ⟨ib, Nat.lt_of_succ_lt hib⟩ :=
          Fin.ext heq
        rw [hfin]; exact hmb.1
      have hmb2 : b ≤ x ⟨ia + 1, hia⟩ := by
        have hfin : (⟨ia + 1, hia⟩ : Fin L) = ⟨ib + 1, hib⟩ := by ext; dsimp only; omega
        rw [hfin]; exact hmb.2
      rw [hf_on_seg ia hia a hma.1 hma.2, hf_on_seg ia hia b hmb1 hmb2]
      have hxd : (0 : ℝ) < (x ⟨ia + 1, hia⟩ : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ) :=
        sub_pos.2 (Subtype.coe_lt_coe.2
          (hx (show (⟨ia, Nat.lt_of_succ_lt hia⟩ : Fin L) < ⟨ia + 1, hia⟩ by simp)))
      have hyd : (0 : ℝ) < (y ⟨ia + 1, hia⟩ : ℝ) - (y ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ) :=
        sub_pos.2 (Subtype.coe_lt_coe.2
          (hy (show (⟨ia, Nat.lt_of_succ_lt hia⟩ : Fin L) < ⟨ia + 1, hia⟩ by simp)))
      have hdiv : ((a : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ)) /
          ((x ⟨ia + 1, hia⟩ : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ)) <
          ((b : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ)) /
          ((x ⟨ia + 1, hia⟩ : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ)) :=
        div_lt_div_of_pos_right (sub_lt_sub_right (Subtype.coe_lt_coe.2 hab) _) hxd
      dsimp only [segFun]
      nlinarith
    · have hlt_idx : ia < ib := by
        by_contra hge
        have hgt : ib < ia := lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm heq)
        have hle : x ⟨ib + 1, hib⟩ ≤ x ⟨ia, Nat.lt_of_succ_lt hia⟩ :=
          hx.monotone (show (⟨ib + 1, hib⟩ : Fin L) ≤ ⟨ia, Nat.lt_of_succ_lt hia⟩ from
            Nat.succ_le_of_lt hgt)
        have : b ≤ a := le_trans (le_trans hmb.2 hle) hma.1
        exact not_le_of_gt hab this
      -- If `a = x (ia + 1)` and `b = x ib` with `ia + 1 = ib`, then `a = b`, impossible.
      have hfa_le : (f a : ℝ) ≤ (y ⟨ia + 1, hia⟩ : ℝ) := by
        rw [hf_on_seg ia hia a hma.1 hma.2]
        exact (hsegFun_bounds ia hia a hma.1 hma.2).2
      have hfb_ge : (y ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ) ≤ (f b : ℝ) := by
        rw [hf_on_seg ib hib b hmb.1 hmb.2]
        exact (hsegFun_bounds ib hib b hmb.1 hmb.2).1
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt_idx) with hnext | hgap
      · -- `ia + 1 = ib`: either `a < x (ia + 1)` or `x ib < b`.
        have hfin_next : (⟨ia + 1, hia⟩ : Fin L) = ⟨ib, Nat.lt_of_succ_lt hib⟩ := Fin.ext hnext
        have hy_mid : (y ⟨ia + 1, hia⟩ : ℝ) = (y ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ) := by
          rw [hfin_next]
        by_cases ha_lt : a < x ⟨ia + 1, hia⟩
        · have hxd : (0 : ℝ) < (x ⟨ia + 1, hia⟩ : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ) :=
            sub_pos.2 (Subtype.coe_lt_coe.2
              (hx (show (⟨ia, Nat.lt_of_succ_lt hia⟩ : Fin L) < ⟨ia + 1, hia⟩ by simp)))
          have hyd : (0 : ℝ) < (y ⟨ia + 1, hia⟩ : ℝ) - (y ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ) :=
            sub_pos.2 (Subtype.coe_lt_coe.2
              (hy (show (⟨ia, Nat.lt_of_succ_lt hia⟩ : Fin L) < ⟨ia + 1, hia⟩ by simp)))
          have hlam : ((a : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ)) /
              ((x ⟨ia + 1, hia⟩ : ℝ) - (x ⟨ia, Nat.lt_of_succ_lt hia⟩ : ℝ)) < 1 :=
            (div_lt_one hxd).2 (sub_lt_sub_right (Subtype.coe_lt_coe.2 ha_lt) _)
          have hfa_lt : (f a : ℝ) < (y ⟨ia + 1, hia⟩ : ℝ) := by
            rw [hf_on_seg ia hia a hma.1 hma.2]
            dsimp only [segFun]; nlinarith
          linarith
        · have ha_eq : a = x ⟨ia + 1, hia⟩ := le_antisymm hma.2 (le_of_not_gt ha_lt)
          have hb_gt : x ⟨ib, Nat.lt_of_succ_lt hib⟩ < b := by
            rw [← hfin_next, ← ha_eq]; exact hab
          have hxd : (0 : ℝ) < (x ⟨ib + 1, hib⟩ : ℝ) - (x ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ) :=
            sub_pos.2 (Subtype.coe_lt_coe.2
              (hx (show (⟨ib, Nat.lt_of_succ_lt hib⟩ : Fin L) < ⟨ib + 1, hib⟩ by simp)))
          have hyd : (0 : ℝ) < (y ⟨ib + 1, hib⟩ : ℝ) - (y ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ) :=
            sub_pos.2 (Subtype.coe_lt_coe.2
              (hy (show (⟨ib, Nat.lt_of_succ_lt hib⟩ : Fin L) < ⟨ib + 1, hib⟩ by simp)))
          have hlam : 0 < ((b : ℝ) - (x ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ)) /
              ((x ⟨ib + 1, hib⟩ : ℝ) - (x ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ)) :=
            div_pos (sub_pos.2 (Subtype.coe_lt_coe.2 hb_gt)) hxd
          have hfb_gt : (y ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ) < (f b : ℝ) := by
            rw [hf_on_seg ib hib b hmb.1 hmb.2]
            dsimp only [segFun]; nlinarith
          linarith
      · have hylt : (y ⟨ia + 1, hia⟩ : ℝ) < (y ⟨ib, Nat.lt_of_succ_lt hib⟩ : ℝ) :=
          hy (show (⟨ia + 1, hia⟩ : Fin L) < ⟨ib, Nat.lt_of_succ_lt hib⟩ from hgap)
        linarith
  have hf0 : f 0 = 0 := by
    apply Subtype.ext
    have h0x : (0 : unitInterval) = x ⟨0, by omega⟩ := hx0.symm
    conv_lhs => rw [h0x]
    rw [hf_on_seg 0 (by omega) (x ⟨0, by omega⟩) le_rfl
      (hx.monotone (show (⟨0, by omega⟩ : Fin L) ≤ ⟨1, by omega⟩ by simp))]
    simp [segFun, hy0]
  have hf1 : f 1 = 1 := by
    apply Subtype.ext
    have hhi : L - 2 + 1 < L := by omega
    have hlast_eq : (⟨L - 2 + 1, hhi⟩ : Fin L) = ⟨L - 1, by omega⟩ := by ext; dsimp only; omega
    have h1x : (1 : unitInterval) = x ⟨L - 2 + 1, hhi⟩ := by rw [hlast_eq, hx1]
    conv_lhs => rw [h1x]
    rw [hf_on_seg (L - 2) hhi (x ⟨L - 2 + 1, hhi⟩)
      (hx.monotone (show (⟨L - 2, Nat.lt_of_succ_lt hhi⟩ : Fin L) ≤ ⟨L - 2 + 1, hhi⟩ by simp))
      le_rfl]
    have hxd : (x ⟨L - 2 + 1, hhi⟩ : ℝ) - (x ⟨L - 2, Nat.lt_of_succ_lt hhi⟩ : ℝ) ≠ 0 :=
      (sub_pos.2 (Subtype.coe_lt_coe.2
        (hx (show (⟨L - 2, Nat.lt_of_succ_lt hhi⟩ : Fin L) < ⟨L - 2 + 1, hhi⟩ by simp)))).ne'
    dsimp only [segFun]
    rw [div_self hxd, one_mul, add_sub_cancel, hlast_eq, hy1]
  have hf_bij : Function.Bijective f := by
    refine ⟨hf_strictMono.injective, fun z => ?_⟩
    have hmem : z ∈ Set.Icc (f 0) (f 1) := by rw [hf0, hf1]; exact ⟨z.2.1, z.2.2⟩
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn hmem
    exact ⟨r, hr⟩
  have hf_apply : ∀ k : Fin L, f (x k) = y k := by
    intro k
    apply Subtype.ext
    by_cases hk : k.1 + 1 < L
    · have hfin : (⟨k.1, Nat.lt_of_succ_lt hk⟩ : Fin L) = k := Fin.ext rfl
      rw [hf_on_seg k.1 hk (x k) (by rw [hfin])
        (hx.monotone (show k ≤ ⟨k.1 + 1, hk⟩ by change k.1 ≤ k.1 + 1; omega))]
      simp [segFun, hfin]
    · have hk_eq : k.1 = L - 1 := by omega
      have hhi : L - 2 + 1 < L := by omega
      have hfin : (⟨L - 2 + 1, hhi⟩ : Fin L) = k := by ext; dsimp only; omega
      rw [hf_on_seg (L - 2) hhi (x k)
        (hx.monotone (show (⟨L - 2, Nat.lt_of_succ_lt hhi⟩ : Fin L) ≤ k by
          change L - 2 ≤ k.1; omega))
        (by rw [hfin])]
      have hxd : (x ⟨L - 2 + 1, hhi⟩ : ℝ) - (x ⟨L - 2, Nat.lt_of_succ_lt hhi⟩ : ℝ) ≠ 0 :=
        (sub_pos.2 (Subtype.coe_lt_coe.2
          (hx (show (⟨L - 2, Nat.lt_of_succ_lt hhi⟩ : Fin L) < ⟨L - 2 + 1, hhi⟩ by simp)))).ne'
      dsimp only [segFun]
      rw [← hfin, div_self hxd, one_mul, add_sub_cancel]
  exact
    ⟨{ toHomeomorph := hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
       map_zero := hf0 }, hf_apply, hf_on_seg⟩

/-- Construct an `OrientableIntervalHomeo` by piecewise linear interpolation through strictly
increasing knot sequences `0 = x₀ < x₁ < … < x_{L-1} = 1` and `0 = y₀ < y₁ < … < y_{L-1} = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def ofKnots {L : ℕ} (hL : 2 ≤ L)
    (x y : Fin L → unitInterval)
    (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : x ⟨0, by omega⟩ = 0) (hx1 : x ⟨L - 1, by omega⟩ = 1)
    (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨L - 1, by omega⟩ = 1) :
    OrientableIntervalHomeo :=
  (ofKnotsWithSpec hL x y hx hy hx0 hx1 hy0 hy1).1

theorem ofKnots_apply {L : ℕ} (hL : 2 ≤ L)
    (x y : Fin L → unitInterval)
    (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : x ⟨0, by omega⟩ = 0) (hx1 : x ⟨L - 1, by omega⟩ = 1)
    (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨L - 1, by omega⟩ = 1)
    (k : Fin L) :
    (ofKnots hL x y hx hy hx0 hx1 hy0 hy1).toHomeomorph (x k) = y k :=
  (ofKnotsWithSpec hL x y hx hy hx0 hx1 hy0 hy1).2.1 k

theorem ofKnots_apply_segment {L : ℕ} (hL : 2 ≤ L)
    (x y : Fin L → unitInterval)
    (hx : StrictMono x) (hy : StrictMono y)
    (hx0 : x ⟨0, by omega⟩ = 0) (hx1 : x ⟨L - 1, by omega⟩ = 1)
    (hy0 : y ⟨0, by omega⟩ = 0) (hy1 : y ⟨L - 1, by omega⟩ = 1)
    {i : ℕ} (hi : i + 1 < L) {r : unitInterval}
    (hlo : x ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ r) (hhi : r ≤ x ⟨i + 1, hi⟩) :
    ((ofKnots hL x y hx hy hx0 hx1 hy0 hy1).toHomeomorph r : ℝ) =
      (y ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) +
        ((r : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) /
          ((x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) *
        ((y ⟨i + 1, hi⟩ : ℝ) - (y ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ)) :=
  (ofKnotsWithSpec hL x y hx hy hx0 hx1 hy0 hy1).2.2 i hi r hlo hhi

end OrientableIntervalHomeo

/-! ### Intrinsic curve Voronoi cells with lexicographic tie-breaking -/

/-- The **intrinsic Voronoi cell** `V(u_i)` of the `i`-th vertex `s_i` along `[0, 1]` with
lexicographic tie-breaking (smaller index wins ties, matching `main.tex:420`). -/
@[nolint defsWithUnderscore]
def curveVoronoiCell {m : ℕ} (s : Fin m → unitInterval) (i : Fin m) : Set ℝ :=
  {q ∈ Set.Icc (0 : ℝ) 1 |
    (∀ j : Fin m, |q - (s i : ℝ)| ≤ |q - (s j : ℝ)|) ∧
    (∀ j : Fin m, j < i → |q - (s i : ℝ)| < |q - (s j : ℝ)|)}

theorem mem_curveVoronoiCell_iff {m : ℕ} {s : Fin m → unitInterval} {i : Fin m} {q : ℝ} :
    q ∈ curveVoronoiCell s i ↔
      q ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ j : Fin m, |q - (s i : ℝ)| ≤ |q - (s j : ℝ)|) ∧
      (∀ j : Fin m, j < i → |q - (s i : ℝ)| < |q - (s j : ℝ)|) := by
  rfl

/-- Midpoint boundary `((s i) + (s (i + 1))) / 2` between consecutive Voronoi cells. -/
@[nolint defsWithUnderscore]
noncomputable def knotMid {m : ℕ} (s : Fin m → unitInterval) (i : ℕ) (hi : i + 1 < m) : ℝ :=
  ((s ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) + (s ⟨i + 1, hi⟩ : ℝ)) / 2

theorem knotMid_congr {m : ℕ} (s : Fin m → unitInterval) {i j : ℕ}
    (hi : i + 1 < m) (hj : j + 1 < m) (h : i = j) :
    knotMid s i hi = knotMid s j hj := by
  subst h; rfl

theorem lt_knotMid {m : ℕ} {s : Fin m → unitInterval} (hs : StrictMono s)
    {i : ℕ} (hi : i + 1 < m) :
    (s ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) < knotMid s i hi := by
  dsimp only [knotMid]
  have hlt : (s ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) < (s ⟨i + 1, hi⟩ : ℝ) :=
    hs (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
  linarith

theorem knotMid_lt {m : ℕ} {s : Fin m → unitInterval} (hs : StrictMono s)
    {i : ℕ} (hi : i + 1 < m) :
    knotMid s i hi < (s ⟨i + 1, hi⟩ : ℝ) := by
  dsimp only [knotMid]
  have hlt : (s ⟨i, Nat.lt_of_succ_lt hi⟩ : ℝ) < (s ⟨i + 1, hi⟩ : ℝ) :=
    hs (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
  linarith

theorem knotMid_mem_Icc {m : ℕ} (s : Fin m → unitInterval) {i : ℕ} (hi : i + 1 < m) :
    knotMid s i hi ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [knotMid]
  constructor <;>
    linarith [(s ⟨i, Nat.lt_of_succ_lt hi⟩).2.1, (s ⟨i + 1, hi⟩).2.1,
      (s ⟨i, Nat.lt_of_succ_lt hi⟩).2.2, (s ⟨i + 1, hi⟩).2.2]

theorem pairwise_disjoint_curveVoronoiCell {m : ℕ} (s : Fin m → unitInterval) :
    Pairwise (Function.onFun Disjoint (curveVoronoiCell s)) := by
  intro i j hij
  change Disjoint (curveVoronoiCell s i) (curveVoronoiCell s j)
  rw [Set.disjoint_left]
  intro q hqi hqj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hqi.2.1 j, hqj.2.2 i hlt]
  · linarith [hqj.2.1 i, hqi.2.2 j hgt]

theorem exists_unique_mem_curveVoronoiCell {m : ℕ} (hm : 0 < m) (s : Fin m → unitInterval)
    (r : unitInterval) :
    ∃! i : Fin m, (r : ℝ) ∈ curveVoronoiCell s i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin m => |(r : ℝ) - (s j : ℝ)|) hne
  let M : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m => |(r : ℝ) - (s j : ℝ)| = |(r : ℝ) - (s i₀ : ℝ)|
  have hMne : M.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  set i := M.min' hMne
  have hiM : i ∈ M := Finset.min'_mem M hMne
  have hieq : |(r : ℝ) - (s i : ℝ)| = |(r : ℝ) - (s i₀ : ℝ)| := (Finset.mem_filter.1 hiM).2
  have hi_mem : (r : ℝ) ∈ curveVoronoiCell s i := by
    refine ⟨r.2, fun j => ?_, fun j hji => ?_⟩
    · rw [hieq]; exact hi₀_min j (Finset.mem_univ j)
    · have hle : |(r : ℝ) - (s i : ℝ)| ≤ |(r : ℝ) - (s j : ℝ)| := by
        rw [hieq]; exact hi₀_min j (Finset.mem_univ j)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hjM : j ∈ M := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.symm.trans hieq⟩
      exact not_le_of_gt hji (Finset.min'_le M j hjM)
  refine ⟨i, hi_mem, fun j hj => ?_⟩
  by_contra hne'
  exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell s hne') hj hi_mem

/-- Exact midpoint interval characterization of `curveVoronoiCell s i` for strictly increasing
knots `s : Fin m → unitInterval`. -/
theorem mem_curveVoronoiCell_iff_mid {m : ℕ} {s : Fin m → unitInterval} (hs : StrictMono s)
    {i : Fin m} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    q ∈ curveVoronoiCell s i ↔
      (∀ (h0 : 0 < i.1), knotMid s (i.1 - 1) (by omega) < q) ∧
      (∀ (h1 : i.1 + 1 < m), q ≤ knotMid s i.1 h1) := by
  change (q ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ j : Fin m, |q - (s i : ℝ)| ≤ |q - (s j : ℝ)|) ∧
    (∀ j : Fin m, j < i → |q - (s i : ℝ)| < |q - (s j : ℝ)|)) ↔ _
  simp only [hq, true_and]
  constructor
  · rintro ⟨hle, hlt⟩
    constructor
    · intro h0
      let prev : Fin m := ⟨i.1 - 1, by omega⟩
      have hpi : prev < i := by change i.1 - 1 < i.1; omega
      have hsp : (s prev : ℝ) < (s i : ℝ) := hs hpi
      have hstrict := hlt prev hpi
      have hprev_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := by ext; dsimp only; omega
      dsimp only [knotMid]
      rw [hprev_eq]
      by_contra hge
      push Not at hge
      have h1 : |q - (s prev : ℝ)| ≤ |q - (s i : ℝ)| := by
        rcases le_or_gt (s prev : ℝ) q with hqp | hqp
        · rw [abs_of_nonneg (sub_nonneg.2 hqp), abs_of_nonpos (by linarith)]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.2 hqp.le), abs_of_nonpos (by linarith)]
          linarith
      linarith
    · intro h1
      let nxt : Fin m := ⟨i.1 + 1, h1⟩
      have hin : i < nxt := by change i.1 < i.1 + 1; omega
      have hsn : (s i : ℝ) < (s nxt : ℝ) := hs hin
      have hweak := hle nxt
      dsimp only [knotMid]
      by_contra hgt
      push Not at hgt
      have h2 : |q - (s nxt : ℝ)| < |q - (s i : ℝ)| := by
        rcases le_or_gt q (s nxt : ℝ) with hqn | hqn
        · rw [abs_of_nonpos (sub_nonpos.2 hqn), abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_pos (sub_pos.2 hqn), abs_of_pos (by linarith)]
          linarith
      linarith
  · rintro ⟨hlo, hhi⟩
    have hlt_left : ∀ j : Fin m, j < i → |q - (s i : ℝ)| < |q - (s j : ℝ)| := by
      intro j hji
      have h0 : 0 < i.1 := Nat.pos_of_ne_zero (by have := hji; change j.1 < i.1 at this; omega)
      have hmid := hlo h0
      have hprev_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := by ext; dsimp only; omega
      dsimp only [knotMid] at hmid
      rw [hprev_eq] at hmid
      have hjp : (s j : ℝ) ≤ (s ⟨i.1 - 1, by omega⟩ : ℝ) :=
        hs.monotone (show j ≤ ⟨i.1 - 1, by omega⟩ by
          change j.1 ≤ i.1 - 1; change j.1 < i.1 at hji; omega)
      have hji' : (s j : ℝ) < (s i : ℝ) := hs hji
      rcases le_or_gt (s i : ℝ) q with hqi | hqi
      · rw [abs_of_nonneg (sub_nonneg.2 hqi), abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.2 hqi.le), abs_of_pos (by linarith)]
        linarith
    have hle_right : ∀ j : Fin m, i < j → |q - (s i : ℝ)| ≤ |q - (s j : ℝ)| := by
      intro j hij
      have h1 : i.1 + 1 < m := by change i.1 < j.1 at hij; have := j.2; omega
      have hmid := hhi h1
      dsimp only [knotMid] at hmid
      have hnj : (s ⟨i.1 + 1, h1⟩ : ℝ) ≤ (s j : ℝ) :=
        hs.monotone (show ⟨i.1 + 1, h1⟩ ≤ j by
          change i.1 + 1 ≤ j.1; change i.1 < j.1 at hij; omega)
      have hij' : (s i : ℝ) < (s j : ℝ) := hs hij
      rcases le_or_gt q (s i : ℝ) with hqi | hqi
      · rw [abs_of_nonpos (sub_nonpos.2 hqi), abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_pos (sub_pos.2 hqi), abs_of_nonpos (by linarith)]
        linarith
    refine ⟨fun j => ?_, hlt_left⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact (hlt_left j hji).le
    · exact le_rfl
    · exact hle_right j hij

theorem knot_mem_curveVoronoiCell {m : ℕ} {s : Fin m → unitInterval} (hs : StrictMono s)
    (i : Fin m) : (s i : ℝ) ∈ curveVoronoiCell s i := by
  rw [mem_curveVoronoiCell_iff_mid hs (s i).2]
  constructor
  · intro h0
    have hprev_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin m) = i := by ext; dsimp only; omega
    dsimp only [knotMid]
    rw [hprev_eq]
    have hlt : (s ⟨i.1 - 1, by omega⟩ : ℝ) < (s i : ℝ) :=
      hs (show (⟨i.1 - 1, by omega⟩ : Fin m) < i by change i.1 - 1 < i.1; omega)
    linarith
  · intro h1
    dsimp only [knotMid]
    have hlt : (s i : ℝ) < (s ⟨i.1 + 1, h1⟩ : ℝ) :=
      hs (show i < ⟨i.1 + 1, h1⟩ by change i.1 < i.1 + 1; omega)
    linarith

/-! ### Homeomorphism-induced discrete traversal `T_h` (Section 4.2) -/

/-- The **discrete traversal `T_h` induced by an orientable homeomorphism `h`** (`main.tex:420`):
`(i, j) ∈ T_h` iff `h(s_i) ∈ V(t_j)` or `h⁻¹(t_j) ∈ V(s_i)`. -/
@[nolint defsWithUnderscore]
noncomputable def inducedTraversal {m' m'' : ℕ}
    (s : Fin m' → unitInterval) (t : Fin m'' → unitInterval)
    (h : OrientableIntervalHomeo) : Finset (Fin m' × Fin m'') := by
  classical
  exact Finset.univ.filter fun p =>
    (h.toHomeomorph (s p.1) : ℝ) ∈ curveVoronoiCell t p.2 ∨
    (h.toHomeomorph.symm (t p.2) : ℝ) ∈ curveVoronoiCell s p.1

theorem mem_inducedTraversal_iff {m' m'' : ℕ}
    {s : Fin m' → unitInterval} {t : Fin m'' → unitInterval}
    {h : OrientableIntervalHomeo} {p : Fin m' × Fin m''} :
    p ∈ inducedTraversal s t h ↔
      (h.toHomeomorph (s p.1) : ℝ) ∈ curveVoronoiCell t p.2 ∨
      (h.toHomeomorph.symm (t p.2) : ℝ) ∈ curveVoronoiCell s p.1 := by
  classical
  simp [inducedTraversal]

/-- **No-crossing lemma for `inducedTraversal`**: if `(i₁, j₁) ∈ T_h` and `(i₂, j₂) ∈ T_h` with
`i₁ < i₂`, then `j₁ ≤ j₂`. -/
theorem inducedTraversal_no_crossing {m' m'' : ℕ}
    {s : Fin m' → unitInterval} {t : Fin m'' → unitInterval}
    (hs : StrictMono s) (ht : StrictMono t) (h : OrientableIntervalHomeo)
    {p q : Fin m' × Fin m''}
    (hp : p ∈ inducedTraversal s t h) (hq : q ∈ inducedTraversal s t h)
    (hi : p.1 < q.1) : p.2 ≤ q.2 := by
  by_contra hgt
  have hj : q.2 < p.2 := lt_of_not_ge hgt
  -- Midpoint `r̄` between `s p.1` and `s (p.1 + 1)` and `s̄` between `t q.2` and `t (q.2 + 1)`.
  have hpi : p.1.1 + 1 < m' := by change p.1.1 < q.1.1 at hi; have := q.1.2; omega
  have hqj : q.2.1 + 1 < m'' := by change q.2.1 < p.2.1 at hj; have := p.2.2; omega
  let rbar : unitInterval :=
    ⟨knotMid s p.1.1 hpi,
      by dsimp only [knotMid]; linarith [(s ⟨p.1.1, Nat.lt_of_succ_lt hpi⟩).2.1,
        (s ⟨p.1.1 + 1, hpi⟩).2.1],
      by dsimp only [knotMid]; linarith [(s ⟨p.1.1, Nat.lt_of_succ_lt hpi⟩).2.2,
        (s ⟨p.1.1 + 1, hpi⟩).2.2]⟩
  let sbar : unitInterval :=
    ⟨knotMid t q.2.1 hqj,
      by dsimp only [knotMid]; linarith [(t ⟨q.2.1, Nat.lt_of_succ_lt hqj⟩).2.1,
        (t ⟨q.2.1 + 1, hqj⟩).2.1],
      by dsimp only [knotMid]; linarith [(t ⟨q.2.1, Nat.lt_of_succ_lt hqj⟩).2.2,
        (t ⟨q.2.1 + 1, hqj⟩).2.2]⟩
  -- From `p ∈ T_h`, we get `sbar < h rbar`.
  have hgt_bar : sbar < h.toHomeomorph rbar := by
    rw [mem_inducedTraversal_iff] at hp
    rcases hp with hp1 | hp2
    · have h1 := ((mem_curveVoronoiCell_iff_mid ht (h.toHomeomorph (s p.1)).2).1 hp1).1
        (by change q.2.1 < p.2.1 at hj; omega)
      have hmid_le : (sbar : ℝ) ≤ knotMid t (p.2.1 - 1) (by omega) := by
        dsimp only [sbar, knotMid]
        have h1' : (t ⟨q.2.1, Nat.lt_of_succ_lt hqj⟩ : ℝ) ≤ (t ⟨p.2.1 - 1, by omega⟩ : ℝ) :=
          ht.monotone (show (⟨q.2.1, Nat.lt_of_succ_lt hqj⟩ : Fin m'') ≤ ⟨p.2.1 - 1, by omega⟩ by
            change q.2.1 ≤ p.2.1 - 1; change q.2.1 < p.2.1 at hj; omega)
        have h2' : (t ⟨q.2.1 + 1, hqj⟩ : ℝ) ≤ (t ⟨p.2.1 - 1 + 1, by omega⟩ : ℝ) :=
          ht.monotone (show (⟨q.2.1 + 1, hqj⟩ : Fin m'') ≤ ⟨p.2.1 - 1 + 1, by omega⟩ by
            change q.2.1 + 1 ≤ p.2.1 - 1 + 1; change q.2.1 < p.2.1 at hj; omega)
        linarith
      have hsp_lt : s p.1 < rbar := by
        change (s p.1 : ℝ) < knotMid s p.1.1 hpi
        dsimp only [knotMid]
        have : (s p.1 : ℝ) < (s ⟨p.1.1 + 1, hpi⟩ : ℝ) :=
          hs (show p.1 < ⟨p.1.1 + 1, hpi⟩ by change p.1.1 < p.1.1 + 1; omega)
        linarith
      have hlt1 : sbar < h.toHomeomorph (s p.1) :=
        Subtype.coe_lt_coe.1 (lt_of_le_of_lt hmid_le h1)
      exact lt_trans hlt1 (h.strictMono hsp_lt)
    · have h2 := ((mem_curveVoronoiCell_iff_mid hs (h.toHomeomorph.symm (t p.2)).2).1 hp2).2 hpi
      have hle_r : h.toHomeomorph.symm (t p.2) ≤ rbar := h2
      have hle_h : t p.2 ≤ h.toHomeomorph rbar := by
        have := h.strictMono.monotone hle_r
        simpa only [Homeomorph.apply_symm_apply] using this
      have hsbar_lt : sbar < t p.2 := by
        change knotMid t q.2.1 hqj < (t p.2 : ℝ)
        dsimp only [knotMid]
        have h1' : (t ⟨q.2.1, Nat.lt_of_succ_lt hqj⟩ : ℝ) < (t p.2 : ℝ) := ht hj
        have h2' : (t ⟨q.2.1 + 1, hqj⟩ : ℝ) ≤ (t p.2 : ℝ) :=
          ht.monotone (show (⟨q.2.1 + 1, hqj⟩ : Fin m'') ≤ p.2 by
            change q.2.1 + 1 ≤ p.2.1; change q.2.1 < p.2.1 at hj; omega)
        linarith
      exact lt_of_lt_of_le hsbar_lt hle_h
  -- From `q ∈ T_h`, we get `h rbar < sbar`.
  have hlt_bar : h.toHomeomorph rbar < sbar := by
    rw [mem_inducedTraversal_iff] at hq
    rcases hq with hq1 | hq2
    · have h1 := ((mem_curveVoronoiCell_iff_mid ht (h.toHomeomorph (s q.1)).2).1 hq1).2 hqj
      have hle_s : h.toHomeomorph (s q.1) ≤ sbar := h1
      have hrbar_lt : rbar < s q.1 := by
        change knotMid s p.1.1 hpi < (s q.1 : ℝ)
        dsimp only [knotMid]
        have h1' : (s ⟨p.1.1, Nat.lt_of_succ_lt hpi⟩ : ℝ) < (s q.1 : ℝ) := hs hi
        have h2' : (s ⟨p.1.1 + 1, hpi⟩ : ℝ) ≤ (s q.1 : ℝ) :=
          hs.monotone (show (⟨p.1.1 + 1, hpi⟩ : Fin m') ≤ q.1 by
            change p.1.1 + 1 ≤ q.1.1; change p.1.1 < q.1.1 at hi; omega)
        linarith
      exact lt_of_lt_of_le (h.strictMono hrbar_lt) hle_s
    · have h2 := ((mem_curveVoronoiCell_iff_mid hs (h.toHomeomorph.symm (t q.2)).2).1 hq2).1
        (by change p.1.1 < q.1.1 at hi; omega)
      have hmid_le : (rbar : ℝ) ≤ knotMid s (q.1.1 - 1) (by omega) := by
        dsimp only [rbar, knotMid]
        have h1' : (s ⟨p.1.1, Nat.lt_of_succ_lt hpi⟩ : ℝ) ≤ (s ⟨q.1.1 - 1, by omega⟩ : ℝ) :=
          hs.monotone (show (⟨p.1.1, Nat.lt_of_succ_lt hpi⟩ : Fin m') ≤ ⟨q.1.1 - 1, by omega⟩ by
            change p.1.1 ≤ q.1.1 - 1; change p.1.1 < q.1.1 at hi; omega)
        have h2' : (s ⟨p.1.1 + 1, hpi⟩ : ℝ) ≤ (s ⟨q.1.1 - 1 + 1, by omega⟩ : ℝ) :=
          hs.monotone (show (⟨p.1.1 + 1, hpi⟩ : Fin m') ≤ ⟨q.1.1 - 1 + 1, by omega⟩ by
            change p.1.1 + 1 ≤ q.1.1 - 1 + 1; change p.1.1 < q.1.1 at hi; omega)
        linarith
      have hrbar_lt : rbar < h.toHomeomorph.symm (t q.2) :=
        Subtype.coe_lt_coe.1 (lt_of_le_of_lt hmid_le h2)
      have hlt_t : h.toHomeomorph rbar < t q.2 := by
        have := h.strictMono hrbar_lt
        simpa only [Homeomorph.apply_symm_apply] using this
      have ht_lt : t q.2 < sbar := by
        change (t q.2 : ℝ) < knotMid t q.2.1 hqj
        dsimp only [knotMid]
        have : (t q.2 : ℝ) < (t ⟨q.2.1 + 1, hqj⟩ : ℝ) :=
          ht (show q.2 < ⟨q.2.1 + 1, hqj⟩ by change q.2.1 < q.2.1 + 1; omega)
        linarith
      exact lt_trans hlt_t ht_lt
  exact not_lt_of_gt hgt_bar hlt_bar

/-- **Proposition 5, Part 1 (Consistency, `main.tex:423-442`)**:
For any strictly increasing endpoint-fixing knot sequences `s, t` (`m', m'' ≥ 2`) and any
orientable homeomorphism `h : [0, 1] ≃ₜ [0, 1]` with `h(0) = 0`, the induced set
`inducedTraversal s t h` is a valid (boundary-complete) discrete traversal. -/
theorem inducedTraversal_isTraversalSet {m' m'' : ℕ} (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {s : Fin m' → unitInterval} {t : Fin m'' → unitInterval}
    (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s ⟨0, by omega⟩ = 0) (hs1 : s ⟨m' - 1, by omega⟩ = 1)
    (ht0 : t ⟨0, by omega⟩ = 0) (ht1 : t ⟨m'' - 1, by omega⟩ = 1)
    (h : OrientableIntervalHomeo) :
    IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') (inducedTraversal s t h) := by
  rw [isTraversalSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(0, 0) ∈ T_h` since `h(0) = 0 ∈ V(t 0)`.
    rw [mem_inducedTraversal_iff]
    left
    rw [hs0, h.map_zero, ← ht0]
    exact knot_mem_curveVoronoiCell ht ⟨0, by omega⟩
  · -- `(m' - 1, m'' - 1) ∈ T_h` since `h(1) = 1 ∈ V(t (m'' - 1))`.
    rw [mem_inducedTraversal_iff]
    left
    rw [hs1, h.map_one, ← ht1]
    exact knot_mem_curveVoronoiCell ht ⟨m'' - 1, by omega⟩
  · -- Boundary-complete successor condition 2.
    intro ⟨i, j⟩ hij hne
    by_cases hi : i.1 + 1 < m' <;> by_cases hj : j.1 + 1 < m''
    · -- Interior `(i, j)`: assume none of `(i, j+1), (i+1, j), (i+1, j+1)` is in `T_h`.
      by_contra hnone
      push Not at hnone
      have hnot_r : (⟨i.1 + 1, hi⟩, j) ∉ inducedTraversal s t h := fun hm =>
        hnone _ hm (isTraversalStep_iff.2 ⟨fun heq => by
          have := congrArg (fun p : Fin m' × Fin m'' => p.1.1) heq; dsimp only at this; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
      have hnot_u : (i, ⟨j.1 + 1, hj⟩) ∉ inducedTraversal s t h := fun hm =>
        hnone _ hm (isTraversalStep_iff.2 ⟨fun heq => by
          have := congrArg (fun p : Fin m' × Fin m'' => p.2.1) heq; dsimp only at this; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
      have hnot_d : (⟨i.1 + 1, hi⟩, ⟨j.1 + 1, hj⟩) ∉ inducedTraversal s t h := fun hm =>
        hnone _ hm (isTraversalStep_iff.2 ⟨fun heq => by
          have := congrArg (fun p : Fin m' × Fin m'' => p.1.1) heq; dsimp only at this; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
      -- Find the unique cell `k` containing `h(s (i + 1))`.
      obtain ⟨k, hk, _⟩ :=
        exists_unique_mem_curveVoronoiCell (by omega : 0 < m'') t (h.toHomeomorph (s ⟨i.1 + 1, hi⟩))
      have hmem_k : (⟨i.1 + 1, hi⟩, k) ∈ inducedTraversal s t h :=
        mem_inducedTraversal_iff.2 (Or.inl hk)
      have hjk : j ≤ k :=
        inducedTraversal_no_crossing hs ht h hij hmem_k
          (show i < ⟨i.1 + 1, hi⟩ by change i.1 < i.1 + 1; omega)
      have hk_ge : j.1 + 2 ≤ k.1 := by
        have h1 : k ≠ j := fun heq => hnot_r (heq ▸ hmem_k)
        have h2 : k ≠ ⟨j.1 + 1, hj⟩ := fun heq => hnot_d (heq ▸ hmem_k)
        have hjk' : j.1 ≤ k.1 := hjk
        have h1' : k.1 ≠ j.1 := fun h => h1 (Fin.ext h)
        have h2' : k.1 ≠ j.1 + 1 := fun h => h2 (Fin.ext h)
        omega
      -- Hence `t (j + 1) < h(s (i + 1))`.
      have ht_lt_hs : t ⟨j.1 + 1, hj⟩ < h.toHomeomorph (s ⟨i.1 + 1, hi⟩) := by
        have hlow := ((mem_curveVoronoiCell_iff_mid ht (h.toHomeomorph (s ⟨i.1 + 1, hi⟩)).2).1 hk).1
          (by omega)
        have hle_mid : (t ⟨j.1 + 1, hj⟩ : ℝ) ≤ knotMid t (k.1 - 1) (by omega) := by
          dsimp only [knotMid]
          have ha : (t ⟨j.1 + 1, hj⟩ : ℝ) ≤ (t ⟨k.1 - 1, by omega⟩ : ℝ) :=
            ht.monotone (show (⟨j.1 + 1, hj⟩ : Fin m'') ≤ ⟨k.1 - 1, by omega⟩ by
              change j.1 + 1 ≤ k.1 - 1; omega)
          have hb : (t ⟨j.1 + 1, hj⟩ : ℝ) ≤ (t ⟨k.1 - 1 + 1, by omega⟩ : ℝ) :=
            ht.monotone (show (⟨j.1 + 1, hj⟩ : Fin m'') ≤ ⟨k.1 - 1 + 1, by omega⟩ by
              change j.1 + 1 ≤ k.1 - 1 + 1; omega)
          linarith
        exact Subtype.coe_lt_coe.1 (lt_of_le_of_lt hle_mid hlow)
      -- Symmetrically, find the unique cell `ℓ` containing `h⁻¹(t (j + 1))`.
      obtain ⟨l, hl, _⟩ :=
        exists_unique_mem_curveVoronoiCell (by omega : 0 < m') s
          (h.toHomeomorph.symm (t ⟨j.1 + 1, hj⟩))
      have hmem_l : (l, ⟨j.1 + 1, hj⟩) ∈ inducedTraversal s t h :=
        mem_inducedTraversal_iff.2 (Or.inr hl)
      have hil : i ≤ l := by
        by_contra hlt
        have hli : l < i := lt_of_not_ge hlt
        have := inducedTraversal_no_crossing hs ht h hmem_l hij hli
        have : j.1 + 1 ≤ j.1 := this
        omega
      have hl_ge : i.1 + 2 ≤ l.1 := by
        have h1 : l ≠ i := fun heq => hnot_u (heq ▸ hmem_l)
        have h2 : l ≠ ⟨i.1 + 1, hi⟩ := fun heq => hnot_d (heq ▸ hmem_l)
        have hil' : i.1 ≤ l.1 := hil
        have h1' : l.1 ≠ i.1 := fun h => h1 (Fin.ext h)
        have h2' : l.1 ≠ i.1 + 1 := fun h => h2 (Fin.ext h)
        omega
      -- Hence `s (i + 1) < h⁻¹(t (j + 1))`, i.e., `h(s (i + 1)) < t (j + 1)`, contradiction!
      have hs_lt_ht : s ⟨i.1 + 1, hi⟩ < h.toHomeomorph.symm (t ⟨j.1 + 1, hj⟩) := by
        have hlow := ((mem_curveVoronoiCell_iff_mid hs
          (h.toHomeomorph.symm (t ⟨j.1 + 1, hj⟩)).2).1 hl).1 (by omega)
        have hle_mid : (s ⟨i.1 + 1, hi⟩ : ℝ) ≤ knotMid s (l.1 - 1) (by omega) := by
          dsimp only [knotMid]
          have ha : (s ⟨i.1 + 1, hi⟩ : ℝ) ≤ (s ⟨l.1 - 1, by omega⟩ : ℝ) :=
            hs.monotone (show (⟨i.1 + 1, hi⟩ : Fin m') ≤ ⟨l.1 - 1, by omega⟩ by
              change i.1 + 1 ≤ l.1 - 1; omega)
          have hb : (s ⟨i.1 + 1, hi⟩ : ℝ) ≤ (s ⟨l.1 - 1 + 1, by omega⟩ : ℝ) :=
            hs.monotone (show (⟨i.1 + 1, hi⟩ : Fin m') ≤ ⟨l.1 - 1 + 1, by omega⟩ by
              change i.1 + 1 ≤ l.1 - 1 + 1; omega)
          linarith
        exact Subtype.coe_lt_coe.1 (lt_of_le_of_lt hle_mid hlow)
      have hcontra : h.toHomeomorph (s ⟨i.1 + 1, hi⟩) < t ⟨j.1 + 1, hj⟩ := by
        have := h.strictMono hs_lt_ht
        simpa only [Homeomorph.apply_symm_apply] using this
      exact not_lt_of_gt ht_lt_hs hcontra
    · -- Boundary `j = m'' - 1`, `i < m' - 1`: `h(s (i + 1))` must lie in `V(t (m'' - 1))`.
      obtain ⟨k, hk, _⟩ :=
        exists_unique_mem_curveVoronoiCell (by omega : 0 < m'') t (h.toHomeomorph (s ⟨i.1 + 1, hi⟩))
      have hmem_k : (⟨i.1 + 1, hi⟩, k) ∈ inducedTraversal s t h :=
        mem_inducedTraversal_iff.2 (Or.inl hk)
      have hjk : j ≤ k :=
        inducedTraversal_no_crossing hs ht h hij hmem_k
          (show i < ⟨i.1 + 1, hi⟩ by change i.1 < i.1 + 1; omega)
      have hkj : k = j := Fin.ext (by have := k.2; have : j.1 ≤ k.1 := hjk; omega)
      refine ⟨(⟨i.1 + 1, hi⟩, j), hkj ▸ hmem_k,
        isTraversalStep_iff.2 ⟨fun heq => ?_, ?_, ?_, ?_, ?_⟩⟩
      · have := congrArg (fun p : Fin m' × Fin m'' => p.1.1) heq; dsimp only at this; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    · -- Boundary `i = m' - 1`, `j < m'' - 1`: `h⁻¹(t (j + 1))` must lie in `V(s (m' - 1))`.
      obtain ⟨l, hl, _⟩ :=
        exists_unique_mem_curveVoronoiCell (by omega : 0 < m') s
          (h.toHomeomorph.symm (t ⟨j.1 + 1, hj⟩))
      have hmem_l : (l, ⟨j.1 + 1, hj⟩) ∈ inducedTraversal s t h :=
        mem_inducedTraversal_iff.2 (Or.inr hl)
      have hil : i ≤ l := by
        by_contra hlt
        have := inducedTraversal_no_crossing hs ht h hmem_l hij (lt_of_not_ge hlt)
        have : j.1 + 1 ≤ j.1 := this
        omega
      have hli : l = i := Fin.ext (by have := l.2; have : i.1 ≤ l.1 := hil; omega)
      refine ⟨(i, ⟨j.1 + 1, hj⟩), hli ▸ hmem_l,
        isTraversalStep_iff.2 ⟨fun heq => ?_, ?_, ?_, ?_, ?_⟩⟩
      · have := congrArg (fun p : Fin m' × Fin m'' => p.2.1) heq; dsimp only at this; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    · exfalso
      apply hne
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · -- Condition 3: no crossing `(i, j + 1)` with `(i + 1, j)`.
    intro i hi j hj hp hq
    have hle := inducedTraversal_no_crossing hs ht h hp hq
      (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m') < ⟨i + 1, hi⟩ by simp)
    have : j + 1 ≤ j := hle
    omega

/-! ### Part 3: Counterexample & sharp repair for Proposition 5 Part 2 -/

/-- **Universal cardinality upper bound for induced traversals**: for any `m', m'' ≥ 2`, strictly
increasing endpoint-fixing knots `s, t`, and any orientable homeomorphism `h`,
`|inducedTraversal s t h| ≤ m' + m'' - 2`. -/
theorem card_inducedTraversal_le {m' m'' : ℕ} (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {s : Fin m' → unitInterval} {t : Fin m'' → unitInterval}
    (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s ⟨0, by omega⟩ = 0) (hs1 : s ⟨m' - 1, by omega⟩ = 1)
    (ht0 : t ⟨0, by omega⟩ = 0) (ht1 : t ⟨m'' - 1, by omega⟩ = 1)
    (h : OrientableIntervalHomeo) :
    (inducedTraversal s t h).card ≤ m' + m'' - 2 := by
  classical
  -- Map each `i` to the unique `a i` with `h(s i) ∈ V(t (a i))`, and each `j` to `b j`.
  choose a ha _ using fun i : Fin m' =>
    exists_unique_mem_curveVoronoiCell (by omega : 0 < m'') t (h.toHomeomorph (s i))
  choose b hb _ using fun j : Fin m'' =>
    exists_unique_mem_curveVoronoiCell (by omega : 0 < m') s (h.toHomeomorph.symm (t j))
  let A : Finset (Fin m' × Fin m'') := Finset.univ.image fun i : Fin m' => (i, a i)
  let B : Finset (Fin m' × Fin m'') := Finset.univ.image fun j : Fin m'' => (b j, j)
  have hsub : inducedTraversal s t h ⊆ A ∪ B := by
    intro ⟨i, j⟩ hp
    rw [mem_inducedTraversal_iff] at hp
    rw [Finset.mem_union]
    rcases hp with hp1 | hp2
    · left
      have hjeq : j = a i := by
        by_contra hne
        exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell t hne) hp1 (ha i)
      subst hjeq
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · right
      have hieq : i = b j := by
        by_contra hne
        exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell s hne) hp2 (hb j)
      subst hieq
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  -- Both `(0, 0)` and `(m' - 1, m'' - 1)` lie in `A ∩ B`.
  let p0 : Fin m' × Fin m'' := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p1 : Fin m' × Fin m'' := (⟨m' - 1, by omega⟩, ⟨m'' - 1, by omega⟩)
  have hp0_ne : p0 ≠ p1 := fun heq => by
    have := congrArg (fun p : Fin m' × Fin m'' => p.1.1) heq
    dsimp only [p0, p1] at this; omega
  have ha0 : a ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    by_contra hne
    have hm0 : (h.toHomeomorph (s ⟨0, by omega⟩) : ℝ) ∈ curveVoronoiCell t ⟨0, by omega⟩ := by
      rw [hs0, h.map_zero, ← ht0]; exact knot_mem_curveVoronoiCell ht ⟨0, by omega⟩
    exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell t hne) (ha _) hm0
  have hb0 : b ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    by_contra hne
    have hm0 : (h.toHomeomorph.symm (t ⟨0, by omega⟩) : ℝ) ∈ curveVoronoiCell s ⟨0, by omega⟩ := by
      rw [ht0, h.symm_map_zero, ← hs0]; exact knot_mem_curveVoronoiCell hs ⟨0, by omega⟩
    exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell s hne) (hb _) hm0
  have ha1 : a ⟨m' - 1, by omega⟩ = ⟨m'' - 1, by omega⟩ := by
    by_contra hne
    have hm1 : (h.toHomeomorph (s ⟨m' - 1, by omega⟩) : ℝ) ∈
        curveVoronoiCell t ⟨m'' - 1, by omega⟩ := by
      rw [hs1, h.map_one, ← ht1]; exact knot_mem_curveVoronoiCell ht ⟨m'' - 1, by omega⟩
    exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell t hne) (ha _) hm1
  have hb1 : b ⟨m'' - 1, by omega⟩ = ⟨m' - 1, by omega⟩ := by
    by_contra hne
    have hm1 : (h.toHomeomorph.symm (t ⟨m'' - 1, by omega⟩) : ℝ) ∈
        curveVoronoiCell s ⟨m' - 1, by omega⟩ := by
      rw [ht1, h.symm_map_one, ← hs1]; exact knot_mem_curveVoronoiCell hs ⟨m' - 1, by omega⟩
    exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell s hne) (hb _) hm1
  have hp0_inter : p0 ∈ A ∩ B := Finset.mem_inter.2
    ⟨Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [p0, ha0]⟩,
     Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [p0, hb0]⟩⟩
  have hp1_inter : p1 ∈ A ∩ B := Finset.mem_inter.2
    ⟨Finset.mem_image.2 ⟨⟨m' - 1, by omega⟩, Finset.mem_univ _, by simp [p1, ha1]⟩,
     Finset.mem_image.2 ⟨⟨m'' - 1, by omega⟩, Finset.mem_univ _, by simp [p1, hb1]⟩⟩
  have hinter_ge2 : 2 ≤ (A ∩ B).card := by
    have hpair : ({p0, p1} : Finset _) ⊆ A ∩ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({p0, p1} : Finset _).card = 2 := Finset.card_pair hp0_ne
    exact hcard_pair ▸ Finset.card_le_card hpair
  have hA_le : A.card ≤ m' := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m'))))
  have hB_le : B.card ≤ m'' := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m''))))
  have hunion := Finset.card_union_add_card_inter A B
  have hcard_le := Finset.card_le_card hsub
  omega

/-- **Counterexample to the literal converse of Proposition 5** (Section 4.2,
`main.tex:424`): for `m' = m'' = 2` with knots `s = t = ![0, 1]`, the discrete traversal
`T = {(0, 0), (0, 1), (1, 1)}` satisfies both `IsTraversalSet` and `IsLiteralTraversalSet`, yet
no orientable homeomorphism `h` satisfies `inducedTraversal s t h = T` (since `|T_h| ≤ 2 < 3`). -/
theorem exists_traversal_not_inducedTraversal :
    let s : Fin 2 → unitInterval := ![0, 1]
    let T : Finset (Fin 2 × Fin 2) := {((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 1)}
    StrictMono s ∧ s 0 = 0 ∧ s 1 = 1 ∧
      IsTraversalSet (by omega : 0 < 2) (by omega : 0 < 2) T ∧
      ∀ h : OrientableIntervalHomeo, inducedTraversal s s h ≠ T := by
  dsimp only
  have hs : StrictMono (![(0 : unitInterval), 1]) := by
    intro a b hab
    rcases a with ⟨_ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _, hb⟩ <;> simp_all <;> omega
  refine ⟨hs, rfl, rfl, ?_, ?_⟩
  · rw [isTraversalSet_iff]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro p hp hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨(0, 1), by simp, isTraversalStep_iff.2 (by decide)⟩
      · exact ⟨(1, 1), by simp, isTraversalStep_iff.2 (by decide)⟩
      · exact (hne rfl).elim
    · intro i hi j hj hp hq
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0 hj0
      simp at hq
  · intro h heq
    have hle := card_inducedTraversal_le (m' := 2) (m'' := 2) le_rfl le_rfl hs hs rfl rfl rfl rfl h
    rw [heq] at hle
    have hcard :
        ({((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)).card = 3 := by
      decide
    omega

end Papers.arxiv_2607_03112
