module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.SU2.Borel
public import Papers.arxiv_2609_35722.DegreesOfFreedom
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Topology.Instances.Matrix

/-!
# Two-Dimensional Non-Abelian Tree-Order Link Reconstruction and Unit Haar Jacobian

This module formalizes the two-dimensional non-Abelian comb-gauge bijection between gauge-fixed
link fields and pairs `(P_F, Ω)` of $V - 1$ free plaquettes and two Polyakov holonomies, the
single-unknown link reconstruction equations, the exact corner-plaquette global-closure formula,
and product Haar measure preservation (unit Jacobian) from `arXiv:2609.35722v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.CombGaugeLinkField2D`,
  `Papers.arxiv_2609_35722.FreePlaquetteIdx2D`,
  `Papers.arxiv_2609_35722.freePlaqHolonomyEquivNonTreeIdx2D`: comb-gauge link carrier, free
  plaquette index carrier, and pairing bijection with non-tree links.
- `Papers.arxiv_2609_35722.plaquette_solve_horizontal`,
  `Papers.arxiv_2609_35722.plaquette_solve_vertical`,
  `Papers.arxiv_2609_35722.combGaugeEquivPlaquetteHolonomy2D`: single-link sweep equations and
  exact two-sided bijection between comb-gauge link fields and `(P_F, Ω)`.
- `Papers.arxiv_2609_35722.combGauge_corner_plaquette_eq`: exact determination of the top-right
  corner plaquette $P_{p_*}$ from the $V - 1$ free plaquettes and the holonomy commutator.
- `Papers.arxiv_2609_35722.measurePreserving_reconstructNonTreeLinks2D`,
  `Papers.arxiv_2609_35722.measurePreserving_reconstructNonTreeLinks2D_su2`: unit Haar Jacobian
  preservation for arbitrary second-countable compact groups and for `TauCeti.SU2`.

## Source correspondence

- `appendix/01_degrees_of_freedom.tex` (`app:dof.tree`, `fig:dof`)
- `appendix/03_single_level.tex` (`app:su2single`, `eq:su2_link_from_plaq`,
  `eq:su2_closure_solve`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open MeasureTheory BigOperators

private lemma zmod_natCast_sub_one_eq_neg_one (n : ℕ) [NeZero n] :
    ((n - 1 : ℕ) : ZMod n) = -1 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.sub_add_cancel hn, ZMod.natCast_self]
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

private lemma zmod_val_neg_one_add_one (n : ℕ) [NeZero n] :
    ZMod.val (-1 : ZMod n) + 1 = n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← zmod_natCast_sub_one_eq_neg_one n, ZMod.val_natCast_of_lt (by omega),
    Nat.sub_add_cancel hn]

private lemma zmod_val_add_one_of_lt {n : ℕ} [NeZero n] {t : ZMod n} (h : ZMod.val t + 1 < n) :
    ZMod.val (t + 1) = ZMod.val t + 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add]
  exact ZMod.val_natCast_of_lt h

private lemma zmod_val_sub_one_of_ne_zero {n : ℕ} [NeZero n] {t : ZMod n} (ht : t ≠ 0) :
    ZMod.val (t - 1) + 1 = ZMod.val t := by
  have hpos : 1 ≤ ZMod.val t := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    ht (by rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero])
  have heq : t - 1 = ((ZMod.val t - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [heq, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt t)),
    Nat.sub_add_cancel hpos]

private lemma zmod_add_one_eq_zero_of_val_succ_eq {n : ℕ} [NeZero n] {t : ZMod n}
    (h : ZMod.val t + 1 = n) : t + 1 = 0 := by
  rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]

private lemma zmod_add_one_ne_zero_of_lt {n : ℕ} [NeZero n] {t : ZMod n}
    (h : ZMod.val t + 1 < n) : t + 1 ≠ 0 := fun h0 ↦ by
  have hv := zmod_val_add_one_of_lt h; rw [h0] at hv; simp at hv

/-! ### Two-Dimensional Non-Abelian Comb-Gauge Bijection and Unit Haar Jacobian -/

/-- Two-dimensional link fields in comb gauge ($U_\mu(x) = 1$ on all $V - 1$ comb-tree links). -/
abbrev CombGaugeLinkField2D (L : Fin 2 → ℕ) (G : Type*) [One G] : Type _ :=
  { U : LinkField 2 L G // ∀ x μ, isCombTreeLink x μ → U x μ = 1 }

/-- Oriented link indices on `TorusSite 2 L` lying outside the nested comb spanning tree. -/
abbrev NonTreeLinkIdx2D (L : Fin 2 → ℕ) : Type :=
  { e : TorusSite 2 L × Fin 2 // ¬ isCombTreeLink e.1 e.2 }

/-- The $V - 1$ free plaquette base sites in two dimensions: all sites except the top-right corner
$p_* = (L_0 - 1, L_1 - 1)$. -/
abbrev FreePlaquetteIdx2D (L : Fin 2 → ℕ) : Type :=
  { x : TorusSite 2 L // ¬ (ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1) }

/-- Canonical equivalence between comb-gauge link fields in $d = 2$ and unconstrained group tuples
on `NonTreeLinkIdx2D L`. -/
def combGaugeEquivNonTreeLinks2D (L : Fin 2 → ℕ) (G : Type*) [One G] :
    CombGaugeLinkField2D L G ≃ (NonTreeLinkIdx2D L → G) where
  toFun U e := U.1 e.1.1 e.1.2
  invFun u := ⟨fun x μ ↦ if h : isCombTreeLink x μ then 1 else u ⟨(x, μ), h⟩,
    fun x μ h ↦ by simp [h]⟩
  left_inv U := by ext x μ; by_cases h : isCombTreeLink x μ <;> simp [h, U.2 x μ]
  right_inv u := by ext ⟨⟨x, μ⟩, h⟩; simp [h]

/-- Exact group identity solving an elementary 2D plaquette $P_{01}(x)$ for $U_0(x + \hat 1)$. -/
theorem plaquette_solve_horizontal {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (U : LinkField 2 L G) (x : TorusSite 2 L) :
    U (shift x 1) 0 = (U x 1)⁻¹ * (plaquette U x 0 1)⁻¹ * U x 0 * U (shift x 0) 1 := by
  rw [plaquette_def]; group

/-- Exact group identity solving an elementary 2D plaquette $P_{01}(x)$ for $U_1(x + \hat 0)$. -/
theorem plaquette_solve_vertical {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (U : LinkField 2 L G) (x : TorusSite 2 L) :
    U (shift x 0) 1 = (U x 0)⁻¹ * plaquette U x 0 1 * U x 1 * U (shift x 1) 0 := by
  rw [plaquette_def]; group

private def toNonTreeIdx2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)] :
    FreePlaquetteIdx2D L ⊕ Fin 2 → NonTreeLinkIdx2D L
  | Sum.inr 0 =>
    ⟨(shiftInv 0 0, 0), by simp [isCombTreeLink_def, shiftInv_def, zmod_val_neg_one_add_one]⟩
  | Sum.inr 1 =>
    ⟨(shiftInv 0 1, 1), by simp [isCombTreeLink_def, shiftInv_def, zmod_val_neg_one_add_one]⟩
  | Sum.inl ⟨y, _⟩ =>
    if hy1 : ZMod.val (y 1) + 1 < L 1 then
      ⟨(shift y 1, 0), by
        rw [isCombTreeLink_def]; dsimp only; rintro ⟨_, hzero⟩
        exact zmod_add_one_ne_zero_of_lt hy1 (by simpa using hzero 1 (by decide))⟩
    else
      ⟨(shift y 0, 1), by
        rw [isCombTreeLink_def]; dsimp only; rintro ⟨hlt, _⟩
        rw [shift_apply_of_ne y (by decide)] at hlt; exact hy1 hlt⟩

private def ofNonTreeIdx2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (e : NonTreeLinkIdx2D L) : FreePlaquetteIdx2D L ⊕ Fin 2 :=
  if e.1.2 = 0 then
    if hx1 : e.1.1 1 = 0 then Sum.inr 0
    else Sum.inl ⟨shiftInv e.1.1 1, fun ⟨_, h1⟩ ↦ by
      rw [shiftInv_def, Function.update_self, zmod_val_sub_one_of_ne_zero hx1] at h1
      exact (ZMod.val_lt (e.1.1 1)).ne h1⟩
  else
    if hx0 : e.1.1 0 = 0 then Sum.inr 1
    else Sum.inl ⟨shiftInv e.1.1 0, fun ⟨h0, _⟩ ↦ by
      rw [shiftInv_def, Function.update_self, zmod_val_sub_one_of_ne_zero hx0] at h0
      exact (ZMod.val_lt (e.1.1 0)).ne h0⟩

/-- Bijection pairing each free plaquette or global holonomy in $d = 2$ with the unique non-tree
link it closes in comb-sweep order. -/
def freePlaqHolonomyEquivNonTreeIdx2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)] :
    FreePlaquetteIdx2D L ⊕ Fin 2 ≃ NonTreeLinkIdx2D L where
  toFun := toNonTreeIdx2D L
  invFun := ofNonTreeIdx2D L
  left_inv s := by
    rcases s with ⟨y, hy⟩ | μ
    · by_cases hy1 : ZMod.val (y 1) + 1 < L 1
      · have hne : y 1 + 1 ≠ 0 := zmod_add_one_ne_zero_of_lt hy1
        simp [toNonTreeIdx2D, ofNonTreeIdx2D, hy1, hne]
      · have hy0 : ZMod.val (y 0) + 1 < L 0 := by
          have := ZMod.val_lt (y 0); have := ZMod.val_lt (y 1); omega
        have hne : y 0 + 1 ≠ 0 := zmod_add_one_ne_zero_of_lt hy0
        have h10 : ¬ ((1 : Fin 2) = 0) := by decide
        simp [toNonTreeIdx2D, ofNonTreeIdx2D, hy1, h10, hne]
    · fin_cases μ <;> simp [toNonTreeIdx2D, ofNonTreeIdx2D, shiftInv_def]
  right_inv := by
    rintro ⟨⟨x, μ⟩, he⟩
    dsimp only at he
    fin_cases μ
    · change ¬ isCombTreeLink x 0 at he
      change toNonTreeIdx2D L (ofNonTreeIdx2D L ⟨(x, 0), he⟩) = ⟨(x, 0), he⟩
      by_cases hx1 : x 1 = 0
      · have hx0_nlt : ¬ ZMod.val (x 0) + 1 < L 0 := fun hlt ↦ he (isCombTreeLink_iff.mpr
          ⟨hlt, fun ν hν ↦ by
            fin_cases ν
            · exact absurd hν (lt_irrefl 0)
            · exact hx1⟩)
        have hx0_neg1 : x 0 = -1 := eq_neg_of_add_eq_zero_left
          (zmod_add_one_eq_zero_of_val_succ_eq (by have := ZMod.val_lt (x 0); omega))
        ext1
        dsimp only [ofNonTreeIdx2D]
        simp only [↓reduceIte, hx1, ↓reduceDIte, toNonTreeIdx2D, Prod.mk.injEq, and_true]
        ext ν; fin_cases ν <;> simp [shiftInv_def, hx0_neg1, hx1]
      · have hy1 : ZMod.val (shiftInv x 1 1) + 1 < L 1 := by
          rw [shiftInv_def, Function.update_self, zmod_val_sub_one_of_ne_zero hx1]
          exact ZMod.val_lt (x 1)
        ext1
        simp [ofNonTreeIdx2D, toNonTreeIdx2D, hx1, hy1]
    · change ¬ isCombTreeLink x 1 at he
      change toNonTreeIdx2D L (ofNonTreeIdx2D L ⟨(x, 1), he⟩) = ⟨(x, 1), he⟩
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      have hx1_nlt : ¬ ZMod.val (x 1) + 1 < L 1 := fun hlt ↦ he (isCombTreeLink_iff.mpr
        ⟨hlt, fun ν hν ↦ by fin_cases ν <;> simp at hν⟩)
      have hx1_neg1 : x 1 = -1 := eq_neg_of_add_eq_zero_left
        (zmod_add_one_eq_zero_of_val_succ_eq (by have := ZMod.val_lt (x 1); omega))
      by_cases hx0 : x 0 = 0
      · ext1
        dsimp only [ofNonTreeIdx2D]
        simp only [h10, ↓reduceIte, hx0, ↓reduceDIte, toNonTreeIdx2D, Prod.mk.injEq, and_true]
        ext ν; fin_cases ν <;> simp [shiftInv_def, hx0, hx1_neg1]
      · have hy1_nlt : ¬ ZMod.val (shiftInv x 0 1) + 1 < L 1 := by
          rw [shiftInv_def, Function.update_of_ne (by decide)]; exact hx1_nlt
        ext1
        simp [ofNonTreeIdx2D, toNonTreeIdx2D, h10, hx0, hy1_nlt]

section TriangularShear

private def sweepRank2D {L : Fin 2 → ℕ} (e : NonTreeLinkIdx2D L) : ℕ :=
  if e.1.2 = 0 then ZMod.val (e.1.1 1)
  else if e.1.1 0 = 0 then 0
  else L 1 + ZMod.val (e.1.1 0)

private lemma sweepRank2D_lt {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)] (e : NonTreeLinkIdx2D L) :
    sweepRank2D e < L 1 + L 0 := by
  have h0 := ZMod.val_lt (e.1.1 0); have h1 := ZMod.val_lt (e.1.1 1)
  simp only [sweepRank2D]; split_ifs <;> omega

private def truncLinks2D {L : Fin 2 → ℕ} {G : Type*} [One G]
    (u : NonTreeLinkIdx2D L → G) (r : ℕ) : NonTreeLinkIdx2D L → G :=
  fun e ↦ if sweepRank2D e < r then u e else 1

private def leftMul2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (e : NonTreeLinkIdx2D L) (u : NonTreeLinkIdx2D L → G) : G :=
  let U := (combGaugeEquivNonTreeLinks2D L G).symm (truncLinks2D u (sweepRank2D e))
  if e.1.2 = 0 then (if e.1.1 1 = 0 then 1 else U.1 (shiftInv e.1.1 1) 0)
  else (if e.1.1 0 = 0 then 1 else U.1 (shiftInv e.1.1 0) 0)

private def rightMul2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (e : NonTreeLinkIdx2D L) (u : NonTreeLinkIdx2D L → G) : G :=
  let U := (combGaugeEquivNonTreeLinks2D L G).symm (truncLinks2D u (sweepRank2D e))
  if e.1.2 = 0 then 1 else (if e.1.1 0 = 0 then 1 else (U.1 (shiftInv e.1.1 0) 1)⁻¹)

private def invFlag2D {L : Fin 2 → ℕ} (e : NonTreeLinkIdx2D L) : Bool :=
  decide (e.1.2 = 0 ∧ e.1.1 1 ≠ 0)

private lemma leftMul2D_congr {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (e : NonTreeLinkIdx2D L) {u₁ u₂ : NonTreeLinkIdx2D L → G}
    (h : ∀ e', sweepRank2D e' < sweepRank2D e → u₁ e' = u₂ e') :
    leftMul2D e u₁ = leftMul2D e u₂ := by
  have htr : truncLinks2D u₁ (sweepRank2D e) = truncLinks2D u₂ (sweepRank2D e) := by
    ext e'; simp only [truncLinks2D]; split_ifs with hlt
    · exact h e' hlt
    · rfl
  simp [leftMul2D, htr]

private lemma rightMul2D_congr {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (e : NonTreeLinkIdx2D L) {u₁ u₂ : NonTreeLinkIdx2D L → G}
    (h : ∀ e', sweepRank2D e' < sweepRank2D e → u₁ e' = u₂ e') :
    rightMul2D e u₁ = rightMul2D e u₂ := by
  have htr : truncLinks2D u₁ (sweepRank2D e) = truncLinks2D u₂ (sweepRank2D e) := by
    ext e'; simp only [truncLinks2D]; split_ifs with hlt
    · exact h e' hlt
    · rfl
  simp [rightMul2D, htr]

private def forwardShear2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (u : NonTreeLinkIdx2D L → G) : NonTreeLinkIdx2D L → G :=
  fun e ↦ leftMul2D e u * (if invFlag2D e then (u e)⁻¹ else u e) * rightMul2D e u

private def invShearAux2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (w : NonTreeLinkIdx2D L → G) : ℕ → NonTreeLinkIdx2D L → G
  | 0 => 1
  | m + 1 =>
    let prev := invShearAux2D w m
    fun e ↦
      if sweepRank2D e = m then
        if invFlag2D e then (w e)⁻¹ * leftMul2D e prev * rightMul2D e prev
        else (leftMul2D e prev)⁻¹ * w e * (rightMul2D e prev)⁻¹
      else prev e

private def invShear2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (w : NonTreeLinkIdx2D L → G) : NonTreeLinkIdx2D L → G :=
  invShearAux2D w (L 1 + L 0)

private lemma invShearAux2D_stable {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (w : NonTreeLinkIdx2D L → G) {e : NonTreeLinkIdx2D L} :
    ∀ {m : ℕ}, sweepRank2D e < m →
      invShearAux2D w m e = invShearAux2D w (sweepRank2D e + 1) e
  | 0, hm => by omega
  | m + 1, hm => by
    by_cases heq : sweepRank2D e = m
    · subst heq; rfl
    · rw [invShearAux2D]; simp only [heq, ↓reduceIte]; exact invShearAux2D_stable w (by omega)

private lemma forward_invShear2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)] {G : Type*} [Group G]
    (w : NonTreeLinkIdx2D L → G) :
    forwardShear2D (invShear2D w) = w := by
  ext e
  let r := sweepRank2D e
  have he_val : invShear2D w e = invShearAux2D w (r + 1) e :=
    invShearAux2D_stable w (sweepRank2D_lt e)
  have hprev : ∀ e', sweepRank2D e' < r → invShear2D w e' = invShearAux2D w r e' := fun e' he' ↦ by
    rw [invShear2D, invShearAux2D_stable w (sweepRank2D_lt e'), invShearAux2D_stable w he']
  simp only [forwardShear2D, leftMul2D_congr e hprev, rightMul2D_congr e hprev, he_val,
    invShearAux2D, show sweepRank2D e = r from rfl, ↓reduceIte]
  by_cases hinv : invFlag2D e = true
  · have hrm : rightMul2D e (invShearAux2D w r) = 1 := by
      simp [rightMul2D, (of_decide_eq_true hinv).1]
    simp only [hinv, ↓reduceIte, hrm]; group
  · simp only [Bool.not_eq_true] at hinv
    simp only [hinv, Bool.false_eq_true, ↓reduceIte]; group

private lemma inv_forwardShear2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)] {G : Type*} [Group G]
    (u : NonTreeLinkIdx2D L → G) :
    invShear2D (forwardShear2D u) = u := by
  suffices h : ∀ m e, sweepRank2D e < m → invShearAux2D (forwardShear2D u) m e = u e by
    ext e; exact h (L 1 + L 0) e (sweepRank2D_lt e)
  intro m; induction m with
  | zero => intro e hm; omega
  | succ m ih =>
    intro e hm
    by_cases heq : sweepRank2D e = m
    · have hl := leftMul2D_congr e fun e' he' ↦ ih e' (heq ▸ he')
      have hr := rightMul2D_congr e fun e' he' ↦ ih e' (heq ▸ he')
      simp only [invShearAux2D, heq, ↓reduceIte, hl, hr, forwardShear2D]
      by_cases hinv : invFlag2D e = true
      · have hrm : rightMul2D e u = 1 := by simp [rightMul2D, (of_decide_eq_true hinv).1]
        simp only [hinv, ↓reduceIte, hrm]; group
      · simp only [Bool.not_eq_true] at hinv
        simp only [hinv, Bool.false_eq_true, ↓reduceIte]; group
    · simp only [invShearAux2D, heq, ↓reduceIte]; exact ih e (by omega)

private lemma forwardShear2D_eq_plaquette_holonomy {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] (u : NonTreeLinkIdx2D L → G)
    (s : FreePlaquetteIdx2D L ⊕ Fin 2) :
    forwardShear2D u (freePlaqHolonomyEquivNonTreeIdx2D L s) =
      match s with
      | Sum.inl p => plaquette ((combGaugeEquivNonTreeLinks2D L G).symm u).1 p.1 0 1
      | Sum.inr μ => holonomy ((combGaugeEquivNonTreeLinks2D L G).symm u).1 0 μ := by
  let U := (combGaugeEquivNonTreeLinks2D L G).symm u
  have hUe : ∀ e : NonTreeLinkIdx2D L, U.1 e.1.1 e.1.2 = u e :=
    congrFun ((combGaugeEquivNonTreeLinks2D L G).right_inv u)
  rcases s with ⟨y, hy⟩ | μ
  · by_cases hy1 : ZMod.val (y 1) + 1 < L 1
    · let e := freePlaqHolonomyEquivNonTreeIdx2D L (Sum.inl ⟨y, hy⟩)
      have he1 : e.1 = (shift y 1, 0) := by
        simp [e, freePlaqHolonomyEquivNonTreeIdx2D, toNonTreeIdx2D, hy1]
      have he11 : e.1.1 = shift y 1 := congrArg Prod.fst he1
      have he12 : e.1.2 = 0 := congrArg Prod.snd he1
      have hy1_ne : y 1 + 1 ≠ 0 := zmod_add_one_ne_zero_of_lt hy1
      have hy1_ne' : shift y 1 1 ≠ 0 := by simpa using hy1_ne
      have hrk : sweepRank2D e = ZMod.val (y 1) + 1 := by
        simp only [sweepRank2D, he12, ↓reduceIte, he11, shift_apply_self,
          zmod_val_add_one_of_lt hy1]
      have hUy0 : leftMul2D e u = U.1 y 0 := by
        simp only [leftMul2D, he12, he11, ↓reduceIte, hy1_ne', shiftInv_shift]
        by_cases htree : isCombTreeLink y 0
        · simp [combGaugeEquivNonTreeLinks2D, htree, U]
        · have hrk' : sweepRank2D ⟨(y, 0), htree⟩ < sweepRank2D e := by
            rw [hrk]; simp [sweepRank2D]
          simp [combGaugeEquivNonTreeLinks2D, htree, truncLinks2D, hrk', U]
      have hUy1 : U.1 y 1 = 1 := U.2 y 1
        (isCombTreeLink_iff.mpr ⟨hy1, fun ν hν ↦ by fin_cases ν <;> simp at hν⟩)
      have hUsy1 : U.1 (shift y 0) 1 = 1 := U.2 (shift y 0) 1
        (isCombTreeLink_iff.mpr ⟨by rw [shift_apply_of_ne y (by decide)]; exact hy1,
         fun ν hν ↦ by fin_cases ν <;> simp at hν⟩)
      have hUey : U.1 (shift y 1) 0 = u e := by rw [← he11, ← he12]; exact hUe e
      have hrm : rightMul2D e u = 1 := by simp [rightMul2D, he12]
      have hinv : invFlag2D e = true := by simp [invFlag2D, he12, he11, hy1_ne]
      change forwardShear2D u e = plaquette U.1 y 0 1
      rw [forwardShear2D, hUy0, hrm, hinv, plaquette_def, hUsy1, hUy1, hUey]; simp
    · have hy1_eq : ZMod.val (y 1) + 1 = L 1 := by have := ZMod.val_lt (y 1); omega
      have hy0_lt : ZMod.val (y 0) + 1 < L 0 := by have := ZMod.val_lt (y 0); omega
      let e := freePlaqHolonomyEquivNonTreeIdx2D L (Sum.inl ⟨y, hy⟩)
      have he1 : e.1 = (shift y 0, 1) := by
        simp [e, freePlaqHolonomyEquivNonTreeIdx2D, toNonTreeIdx2D, hy1]
      have he11 : e.1.1 = shift y 0 := congrArg Prod.fst he1
      have he12 : e.1.2 = 1 := congrArg Prod.snd he1
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      have hy0_ne : shift y 0 0 ≠ 0 := by simpa using zmod_add_one_ne_zero_of_lt hy0_lt
      have hrk : sweepRank2D e = L 1 + (ZMod.val (y 0) + 1) := by
        simp only [sweepRank2D, he12, he11, h10, ↓reduceIte, hy0_ne]
        rw [shift_apply_self, zmod_val_add_one_of_lt hy0_lt]
      have hUy0 : leftMul2D e u = U.1 y 0 := by
        simp only [leftMul2D, he12, he11, h10, ↓reduceIte, hy0_ne, shiftInv_shift]
        by_cases htree : isCombTreeLink y 0
        · simp [combGaugeEquivNonTreeLinks2D, htree, U]
        · have hrk' : sweepRank2D ⟨(y, 0), htree⟩ < sweepRank2D e := by
            have := ZMod.val_lt (y 1); rw [hrk]; simp only [sweepRank2D, ↓reduceIte]; omega
          simp [combGaugeEquivNonTreeLinks2D, htree, truncLinks2D, hrk', U]
      have hUy1 : rightMul2D e u = (U.1 y 1)⁻¹ := by
        simp only [rightMul2D, he12, he11, h10, ↓reduceIte, hy0_ne, shiftInv_shift]
        have hntree : ¬ isCombTreeLink y 1 := fun h ↦ hy1 (isCombTreeLink_iff.mp h).1
        have hrk' : sweepRank2D ⟨(y, 1), hntree⟩ < sweepRank2D e := by
          rw [hrk]; simp only [sweepRank2D, h10, ↓reduceIte]; split_ifs <;> omega
        simp [combGaugeEquivNonTreeLinks2D, hntree, truncLinks2D, hrk', U]
      have hUsy0 : U.1 (shift y 1) 0 = 1 := U.2 (shift y 1) 0 (isCombTreeLink_iff.mpr ⟨by
          rw [shift_apply_of_ne y (by decide)]; exact hy0_lt,
        fun ν hν ↦ by
          fin_cases ν
          · exact absurd hν (lt_irrefl 0)
          · change shift y 1 1 = 0; rw [shift_apply_self]
            exact zmod_add_one_eq_zero_of_val_succ_eq hy1_eq⟩)
      have hUey : U.1 (shift y 0) 1 = u e := by rw [← he11, ← he12]; exact hUe e
      have hinv : invFlag2D e = false := by simp [invFlag2D, he12, h10]
      change forwardShear2D u e = plaquette U.1 y 0 1
      rw [forwardShear2D, hUy0, hUy1, hinv, plaquette_def, hUsy0, hUey]; simp [mul_assoc]
  · fin_cases μ
    · let e := freePlaqHolonomyEquivNonTreeIdx2D L (Sum.inr 0)
      have he11 : e.1.1 = shiftInv 0 0 := rfl
      have he12 : e.1.2 = 0 := rfl
      have hx1 : e.1.1 1 = 0 := by simp [he11, shiftInv_def]
      change forwardShear2D u e = holonomy U.1 0 0
      rw [holonomy_zero_of_combGauge U.2 0, show U.1 (shiftInv 0 0) 0 = u e from hUe e]
      simp [forwardShear2D, leftMul2D, rightMul2D, invFlag2D, he12, hx1]
    · let e := freePlaqHolonomyEquivNonTreeIdx2D L (Sum.inr 1)
      have he11 : e.1.1 = shiftInv 0 1 := rfl
      have he12 : e.1.2 = 1 := rfl
      have hx0 : e.1.1 0 = 0 := by simp [he11, shiftInv_def]
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      change forwardShear2D u e = holonomy U.1 0 1
      rw [holonomy_zero_of_combGauge U.2 1, show U.1 (shiftInv 0 1) 1 = u e from hUe e]
      simp [forwardShear2D, leftMul2D, rightMul2D, invFlag2D, he12, hx0, h10]

/-- Explicit bijection between unconstrained non-tree links in $d = 2$ and pairs `(P_F, Ω)` of
$V - 1$ free plaquettes and two global Polyakov holonomies. -/
def nonTreeLinksEquivPlaquetteHolonomy2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (G : Type*) [Group G] :
    (NonTreeLinkIdx2D L → G) ≃ (FreePlaquetteIdx2D L → G) × (Fin 2 → G) :=
  (Equiv.mk forwardShear2D invShear2D inv_forwardShear2D forward_invShear2D).trans
    ((Equiv.piCongrLeft (fun _ ↦ G) (freePlaqHolonomyEquivNonTreeIdx2D L)).symm.trans
      (Equiv.sumPiEquivProdPi (fun _ ↦ G)))

/-- Explicit two-sided bijection between comb-gauge link fields on $T^2$ and pairs `(P_F, Ω)` of
$V - 1$ free plaquettes and two Polyakov holonomies. -/
def combGaugeEquivPlaquetteHolonomy2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (G : Type*) [Group G] :
    CombGaugeLinkField2D L G ≃ (FreePlaquetteIdx2D L → G) × (Fin 2 → G) :=
  (combGaugeEquivNonTreeLinks2D L G).trans (nonTreeLinksEquivPlaquetteHolonomy2D L G)

@[simp, grind =]
theorem combGaugeEquivPlaquetteHolonomy2D_apply {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] (U : CombGaugeLinkField2D L G) :
    combGaugeEquivPlaquetteHolonomy2D L G U =
      (fun p ↦ plaquette U.1 p.1 0 1, fun μ ↦ holonomy U.1 0 μ) := by
  ext p
  · simpa only [combGaugeEquivPlaquetteHolonomy2D, nonTreeLinksEquivPlaquetteHolonomy2D,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumPiEquivProdPi_apply,
      Equiv.piCongrLeft_symm_apply, Equiv.symm_apply_apply] using
      forwardShear2D_eq_plaquette_holonomy (combGaugeEquivNonTreeLinks2D L G U) (Sum.inl p)
  · simpa only [combGaugeEquivPlaquetteHolonomy2D, nonTreeLinksEquivPlaquetteHolonomy2D,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.sumPiEquivProdPi_apply,
      Equiv.piCongrLeft_symm_apply, Equiv.symm_apply_apply] using
      forwardShear2D_eq_plaquette_holonomy (combGaugeEquivNonTreeLinks2D L G U) (Sum.inr p)

/-- Two-dimensional lattice site $(i, j)$ obtained by shifting `0` by `i` along `0` and `j` along
`1`. -/
def site2D (L : Fin 2 → ℕ) (i j : ℕ) : TorusSite 2 L :=
  shiftNat (shiftNat 0 0 i) 1 j

@[simp]
private lemma site2D_apply_zero (L : Fin 2 → ℕ) (i j : ℕ) :
    site2D L i j 0 = (i : ZMod (L 0)) := by simp [site2D, shiftNat_def]

@[simp]
private lemma site2D_apply_one (L : Fin 2 → ℕ) (i j : ℕ) :
    site2D L i j 1 = (j : ZMod (L 1)) := by simp [site2D, shiftNat_def]

/-- Ordered product of the first `k` elementary plaquettes in column `i` on $T^2$. -/
def colPlaqProd2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (U : LinkField 2 L G) (i : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => colPlaqProd2D U i k * plaquette U (site2D L i k) 0 1

/-- Reverse-column ordered product of full column plaquette products across columns `< m` on
$T^2$. -/
def colBlockProd2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (U : LinkField 2 L G) : ℕ → G
  | 0 => 1
  | m + 1 => colPlaqProd2D U m (L 1) * colBlockProd2D U m

/-- In two-dimensional comb gauge, the ordered product of all $V$ plaquettes telescopes without
parallel-transport factors to the commutator $\Omega_0 \Omega_1 \Omega_0^{-1} \Omega_1^{-1}$,
uniquely determining the corner plaquette $P_{01}(L_0 - 1, L_1 - 1)$ from the $V - 1$ free
plaquettes and the two holonomies. -/
theorem combGauge_corner_plaquette_eq {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] (U : CombGaugeLinkField2D L G) :
    plaquette U.1 (site2D L (L 0 - 1) (L 1 - 1)) 0 1 =
      (colPlaqProd2D U.1 (L 0 - 1) (L 1 - 1))⁻¹ *
        (holonomy U.1 0 0 * holonomy U.1 0 1 * (holonomy U.1 0 0)⁻¹ * (holonomy U.1 0 1)⁻¹) *
        (colBlockProd2D U.1 (L 0 - 1))⁻¹ := by
  have hcol_k : ∀ i k, k + 1 ≤ L 1 →
      colPlaqProd2D U.1 i k = U.1 (site2D L i 0) 0 * (U.1 (site2D L i k) 0)⁻¹ := fun i k hk ↦ by
    induction k with
    | zero => simp [colPlaqProd2D]
    | succ k ih =>
      have hk_lt : ZMod.val (site2D L i k 1) + 1 < L 1 := by
        rw [site2D_apply_one, ZMod.val_natCast_of_lt (by omega)]; omega
      have htree_y : isCombTreeLink (site2D L i k) 1 :=
        isCombTreeLink_iff.mpr ⟨hk_lt, fun ν hν ↦ by fin_cases ν <;> simp at hν⟩
      have htree_sy : isCombTreeLink (shift (site2D L i k) 0) 1 :=
        isCombTreeLink_iff.mpr ⟨by rw [shift_apply_of_ne _ (by decide)]; exact hk_lt,
          fun ν hν ↦ by fin_cases ν <;> simp at hν⟩
      have hsh1 : shift (site2D L i k) 1 = site2D L i (k + 1) := by ext ν; fin_cases ν <;> simp
      rw [colPlaqProd2D, ih (by omega), plaquette_def, U.2 _ 1 htree_y, U.2 _ 1 htree_sy, hsh1]
      group
  have hL0 : 1 ≤ L 0 := Nat.pos_of_ne_zero (NeZero.ne (L 0))
  have hL1 : 1 ≤ L 1 := Nat.pos_of_ne_zero (NeZero.ne (L 1))
  have hcol_full : ∀ i,
      colPlaqProd2D U.1 i (L 1) =
        U.1 (site2D L i 0) 0 * U.1 (site2D L (i + 1) (L 1 - 1)) 1 *
          (U.1 (site2D L i 0) 0)⁻¹ * (U.1 (site2D L i (L 1 - 1)) 1)⁻¹ := fun i ↦ by
    conv_lhs => rw [show L 1 = (L 1 - 1) + 1 by omega]
    rw [colPlaqProd2D, hcol_k i (L 1 - 1) (by omega), plaquette_def]
    have hsh0 : shift (site2D L i (L 1 - 1)) 0 = site2D L (i + 1) (L 1 - 1) := by
      ext ν; fin_cases ν <;> simp
    have hsh1 : shift (site2D L i (L 1 - 1)) 1 = site2D L i 0 := by
      ext ν; fin_cases ν
      · simp
      · simp [zmod_natCast_sub_one_eq_neg_one]
    rw [hsh0, hsh1]; group
  have hblock : ∀ m, m < L 0 →
      colBlockProd2D U.1 m = U.1 (site2D L m (L 1 - 1)) 1 * (U.1 (site2D L 0 (L 1 - 1)) 1)⁻¹ :=
    fun m hm ↦ by
    induction m with
    | zero => simp [colBlockProd2D]
    | succ m ih =>
      have htree_x : isCombTreeLink (site2D L m 0) 0 :=
        isCombTreeLink_iff.mpr
          ⟨by rw [site2D_apply_zero, ZMod.val_natCast_of_lt (by omega)]; exact hm,
           fun ν hν ↦ by
             fin_cases ν
             · exact absurd hν (lt_irrefl 0)
             · simp⟩
      rw [colBlockProd2D, hcol_full m, U.2 _ 0 htree_x, ih (by omega)]; group
  have htop := hcol_full (L 0 - 1)
  conv_lhs at htop => rw [show L 1 = (L 1 - 1) + 1 by omega, colPlaqProd2D]
  have hsite_hol0 : site2D L (L 0 - 1) 0 = shiftInv 0 0 := by
    ext ν; fin_cases ν <;> simp [shiftInv_def, zmod_natCast_sub_one_eq_neg_one]
  have hsite_hol1 : site2D L 0 (L 1 - 1) = shiftInv 0 1 := by
    ext ν; fin_cases ν <;> simp [shiftInv_def, zmod_natCast_sub_one_eq_neg_one]
  have hsite_wrap : site2D L (L 0 - 1 + 1) (L 1 - 1) = site2D L 0 (L 1 - 1) := by
    rw [show L 0 - 1 + 1 = L 0 by omega]; simp [site2D]
  rw [hsite_wrap, hsite_hol0, ← holonomy_zero_of_combGauge U.2 0] at htop
  have hblk := hblock (L 0 - 1) (by omega)
  rw [hsite_hol1, ← holonomy_zero_of_combGauge U.2 1] at htop hblk
  calc plaquette U.1 (site2D L (L 0 - 1) (L 1 - 1)) 0 1
      = (colPlaqProd2D U.1 (L 0 - 1) (L 1 - 1))⁻¹ *
          (colPlaqProd2D U.1 (L 0 - 1) (L 1 - 1) *
            plaquette U.1 (site2D L (L 0 - 1) (L 1 - 1)) 0 1) := by group
    _ = (colPlaqProd2D U.1 (L 0 - 1) (L 1 - 1))⁻¹ *
          (holonomy U.1 0 0 * holonomy U.1 0 1 * (holonomy U.1 0 0)⁻¹ *
            (U.1 (site2D L (L 0 - 1) (L 1 - 1)) 1)⁻¹) := by rw [htop]
    _ = (colPlaqProd2D U.1 (L 0 - 1) (L 1 - 1))⁻¹ *
          (holonomy U.1 0 0 * holonomy U.1 0 1 * (holonomy U.1 0 0)⁻¹ * (holonomy U.1 0 1)⁻¹) *
          (colBlockProd2D U.1 (L 0 - 1))⁻¹ := by rw [hblk]; group

private lemma measurable_truncLinkVal2D {L : Fin 2 → ℕ} {G : Type*} [One G] [MeasurableSpace G]
    (r : ℕ) (x : TorusSite 2 L) (μ : Fin 2) :
    Measurable fun u : NonTreeLinkIdx2D L → G ↦
      ((combGaugeEquivNonTreeLinks2D L G).symm (truncLinks2D u r)).1 x μ := by
  have htr : Measurable (truncLinks2D (L := L) (G := G) · r) :=
    measurable_pi_iff.mpr fun e' ↦ by
      simp only [truncLinks2D]; split_ifs
      · exact measurable_pi_apply e'
      · exact measurable_const
  change Measurable fun u : NonTreeLinkIdx2D L → G ↦
    if h : isCombTreeLink x μ then (1 : G) else truncLinks2D u r ⟨(x, μ), h⟩
  split_ifs with h
  · exact measurable_const
  · exact (measurable_pi_apply ⟨(x, μ), h⟩).comp htr

private lemma measurable_leftMul2D {L : Fin 2 → ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    (e : NonTreeLinkIdx2D L) :
    Measurable (leftMul2D e : (NonTreeLinkIdx2D L → G) → G) := by
  unfold leftMul2D
  split_ifs <;> first | exact measurable_const | exact measurable_truncLinkVal2D _ _ _

private lemma measurable_rightMul2D {L : Fin 2 → ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] (e : NonTreeLinkIdx2D L) :
    Measurable (rightMul2D e : (NonTreeLinkIdx2D L → G) → G) := by
  unfold rightMul2D; split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact (measurable_truncLinkVal2D _ _ _).inv

private def stepShear2D {L : Fin 2 → ℕ} {G : Type*} [Group G] (m : ℕ)
    (u : NonTreeLinkIdx2D L → G) : NonTreeLinkIdx2D L → G :=
  fun e ↦ if sweepRank2D e = m then
    leftMul2D e u * (if invFlag2D e then (u e)⁻¹ else u e) * rightMul2D e u else u e

private def forwardShearStage2D {L : Fin 2 → ℕ} {G : Type*} [Group G] :
    ℕ → (NonTreeLinkIdx2D L → G) → (NonTreeLinkIdx2D L → G)
  | 0 => id
  | m + 1 => forwardShearStage2D m ∘ stepShear2D m

private lemma forwardShearStage2D_eq {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)] {G : Type*} [Group G] :
    forwardShearStage2D (L 1 + L 0) = (forwardShear2D : (NonTreeLinkIdx2D L → G) → _) := by
  suffices h : ∀ m u e,
      forwardShearStage2D m u e = if sweepRank2D e < m then forwardShear2D u e else u e by
    ext u e; rw [h (L 1 + L 0) u e]; simp [sweepRank2D_lt e]
  intro m; induction m with
  | zero => intro u e; simp [forwardShearStage2D]
  | succ m ih =>
    intro u e; simp only [forwardShearStage2D, Function.comp_apply, ih]
    by_cases hlt : sweepRank2D e < m
    · have hne : sweepRank2D e ≠ m := by omega
      have hlt' : sweepRank2D e < m + 1 := by omega
      have hcongr : ∀ e', sweepRank2D e' < sweepRank2D e → stepShear2D m u e' = u e' :=
        fun e' _ ↦ by simp [stepShear2D, show sweepRank2D e' ≠ m by omega]
      simp [hlt, hlt', forwardShear2D, leftMul2D_congr e hcongr, rightMul2D_congr e hcongr,
        stepShear2D, hne]
    · by_cases heq : sweepRank2D e = m
      · simp [stepShear2D, heq, forwardShear2D]
      · have hnlt' : ¬ sweepRank2D e < m + 1 := by omega
        simp [hlt, hnlt', stepShear2D, heq]

private lemma measurePreserving_stepShear2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (m : ℕ) :
    MeasurePreserving (stepShear2D m)
      (Measure.pi fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb G)
      (Measure.pi fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb G) := by
  let p : NonTreeLinkIdx2D L → Prop := fun e ↦ sweepRank2D e < m
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NonTreeLinkIdx2D L ↦ G) p
  let μLt := Measure.pi fun _ : Subtype p ↦ TauCeti.haarProb G
  let μGe := Measure.pi fun _ : { e // ¬ p e } ↦ TauCeti.haarProb G
  have hSplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb G) p
  have heSplit_apply : ∀ u : NonTreeLinkIdx2D L → G,
      eSplit u = (fun x ↦ u x.1, fun x ↦ u x.1) := fun _ ↦ rfl
  have heSplit_symm : ∀ (z : (Subtype p → G) × ({ e // ¬ p e } → G)) (e : NonTreeLinkIdx2D L),
      eSplit.symm z e = if h : p e then z.1 ⟨e, h⟩ else z.2 ⟨e, h⟩ := fun _ _ ↦ rfl
  let fCoord : (Subtype p → G) → { e // ¬ p e } → G → G := fun uLt e v ↦
    if sweepRank2D e.1 = m then
      leftMul2D e.1 (eSplit.symm (uLt, 1)) * (if invFlag2D e.1 then v⁻¹ else v) *
        rightMul2D e.1 (eSplit.symm (uLt, 1))
    else v
  let fFib : (Subtype p → G) → ({ e // ¬ p e } → G) → ({ e // ¬ p e } → G) :=
    fun uLt uGe e ↦ fCoord uLt e (uGe e)
  have hmeas_u0 : Measurable fun z : (Subtype p → G) × ({ e // ¬ p e } → G) ↦
      eSplit.symm (z.1, 1) :=
    eSplit.symm.measurable.comp (measurable_fst.prodMk measurable_const)
  have hmeas_fib : Measurable (Function.uncurry fFib) := by
    refine measurable_pi_iff.mpr fun e ↦ ?_
    simp only [Function.uncurry, fFib, fCoord]
    split_ifs with hm hinv
    · exact (((measurable_leftMul2D e.1).comp hmeas_u0).mul
        ((measurable_pi_apply e).comp measurable_snd).inv).mul
        ((measurable_rightMul2D e.1).comp hmeas_u0)
    · exact (((measurable_leftMul2D e.1).comp hmeas_u0).mul
        ((measurable_pi_apply e).comp measurable_snd)).mul
        ((measurable_rightMul2D e.1).comp hmeas_u0)
    · exact (measurable_pi_apply e).comp measurable_snd
  have hmp_fib : ∀ uLt : Subtype p → G, MeasurePreserving (fFib uLt) μGe μGe := fun uLt ↦
    measurePreserving_pi
      (fun _ : { e // ¬ p e } ↦ TauCeti.haarProb G)
      (fun _ : { e // ¬ p e } ↦ TauCeti.haarProb G)
      (f := fCoord uLt) fun e ↦ by
      simp only [fCoord]; split_ifs with hm hinv
      · have hl := measurePreserving_mul_left (TauCeti.haarProb G)
          (leftMul2D e.1 (eSplit.symm (uLt, 1)))
        have hr := measurePreserving_mul_right (TauCeti.haarProb G)
          (rightMul2D e.1 (eSplit.symm (uLt, 1)))
        simpa [Function.comp_def, mul_assoc] using
          hr.comp (hl.comp (Measure.measurePreserving_inv (TauCeti.haarProb G)))
      · have hl := measurePreserving_mul_left (TauCeti.haarProb G)
          (leftMul2D e.1 (eSplit.symm (uLt, 1)))
        have hr := measurePreserving_mul_right (TauCeti.haarProb G)
          (rightMul2D e.1 (eSplit.symm (uLt, 1)))
        simpa [Function.comp_def, mul_assoc] using hr.comp hl
      · exact MeasurePreserving.id _
  have hskew : MeasurePreserving (fun z : (Subtype p → G) × ({ e // ¬ p e } → G) ↦
      (z.1, fFib z.1 z.2)) (μLt.prod μGe) (μLt.prod μGe) :=
    (MeasurePreserving.id μLt).skew_product hmeas_fib
      (Filter.Eventually.of_forall fun uLt ↦ (hmp_fib uLt).map_eq)
  have hconj : (stepShear2D m : (NonTreeLinkIdx2D L → G) → _) =
      eSplit.symm ∘ (fun z ↦ (z.1, fFib z.1 z.2)) ∘ eSplit := by
    ext u e
    simp only [Function.comp_apply, heSplit_apply, heSplit_symm]
    by_cases hp : p e
    · have hne : sweepRank2D e ≠ m := by change sweepRank2D e < m at hp; omega
      simp [stepShear2D, hne, hp]
    · simp only [hp, ↓reduceDIte, fFib, fCoord]
      by_cases hm : sweepRank2D e = m
      · have hcongr : ∀ e', sweepRank2D e' < sweepRank2D e →
            eSplit.symm (fun x : Subtype p ↦ u x.1, 1) e' = u e' := fun e' he' ↦ by
          have hp' : p e' := by change sweepRank2D e' < m; omega
          simp [heSplit_symm, hp']
        simp only [stepShear2D, hm, ↓reduceIte]
        rw [leftMul2D_congr e hcongr, rightMul2D_congr e hcongr]
      · simp [stepShear2D, hm]
  rw [hconj]; exact hSplit.symm.comp (hskew.comp hSplit)

private lemma measurable_invShearAux2D {L : Fin 2 → ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] :
    ∀ m : ℕ, Measurable (fun w : NonTreeLinkIdx2D L → G ↦ invShearAux2D w m)
  | 0 => measurable_const
  | m + 1 => by
    have ih := measurable_invShearAux2D (L := L) (G := G) m
    refine measurable_pi_iff.mpr fun e ↦ ?_
    simp only [invShearAux2D]; split_ifs with hm hinv
    · exact (((measurable_pi_apply e).inv.mul ((measurable_leftMul2D e).comp ih)).mul
        ((measurable_rightMul2D e).comp ih))
    · exact ((((measurable_leftMul2D e).comp ih).inv.mul (measurable_pi_apply e)).mul
        ((measurable_rightMul2D e).comp ih).inv)
    · exact (measurable_pi_apply e).comp ih

/-- Unit Haar Jacobian in $d = 2$: reconstructing the $V + 1$ non-tree comb-gauge links from the
$V - 1$ free plaquettes and two Polyakov holonomies preserves the product normalized Haar measure
for every second-countable compact topological group `G`. -/
theorem measurePreserving_reconstructNonTreeLinks2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    MeasurePreserving (nonTreeLinksEquivPlaquetteHolonomy2D L G).symm
      ((Measure.pi fun _ : FreePlaquetteIdx2D L ↦ TauCeti.haarProb G).prod
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb G))
      (Measure.pi fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb G) := by
  have hStage : ∀ m, MeasurePreserving (forwardShearStage2D m)
      (Measure.pi fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb G)
      (Measure.pi fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb G) := fun m ↦ by
    induction m with
    | zero => exact MeasurePreserving.id _
    | succ m ih => exact ih.comp (measurePreserving_stepShear2D m)
  have hFwd := forwardShearStage2D_eq (L := L) (G := G) ▸ hStage (L 1 + L 0)
  let meShear : (NonTreeLinkIdx2D L → G) ≃ᵐ (NonTreeLinkIdx2D L → G) :=
    { toEquiv := Equiv.mk forwardShear2D invShear2D inv_forwardShear2D forward_invShear2D
      measurable_toFun := hFwd.measurable
      measurable_invFun := measurable_invShearAux2D (L := L) (G := G) (L 1 + L 0) }
  exact (MeasurePreserving.symm meShear hFwd).comp
    ((measurePreserving_piCongrLeft (fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb G)
      (freePlaqHolonomyEquivNonTreeIdx2D L)).comp
      (measurePreserving_sumPiEquivProdPi_symm
        (fun _ : FreePlaquetteIdx2D L ⊕ Fin 2 ↦ TauCeti.haarProb G)))

/-- Direct specialization of `measurePreserving_reconstructNonTreeLinks2D` to $G = SU(2)$. -/
theorem measurePreserving_reconstructNonTreeLinks2D_su2 (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)] :
    MeasurePreserving (nonTreeLinksEquivPlaquetteHolonomy2D L TauCeti.SU2).symm
      ((Measure.pi fun _ : FreePlaquetteIdx2D L ↦ TauCeti.haarProb TauCeti.SU2).prod
        (Measure.pi fun _ : Fin 2 ↦ TauCeti.haarProb TauCeti.SU2))
      (Measure.pi fun _ : NonTreeLinkIdx2D L ↦ TauCeti.haarProb TauCeti.SU2) := by
  have : SecondCountableTopology TauCeti.SU2 :=
    TopologicalSpace.secondCountableTopology_induced
      TauCeti.SU2 (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  exact measurePreserving_reconstructNonTreeLinks2D L TauCeti.SU2

end TriangularShear

end Papers.arxiv_2609_35722
