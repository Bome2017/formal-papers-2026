module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_10062.Tiling
public import Papers.arxiv_2607_10062.PlanarSpanner
public import Papers.arxiv_2607_10062.PlanarSparsity

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-2 Nonatree Charging for Planar Bichromatic `(3 + ε)`-Spanners

This module formalizes the Type-2 nonatree charging sparsity analysis from "Bichromatic Geometric
Spanners" (`arXiv:2607.10062v2`, Section 2.4):

* **Nonatree phase hierarchy (`lem:type2-pre`, `lem:type2`)**: `phaseScale2D`, `parentCoord2D`,
  `parentIdx2D`, `parentNode2D`, `ancIter2D`, `tileNodes2D`, `childrenOf2D`, `anchors2D`,
  `card_anchors2D_le`, `activeTilePairs2D`, `card_activeTilePairs2D_le`,
  `unique_descendant_of_chain2D`, `planar_type2_anchor_bound` (`≤ 296` Type-2 edge charges / `148`
  active pairs per compressed-nonatree anchor), and `planar_type2_edges_card_le`
  (`≤ 30784 * (R ∪ B).card`).

The runtime augmented nonatree bound (`augmentedNonatree2D`, `activeType2Nodes2D`,
`card_augmentedNonatree2D_activeType2_le`) and main planar theorems (`thm:main`) are formalized
in `Papers/arxiv_2607_10062/PlanarMain.lean`.

## Main declarations

* `Papers.arxiv_2607_10062.phaseScale2D`, `Papers.arxiv_2607_10062.parentCoord2D`,
  `Papers.arxiv_2607_10062.parentIdx2D`, `Papers.arxiv_2607_10062.parentNode2D`,
  `Papers.arxiv_2607_10062.ancIter2D`
* `Papers.arxiv_2607_10062.tileNodes2D`, `Papers.arxiv_2607_10062.childrenOf2D`,
  `Papers.arxiv_2607_10062.anchors2D`, `Papers.arxiv_2607_10062.card_anchors2D_le`,
  `Papers.arxiv_2607_10062.activeTilePairs2D`,
  `Papers.arxiv_2607_10062.card_activeTilePairs2D_le`
* `Papers.arxiv_2607_10062.unique_descendant_of_chain2D`,
  `Papers.arxiv_2607_10062.planar_type2_anchor_bound`,
  `Papers.arxiv_2607_10062.planar_type2_edges_card_le`

## Source correspondence

* Section 2.4 (`lem:type2-pre`, `lem:type2`): `card_anchors2D_le`, `card_activeTilePairs2D_le`,
  `planar_type2_anchor_bound`, `planar_type2_edges_card_le`.
-/

public section

namespace Papers.arxiv_2607_10062

/-! ### Compressed nonatree hierarchy (`σ : Fin 13`) -/

section PlanarNonatree

/-- Scale factor `γ ^ (13 * q + σ)` in residue phase `σ : Fin 13` and level `q : ℤ`
(`γ = 3^{1/13}` for `μ = 11`). -/
noncomputable def phaseScale2D (σ : Fin 13) (q : ℤ) : ℝ :=
  scaleFactor 11 (13 * q + (σ : ℤ))

theorem phaseScale2D_def (σ : Fin 13) (q : ℤ) :
    phaseScale2D σ q = scaleFactor 11 (13 * q + (σ : ℤ)) := by rfl

/-- One-level parent grid coordinate (`(j + 1) / 3` when shifted, `(j - 1) / 3 + 1` else). -/
def parentCoord2D (b : Bool) (j : ℤ) : ℤ :=
  if b then (j + 1) / 3 else (j - 1) / 3 + 1

theorem parentCoord2D_def (b : Bool) (j : ℤ) :
    parentCoord2D b j = if b then (j + 1) / 3 else (j - 1) / 3 + 1 := by rfl

/-- Coordinatewise one-level parent tile index `(i, j)` in a planar nonatree. -/
def parentIdx2D (shift : Bool) (idx : ℤ × ℤ) : ℤ × ℤ :=
  (parentCoord2D false idx.1, parentCoord2D shift idx.2)

theorem parentIdx2D_def (shift : Bool) (idx : ℤ × ℤ) :
    parentIdx2D shift idx = (parentCoord2D false idx.1, parentCoord2D shift idx.2) := by rfl

/-- One-level parent node `(q + 1, parentIdx2D shift idx)` in the planar phase nonatree. -/
def parentNode2D (shift : Bool) (v : ℤ × (ℤ × ℤ)) : ℤ × (ℤ × ℤ) :=
  (v.1 + 1, parentIdx2D shift v.2)

theorem parentNode2D_def (shift : Bool) (v : ℤ × (ℤ × ℤ)) :
    parentNode2D shift v = (v.1 + 1, parentIdx2D shift v.2) := by rfl

/-- `t`-step ancestor node in the planar phase nonatree. -/
def ancIter2D (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) : ℤ × (ℤ × ℤ) :=
  (v.1 + (t : ℤ), (parentIdx2D shift)^[t] v.2)

theorem ancIter2D_zero (shift : Bool) (v : ℤ × (ℤ × ℤ)) :
    ancIter2D shift 0 v = v := by simp [ancIter2D]

theorem ancIter2D_succ (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) :
    ancIter2D shift (t + 1) v = parentNode2D shift (ancIter2D shift t v) := by
  ext
  · simp [ancIter2D, parentNode2D]; omega
  · simp [ancIter2D, parentNode2D, Function.iterate_succ_apply']
  · simp [ancIter2D, parentNode2D, Function.iterate_succ_apply']

theorem ancIter2D_fst (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) :
    (ancIter2D shift t v).1 = v.1 + (t : ℤ) := by rfl

private theorem ancIter2D_add (shift : Bool) (t₁ t₂ : ℕ) (v : ℤ × (ℤ × ℤ)) :
    ancIter2D shift (t₁ + t₂) v = ancIter2D shift t₂ (ancIter2D shift t₁ v) := by
  ext
  · simp [ancIter2D, add_assoc]
  · simp only [ancIter2D]; rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply]
  · simp only [ancIter2D]; rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply]

private theorem iterate_parentCoord2D_false (t : ℕ) (j : ℤ) :
    (parentCoord2D false)^[t] j = (j - 1) / (3 : ℤ) ^ t + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp [parentCoord2D]
    rw [add_sub_cancel_right, Int.ediv_ediv_of_nonneg (by positivity), pow_succ]

private theorem iterate_parentCoord2D_false_eq_iff (t : ℕ) (j k : ℤ) :
    (parentCoord2D false)^[t] j = k ↔
      (k - 1) * (3 : ℤ) ^ t + 1 ≤ j ∧ j ≤ k * (3 : ℤ) ^ t := by
  rw [iterate_parentCoord2D_false]
  have hpos : (0 : ℤ) < (3 : ℤ) ^ t := by positivity
  have hdiv := Int.mul_ediv_add_emod (j - 1) ((3 : ℤ) ^ t)
  have hr0 := Int.emod_nonneg (j - 1) hpos.ne'
  have hr1 := Int.emod_lt_of_pos (j - 1) hpos
  constructor
  · intro h; have hq : (j - 1) / (3 : ℤ) ^ t = k - 1 := by omega
    rw [hq, mul_comm] at hdiv; constructor <;> linarith
  · rintro ⟨h1, h2⟩; nlinarith

private theorem ancIter2D_snd_fst (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) :
    (ancIter2D shift t v).2.1 = (parentCoord2D false)^[t] v.2.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ancIter2D] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [parentIdx2D]; rw [ih]

private theorem ancIter2D_snd_snd_of_eq (shift : Bool) (t : ℕ)
    {v₁ v₂ : ℤ × (ℤ × ℤ)} (hm : v₁.2.2 = v₂.2.2) :
    (ancIter2D shift t v₁).2.2 = (ancIter2D shift t v₂).2.2 := by
  induction t with
  | zero => exact hm
  | succ t ih =>
    simp only [ancIter2D] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [parentIdx2D]; rw [ih]

private theorem phaseScale2D_succ (σ : Fin 13) (q : ℤ) :
    phaseScale2D σ (q + 1) = 3 * phaseScale2D σ q := by
  dsimp [phaseScale2D]
  have h13 : scaleFactor 11 13 = 3 := by
    rw [scaleFactor_zpow, show (13 : ℤ) = ((11 + 2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      scaleBase_pow_add_two 11]
  rw [show 13 * (q + 1) + (σ : ℤ) = (13 * q + (σ : ℤ)) + 13 by ring, scaleFactor_add,
    h13, mul_comm]

private theorem mem_genTile_parentIdx2D {shift : Bool} {ε θ : ℝ} (hε : 0 < ε)
    {σ : Fin 13} {q : ℤ} {c : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ genTile shift ε θ (phaseScale2D σ q) c.1 c.2) :
    x ∈ genTile shift ε θ (phaseScale2D σ (q + 1))
      (parentIdx2D shift c).1 (parentIdx2D shift c).2 := by
  have hlam : 0 < phaseScale2D σ q := scaleFactor_pos 11 _
  have hlam' : 0 < phaseScale2D σ (q + 1) := scaleFactor_pos 11 _
  have hscale : phaseScale2D σ (q + 1) = 3 * phaseScale2D σ q := phaseScale2D_succ σ q
  rw [mem_genTile_iff hlam] at hx
  rw [mem_genTile_iff hlam']
  dsimp [parentIdx2D]
  have hi_bds := (iterate_parentCoord2D_false_eq_iff 1 c.1 (parentCoord2D false c.1)).mp rfl
  simp only [pow_one] at hi_bds
  have h0_lo : ((parentCoord2D false c.1 : ℝ) - 1) * phaseScale2D σ (q + 1) ≤
      (rotCW θ x) 0 := by
    rw [hscale]
    have hm : ((parentCoord2D false c.1 : ℝ) - 1) * 3 ≤ (c.1 : ℝ) - 1 := by
      have hz : (parentCoord2D false c.1 - 1) * 3 ≤ c.1 - 1 := by omega
      have hr : (((parentCoord2D false c.1 - 1) * 3 : ℤ) : ℝ) ≤ ((c.1 - 1 : ℤ) : ℝ) := by
        exact_mod_cast hz
      push_cast at hr
      exact hr
    nlinarith [hx.1]
  have h0_hi : (rotCW θ x) 0 ≤ (parentCoord2D false c.1 : ℝ) * phaseScale2D σ (q + 1) := by
    rw [hscale]
    have hm : (c.1 : ℝ) ≤ (parentCoord2D false c.1 : ℝ) * 3 := by
      exact_mod_cast (show c.1 ≤ parentCoord2D false c.1 * 3 by omega)
    nlinarith [hx.2.1]
  refine ⟨h0_lo, h0_hi, ?_⟩
  have hδ : 0 < delta ε := delta_pos hε
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
    have hj_bds := (iterate_parentCoord2D_false_eq_iff 1 c.2 (parentCoord2D false c.2)).mp rfl
    simp only [pow_one] at hj_bds
    constructor
    · rw [hscale]
      have hm : ((parentCoord2D false c.2 : ℝ) - 1) * 3 ≤ (c.2 : ℝ) - 1 := by
        have hz : (parentCoord2D false c.2 - 1) * 3 ≤ c.2 - 1 := by omega
        have hr : (((parentCoord2D false c.2 - 1) * 3 : ℤ) : ℝ) ≤ ((c.2 - 1 : ℤ) : ℝ) := by
          exact_mod_cast hz
        push_cast at hr
        exact hr
      nlinarith [hx.2.2.1]
    · rw [hscale]
      have hm : (c.2 : ℝ) ≤ (parentCoord2D false c.2 : ℝ) * 3 := by
        exact_mod_cast (show c.2 ≤ parentCoord2D false c.2 * 3 by omega)
      nlinarith [hx.2.2.2]
  · simp only [↓reduceIte] at hx ⊢
    dsimp [parentCoord2D]
    have hd := Int.mul_ediv_add_emod (c.2 + 1) 3
    have hr0 := Int.emod_nonneg (c.2 + 1) (by norm_num : (3 : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos (c.2 + 1) (by norm_num : (0 : ℤ) < 3)
    have hm1 : ((((c.2 + 1) / 3 : ℤ) : ℝ) - 1 / 2) * 3 ≤ (c.2 : ℝ) - 1 / 2 := by
      have : 3 * ((c.2 + 1) / 3) - 1 ≤ c.2 := by omega
      have : (3 * (((c.2 + 1) / 3 : ℤ) : ℝ) - 1) ≤ (c.2 : ℝ) := by exact_mod_cast this
      linarith
    have hm2 : (c.2 : ℝ) + 1 / 2 ≤ ((((c.2 + 1) / 3 : ℤ) : ℝ) + 1 / 2) * 3 := by
      have : c.2 ≤ 3 * ((c.2 + 1) / 3) + 1 := by omega
      have : (c.2 : ℝ) ≤ (3 * (((c.2 + 1) / 3 : ℤ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    rw [hscale]
    constructor
    · nlinarith [hx.2.2.1, mul_pos hδ hlam]
    · nlinarith [hx.2.2.2, mul_pos hδ hlam]

/-- Active nonatree nodes `(q, (i, j))` across levels `qMin ≤ q ≤ qTop` in phase `σ : Fin 13`. -/
noncomputable def tileNodes2D (U : Finset (EuclideanSpace ℝ (Fin 2))) (shift : Bool)
    (ε θ : ℝ) (qMin qTop : ℤ) (σ : Fin 13) : Finset (ℤ × (ℤ × ℤ)) := by
  classical
  exact (Finset.Icc qMin qTop).biUnion fun q ↦
    ((tileCoordsFor U shift ε θ (13 * q + (σ : ℤ))).filter
      fun c ↦ ∃ x ∈ U, x ∈ genTile shift ε θ (phaseScale2D σ q) c.1 c.2).image
      fun c ↦ (q, c)

theorem mem_tileNodes2D_iff {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {shift : Bool} {ε : ℝ} (hε : 0 < ε) {θ : ℝ} {qMin qTop : ℤ} {σ : Fin 13}
    {v : ℤ × (ℤ × ℤ)} :
    v ∈ tileNodes2D U shift ε θ qMin qTop σ ↔
      qMin ≤ v.1 ∧ v.1 ≤ qTop ∧
        ∃ x ∈ U, x ∈ genTile shift ε θ (phaseScale2D σ v.1) v.2.1 v.2.2 := by
  simp only [tileNodes2D, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨q, hq, c, ⟨_, x, hxU, hxT⟩, rfl⟩
    exact ⟨hq.1, hq.2, x, hxU, hxT⟩
  · rintro ⟨hq1, hq2, x, hxU, hxT⟩
    refine ⟨v.1, ⟨hq1, hq2⟩, v.2, ⟨?_, x, hxU, hxT⟩, by ext <;> rfl⟩
    rw [tileCoordsFor_def, Finset.mem_biUnion]
    refine ⟨x, hxU, ?_⟩
    rw [tileColRange_def, tileRowRange_def, ← phaseScale2D_def]
    have hlam : 0 < phaseScale2D σ v.1 := scaleFactor_pos 11 _
    rw [mem_genTile_iff hlam] at hxT
    have hδlam : 0 < delta ε * phaseScale2D σ v.1 := mul_pos (delta_pos hε) hlam
    rw [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hle : (Int.floor ((rotCW θ x) 0 / phaseScale2D σ v.1) : ℝ) < (v.2.1 : ℝ) + 1 :=
        lt_of_le_of_lt (Int.floor_le _) (by linarith [(div_le_iff₀ hlam).mpr hxT.2.1])
      have hleZ : Int.floor ((rotCW θ x) 0 / phaseScale2D σ v.1) < v.2.1 + 1 := by
        exact_mod_cast hle
      omega
    · have hlt : (v.2.1 - 1 : ℝ) <
          (Int.floor ((rotCW θ x) 0 / phaseScale2D σ v.1) : ℝ) + 1 :=
        lt_of_le_of_lt ((le_div_iff₀ hlam).mpr hxT.1) (Int.lt_floor_add_one _)
      have hltZ : v.2.1 - 1 < Int.floor ((rotCW θ x) 0 / phaseScale2D σ v.1) + 1 := by
        exact_mod_cast hlt
      omega
    · cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hxT ⊢
      · have hy2 : (rotCW θ x) 1 / (delta ε * phaseScale2D σ v.1) ≤ (v.2.2 : ℝ) :=
          (div_le_iff₀ hδlam).mpr (by linarith [hxT.2.2.2])
        have hy1 : (v.2.2 : ℝ) - 1 ≤ (rotCW θ x) 1 / (delta ε * phaseScale2D σ v.1) :=
          (le_div_iff₀ hδlam).mpr (by linarith [hxT.2.2.1])
        have hle :
            (Int.floor ((rotCW θ x) 1 / (delta ε * phaseScale2D σ v.1)) : ℝ) <
              (v.2.2 : ℝ) + 1 :=
          lt_of_le_of_lt (Int.floor_le _) (by linarith)
        have hleZ :
            Int.floor ((rotCW θ x) 1 / (delta ε * phaseScale2D σ v.1)) < v.2.2 + 1 := by
          exact_mod_cast hle
        have hlt : (v.2.2 - 1 : ℝ) <
            (Int.floor ((rotCW θ x) 1 / (delta ε * phaseScale2D σ v.1)) : ℝ) + 1 :=
          lt_of_le_of_lt hy1 (Int.lt_floor_add_one _)
        have hltZ :
            v.2.2 - 1 < Int.floor ((rotCW θ x) 1 / (delta ε * phaseScale2D σ v.1)) + 1 := by
          exact_mod_cast hlt
        omega
      · set y := (rotCW θ x) 1 / (delta ε * phaseScale2D σ v.1)
        have hy1 : (v.2.2 : ℝ) - 1 / 2 ≤ y := (le_div_iff₀ hδlam).mpr (by linarith [hxT.2.2.1])
        have hy2 : y ≤ (v.2.2 : ℝ) + 1 / 2 := (div_le_iff₀ hδlam).mpr (by linarith [hxT.2.2.2])
        have hfl1 : (Int.floor (y + 1 / 2) : ℝ) < (v.2.2 : ℝ) + 2 :=
          lt_of_le_of_lt (Int.floor_le _) (by linarith)
        have hfl1Z : Int.floor (y + 1 / 2) < v.2.2 + 2 := by exact_mod_cast hfl1
        have hfl2 : (v.2.2 : ℝ) < (Int.floor (y + 1 / 2) : ℝ) + 1 :=
          lt_of_le_of_lt (by linarith) (Int.lt_floor_add_one _)
        have hfl2Z : v.2.2 < Int.floor (y + 1 / 2) + 1 := by exact_mod_cast hfl2
        omega

private theorem ancIter2D_mem_of_mem_tileNodes2D {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {shift : Bool} {ε : ℝ} (hε : 0 < ε) {θ : ℝ} {qMin qTop : ℤ} {σ : Fin 13}
    {w : ℤ × (ℤ × ℤ)} (hw : w ∈ tileNodes2D U shift ε θ qMin qTop σ)
    (m : ℕ) (hm : w.1 + (m : ℤ) ≤ qTop) :
    ancIter2D shift m w ∈ tileNodes2D U shift ε θ qMin qTop σ := by
  induction m with
  | zero => simpa [ancIter2D] using hw
  | succ m ih =>
    have hprev := ih (by omega)
    obtain ⟨hq1, _, x, hxU, hxT⟩ := (mem_tileNodes2D_iff hε).mp hprev
    have hstep : ancIter2D shift (m + 1) w = parentNode2D shift (ancIter2D shift m w) := by
      rw [ancIter2D_add]; rfl
    rw [hstep]
    refine (mem_tileNodes2D_iff hε).mpr ⟨by dsimp [parentNode2D]; omega,
      by dsimp [parentNode2D, ancIter2D] at hm ⊢; omega, x, hxU, ?_⟩
    exact mem_genTile_parentIdx2D hε hxT

/-- Children of `v` in `T` at levels strictly below `qTop`. -/
def childrenOf2D (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) : Finset (ℤ × (ℤ × ℤ)) :=
  T.filter fun w ↦ w.1 < qTop ∧ parentNode2D shift w = v

theorem mem_childrenOf2D_iff {T : Finset (ℤ × (ℤ × ℤ))} {shift : Bool} {qTop : ℤ}
    {v w : ℤ × (ℤ × ℤ)} :
    w ∈ childrenOf2D T shift qTop v ↔ w ∈ T ∧ w.1 < qTop ∧ parentNode2D shift w = v := by
  simp [childrenOf2D]

theorem card_childrenOf2D_le (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) : (childrenOf2D T shift qTop v).card ≤ 9 := by
  let colBox : Finset ℤ := Finset.Icc (3 * v.2.1 - 2) (3 * v.2.1)
  let rowBox : Finset ℤ :=
    if shift then Finset.Icc (3 * v.2.2 - 1) (3 * v.2.2 + 1)
    else Finset.Icc (3 * v.2.2 - 2) (3 * v.2.2)
  have hsub : childrenOf2D T shift qTop v ⊆
      (colBox ×ˢ rowBox).image fun idx ↦ (v.1 - 1, idx) := by
    intro w hw
    rw [childrenOf2D, Finset.mem_filter] at hw
    have hp := hw.2.2
    have hq : w.1 = v.1 - 1 := by
      have := congrArg Prod.fst hp; dsimp [parentNode2D] at this; omega
    have h1 : parentCoord2D false w.2.1 = v.2.1 :=
      congrArg Prod.fst (congrArg Prod.snd hp)
    have h2 : parentCoord2D shift w.2.2 = v.2.2 :=
      congrArg Prod.snd (congrArg Prod.snd hp)
    have h1_bds := (iterate_parentCoord2D_false_eq_iff 1 w.2.1 v.2.1).mp h1
    simp only [pow_one] at h1_bds
    refine Finset.mem_image.mpr ⟨w.2, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by ext <;> simp [hq]⟩
    cases hsh : shift <;> simp only [hsh, Bool.false_eq_true, ↓reduceIte, rowBox, Finset.mem_Icc]
    · have h2_bds := (iterate_parentCoord2D_false_eq_iff 1 w.2.2 v.2.2).mp (hsh ▸ h2)
      simp only [pow_one] at h2_bds; omega
    · simp only [parentCoord2D, hsh, ↓reduceIte] at h2
      have hd := Int.mul_ediv_add_emod (w.2.2 + 1) 3
      have hr0 := Int.emod_nonneg (w.2.2 + 1) (by norm_num : (3 : ℤ) ≠ 0)
      have hr1 := Int.emod_lt_of_pos (w.2.2 + 1) (by norm_num : (0 : ℤ) < 3)
      omega
  have hcol_card : colBox.card ≤ 3 := by dsimp [colBox]; rw [Int.card_Icc]; omega
  have hrow_card : rowBox.card ≤ 3 := by
    dsimp [rowBox]; split_ifs <;> rw [Int.card_Icc] <;> omega
  calc (childrenOf2D T shift qTop v).card
      ≤ ((colBox ×ˢ rowBox).image fun idx ↦ (v.1 - 1, idx)).card := Finset.card_le_card hsub
    _ ≤ (colBox ×ˢ rowBox).card := Finset.card_image_le
    _ = colBox.card * rowBox.card := Finset.card_product _ _
    _ ≤ 3 * 3 := Nat.mul_le_mul hcol_card hrow_card
    _ = 9 := by norm_num

private theorem branching_card_le_leaves2D (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ) :
    (T.filter fun v ↦ 2 ≤ (childrenOf2D T shift qTop v).card).card ≤
      (T.filter fun v ↦ (childrenOf2D T shift qTop v).card = 0).card := by
  have hdisj : Set.PairwiseDisjoint (T : Set (ℤ × (ℤ × ℤ))) (childrenOf2D T shift qTop) := by
    intro v₁ _ v₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    dsimp [childrenOf2D] at hw₁ hw₂; rw [Finset.mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  have hsum_le : ∑ v ∈ T, (childrenOf2D T shift qTop v).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ T)
  let L := T.filter fun v ↦ (childrenOf2D T shift qTop v).card = 0
  let B := T.filter fun v ↦ 2 ≤ (childrenOf2D T shift qTop v).card
  let M := T.filter fun v ↦ (childrenOf2D T shift qTop v).card = 1
  have hT_split : T.card = L.card + M.card + B.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (fun v ↦ (childrenOf2D T shift qTop v).card = 0) (s := T)
    have h2 := Finset.card_filter_add_card_filter_not
      (fun v ↦ (childrenOf2D T shift qTop v).card = 1)
      (s := T.filter fun v ↦ ¬ (childrenOf2D T shift qTop v).card = 0)
    have hm : ((T.filter fun v ↦ ¬ (childrenOf2D T shift qTop v).card = 0).filter
        fun v ↦ (childrenOf2D T shift qTop v).card = 1) = M := by
      ext v; dsimp only [M]; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have hb : ((T.filter fun v ↦ ¬ (childrenOf2D T shift qTop v).card = 0).filter
        fun v ↦ ¬ (childrenOf2D T shift qTop v).card = 1) = B := by
      ext v; dsimp only [B]; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, by omega⟩, fun h ↦ ⟨⟨h.1, by omega⟩, by omega⟩⟩
    rw [← h2, hm, hb] at h1
    change L.card + (M.card + B.card) = T.card at h1
    omega
  have hsum_ge : M.card + 2 * B.card ≤ ∑ v ∈ T, (childrenOf2D T shift qTop v).card := by
    have hdisjMB : Disjoint M B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hM_le : M.card ≤ ∑ v ∈ M, (childrenOf2D T shift qTop v).card := by
      have h := Finset.sum_le_sum (s := M) fun v hv ↦ (Finset.mem_filter.mp hv).2.symm.le
      simpa using h
    have hB_le : 2 * B.card ≤ ∑ v ∈ B, (childrenOf2D T shift qTop v).card := by
      have h := Finset.sum_le_sum (s := B) fun v hv ↦ (Finset.mem_filter.mp hv).2
      simpa [mul_comm] using h
    calc M.card + 2 * B.card
        ≤ (∑ v ∈ M, (childrenOf2D T shift qTop v).card) +
          (∑ v ∈ B, (childrenOf2D T shift qTop v).card) := add_le_add hM_le hB_le
      _ = ∑ v ∈ M ∪ B, (childrenOf2D T shift qTop v).card := (Finset.sum_union hdisjMB).symm
      _ ≤ ∑ v ∈ T, (childrenOf2D T shift qTop v).card := Finset.sum_le_sum_of_subset
          (Finset.union_subset (Finset.filter_subset _ T) (Finset.filter_subset _ T))
  change B.card ≤ L.card; omega

/-- Compressed-nonatree anchor nodes in `T` (root level `qTop` or `≥ 2` active children). -/
def anchors2D (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ) :
    Finset (ℤ × (ℤ × ℤ)) :=
  T.filter fun v ↦ v.1 = qTop ∨ 2 ≤ (childrenOf2D T shift qTop v).card

theorem mem_anchors2D_iff {T : Finset (ℤ × (ℤ × ℤ))} {shift : Bool} {qTop : ℤ}
    {v : ℤ × (ℤ × ℤ)} :
    v ∈ anchors2D T shift qTop ↔
      v ∈ T ∧ (v.1 = qTop ∨ 2 ≤ (childrenOf2D T shift qTop v).card) := by
  simp [anchors2D]

private theorem card_tileCoordsFor_le (U : Finset (EuclideanSpace ℝ (Fin 2))) (shift : Bool)
    (ε θ : ℝ) (p : ℤ) :
    (tileCoordsFor U shift ε θ p).card ≤ 4 * U.card := by
  rw [tileCoordsFor_def]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ x ∈ U, (tileColRange θ (scaleFactor 11 p) x ×ˢ
          tileRowRange shift ε θ (scaleFactor 11 p) x).card
      ≤ ∑ _ ∈ U, 4 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.card_product, tileColRange_def, tileRowRange_def]
        have h1 : (Finset.Icc (Int.floor ((rotCW θ x) 0 / scaleFactor 11 p))
            (Int.floor ((rotCW θ x) 0 / scaleFactor 11 p) + 1)).card ≤ 2 := by
          rw [Int.card_Icc]; omega
        have h2 : (if shift then
            Finset.Icc (Int.floor ((rotCW θ x) 1 / (delta ε * scaleFactor 11 p) + 1 / 2) - 1)
              (Int.floor ((rotCW θ x) 1 / (delta ε * scaleFactor 11 p) + 1 / 2))
          else
            Finset.Icc (Int.floor ((rotCW θ x) 1 / (delta ε * scaleFactor 11 p)))
              (Int.floor ((rotCW θ x) 1 / (delta ε * scaleFactor 11 p)) + 1)).card ≤ 2 := by
          split_ifs <;> rw [Int.card_Icc] <;> omega
        exact Nat.mul_le_mul h1 h2
    _ = 4 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem exists_child_of_mem_genTile {shift : Bool} {ε θ : ℝ} (hε : 0 < ε)
    {σ : Fin 13} {q : ℤ} {c : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ genTile shift ε θ (phaseScale2D σ q) c.1 c.2) :
    ∃ c' : ℤ × ℤ, parentIdx2D shift c' = c ∧
      x ∈ genTile shift ε θ (phaseScale2D σ (q - 1)) c'.1 c'.2 := by
  have hlam : 0 < phaseScale2D σ (q - 1) := scaleFactor_pos 11 _
  have hlam' : 0 < phaseScale2D σ q := scaleFactor_pos 11 _
  have hscale : phaseScale2D σ q = 3 * phaseScale2D σ (q - 1) := by
    simpa using phaseScale2D_succ σ (q - 1)
  rw [mem_genTile_iff hlam'] at hx
  have hi_ex : ∃ i' ∈ ({3 * c.1 - 2, 3 * c.1 - 1, 3 * c.1} : Finset ℤ),
      parentCoord2D false i' = c.1 ∧
      ((i' - 1 : ℝ) * phaseScale2D σ (q - 1) ≤ (rotCW θ x) 0 ∧
        (rotCW θ x) 0 ≤ (i' : ℝ) * phaseScale2D σ (q - 1)) := by
    by_cases h1 : (rotCW θ x) 0 ≤ ((3 * c.1 - 2 : ℤ) : ℝ) * phaseScale2D σ (q - 1)
    · refine ⟨3 * c.1 - 2, by simp, ?_, ?_, h1⟩
      · dsimp [parentCoord2D]; omega
      · rw [hscale] at hx; push_cast; linarith [hx.1]
    · by_cases h2 : (rotCW θ x) 0 ≤ ((3 * c.1 - 1 : ℤ) : ℝ) * phaseScale2D σ (q - 1)
      · refine ⟨3 * c.1 - 1, by simp, ?_, ?_, h2⟩
        · dsimp [parentCoord2D]; omega
        · push_cast at h1 ⊢; linarith
      · refine ⟨3 * c.1, by simp, ?_, ?_, ?_⟩
        · dsimp [parentCoord2D]; omega
        · push_cast at h2 ⊢; linarith
        · rw [hscale] at hx; push_cast; linarith [hx.2.1]
  obtain ⟨i', _, hi'_par, hi'_bds⟩ := hi_ex
  have hδlam : 0 < delta ε * phaseScale2D σ (q - 1) := mul_pos (delta_pos hε) hlam
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    have hj_ex : ∃ j' : ℤ, parentCoord2D false j' = c.2 ∧
        ((j' - 1 : ℝ) * delta ε * phaseScale2D σ (q - 1) ≤ (rotCW θ x) 1 ∧
          (rotCW θ x) 1 ≤ (j' : ℝ) * delta ε * phaseScale2D σ (q - 1)) := by
      by_cases h1 : (rotCW θ x) 1 ≤ ((3 * c.2 - 2 : ℤ) : ℝ) * delta ε * phaseScale2D σ (q - 1)
      · refine ⟨3 * c.2 - 2, by dsimp [parentCoord2D]; omega, ?_, h1⟩
        rw [hscale] at hx; push_cast; linarith [hx.2.2.1]
      · by_cases h2 :
            (rotCW θ x) 1 ≤ ((3 * c.2 - 1 : ℤ) : ℝ) * delta ε * phaseScale2D σ (q - 1)
        · refine ⟨3 * c.2 - 1, by dsimp [parentCoord2D]; omega, ?_, h2⟩
          push_cast at h1 ⊢; linarith
        · refine ⟨3 * c.2, by dsimp [parentCoord2D]; omega, ?_, ?_⟩
          · push_cast at h2 ⊢; linarith
          · rw [hscale] at hx; push_cast; linarith [hx.2.2.2]
    obtain ⟨j', hj'_par, hj'_bds⟩ := hj_ex
    refine ⟨(i', j'), Prod.ext hi'_par hj'_par, ?_⟩
    rw [mem_genTile_iff hlam]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hi'_bds.1, hi'_bds.2, hj'_bds⟩
  · simp only [↓reduceIte] at hx
    have hj_ex : ∃ j' : ℤ, parentCoord2D true j' = c.2 ∧
        (((j' : ℝ) - 1 / 2) * delta ε * phaseScale2D σ (q - 1) ≤ (rotCW θ x) 1 ∧
          (rotCW θ x) 1 ≤ ((j' : ℝ) + 1 / 2) * delta ε * phaseScale2D σ (q - 1)) := by
      by_cases h1 :
          (rotCW θ x) 1 ≤ (((3 * c.2 - 1 : ℤ) : ℝ) + 1 / 2) * delta ε * phaseScale2D σ (q - 1)
      · refine ⟨3 * c.2 - 1, by dsimp [parentCoord2D]; omega, ?_, h1⟩
        rw [hscale] at hx; push_cast; linarith [hx.2.2.1]
      · by_cases h2 :
            (rotCW θ x) 1 ≤ (((3 * c.2 : ℤ) : ℝ) + 1 / 2) * delta ε * phaseScale2D σ (q - 1)
        · refine ⟨3 * c.2, by dsimp [parentCoord2D]; omega, ?_, h2⟩
          push_cast at h1 ⊢; linarith
        · refine ⟨3 * c.2 + 1, by dsimp [parentCoord2D]; omega, ?_, ?_⟩
          · push_cast at h2 ⊢; linarith
          · rw [hscale] at hx; push_cast; linarith [hx.2.2.2]
    obtain ⟨j', hj'_par, hj'_bds⟩ := hj_ex
    refine ⟨(i', j'), Prod.ext hi'_par hj'_par, ?_⟩
    rw [mem_genTile_iff hlam]
    simp only [↓reduceIte]
    exact ⟨hi'_bds.1, hi'_bds.2, hj'_bds⟩

/-- At most `8 * U.card` anchors lie in a compressed phase nonatree (`eq:partition`). -/
theorem card_anchors2D_le {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {shift : Bool} {ε : ℝ} (hε : 0 < ε) {θ : ℝ} {qMin qTop : ℤ} {σ : Fin 13} :
    (anchors2D (tileNodes2D U shift ε θ qMin qTop σ) shift qTop).card ≤ 8 * U.card := by
  set T := tileNodes2D U shift ε θ qMin qTop σ
  let Ttop := T.filter fun v ↦ v.1 = qTop
  let B := T.filter fun v ↦ 2 ≤ (childrenOf2D T shift qTop v).card
  let L := T.filter fun v ↦ (childrenOf2D T shift qTop v).card = 0
  have hTtop : Ttop.card ≤ 4 * U.card := by
    have hsub : Ttop ⊆ (tileCoordsFor U shift ε θ (13 * qTop + (σ : ℤ))).image
        fun c ↦ (qTop, c) := by
      intro v hv
      obtain ⟨hvT, hqTop⟩ := Finset.mem_filter.mp hv
      simp only [T, tileNodes2D, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_filter] at hvT
      obtain ⟨q, _, c, ⟨hc, _⟩, rfl⟩ := hvT
      dsimp at hqTop
      subst hqTop
      exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (card_tileCoordsFor_le U shift ε θ _))
  have hL : L.card ≤ 4 * U.card := by
    have hsub : L ⊆ (tileCoordsFor U shift ε θ (13 * qMin + (σ : ℤ))).image
        fun c ↦ (qMin, c) := by
      intro v hv
      obtain ⟨hvT, hleaf⟩ := Finset.mem_filter.mp hv
      obtain ⟨hqMin, hqTop', x, hxU, hxT⟩ := (mem_tileNodes2D_iff hε).mp hvT
      have hv1 : v.1 = qMin := by
        by_contra hne
        obtain ⟨c', hc'_par, hxT'⟩ := exists_child_of_mem_genTile hε hxT
        have hw_mem : (v.1 - 1, c') ∈ T :=
          (mem_tileNodes2D_iff hε).mpr ⟨by omega, by omega, x, hxU, hxT'⟩
        have hw_child : (v.1 - 1, c') ∈ childrenOf2D T shift qTop v := by
          dsimp [childrenOf2D]; rw [Finset.mem_filter]
          refine ⟨hw_mem, by omega, ?_⟩
          dsimp [parentNode2D]; ext <;> simp [hc'_par]
        exact Finset.card_ne_zero_of_mem hw_child hleaf
      simp only [T, tileNodes2D, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_filter] at hvT
      obtain ⟨q, _, c, ⟨hc, _⟩, rfl⟩ := hvT
      dsimp at hv1
      subst hv1
      exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (card_tileCoordsFor_le U shift ε θ _))
  have hsubA : anchors2D T shift qTop ⊆ Ttop ∪ B := by
    intro v hv; obtain ⟨hvT, h1 | h2⟩ := Finset.mem_filter.mp hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, h2⟩)
  calc (anchors2D T shift qTop).card
      ≤ (Ttop ∪ B).card := Finset.card_le_card hsubA
    _ ≤ Ttop.card + B.card := Finset.card_union_le _ _
    _ ≤ 4 * U.card + L.card := add_le_add hTtop (branching_card_le_leaves2D T shift qTop)
    _ ≤ 8 * U.card := by omega

/-- Unique descendant along a single-child ascending chain in a planar nonatree. -/
theorem unique_descendant_of_chain2D
    (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (t : ℕ) {w₁ w₂ : ℤ × (ℤ × ℤ)}
    (hup₁ : ∀ m ≤ t, ancIter2D shift m w₁ ∈ T) (hup₂ : ∀ m ≤ t, ancIter2D shift m w₂ ∈ T)
    (hfst : w₁.1 = w₂.1) (hanc : ancIter2D shift t w₁ = ancIter2D shift t w₂)
    (hchain : ∀ m : ℕ, 1 ≤ m → m ≤ t →
      (childrenOf2D T shift qTop (ancIter2D shift m w₂)).card ≤ 1)
    (htop : w₂.1 + (t : ℤ) ≤ qTop) : w₁ = w₂ := by
  induction t generalizing w₁ w₂ with
  | zero => simpa [ancIter2D] using hanc
  | succ t ih =>
    let p₁ := ancIter2D shift 1 w₁
    let p₂ := ancIter2D shift 1 w₂
    have hp_eq : p₁ = p₂ := by
      refine ih (fun m hm ↦ ?_) (fun m hm ↦ ?_) ?_ ?_ (fun m hm1 hm2 ↦ ?_) ?_
      · rw [← ancIter2D_add]; exact hup₁ (1 + m) (by omega)
      · rw [← ancIter2D_add]; exact hup₂ (1 + m) (by omega)
      · dsimp [p₁, p₂, ancIter2D]; omega
      · dsimp [p₁, p₂]; rw [← ancIter2D_add, ← ancIter2D_add, add_comm 1 t]; exact hanc
      · dsimp [p₂]; rw [← ancIter2D_add]; exact hchain (1 + m) (by omega) (by omega)
      · dsimp [p₂, ancIter2D]; omega
    have hw1 : w₁ ∈ T := by simpa [ancIter2D] using hup₁ 0 (Nat.zero_le _)
    have hw2 : w₂ ∈ T := by simpa [ancIter2D] using hup₂ 0 (Nat.zero_le _)
    have hmem₁ : w₁ ∈ childrenOf2D T shift qTop p₂ := by
      dsimp [childrenOf2D]; rw [Finset.mem_filter]
      exact ⟨hw1, by omega, by rw [← hp_eq]; rfl⟩
    have hmem₂ : w₂ ∈ childrenOf2D T shift qTop p₂ := by
      dsimp [childrenOf2D]; rw [Finset.mem_filter]
      exact ⟨hw2, by omega, rfl⟩
    exact Finset.card_le_one.mp (hchain 1 le_rfl (by omega)) w₁ hmem₁ w₂ hmem₂

private theorem ancIter2D_partner_eq
    (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool)
    (qTop : ℤ) (v c : ℤ × (ℤ × ℤ)) (side : Bool) (s : ℕ) (hs : s = 11 ∨ s = 12)
    (t0 : ℕ) (wc0 wo0 : ℤ × (ℤ × ℤ))
    (hup_wc : ∀ m ≤ t0 - 1, ancIter2D shift m wc0 ∈ T)
    (hup_wo : ∀ m ≤ t0 - 1, ancIter2D shift m wo0 ∈ T)
    (ht0 : 4 ≤ t0) (hfst0 : wc0.1 = wo0.1) (htop0 : wc0.1 + (t0 : ℤ) = v.1) (hv_top : v.1 ≤ qTop)
    (h2_eq : wo0.2.2 = wc0.2.2)
    (h1_eq : wo0.2.1 = wc0.2.1 + (if side then -(s : ℤ) else (s : ℤ)))
    (hc0 : ancIter2D shift (t0 - 1) wc0 = c)
    (hch0 : ∀ m, 1 ≤ m → m < t0 → (childrenOf2D T shift qTop (ancIter2D shift m wc0)).card ≤ 1) :
    ancIter2D shift (t0 - 1) wo0 =
      (c.1, (if side then c.2.1 - 1 else c.2.1 + 1, c.2.2)) := by
  have hne_c : ancIter2D shift (t0 - 1) wo0 ≠ c := by
    intro heq_c
    have hne_w : wo0 ≠ wc0 := fun hww ↦ by
      rw [hww] at h1_eq; rcases hs with rfl | rfl <;>
        cases hsd : side <;> simp [hsd] at h1_eq
    by_cases hall : ∀ m : ℕ, 1 ≤ m → m ≤ t0 - 1 →
        (childrenOf2D T shift qTop (ancIter2D shift m wc0)).card ≤ 1
    · exact hne_w (unique_descendant_of_chain2D T shift qTop (t0 - 1) hup_wo hup_wc
        hfst0.symm (heq_c.trans hc0.symm) hall (by omega))
    · push Not at hall; obtain ⟨m, hm1, hm2, hgt1⟩ := hall
      exact absurd hgt1 (Nat.not_lt.mpr (hch0 m hm1 (by omega)))
  have hc0_bds := (iterate_parentCoord2D_false_eq_iff (t0 - 1) wc0.2.1 c.2.1).mp
    (by rw [← ancIter2D_snd_fst shift, hc0])
  have hpow27 : (27 : ℤ) ≤ (3 : ℤ) ^ (t0 - 1) :=
    (show (27 : ℤ) = (3 : ℤ) ^ 3 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  have hs_bds : (11 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ 12 := by rcases hs with rfl | rfl <;> norm_num
  have h1_val : (ancIter2D shift (t0 - 1) wo0).2.1 =
      if side then c.2.1 - 1 else c.2.1 + 1 := by
    rw [ancIter2D_snd_fst]
    cases hsd : side <;> simp only [hsd, ↓reduceIte, Bool.false_eq_true] at h1_eq ⊢
    · by_cases hle0 : wo0.2.1 ≤ c.2.1 * (3 : ℤ) ^ (t0 - 1)
      · exfalso; apply hne_c; ext
        · have := congrArg Prod.fst hc0; simp only [ancIter2D] at this ⊢; omega
        · rw [ancIter2D_snd_fst]
          exact (iterate_parentCoord2D_false_eq_iff _ _ _).mpr ⟨by linarith, hle0⟩
        · have := congrArg Prod.snd (congrArg Prod.snd hc0)
          rw [ancIter2D_snd_snd_of_eq shift (t0 - 1) h2_eq, this]
      · push Not at hle0
        exact (iterate_parentCoord2D_false_eq_iff _ _ _).mpr ⟨by nlinarith, by nlinarith⟩
    · by_cases hge0 : (c.2.1 - 1) * (3 : ℤ) ^ (t0 - 1) + 1 ≤ wo0.2.1
      · exfalso; apply hne_c; ext
        · have := congrArg Prod.fst hc0; simp only [ancIter2D] at this ⊢; omega
        · rw [ancIter2D_snd_fst]
          exact (iterate_parentCoord2D_false_eq_iff _ _ _).mpr ⟨hge0, by linarith⟩
        · have := congrArg Prod.snd (congrArg Prod.snd hc0)
          rw [ancIter2D_snd_snd_of_eq shift (t0 - 1) h2_eq, this]
      · push Not at hge0
        exact (iterate_parentCoord2D_false_eq_iff _ _ _).mpr ⟨by nlinarith, by nlinarith⟩
  ext
  · have := congrArg Prod.fst hc0; simp only [ancIter2D] at this ⊢; omega
  · exact h1_val
  · have := congrArg Prod.snd (congrArg Prod.snd hc0)
    rw [ancIter2D_snd_snd_of_eq shift (t0 - 1) h2_eq, this]

private theorem ancIter2D_partner_ne
    (shift : Bool) (side : Bool)
    (s : ℕ) (hs : s = 11 ∨ s = 12) (k : ℕ) (hk1 : 1 ≤ k)
    (wca woa wcb wob : ℤ × (ℤ × ℤ))
    (hwca_k : ancIter2D shift k wca = wcb)
    (hoa1 : woa.2.1 = wca.2.1 + (if side then -(s : ℤ) else (s : ℤ)))
    (hob1 : wob.2.1 = wcb.2.1 + (if side then -(s : ℤ) else (s : ℤ))) :
    ancIter2D shift k woa ≠ wob := by
  intro hzw
  have hwc_bds := (iterate_parentCoord2D_false_eq_iff k wca.2.1 wcb.2.1).mp
    (by rw [← ancIter2D_snd_fst shift, hwca_k])
  have hz_bds := (iterate_parentCoord2D_false_eq_iff k woa.2.1 wob.2.1).mp
    (by rw [← ancIter2D_snd_fst shift]; exact congrArg (fun q ↦ q.2.1) hzw)
  have h3k : (3 : ℤ) ≤ (3 : ℤ) ^ k :=
    (show (3 : ℤ) = (3 : ℤ) ^ 1 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hk1
  have hs_bds : (11 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ 12 := by rcases hs with rfl | rfl <;> norm_num
  cases hsd : side <;>
    simp only [hsd, ↓reduceIte, Bool.false_eq_true] at hoa1 hob1 <;> nlinarith

private theorem card_type2PairEdges_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    (type2PairEdges R B ε shift θ p i j s).card ≤ 2 := by
  classical
  by_cases h2 : isType2Pair2D R B ε shift θ p i j s
  · rw [type2PairEdges_eq_pairEdges_of_isType2 (h := h2), pairEdges_def]
    let lam := scaleFactor 11 p
    let S₁ := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam i j)
    let S₂ := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam (i + s) j)
    by_cases hAct : S₁.Nonempty ∧ S₂.Nonempty
    · rw [isType2Pair2D_def] at h2
      obtain ⟨h1R, h1B, h2R, h2B⟩ := h2
      rw [tilePairEdges_case3_eq hAct h1R h1B h2R h2B]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · rw [tilePairEdges_empty_of_inactive hAct]
      simp
  · rw [type2PairEdges_eq_empty_of_not_isType2 (h := h2)]
    simp

private theorem type2PairEdges_eq_empty_of_not_active (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hnot : ¬ ((filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 11 p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)) :
    type2PairEdges R B ε shift θ p i j s = ∅ := by
  classical
  by_cases h2 : isType2Pair2D R B ε shift θ p i j s
  · rw [type2PairEdges_eq_pairEdges_of_isType2 (h := h2), pairEdges_def,
      tilePairEdges_empty_of_inactive hnot]
  · rw [type2PairEdges_eq_empty_of_not_isType2 (h := h2)]

/-- Active horizontal tile pairs `((q, (i, j)), s)` (`s ∈ {11, 12}`) in phase nonatree `T`. -/
def activeTilePairs2D (T : Finset (ℤ × (ℤ × ℤ))) : Finset ((ℤ × (ℤ × ℤ)) × ℕ) :=
  (T ×ˢ ({11, 12} : Finset ℕ)).filter fun p ↦
    (p.1.1, (p.1.2.1 + (p.2 : ℤ), p.1.2.2)) ∈ T

theorem mem_activeTilePairs2D_iff {T : Finset (ℤ × (ℤ × ℤ))} {p : (ℤ × (ℤ × ℤ)) × ℕ} :
    p ∈ activeTilePairs2D T ↔
      p.1 ∈ T ∧ (p.2 = 11 ∨ p.2 = 12) ∧ (p.1.1, (p.1.2.1 + (p.2 : ℤ), p.1.2.2)) ∈ T := by
  simp [activeTilePairs2D, and_assoc]

/-- At most `148` active horizontal tile pairs charge each compressed-nonatree anchor in phase
`σ : Fin 13` (`lem:type2-pre`). -/
theorem card_activeTilePairs2D_le {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) {qMin qTop : ℤ} (σ : Fin 13) :
    let T := tileNodes2D U shift ε θ qMin qTop σ
    (activeTilePairs2D T).card ≤ 148 * (anchors2D T shift qTop).card := by
  classical
  intro T
  let partner (p : (ℤ × (ℤ × ℤ)) × ℕ) : ℤ × (ℤ × ℤ) :=
    (p.1.1, (p.1.2.1 + (p.2 : ℤ), p.1.2.2))
  let activePairs : Finset ((ℤ × (ℤ × ℤ)) × ℕ) :=
    (T ×ˢ ({11, 12} : Finset ℕ)).filter fun p ↦ partner p ∈ T
  change activePairs.card ≤ 148 * (anchors2D T shift qTop).card
  let anchors := anchors2D T shift qTop
  have hAncEx : ∀ w ∈ T, ∃ m : ℕ, m ≤ (qTop - w.1).toNat ∧ ancIter2D shift m w ∈ anchors := by
    intro w hw; obtain ⟨_, hqTop', _⟩ := (mem_tileNodes2D_iff hε0).mp hw
    let kTop := (qTop - w.1).toNat
    refine ⟨kTop, le_rfl, Finset.mem_filter.mpr ⟨ancIter2D_mem_of_mem_tileNodes2D hε0 hw kTop
      (by omega), Or.inl (by simp only [ancIter2D]; omega)⟩⟩
  let anchorDepth (w : ℤ × (ℤ × ℤ)) : ℕ :=
    if h : ∃ m : ℕ, ancIter2D shift m w ∈ anchors then Nat.find h else 0
  let overlineP (w : ℤ × (ℤ × ℤ)) : ℤ × (ℤ × ℤ) :=
    ancIter2D shift (anchorDepth w) w
  have hoverlineP_mem : ∀ w ∈ T, overlineP w ∈ anchors := by
    intro w hw; obtain ⟨m, _, hm⟩ := hAncEx w hw
    simp only [overlineP, anchorDepth]; rw [dite_eq_left ⟨m, hm⟩]
    exact Nat.find_spec (⟨m, hm⟩ : ∃ m, ancIter2D shift m w ∈ anchors)
  have hdepth_le : ∀ w ∈ T, anchorDepth w ≤ (qTop - w.1).toNat := by
    intro w hw; obtain ⟨m, hmle, hm⟩ := hAncEx w hw
    simp only [anchorDepth]; rw [dite_eq_left ⟨m, hm⟩]; exact (Nat.find_min' _ hm).trans hmle
  have hnot_anc_lt : ∀ w ∈ T, ∀ m < anchorDepth w, ancIter2D shift m w ∉ anchors := by
    intro w hw m hm; obtain ⟨m₀, _, hm₀⟩ := hAncEx w hw
    simp only [anchorDepth] at hm; rw [dite_eq_left ⟨m₀, hm₀⟩] at hm; exact Nat.find_min _ hm
  have hchain_lt : ∀ w ∈ T, ∀ m, 1 ≤ m → m < anchorDepth w →
      (childrenOf2D T shift qTop (ancIter2D shift m w)).card ≤ 1 := by
    intro w hw m _ hm2; have hna := hnot_anc_lt w hw m hm2
    have hmT : ancIter2D shift m w ∈ T := ancIter2D_mem_of_mem_tileNodes2D hε0 hw m
      (by have := hdepth_le w hw; have := ((mem_tileNodes2D_iff hε0).mp hw).2.1; omega)
    have hnot2 : ¬ (2 ≤ (childrenOf2D T shift qTop (ancIter2D shift m w)).card) := fun h2 ↦
      hna (Finset.mem_filter.mpr ⟨hmT, Or.inr h2⟩)
    omega
  have hchild_of_pos : ∀ w ∈ T, 1 ≤ anchorDepth w →
      ancIter2D shift (anchorDepth w - 1) w ∈ childrenOf2D T shift qTop (overlineP w) := by
    intro w hw hpos
    have htle := hdepth_le w hw
    have hqTop' := ((mem_tileNodes2D_iff hε0).mp hw).2.1
    dsimp [childrenOf2D]; rw [Finset.mem_filter]
    refine ⟨ancIter2D_mem_of_mem_tileNodes2D hε0 hw _ (by omega),
      by simp only [ancIter2D]; omega, ?_⟩
    change ancIter2D shift 1 (ancIter2D shift (anchorDepth w - 1) w) = overlineP w
    simp only [overlineP]; rw [← ancIter2D_add, show anchorDepth w - 1 + 1 = anchorDepth w by omega]
  let isRightCharged (p : (ℤ × (ℤ × ℤ)) × ℕ) : Bool :=
    decide ((overlineP (partner p)).1 < (overlineP p.1).1)
  let chargeAnchor (p : (ℤ × (ℤ × ℤ)) × ℕ) : ℤ × (ℤ × ℤ) :=
    if isRightCharged p then overlineP (partner p) else overlineP p.1
  have hactive_le : activePairs.card ≤ 148 * anchors.card := by
    have hpart : activePairs.card ≤
        ∑ v ∈ anchors, (activePairs.filter fun p ↦ chargeAnchor p = v).card := by
      have hsub : activePairs ⊆ anchors.biUnion
          fun v ↦ activePairs.filter fun p ↦ chargeAnchor p = v := by
        intro p hp; obtain ⟨hpprod, hpartT⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_biUnion.mpr ⟨chargeAnchor p, ?_, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        dsimp [chargeAnchor]; split_ifs
        · exact hoverlineP_mem _ hpartT
        · exact hoverlineP_mem _ (Finset.mem_product.mp hpprod).1
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hfiber : ∀ v ∈ anchors,
        (activePairs.filter fun p ↦ chargeAnchor p = v).card ≤ 148 := by
      intro v hvA
      set Fv := activePairs.filter fun p ↦ chargeAnchor p = v
      have hprop : ∀ p ∈ Fv,
          let side := isRightCharged p
          let wc := if side then partner p else p.1
          let wo := if side then p.1 else partner p
          wc ∈ T ∧ wo ∈ T ∧ wc.1 = p.1.1 ∧ wo.1 = p.1.1 ∧
          (p.2 = 11 ∨ p.2 = 12) ∧
          overlineP wc = v ∧ v.1 ≤ (overlineP wo).1 ∧
          anchorDepth wc = (v.1 - p.1.1).toNat ∧
          wo.2.2 = wc.2.2 ∧
          wo.2.1 = wc.2.1 + (if side then -(p.2 : ℤ) else (p.2 : ℤ)) ∧
          p = (if side then (wc.1, (wc.2.1 - (p.2 : ℤ), wc.2.2)) else wc, p.2) := by
        intro p hpFv
        obtain ⟨hpAct, hch⟩ := Finset.mem_filter.mp hpFv
        obtain ⟨hpprod, hpartT⟩ := Finset.mem_filter.mp hpAct
        obtain ⟨hpT, hps⟩ := Finset.mem_product.mp hpprod
        have hs11 : p.2 = 11 ∨ p.2 = 12 := by simpa using hps
        by_cases hside : isRightCharged p = true
        · have hlt : (overlineP (partner p)).1 < (overlineP p.1).1 := of_decide_eq_true hside
          have hbar : overlineP (partner p) = v := by
            dsimp [chargeAnchor] at hch; rw [ite_eq_left hside] at hch; exact hch
          have hdepth : anchorDepth (partner p) = (v.1 - p.1.1).toNat := by
            have h1 := congrArg Prod.fst hbar
            change p.1.1 + (anchorDepth (partner p) : ℤ) = v.1 at h1; omega
          simp only [hside, ↓reduceIte]
          refine ⟨hpartT, hpT, rfl, trivial, hs11, hbar, by rw [← hbar]; exact hlt.le, hdepth,
            rfl, by simp only [partner]; omega, ?_⟩
          simp only [partner]; ext <;> simp
        · push Not at hside; have hsideF := Bool.eq_false_iff.mpr hside
          have hge : (overlineP p.1).1 ≤ (overlineP (partner p)).1 := by
            have := of_decide_eq_false hsideF; omega
          have hbar : overlineP p.1 = v := by
            dsimp [chargeAnchor] at hch; rw [ite_eq_right hside] at hch; exact hch
          have hdepth : anchorDepth p.1 = (v.1 - p.1.1).toNat := by
            have h1 := congrArg Prod.fst hbar
            change p.1.1 + (anchorDepth p.1 : ℤ) = v.1 at h1; omega
          simp only [hsideF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hpT, hpartT, trivial, rfl, hs11, hbar, by rw [← hbar]; exact hge, hdepth,
            rfl, by simp only [partner], trivial⟩
      have hwc_of_ht : ∀ p₁ ∈ Fv, ∀ p₂ ∈ Fv,
          (v.1 - p₁.1.1).toNat = (v.1 - p₂.1.1).toNat →
          ancIter2D shift ((v.1 - p₁.1.1).toNat - 1)
            (if isRightCharged p₁ then partner p₁ else p₁.1) =
          ancIter2D shift ((v.1 - p₂.1.1).toNat - 1)
            (if isRightCharged p₂ then partner p₂ else p₂.1) →
          (if isRightCharged p₁ then partner p₁ else p₁.1) =
            (if isRightCharged p₂ then partner p₂ else p₂.1) := by
        intro p₁ hp₁ p₂ hp₂ ht_eq hc_eq
        have h1 := hprop p₁ hp₁; have h2 := hprop p₂ hp₂
        set t := (v.1 - p₂.1.1).toNat
        refine unique_descendant_of_chain2D T shift qTop (t - 1)
          (fun m hm ↦ ancIter2D_mem_of_mem_tileNodes2D hε0 h1.1 m ?_)
          (fun m hm ↦ ancIter2D_mem_of_mem_tileNodes2D hε0 h2.1 m ?_)
          ?_ (ht_eq ▸ hc_eq) (fun m hm1 hm2 ↦ hchain_lt _ h2.1 m hm1 (by omega)) ?_
        · have := hdepth_le _ h1.1; have := ((mem_tileNodes2D_iff hε0).mp h1.1).2.1; omega
        · have := hdepth_le _ h2.1; have := ((mem_tileNodes2D_iff hε0).mp h2.1).2.1; omega
        · have hv1 := congrArg Prod.fst h1.2.2.2.2.2.1
          have hv2 := congrArg Prod.fst h2.2.2.2.2.2.1
          simp only [overlineP, ancIter2D] at hv1 hv2; omega
        · have hv2 := congrArg Prod.fst h2.2.2.2.2.2.1; simp only [overlineP, ancIter2D] at hv2
          have := ((mem_tileNodes2D_iff hε0).mp (Finset.mem_filter.mp hvA).1).2.1; omega
      let Fv0 := Fv.filter fun p ↦ (v.1 - p.1.1).toNat = 0
      let FvS := Fv.filter fun p ↦ 1 ≤ (v.1 - p.1.1).toNat ∧ (v.1 - p.1.1).toNat ≤ 3
      let FvL := Fv.filter fun p ↦ 4 ≤ (v.1 - p.1.1).toNat
      have hFv0 : Fv0.card ≤ 4 := by
        let g : (ℤ × (ℤ × ℤ)) × ℕ → Bool × ℕ := fun p ↦ (isRightCharged p, p.2)
        have hinj : Set.InjOn g Fv0 := by
          intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp₁F, ht₁⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂F, ht₂⟩ := Finset.mem_filter.mp hp₂
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hside : isRightCharged p₁ = isRightCharged p₂ := by
            simpa [g] using congrArg Prod.fst heq
          have hs : p₁.2 = p₂.2 := by
            simpa [g] using congrArg Prod.snd heq
          have hwc₁ : (if isRightCharged p₁ then partner p₁ else p₁.1) = v := by
            have hbar := h1.2.2.2.2.2.1; simp only [overlineP] at hbar
            rw [h1.2.2.2.2.2.2.2.1, ht₁] at hbar; simpa [ancIter2D] using hbar
          have hwc₂ : (if isRightCharged p₂ then partner p₂ else p₂.1) = v := by
            have hbar := h2.2.2.2.2.2.1; simp only [overlineP] at hbar
            rw [h2.2.2.2.2.2.2.2.1, ht₂] at hbar; simpa [ancIter2D] using hbar
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc₁, hwc₂, hside, hs]
        have hsub : Fv0.image g ⊆ (Finset.univ : Finset Bool) ×ˢ ({11, 12} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hp0, rfl⟩ := Finset.mem_image.mp hp
          rw [Finset.mem_product]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases (hprop p (Finset.mem_filter.mp hp0).1).2.2.2.2.1 with h | h <;> simp [g, h]
        calc Fv0.card = (Fv0.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.univ : Finset Bool) ×ˢ ({11, 12} : Finset ℕ)).card :=
              Finset.card_le_card hsub
          _ = 4 := by decide
      have hFvS : FvS.card ≤ 108 := by
        let g : (ℤ × (ℤ × ℤ)) × ℕ → (ℤ × (ℤ × ℤ)) × Bool × ℕ × ℕ := fun p ↦
          (ancIter2D shift ((v.1 - p.1.1).toNat - 1)
            (if isRightCharged p then partner p else p.1),
            isRightCharged p, (v.1 - p.1.1).toNat, p.2)
        have hinj : Set.InjOn g FvS := by
          intro p₁ hp₁ p₂ hp₂ heq
          have hp₁F := (Finset.mem_filter.mp hp₁).1; have hp₂F := (Finset.mem_filter.mp hp₂).1
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hside : isRightCharged p₁ = isRightCharged p₂ := by
            simpa [g] using congrArg (fun z ↦ z.2.1) heq
          have hs : p₁.2 = p₂.2 := by
            simpa [g] using congrArg (fun z ↦ z.2.2.2) heq
          have hwc := hwc_of_ht p₁ hp₁F p₂ hp₂F
            (congrArg (fun z ↦ z.2.2.1) heq) (congrArg Prod.fst heq)
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc, hside, hs]
        have hsub : FvS.image g ⊆ (childrenOf2D T shift qTop v) ×ˢ
            (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 3 ×ˢ ({11, 12} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hpF, ht1, ht3⟩ := Finset.mem_filter.mp hpS; have h1 := hprop p hpF
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc, g]
          refine ⟨?_, ⟨ht1, ht3⟩, ?_⟩
          · have hch := hchild_of_pos _ h1.1 (by omega)
            rw [h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.1] at hch; exact hch
          · rcases h1.2.2.2.2.1 with h | h <;> simp [h]
        calc FvS.card = (FvS.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((childrenOf2D T shift qTop v) ×ˢ (Finset.univ : Finset Bool) ×ˢ
              Finset.Icc 1 3 ×ˢ ({11, 12} : Finset ℕ)).card := Finset.card_le_card hsub
          _ = (childrenOf2D T shift qTop v).card * (2 * (3 * 2)) := by simp [Finset.card_product]
          _ ≤ 9 * 12 := Nat.mul_le_mul_right 12 (card_childrenOf2D_le T shift qTop v)
          _ = 108 := by norm_num
      have hFvL : FvL.card ≤ 36 := by
        let g : (ℤ × (ℤ × ℤ)) × ℕ → (ℤ × (ℤ × ℤ)) × Bool × ℕ := fun p ↦
          (ancIter2D shift ((v.1 - p.1.1).toNat - 1)
            (if isRightCharged p then partner p else p.1), isRightCharged p, p.2)
        have hinj : Set.InjOn g FvL := by
          intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp₁F, _⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂F, _⟩ := Finset.mem_filter.mp hp₂
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hside_eq : isRightCharged p₁ = isRightCharged p₂ := by
            simpa [g] using congrArg (fun z ↦ z.2.1) heq
          have hs_eq : p₁.2 = p₂.2 := by
            simpa [g] using congrArg (fun z ↦ z.2.2) heq
          have ht_eq : (v.1 - p₁.1.1).toNat = (v.1 - p₂.1.1).toNat := by
            by_contra htne
            suffices haux : ∀ pa pb : (ℤ × (ℤ × ℤ)) × ℕ,
                pa ∈ FvL → pb ∈ FvL → isRightCharged pa = isRightCharged pb → pa.2 = pb.2 →
                (v.1 - pb.1.1).toNat < (v.1 - pa.1.1).toNat →
                ancIter2D shift ((v.1 - pa.1.1).toNat - 1)
                  (if isRightCharged pa then partner pa else pa.1) =
                ancIter2D shift ((v.1 - pb.1.1).toNat - 1)
                  (if isRightCharged pb then partner pb else pb.1) → False by
              rcases lt_or_gt_of_ne htne with hlt | hgt
              · exact haux p₂ p₁ hp₂ hp₁ hside_eq.symm hs_eq.symm hlt (congrArg Prod.fst heq).symm
              · exact haux p₁ p₂ hp₁ hp₂ hside_eq hs_eq hgt (congrArg Prod.fst heq)
            intro pa pb hpaL hpbL hsideab hsab hlt hc_ab
            obtain ⟨hpaF, hta4⟩ := Finset.mem_filter.mp hpaL
            obtain ⟨hpbF, htb4⟩ := Finset.mem_filter.mp hpbL
            obtain ⟨hwcaT, hwoaT, _, _, _, hwca_bar, _, _, hwoa_2, hwoa_1, _⟩ :=
              hprop pa hpaF
            obtain ⟨hwcbT, hwobT, _, _, hsb11, hwcb_bar, _, _, hwob_2, hwob_1, _⟩ :=
              hprop pb hpbF
            set ta := (v.1 - pa.1.1).toNat; set tb := (v.1 - pb.1.1).toNat; set k := ta - tb
            have hk1 : 1 ≤ k := by omega
            set side := isRightCharged pb
            set wca := if isRightCharged pa then partner pa else pa.1
            set woa := if isRightCharged pa then pa.1 else partner pa
            set wcb := if side then partner pb else pb.1
            set wob := if side then pb.1 else partner pb
            have hv_top : v.1 ≤ qTop :=
              ((mem_tileNodes2D_iff hε0).mp (Finset.mem_filter.mp hvA).1).2.1
            have hwca_fst : wca.1 + (ta : ℤ) = v.1 := by
              have h := congrArg Prod.fst hwca_bar; simp only [overlineP, ancIter2D] at h; omega
            have hwcb_fst : wcb.1 + (tb : ℤ) = v.1 := by
              have h := congrArg Prod.fst hwcb_bar; simp only [overlineP, ancIter2D] at h; omega
            have hwca_up : ∀ m ≤ ta, ancIter2D shift m wca ∈ T := fun m hm ↦
              ancIter2D_mem_of_mem_tileNodes2D hε0 hwcaT m (by omega)
            have hwcb_up : ∀ m ≤ tb, ancIter2D shift m wcb ∈ T := fun m hm ↦
              ancIter2D_mem_of_mem_tileNodes2D hε0 hwcbT m (by omega)
            have hwoa_up : ∀ m ≤ ta, ancIter2D shift m woa ∈ T := fun m hm ↦
              ancIter2D_mem_of_mem_tileNodes2D hε0 hwoaT m (by omega)
            have hwob_up : ∀ m ≤ tb, ancIter2D shift m wob ∈ T := fun m hm ↦
              ancIter2D_mem_of_mem_tileNodes2D hε0 hwobT m (by omega)
            have hwca_k : ancIter2D shift k wca = wcb := unique_descendant_of_chain2D T shift qTop
              (tb - 1) (fun m hm ↦ by rw [← ancIter2D_add]; exact hwca_up (k + m) (by omega))
              (fun m hm ↦ hwcb_up m (by omega)) (by simp only [ancIter2D]; omega)
              (by rw [← ancIter2D_add, show k + (tb - 1) = ta - 1 by omega]; exact hc_ab)
              (fun m hm1 hm2 ↦ hchain_lt wcb hwcbT m hm1 (by omega)) (by omega)
            set c := ancIter2D shift (tb - 1) wcb
            have hwoa_1' : woa.2.1 = wca.2.1 + (if side then -(pb.2 : ℤ) else (pb.2 : ℤ)) := by
              simpa [side, hsideab, hsab] using hwoa_1
            have hwoa_top := ancIter2D_partner_eq T shift qTop v c side pb.2 hsb11
              ta wca woa (fun m hm ↦ hwca_up m (by omega)) (fun m hm ↦ hwoa_up m (by omega))
              hta4 (by omega) hwca_fst hv_top hwoa_2 hwoa_1' hc_ab
              (fun m hm1 hm2 ↦ hchain_lt wca hwcaT m hm1 (by omega))
            have hwob_top := ancIter2D_partner_eq T shift qTop v c side pb.2 hsb11
              tb wcb wob (fun m hm ↦ hwcb_up m (by omega)) (fun m hm ↦ hwob_up m (by omega))
              htb4 (by omega) hwcb_fst hv_top hwob_2 hwob_1 rfl
              (fun m hm1 hm2 ↦ hchain_lt wcb hwcbT m hm1 (by omega))
            set z := ancIter2D shift k woa
            have hz_ne_wob : z ≠ wob := ancIter2D_partner_ne shift side pb.2 hsb11 k hk1
              wca woa wcb wob hwca_k hwoa_1' hwob_1
            have hz_anc : ancIter2D shift (tb - 1) z = ancIter2D shift (tb - 1) wob := by
              dsimp [z]; rw [← ancIter2D_add, show k + (tb - 1) = ta - 1 by omega]
              exact hwoa_top.trans hwob_top.symm
            by_cases hall : ∀ m : ℕ, 1 ≤ m → m ≤ tb - 1 →
                (childrenOf2D T shift qTop (ancIter2D shift m wob)).card ≤ 1
            · exact hz_ne_wob (unique_descendant_of_chain2D T shift qTop (tb - 1)
                (fun m hm ↦ by
                  dsimp [z]; rw [← ancIter2D_add]; exact hwoa_up (k + m) (by omega))
                (fun m hm ↦ hwob_up m (by omega))
                (by dsimp [z]; simp only [ancIter2D]; omega) hz_anc hall (by omega))
            · push Not at hall; obtain ⟨m, hm1, hm2, hgt1⟩ := hall
              have hm_anc : ancIter2D shift m wob ∈ anchors :=
                Finset.mem_filter.mpr ⟨hwob_up m (by omega), Or.inr (by omega)⟩
              have hd_le : anchorDepth wob ≤ m := by
                obtain ⟨m₀, _, hm₀⟩ := hAncEx wob hwobT
                simp only [anchorDepth]; rw [dite_eq_left ⟨m₀, hm₀⟩]; exact Nat.find_min' _ hm_anc
              have hov_lt : (overlineP wob).1 < v.1 := by simp only [overlineP, ancIter2D]; omega
              omega
          have hwc := hwc_of_ht p₁ hp₁F p₂ hp₂F ht_eq (congrArg Prod.fst heq)
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc, hside_eq, hs_eq]
        have hsub : FvL.image g ⊆ (childrenOf2D T shift qTop v) ×ˢ
            (Finset.univ : Finset Bool) ×ˢ ({11, 12} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hpF, ht4⟩ := Finset.mem_filter.mp hpL; have h1 := hprop p hpF
          simp only [Finset.mem_product, Finset.mem_univ, true_and, g]
          refine ⟨?_, ?_⟩
          · have hch := hchild_of_pos _ h1.1 (by omega)
            rw [h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.1] at hch; exact hch
          · rcases h1.2.2.2.2.1 with h | h <;> simp [h]
        calc FvL.card = (FvL.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((childrenOf2D T shift qTop v) ×ˢ (Finset.univ : Finset Bool) ×ˢ
              ({11, 12} : Finset ℕ)).card := Finset.card_le_card hsub
          _ = (childrenOf2D T shift qTop v).card * (2 * 2) := by simp [Finset.card_product]
          _ ≤ 9 * 4 := Nat.mul_le_mul_right 4 (card_childrenOf2D_le T shift qTop v)
          _ = 36 := by norm_num
      have hFv_sub : Fv ⊆ Fv0 ∪ FvS ∪ FvL := by
        intro p hp; simp only [Fv0, FvS, FvL, Finset.mem_union, Finset.mem_filter]
        have htri : (v.1 - p.1.1).toNat = 0 ∨
            (1 ≤ (v.1 - p.1.1).toNat ∧ (v.1 - p.1.1).toNat ≤ 3) ∨
            4 ≤ (v.1 - p.1.1).toNat := by omega
        rcases htri with h0 | hs | hl
        · exact Or.inl (Or.inl ⟨hp, h0⟩)
        · exact Or.inl (Or.inr ⟨hp, hs⟩)
        · exact Or.inr ⟨hp, hl⟩
      have hsum3 : (Fv0 ∪ FvS ∪ FvL).card ≤ Fv0.card + FvS.card + FvL.card :=
        (Finset.card_union_le (Fv0 ∪ FvS) FvL).trans
          (add_le_add (Finset.card_union_le Fv0 FvS) le_rfl)
      have h148 : Fv.card ≤ 148 := by
        have hle := Finset.card_le_card hFv_sub
        omega
      exact h148
    calc activePairs.card
        ≤ ∑ v ∈ anchors, (activePairs.filter fun p ↦ chargeAnchor p = v).card := hpart
      _ ≤ ∑ _ ∈ anchors, 148 := Finset.sum_le_sum hfiber
      _ = 148 * anchors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  dsimp only [anchors] at hactive_le
  exact hactive_le

/-- Type-2 anchor charging lemma (`lem:type2-pre`): in each phase `σ : Fin 13`, every anchor
`v ∈ anchors2D` receives charges from at most `148` active Type-2 tile pairs (`296` Type-2
edges). -/
theorem planar_type2_anchor_bound {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ)
    {qMin qTop : ℤ} (σ : Fin 13) :
    let U := R ∪ B
    let T := tileNodes2D U shift ε θ qMin qTop σ
    (∑ q ∈ Finset.Icc qMin qTop,
      ∑ c ∈ tileCoordsFor U shift ε θ (13 * q + (σ : ℤ)),
        ∑ s ∈ ({11, 12} : Finset ℕ),
          (type2PairEdges R B ε shift θ (13 * q + (σ : ℤ)) c.1 c.2 s).card) ≤
      296 * (anchors2D T shift qTop).card := by
  classical
  intro U T
  have hsum_active :
      (∑ q ∈ Finset.Icc qMin qTop,
        ∑ c ∈ tileCoordsFor U shift ε θ (13 * q + (σ : ℤ)),
          ∑ s ∈ ({11, 12} : Finset ℕ),
            (type2PairEdges R B ε shift θ (13 * q + (σ : ℤ)) c.1 c.2 s).card) ≤
      2 * (activeTilePairs2D T).card := by
    have hT_sum : (∑ w ∈ T, ∑ s ∈ ({11, 12} : Finset ℕ),
          (type2PairEdges R B ε shift θ (13 * w.1 + (σ : ℤ)) w.2.1 w.2.2 s).card) =
        ∑ q ∈ Finset.Icc qMin qTop,
          ∑ c ∈ tileCoordsFor U shift ε θ (13 * q + (σ : ℤ)),
            ∑ s ∈ ({11, 12} : Finset ℕ),
              (type2PairEdges R B ε shift θ (13 * q + (σ : ℤ)) c.1 c.2 s).card := by
      dsimp [T, tileNodes2D]; rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h), Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs with hc
        · rfl
        · refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
          have hnot : ¬ ((filterMem U (· ∈ genTile shift ε θ
              (scaleFactor 11 (13 * q + (σ : ℤ))) c.1 c.2)).Nonempty ∧
            (filterMem U (· ∈ genTile shift ε θ
              (scaleFactor 11 (13 * q + (σ : ℤ))) (c.1 + s) c.2)).Nonempty) := by
            rintro ⟨⟨x, hx⟩, _⟩
            obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
            exact hc ⟨x, hxU, hxT⟩
          rw [type2PairEdges_eq_empty_of_not_active R B ε shift θ _ c.1 c.2 s hnot]
          simp
      · intro q₁ _ q₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨_, _, h2⟩
        exact hne (congrArg Prod.fst h2).symm
    rw [← hT_sum, ← Finset.sum_product']
    calc ∑ p ∈ T ×ˢ ({11, 12} : Finset ℕ),
          (type2PairEdges R B ε shift θ (13 * p.1.1 + (σ : ℤ)) p.1.2.1 p.1.2.2 p.2).card
        ≤ ∑ p ∈ T ×ˢ ({11, 12} : Finset ℕ), if p ∈ activeTilePairs2D T then 2 else 0 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          by_cases hact : p ∈ activeTilePairs2D T
          · rw [ite_eq_left hact]; exact card_type2PairEdges_le R B ε shift θ _ p.1.2.1 p.1.2.2 p.2
          · rw [ite_eq_right hact]
            have hemp : ¬ ((filterMem U (· ∈ genTile shift ε θ
                (scaleFactor 11 (13 * p.1.1 + (σ : ℤ))) p.1.2.1 p.1.2.2)).Nonempty ∧
              (filterMem U (· ∈ genTile shift ε θ
                (scaleFactor 11 (13 * p.1.1 + (σ : ℤ))) (p.1.2.1 + p.2) p.1.2.2)).Nonempty) := by
              rintro ⟨_, ⟨y, hy⟩⟩
              obtain ⟨hyU, hyT⟩ := mem_filterMem.mp hy
              obtain ⟨hq1, hq2, _⟩ := (mem_tileNodes2D_iff hε0).mp (Finset.mem_product.mp hp).1
              exact hact (Finset.mem_filter.mpr
                ⟨hp, (mem_tileNodes2D_iff hε0).mpr ⟨hq1, hq2, y, hyU, hyT⟩⟩)
            rw [type2PairEdges_eq_empty_of_not_active R B ε shift θ _ p.1.2.1 p.1.2.2 p.2 hemp]
            simp
      _ = 2 * (activeTilePairs2D T).card := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
          rw [Finset.inter_eq_right.mpr
            (by dsimp only [activeTilePairs2D]; exact Finset.filter_subset _ _)]
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hact := card_activeTilePairs2D_le (U := U) hε0 shift θ (qMin := qMin) (qTop := qTop) σ
  dsimp only at hact
  dsimp only [T] at hsum_active ⊢
  exact hsum_active.trans (by omega)

/-- Type-2 sparsity lemma (`lem:type2`): for fixed `(shift, θ)`, the total number of Type-2 edges
across all `13` nonatrees is at most `30784 * (R ∪ B).card`. -/
theorem planar_type2_edges_card_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) :
    (∑ p ∈ scaleRange2D (R ∪ B) ε,
      ∑ c ∈ tileCoordsFor (R ∪ B) shift ε θ p,
        ∑ s ∈ ({11, 12} : Finset ℕ), (type2PairEdges R B ε shift θ p c.1 c.2 s).card) ≤
      30784 * (R ∪ B).card := by
  classical
  set U := R ∪ B
  by_cases hSR : (scaleRange2D U ε).Nonempty
  · let qMin : ℤ := ((scaleRange2D U ε).min' hSR) / 13
    let qTop : ℤ := ((scaleRange2D U ε).max' hSR) / 13
    have hq : qMin ≤ qTop :=
      Int.ediv_le_ediv (by norm_num) (Finset.min'_le _ _ (Finset.max'_mem _ hSR))
    let emb : ℤ → Fin 13 × ℤ := fun p ↦
      (⟨(p % 13).toNat, by
        have := Int.emod_nonneg p (by norm_num : (13 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 13); omega⟩, p / 13)
    have hemb_val : ∀ p : ℤ, 13 * (emb p).2 + ((emb p).1 : ℤ) = p := by
      intro p; dsimp [emb]
      have := Int.emod_nonneg p (by norm_num : (13 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 13)
      have := Int.mul_ediv_add_emod p 13; simp; omega
    have hemb_mem : ∀ p ∈ scaleRange2D U ε,
        emb p ∈ (Finset.univ : Finset (Fin 13)) ×ˢ Finset.Icc qMin qTop := by
      intro p hp; rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, Int.ediv_le_ediv (by norm_num) (Finset.min'_le _ _ hp),
        Int.ediv_le_ediv (by norm_num) (Finset.le_max' _ _ hp)⟩
    let f : ℤ → ℕ := fun p ↦
      ∑ c ∈ tileCoordsFor U shift ε θ p,
        ∑ s ∈ ({11, 12} : Finset ℕ), (type2PairEdges R B ε shift θ p c.1 c.2 s).card
    have hphase : ∀ σ : Fin 13,
        (∑ q ∈ Finset.Icc qMin qTop, f (13 * q + (σ : ℤ))) ≤ 2368 * U.card := by
      intro σ
      have h1 := planar_type2_anchor_bound (R := R) (B := B) hε0 shift θ (qMin := qMin)
        (qTop := qTop) σ
      dsimp only at h1
      have h2 := card_anchors2D_le (U := U) (shift := shift) hε0 (θ := θ) (qMin := qMin)
        (qTop := qTop) (σ := σ)
      dsimp only [U] at h2
      have hmul := h1.trans (Nat.mul_le_mul_left 296 h2)
      change (∑ q ∈ Finset.Icc qMin qTop, f (13 * q + (σ : ℤ))) ≤ 2368 * U.card
      dsimp only [f, U]
      omega
    calc (∑ p ∈ scaleRange2D U ε, f p)
        = ∑ z ∈ (scaleRange2D U ε).image emb, f (13 * z.2 + (z.1 : ℤ)) := by
          rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ by
            have h1 := congrArg (fun z : Fin 13 × ℤ ↦ 13 * z.2 + (z.1 : ℤ)) h
            rwa [hemb_val p₁, hemb_val p₂] at h1]
          exact Finset.sum_congr rfl fun p _ ↦ by rw [hemb_val p]
      _ ≤ ∑ z ∈ (Finset.univ : Finset (Fin 13)) ×ˢ Finset.Icc qMin qTop,
            f (13 * z.2 + (z.1 : ℤ)) :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hemb_mem)
      _ = ∑ σ : Fin 13, ∑ q ∈ Finset.Icc qMin qTop, f (13 * q + (σ : ℤ)) := by
          rw [Finset.sum_product]
      _ ≤ ∑ _ : Fin 13, 2368 * U.card := Finset.sum_le_sum fun σ _ ↦ hphase σ
      _ = 30784 * U.card := by simp [Finset.sum_const]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSR]; simp

end PlanarNonatree

end Papers.arxiv_2607_10062

end
