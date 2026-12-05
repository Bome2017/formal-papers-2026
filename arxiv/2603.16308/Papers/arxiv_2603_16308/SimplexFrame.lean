module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16308.HalfSpace

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Oriented Rational Simplex Frames and Unique Affine Equivalence

Defines oriented rational `n`-simplex frames (`IsOrientedSimplex`) and the standard simplex frame
`stdSimplexFrame n` in `ROQ n`, proves first-order definability in `L_{conv, ≤}`, and establishes
that every oriented rational `n`-simplex frame (`n ≥ 1`) is the image of the standard simplex frame
under a unique rational affine equivalence (`existsUnique_ratAffine_of_isOrientedSimplex`).
-/

public section

namespace Papers.arxiv_2603_16308

open Set Matrix

section OrientedSimplex

private theorem ratDot_stdBasis {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ratDot (fun l : Fin n => if l.1 = j.1 then 1 else 0) x = x j := by
  rw [ratDot_eq_sum]
  refine (Finset.sum_eq_single j (fun l _ hlj => ?_) (fun h => (h (Finset.mem_univ j)).elim)).trans
    (by simp)
  have hlj' : l.1 ≠ j.1 := fun h => hlj (Fin.ext h)
  simp [hlj']

private theorem ratDot_neg_ones {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ratDot (fun _ : Fin n => -1) x = -(∑ j : Fin n, x j) := by
  rw [ratDot_eq_sum]
  simp [Finset.sum_neg_distrib]

/-- The standard oriented `n`-simplex frame in `ROQ n` (`n ≥ 1`):
`f i = {x | 0 < x i}` for `i < n`, and `f n = {x | ∑ x_i < 1}`. -/
def stdSimplexFrame (n : ℕ) (hn : 1 ≤ n) : Fin (n + 1) → ROQ n :=
  fun k =>
    if hk : k.1 < n then
      ROQ.rationalHalfSpace (fun j => if j.1 = k.1 then 1 else 0)
        (fun h0 => by
          have := congrFun h0 ⟨k.1, hk⟩
          simp at this) 0
    else
      ROQ.rationalHalfSpace (fun _ => -1)
        (fun h0 => by
          have := congrFun h0 ⟨0, hn⟩
          simp at this) (-1)

/-- Coordinate half-space formula for `stdSimplexFrame n hn j.castSucc`. -/
theorem stdSimplexFrame_castSucc {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    stdSimplexFrame n hn j.castSucc =
      ROQ.rationalHalfSpace (fun l => if l.1 = j.1 then 1 else 0)
        (fun h0 => by have := congrFun h0 j; simp at this) 0 := by
  unfold stdSimplexFrame
  simp [j.isLt]

/-- Unit-simplex bounding half-space formula for `stdSimplexFrame n hn (Fin.last n)`. -/
theorem stdSimplexFrame_last {n : ℕ} (hn : 1 ≤ n) :
    stdSimplexFrame n hn (Fin.last n) =
      ROQ.rationalHalfSpace (fun _ => -1)
        (fun h0 => by have := congrFun h0 ⟨0, hn⟩; simp at this) (-1) := by
  unfold stdSimplexFrame
  simp

/-- An oriented rational `n`-simplex frame in `ROQ n`: `n + 1` rational open half-spaces such that
every `n`-element subset is an `n`-corner, the intersection of all `n + 1` half-spaces is
nonempty, and the intersection of all `n + 1` complements is empty. -/
def IsOrientedSimplex {n : ℕ} (f : Fin (n + 1) → ROQ n) : Prop :=
  (∀ i, ROQ.IsRationalHalfSpace (f i)) ∧
    (∀ k : Fin (n + 1), IsNCorner (fun j : Fin n => f (k.succAbove j))) ∧
    Finset.univ.inf f ≠ ⊥ ∧
    Finset.univ.inf (fun i => (f i)ᶜ) = ⊥

/-- Characterization of `IsOrientedSimplex` by its defining conjuncts. -/
theorem isOrientedSimplex_iff {n : ℕ} (f : Fin (n + 1) → ROQ n) :
    IsOrientedSimplex f ↔
      (∀ i, ROQ.IsRationalHalfSpace (f i)) ∧
      (∀ k : Fin (n + 1), IsNCorner (fun j : Fin n => f (k.succAbove j))) ∧
      Finset.univ.inf f ≠ ⊥ ∧
      Finset.univ.inf (fun i => (f i)ᶜ) = ⊥ := by
  rfl

/-- First-order definability of `IsOrientedSimplex` in `Mⁿ`. -/
theorem spatialDef_isOrientedSimplex {n : ℕ} {α : Type*} (idx : Fin (n + 1) → α) :
    SpatialDef n (fun v : α → ROQ n => IsOrientedSimplex (fun i => v (idx i))) := by
  have h1 : SpatialDef n (fun v : α → ROQ n => ∀ i, ROQ.IsRationalHalfSpace (v (idx i))) :=
    spatialDef_forall_finite fun i => spatialDef_isRationalHalfSpace (idx i)
  have h2 : SpatialDef n (fun v : α → ROQ n =>
      ∀ k : Fin (n + 1), IsNCorner (fun j : Fin n => v (idx (k.succAbove j)))) :=
    spatialDef_forall_finite fun k => spatialDef_isNCorner (fun j => idx (k.succAbove j))
  have h3 : SpatialDef n (fun v : α → ROQ n => Finset.univ.inf (fun i => v (idx i)) ≠ ⊥) := by
    have h := (spatialDef_signedInf_ne_bot (n := n) (fun _ : Fin (n + 1) => true)).comp idx
    exact spatialDef_congr h (fun v => by simp [Function.comp_apply])
  have h4 : SpatialDef n (fun v : α → ROQ n =>
      Finset.univ.inf (fun i => (v (idx i))ᶜ) = ⊥) := by
    have h := (spatialDef_signedInf_ne_bot (n := n) (fun _ : Fin (n + 1) => false)).not.comp idx
    exact spatialDef_congr h (fun v => by simp [Function.comp_apply])
  exact h1.and (h2.and (h3.and h4))

/-- The standard simplex frame `stdSimplexFrame n` satisfies `IsOrientedSimplex`. -/
theorem isOrientedSimplex_stdSimplexFrame {n : ℕ} (hn : 1 ≤ n) :
    IsOrientedSimplex (stdSimplexFrame n hn) := by
  have hhs : ∀ i, ROQ.IsRationalHalfSpace (stdSimplexFrame n hn i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [stdSimplexFrame_last]; exact ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _
    · rw [stdSimplexFrame_castSucc]; exact ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _
  refine ⟨hhs, ?_, ?_, ?_⟩
  · intro k
    rw [isNCorner_iff]
    refine ⟨fun j => hhs (k.succAbove j), fun σ => ?_⟩
    rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_finset_inf]
    by_cases hk : k = Fin.last n
    · subst hk
      let p : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun j : Fin n => if σ j then 1 else -1)
      refine ⟨p, mem_iInter₂.mpr fun j _ => ?_⟩
      rw [Fin.succAbove_last, stdSimplexFrame_castSucc]
      by_cases hσ : σ j = true
      · simp only [hσ, ↓reduceIte, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff,
          Rat.cast_zero, ratDot_stdBasis]
        simp [p, hσ]
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_neg_left,
          Rat.cast_neg, Rat.cast_zero, ratDot_stdBasis]
        simp [p, hσ]
    · have hklt : k.1 < n :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hk (Fin.ext h))
      let k0 : Fin n := ⟨k.1, hklt⟩
      let jLast : Fin n := ⟨n - 1, by omega⟩
      have hlast_succ : k.succAbove jLast = Fin.last n := by
        ext
        simp only [Fin.succAbove, Fin.val_last]
        have hle : ¬ (jLast.castSucc < k) := by
          simp only [Fin.lt_def, Fin.val_castSucc, jLast]
          omega
        simp only [hle, ↓reduceIte, Fin.val_succ, jLast]
        omega
      let idxOf : Fin n → Fin n := fun l =>
        if h : l.1 < k.1 then l else ⟨l.1 - 1, by omega⟩
      let S : ℝ :=
        ∑ l ∈ Finset.univ.erase k0, (if σ (idxOf l) then (1 : ℝ) else -1)
      let val_k0 : ℝ := (if σ jLast then 0 else 2) - S
      let p : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun l : Fin n =>
          if l = k0 then val_k0
          else if σ (idxOf l) then 1 else -1)
      refine ⟨p, mem_iInter₂.mpr fun j _ => ?_⟩
      by_cases hj : j = jLast
      · subst hj
        rw [hlast_succ, stdSimplexFrame_last]
        have hsum : ∑ l : Fin n, p l = if σ jLast then 0 else 2 := by
          rw [← Finset.add_sum_erase Finset.univ (fun l => p l) (Finset.mem_univ k0)]
          have hpk0 : p k0 = val_k0 := by simp [p]
          have hrest : ∑ l ∈ Finset.univ.erase k0, p l = S := by
            refine Finset.sum_congr rfl fun l hl => ?_
            have hne : l ≠ k0 := Finset.ne_of_mem_erase hl
            simp [p, hne]
          rw [hpk0, hrest]
          dsimp [val_k0]
          ring
        by_cases hσ : σ jLast = true
        · simp only [hσ, ↓reduceIte, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff,
            Rat.cast_neg, Rat.cast_one, ratDot_neg_ones]
          rw [hsum, hσ]; simp
        · have hσ' : σ jLast = false := Bool.eq_false_iff.mpr hσ
          simp only [hσ', Bool.false_eq_true, ↓reduceIte, ROQ.rationalHalfSpace_compl,
            ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_neg_left,
            neg_neg, Rat.cast_one, ratDot_neg_ones]
          rw [hsum, hσ']; simp
      · have hsucc_lt : (k.succAbove j).1 < n := by
          have hne_last : k.succAbove j ≠ Fin.last n := fun heq =>
            hj (Fin.succAbove_right_injective (heq.trans hlast_succ.symm))
          have hlt := (k.succAbove j).isLt
          have hne' : (k.succAbove j).1 ≠ n := fun h => hne_last (Fin.ext h)
          omega
        let l0 : Fin n := ⟨(k.succAbove j).1, hsucc_lt⟩
        have hl0_eq : k.succAbove j = l0.castSucc := Fin.ext rfl
        have hl0_ne : l0 ≠ k0 := by
          intro h
          have h1 : (k.succAbove j).1 = k.1 := by simpa [l0, k0] using congrArg Fin.val h
          exact Fin.succAbove_ne k j (Fin.ext h1)
        have hidx : idxOf l0 = j := by
          ext
          dsimp only [idxOf]
          by_cases hlt : j.castSucc < k
          · have hval : (k.succAbove j).1 = j.1 := by simp [Fin.succAbove, hlt]
            have hlt' : l0.1 < k.1 := by
              have : j.1 < k.1 := hlt
              dsimp [l0]; omega
            simp only [hlt', ↓reduceDIte]
            exact hval
          · have hval : (k.succAbove j).1 = j.1 + 1 := by simp [Fin.succAbove, hlt]
            have hnotlt : ¬ (l0.1 < k.1) := by
              have : k.1 ≤ j.1 := Nat.le_of_not_lt hlt
              dsimp [l0]; omega
            simp only [hnotlt, ↓reduceDIte]
            dsimp [l0]; omega
        rw [hl0_eq, stdSimplexFrame_castSucc]
        have hpl0 : p l0 = if σ j then 1 else -1 := by
          simp [p, hl0_ne, hidx]
        by_cases hσ : σ j = true
        · simp only [hσ, ↓reduceIte, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff,
            Rat.cast_zero, ratDot_stdBasis]
          rw [hpl0, hσ]; simp
        · have hσ' : σ j = false := Bool.eq_false_iff.mpr hσ
          simp only [hσ', Bool.false_eq_true, ↓reduceIte, ROQ.rationalHalfSpace_compl,
            ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_neg_left,
            Rat.cast_neg, Rat.cast_zero, ratDot_stdBasis]
          rw [hpl0, hσ']; simp
  · rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_finset_inf]
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ) / ((n : ℝ) + 1))
    refine ⟨p, mem_iInter₂.mpr fun k _ => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [stdSimplexFrame_last, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff,
        ratDot_neg_ones]
      simp only [p, Rat.cast_neg, Rat.cast_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : (n : ℝ) * (1 / ((n : ℝ) + 1)) < 1 := by
        rw [mul_one_div, div_lt_one hpos]
        linarith
      linarith
    · rw [stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff,
        ratDot_stdBasis, Rat.cast_zero]
      dsimp [p]
      positivity
  · apply SetLike.coe_injective
    rw [ROQ.coe_finset_inf, ROQ.coe_bot]
    ext x
    simp only [mem_iInter, Finset.mem_univ, true_implies, mem_empty_iff_false, iff_false]
    intro hx
    have hneg : ∀ j : Fin n, x j < 0 := by
      intro j
      have hj := hx j.castSucc
      rw [stdSimplexFrame_castSucc, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
        mem_rationalHalfSpaceSet_iff, ratDot_neg_left, ratDot_stdBasis, Rat.cast_neg,
        Rat.cast_zero] at hj
      linarith
    have hlast := hx (Fin.last n)
    rw [stdSimplexFrame_last, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
      mem_rationalHalfSpaceSet_iff, ratDot_neg_left, ratDot_neg_ones, neg_neg,
      neg_neg, Rat.cast_one] at hlast
    have hsum_neg : ∑ j : Fin n, x j ≤ 0 := Finset.sum_nonpos fun j _ => (hneg j).le
    linarith

/-- Any rational affine equivalence preserves `IsOrientedSimplex`. -/
theorem isOrientedSimplex_mapROQ {n : ℕ} (τ : RatAffineEquiv n) {f : Fin (n + 1) → ROQ n}
    (hf : IsOrientedSimplex f) : IsOrientedSimplex (fun i => τ.mapROQ (f i)) := by
  have hdef := spatialDef_isOrientedSimplex (n := n) (id : Fin (n + 1) → Fin (n + 1))
  obtain ⟨φ, hφ⟩ := spatialDef_iff.mp hdef
  have h1 : φ.Realize f := (hφ f).mpr hf
  have h2 : φ.Realize (fun i => τ.mapROQ (f i)) := (τ.realize_formula φ f).mpr h1
  exact (hφ (fun i => τ.mapROQ (f i))).mp h2

/-- Every oriented rational `n`-simplex frame (`n ≥ 1`) is the image of `stdSimplexFrame n`
under a unique rational affine equivalence. -/
theorem existsUnique_ratAffine_of_isOrientedSimplex {n : ℕ} (hn : 1 ≤ n)
    {f : Fin (n + 1) → ROQ n} (hf : IsOrientedSimplex f) :
    ∃! τ : RatAffineEquiv n, ∀ i : Fin (n + 1), τ.mapROQ (stdSimplexFrame n hn i) = f i := by
  classical
  have hhs : ∀ i, ∃ (a : Fin n → ℚ) (ha : a ≠ 0) (c : ℚ), f i = ROQ.rationalHalfSpace a ha c :=
    fun i => ROQ.isRationalHalfSpace_iff.mp (hf.1 i)
  choose a ha c hfeq using hhs
  let A0 : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun i : Fin n => a i.castSucc)
  have hcor0 : IsNCorner (fun j : Fin n => f j.castSucc) := by
    have := hf.2.1 (Fin.last n)
    simpa only [Fin.succAbove_last] using this
  have hcor0' : IsNCorner (fun j : Fin n =>
      ROQ.rationalHalfSpace (a j.castSucc) (ha j.castSucc) (c j.castSucc)) := by
    simpa only [← hfeq] using hcor0
  have hdet0 : A0.det ≠ 0 := (isNCorner_iff_det_ne_zero (fun j => ha j.castSucc)
    (fun j => c j.castSucc)).mp hcor0'
  let τ1 : RatAffineEquiv n :=
    { mat := A0
      invMat := A0⁻¹
      inv_mul := Matrix.nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr hdet0)
      mul_inv := Matrix.mul_nonsing_inv A0 (isUnit_iff_ne_zero.mpr hdet0)
      trans := -(fun j => c j.castSucc) }
  have hτ1_coord : ∀ j : Fin n, τ1.mapROQ (f j.castSucc) = stdSimplexFrame n hn j.castSucc := by
    intro j
    apply SetLike.coe_injective
    rw [RatAffineEquiv.coe_mapROQ, hfeq j.castSucc, stdSimplexFrame_castSucc,
      ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_rationalHalfSpaceSet_iff] at hx ⊢
      rw [ratDot_stdBasis, RatAffineEquiv.toAffineEquiv_apply, Rat.cast_zero]
      rw [ratDot_eq_sum] at hx
      simp only [τ1, A0, Matrix.of_apply, Pi.neg_apply, Rat.cast_neg]
      linarith
    · intro hy
      rw [mem_rationalHalfSpaceSet_iff, ratDot_stdBasis, Rat.cast_zero] at hy
      refine ⟨τ1.toAffineEquiv.symm y, ?_, AffineEquiv.apply_symm_apply _ y⟩
      rw [mem_rationalHalfSpaceSet_iff, ratDot_eq_sum]
      have hval := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z j)
        (AffineEquiv.apply_symm_apply τ1.toAffineEquiv y)
      rw [RatAffineEquiv.toAffineEquiv_apply] at hval
      simp only [τ1, A0, Matrix.of_apply, Pi.neg_apply, Rat.cast_neg] at hval
      linarith
  have hτ1_simp : IsOrientedSimplex (fun i => τ1.mapROQ (f i)) := isOrientedSimplex_mapROQ τ1 hf
  obtain ⟨bNeg, hbNeg, dNeg, hlast_eq⟩ := ROQ.isRationalHalfSpace_iff.mp (hτ1_simp.1 (Fin.last n))
  dsimp only at hlast_eq
  let b : Fin n → ℚ := -bNeg
  let d : ℚ := -dNeg
  have hlast_mem : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ ((τ1.mapROQ (f (Fin.last n)) : ROQ n) : Set _) ↔ ratDot b y < (d : ℝ) := by
    intro y
    rw [hlast_eq, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff]
    simp only [b, d, ratDot_neg_left, Rat.cast_neg]
    constructor <;> intro h <;> linarith
  have hlast_compl_mem : ∀ y : EuclideanSpace ℝ (Fin n),
      y ∈ (((τ1.mapROQ (f (Fin.last n)))ᶜ : ROQ n) : Set _) ↔ (d : ℝ) < ratDot b y := by
    intro y
    rw [hlast_eq, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
      mem_rationalHalfSpaceSet_iff]
  have hcoord_mem : ∀ (j : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ ((τ1.mapROQ (f j.castSucc) : ROQ n) : Set _) ↔ 0 < y j := by
    intro j y
    rw [hτ1_coord j, stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace,
      mem_rationalHalfSpaceSet_iff, ratDot_stdBasis, Rat.cast_zero]
  have hcoord_compl_mem : ∀ (j : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      y ∈ (((τ1.mapROQ (f j.castSucc))ᶜ : ROQ n) : Set _) ↔ y j < 0 := by
    intro j y
    rw [hτ1_coord j, stdSimplexFrame_castSucc, ROQ.rationalHalfSpace_compl,
      ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_neg_left, ratDot_stdBasis,
      Rat.cast_neg, Rat.cast_zero]
    constructor <;> intro h <;> linarith
  -- Show every `b k ≠ 0` using the `n`-corner omitting `k.castSucc`.
  have hb_ne : ∀ k : Fin n, b k ≠ 0 := by
    intro k hbk
    have hcor_k := hτ1_simp.2.1 k.castSucc
    let jLast : Fin n := ⟨n - 1, by omega⟩
    have hlast_s : k.castSucc.succAbove jLast = Fin.last n := by
      ext; simp only [Fin.succAbove, Fin.val_last]
      have hle : ¬ (jLast.castSucc < k.castSucc) := by
        simp only [Fin.lt_def, Fin.val_castSucc, jLast]; omega
      simp only [hle, ↓reduceIte, Fin.val_succ, jLast]; omega
    have hvec_k : ∀ j : Fin n, ∃ (aj : Fin n → ℚ) (haj : aj ≠ 0) (cj : ℚ),
        τ1.mapROQ (f (k.castSucc.succAbove j)) = ROQ.rationalHalfSpace aj haj cj ∧ aj k = 0 := by
      intro j
      by_cases hj : j = jLast
      · subst hj
        rw [hlast_s]
        refine ⟨bNeg, hbNeg, dNeg, hlast_eq, ?_⟩
        have : -bNeg k = 0 := hbk
        linarith
      · have hne_last : k.castSucc.succAbove j ≠ Fin.last n := fun heq =>
          hj (Fin.succAbove_right_injective (heq.trans hlast_s.symm))
        have hlt : (k.castSucc.succAbove j).1 < n := by
          have := (k.castSucc.succAbove j).isLt
          have hne' : (k.castSucc.succAbove j).1 ≠ n := fun h => hne_last (Fin.ext h)
          omega
        let j0 : Fin n := ⟨(k.castSucc.succAbove j).1, hlt⟩
        have hj0_eq : k.castSucc.succAbove j = j0.castSucc := Fin.ext rfl
        have hj0_ne : j0 ≠ k := fun h =>
          Fin.succAbove_ne k.castSucc j (hj0_eq.trans (congrArg Fin.castSucc h))
        rw [hj0_eq, hτ1_coord j0, stdSimplexFrame_castSucc]
        refine ⟨_, _, _, rfl, ?_⟩
        have hne_val : k.1 ≠ j0.1 := fun h => hj0_ne (Fin.ext h.symm)
        simp [hne_val]
    choose aK haK cK heqK hzeroK using hvec_k
    have hcorK' : IsNCorner (fun j => ROQ.rationalHalfSpace (aK j) (haK j) (cK j)) := by
      simpa only [← heqK] using hcor_k
    have hdetK := (isNCorner_iff_det_ne_zero haK cK).mp hcorK'
    have hdet0' : (Matrix.of aK).det = 0 := Matrix.det_eq_zero_of_column_eq_zero k hzeroK
    exact hdetK hdet0'
  -- Show `b k > 0` for all `k` and `d > 0`.
  have hcomp_empty : ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin n, y j < 0) → ratDot b y ≤ (d : ℝ) := by
    intro y hy
    by_contra hgt
    have hgt' : (d : ℝ) < ratDot b y := not_le.mp hgt
    have hy_in : y ∈ ((Finset.univ.inf (fun i => (τ1.mapROQ (f i))ᶜ) : ROQ n) : Set _) := by
      rw [ROQ.coe_finset_inf]
      refine mem_iInter₂.mpr fun i _ => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (hlast_compl_mem y).mpr hgt'
      · exact (hcoord_compl_mem j y).mpr (hy j)
    rw [hτ1_simp.2.2.2, ROQ.coe_bot] at hy_in
    exact hy_in
  have hb_pos : ∀ k : Fin n, 0 < b k := by
    intro k
    rcases lt_or_gt_of_ne (hb_ne k) with hneg | hpos
    · exfalso
      let M : ℝ := ((|d| : ℚ) : ℝ) + (∑ j : Fin n, ((|b j| : ℚ) : ℝ)) + 1
      have hM_pos : 0 < M := by
        have h1 : (0 : ℝ) ≤ ((|d| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg d
        have h2 : (0 : ℝ) ≤ ∑ j : Fin n, ((|b j| : ℚ) : ℝ) :=
          Finset.sum_nonneg fun j _ => by exact_mod_cast abs_nonneg (b j)
        dsimp [M]; linarith
      have hbk_neg : (b k : ℝ) < 0 := by exact_mod_cast hneg
      let val : ℝ := -(M / (-(b k : ℝ)) + 1)
      let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun j : Fin n => if j = k then val else -1)
      have hy_neg : ∀ j : Fin n, y j < 0 := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          have hdiv : 0 < M / (-(b j : ℝ)) := div_pos hM_pos (by linarith)
          simp only [y, ↓reduceIte, val]; linarith
        · simp [y, hjk]
      have hle := hcomp_empty y hy_neg
      have hdot : ratDot b y = (b k : ℝ) * val + ∑ j ∈ Finset.univ.erase k, (b j : ℝ) * (-1) := by
        rw [ratDot_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        congr 1
        · simp [y]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ k := Finset.ne_of_mem_erase hj
          simp [y, hne]
      have hterm1 : M < (b k : ℝ) * val := by
        have hne : (b k : ℝ) ≠ 0 := hbk_neg.ne
        have hcalc : (b k : ℝ) * val = M - (b k : ℝ) := by
          dsimp [val]; field_simp [hne]; ring
        linarith
      have hsum_bound : -(∑ j : Fin n, ((|b j| : ℚ) : ℝ)) ≤
          ∑ j ∈ Finset.univ.erase k, (b j : ℝ) * (-1) := by
        have h1 : ∀ j ∈ Finset.univ.erase k, -((|b j| : ℚ) : ℝ) ≤ (b j : ℝ) * (-1) := by
          intro j _
          have := le_abs_self (b j : ℝ)
          push_cast; linarith
        calc -(∑ j : Fin n, ((|b j| : ℚ) : ℝ))
            = ∑ j : Fin n, -((|b j| : ℚ) : ℝ) := by rw [Finset.sum_neg_distrib]
          _ ≤ ∑ j ∈ Finset.univ.erase k, -((|b j| : ℚ) : ℝ) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
              have : 0 ≤ ((|b k| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg (b k)
              linarith
          _ ≤ ∑ j ∈ Finset.univ.erase k, (b j : ℝ) * (-1) := Finset.sum_le_sum h1
      have hd_bound : (d : ℝ) ≤ ((|d| : ℚ) : ℝ) := by exact_mod_cast le_abs_self d
      dsimp [M] at hterm1
      linarith
    · exact hpos
  have hd_pos : 0 < d := by
    have hne := hτ1_simp.2.2.1
    rw [ROQ.ne_bot_iff_nonempty, ROQ.coe_finset_inf] at hne
    obtain ⟨y, hy⟩ := hne
    have hy_pos : ∀ j : Fin n, 0 < y j := fun j =>
      (hcoord_mem j y).mp (mem_iInter₂.mp hy j.castSucc (Finset.mem_univ _))
    have hy_last : ratDot b y < (d : ℝ) :=
      (hlast_mem y).mp (mem_iInter₂.mp hy (Fin.last n) (Finset.mem_univ _))
    have hsum_pos : 0 < ratDot b y := by
      rw [ratDot_eq_sum]
      apply Finset.sum_pos
      · intro j _
        exact mul_pos (by exact_mod_cast hb_pos j) (hy_pos j)
      · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact_mod_cast (hsum_pos.trans hy_last)
  -- Positive diagonal scaling `τ2` sends `τ1(f)` to `stdSimplexFrame n hn`.
  let scale : Fin n → ℚ := fun j => b j / d
  have hscale_pos : ∀ j : Fin n, 0 < scale j := fun j => div_pos (hb_pos j) hd_pos
  let τ2 : RatAffineEquiv n :=
    { mat := Matrix.diagonal scale
      invMat := Matrix.diagonal (fun j => (scale j)⁻¹)
      inv_mul := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [(hscale_pos i).ne']
        · simp [hij]
      mul_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [(hscale_pos i).ne']
        · simp [hij]
      trans := 0 }
  have hτ2_apply : ∀ (y : EuclideanSpace ℝ (Fin n)) (j : Fin n),
      τ2.toAffineEquiv y j = (scale j : ℝ) * y j := by
    intro y j
    rw [RatAffineEquiv.toAffineEquiv_apply]
    simp only [τ2, Matrix.diagonal_apply, Pi.zero_apply, Rat.cast_zero, add_zero]
    have hterm : ∀ l : Fin n, ((if j = l then scale j else 0 : ℚ) : ℝ) * y l =
        if l = j then (scale j : ℝ) * y l else 0 := by
      intro l; by_cases hlj : l = j
      · subst hlj; simp
      · have hjl : j ≠ l := Ne.symm hlj; simp [hlj, hjl]
    simp [hterm]
  let τ : RatAffineEquiv n := (τ1.comp τ2).symm
  have hτ_maps : ∀ i : Fin (n + 1), τ.mapROQ (stdSimplexFrame n hn i) = f i := by
    have hfwd : ∀ i : Fin (n + 1), (τ1.comp τ2).mapROQ (f i) = stdSimplexFrame n hn i := by
      intro i
      rw [RatAffineEquiv.comp_mapROQ]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, stdSimplexFrame_last, ROQ.coe_rationalHalfSpace]
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy' : ratDot b y < (d : ℝ) := (hlast_mem y).mp hy
          rw [mem_rationalHalfSpaceSet_iff, ratDot_neg_ones, Rat.cast_neg, Rat.cast_one]
          have hsum_eq : ∑ j : Fin n, τ2.toAffineEquiv y j = ratDot b y / (d : ℝ) := by
            rw [ratDot_eq_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hτ2_apply y j]
            simp only [scale, Rat.cast_div]
            ring
          rw [hsum_eq]
          have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          have : ratDot b y / (d : ℝ) < 1 := (div_lt_one hdR).mpr hy'
          linarith
        · intro hz
          rw [mem_rationalHalfSpaceSet_iff, ratDot_neg_ones, Rat.cast_neg, Rat.cast_one] at hz
          refine ⟨τ2.toAffineEquiv.symm z, ?_, AffineEquiv.apply_symm_apply _ z⟩
          rw [hlast_mem, ratDot_eq_sum]
          have hval : ∀ j : Fin n,
              (b j : ℝ) * τ2.toAffineEquiv.symm z j = (d : ℝ) * z j := by
            intro j
            have hzj := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w j)
              (AffineEquiv.apply_symm_apply τ2.toAffineEquiv z)
            rw [hτ2_apply] at hzj
            simp only [scale, Rat.cast_div] at hzj
            have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
            rw [← hzj]; field_simp [hdR]
          simp_rw [hval, ← Finset.mul_sum]
          have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          nlinarith
      · apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace]
        ext z
        have hscaleR : (0 : ℝ) < (scale j : ℝ) := by exact_mod_cast hscale_pos j
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy' : 0 < y j := (hcoord_mem j y).mp hy
          rw [mem_rationalHalfSpaceSet_iff, ratDot_stdBasis, Rat.cast_zero, hτ2_apply]
          exact mul_pos hscaleR hy'
        · intro hz
          rw [mem_rationalHalfSpaceSet_iff, ratDot_stdBasis, Rat.cast_zero] at hz
          refine ⟨τ2.toAffineEquiv.symm z, ?_, AffineEquiv.apply_symm_apply _ z⟩
          rw [hcoord_mem j]
          have hzj := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w j)
            (AffineEquiv.apply_symm_apply τ2.toAffineEquiv z)
          rw [hτ2_apply] at hzj
          nlinarith
    intro i
    dsimp [τ]
    rw [← hfwd i, RatAffineEquiv.mapROQ_symm_apply]
  refine ⟨τ, hτ_maps, ?_⟩
  -- Uniqueness: any two `RatAffineEquiv` mapping `stdSimplexFrame n` to `f` agree on the `n + 1`
  -- simplex vertices `0, e_0, ..., e_{n-1}`, hence have the same matrix and translation.
  intro τ' hτ'
  let σ : RatAffineEquiv n := τ'.comp τ.symm
  have hσ_fix : ∀ i : Fin (n + 1), σ.mapROQ (stdSimplexFrame n hn i) = stdSimplexFrame n hn i := by
    intro i
    dsimp only [σ]
    rw [RatAffineEquiv.comp_mapROQ, hτ' i, ← hτ_maps i, RatAffineEquiv.mapROQ_symm_apply]
  have hσ_front : ∀ (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ frontier ((stdSimplexFrame n hn i : ROQ n) : Set _) →
      σ.toAffineEquiv x ∈ frontier ((stdSimplexFrame n hn i : ROQ n) : Set _) := by
    intro i x hx
    have hfr := σ.toHomeomorph.image_frontier ((stdSimplexFrame n hn i : ROQ n) : Set _)
    have himg : σ.toHomeomorph '' ((stdSimplexFrame n hn i : ROQ n) : Set _) =
        ((stdSimplexFrame n hn i : ROQ n) : Set _) := by
      simpa only [RatAffineEquiv.coe_toHomeomorph, ← RatAffineEquiv.coe_mapROQ] using
        congrArg (fun r : ROQ n => (r : Set (EuclideanSpace ℝ (Fin n)))) (hσ_fix i)
    rw [himg] at hfr
    rw [← hfr]
    exact ⟨x, hx, σ.toHomeomorph_apply x⟩
  have hne_basis : ∀ j : Fin n, (fun l : Fin n => if l.1 = j.1 then (1 : ℚ) else 0) ≠ 0 :=
    fun j h0 => by have := congrFun h0 j; simp at this
  have hne_neg1 : (fun _ : Fin n => (-1 : ℚ)) ≠ 0 :=
    fun h0 => by have := congrFun h0 ⟨0, hn⟩; simp at this
  have hσ_zero : σ.toAffineEquiv 0 = 0 := by
    ext j
    have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        frontier ((stdSimplexFrame n hn j.castSucc : ROQ n) : Set _) := by
      rw [stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace,
        frontier_rationalHalfSpaceSet (hne_basis j) 0, mem_rationalHyperplane_iff, ratDot_zero,
        Rat.cast_zero]
    have hmem' := hσ_front j.castSucc 0 hmem
    rw [stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace,
      frontier_rationalHalfSpaceSet (hne_basis j) 0, mem_rationalHyperplane_iff, ratDot_stdBasis,
      Rat.cast_zero] at hmem'
    simpa using hmem'
  have hσ_trans : σ.trans = 0 := by
    funext j
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z j) hσ_zero
    rw [RatAffineEquiv.toAffineEquiv_apply] at h0
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h0
    exact_mod_cast h0
  have hσ_basis : ∀ k : Fin n, σ.toAffineEquiv (ratPoint (fun l => if l = k then 1 else 0)) =
      ratPoint (fun l => if l = k then 1 else 0) := by
    intro k
    let ek : EuclideanSpace ℝ (Fin n) := ratPoint (fun l => if l = k then 1 else 0)
    have hzero_j : ∀ j : Fin n, j ≠ k → σ.toAffineEquiv ek j = 0 := by
      intro j hjk
      have hmem : ek ∈ frontier ((stdSimplexFrame n hn j.castSucc : ROQ n) : Set _) := by
        rw [stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace,
          frontier_rationalHalfSpaceSet (hne_basis j) 0, mem_rationalHyperplane_iff,
          ratDot_stdBasis, Rat.cast_zero]
        simp [ek, hjk]
      have hmem' := hσ_front j.castSucc ek hmem
      rw [stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace,
        frontier_rationalHalfSpaceSet (hne_basis j) 0, mem_rationalHyperplane_iff,
        ratDot_stdBasis, Rat.cast_zero] at hmem'
      exact hmem'
    have hlast_mem' : ek ∈ frontier ((stdSimplexFrame n hn (Fin.last n) : ROQ n) : Set _) := by
      rw [stdSimplexFrame_last, ROQ.coe_rationalHalfSpace,
        frontier_rationalHalfSpaceSet hne_neg1 (-1), mem_rationalHyperplane_iff, ratDot_neg_ones,
        Rat.cast_neg, Rat.cast_one]
      have hterm : ∀ l : Fin n, ek l = if l = k then 1 else 0 := by
        intro l; simp only [ek, ratPoint_apply]; by_cases h : l = k <;> simp [h]
      simp [hterm]
    have hlast_img := hσ_front (Fin.last n) ek hlast_mem'
    rw [stdSimplexFrame_last, ROQ.coe_rationalHalfSpace,
      frontier_rationalHalfSpaceSet hne_neg1 (-1), mem_rationalHyperplane_iff, ratDot_neg_ones,
      Rat.cast_neg, Rat.cast_one] at hlast_img
    have hsum1 : ∑ l : Fin n, σ.toAffineEquiv ek l = 1 := by linarith
    have hkk : σ.toAffineEquiv ek k = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum1
      have hrest : ∑ l ∈ Finset.univ.erase k, σ.toAffineEquiv ek l = 0 :=
        Finset.sum_eq_zero fun l hl => hzero_j l (Finset.ne_of_mem_erase hl)
      linarith
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [ek, hkk]
    · simp [ek, hjk, hzero_j j hjk]
  have hσ_mat : σ.mat = 1 := by
    ext i j
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) (hσ_basis j)
    rw [RatAffineEquiv.toAffineEquiv_apply, hσ_trans] at h
    simp only [Pi.zero_apply, Rat.cast_zero, add_zero, ratPoint_apply] at h
    have hsum : (∑ l : Fin n, (σ.mat i l : ℝ) * (((if l = j then (1 : ℚ) else 0) : ℚ) : ℝ)) =
        (σ.mat i j : ℝ) :=
      (Finset.sum_eq_single j (fun l _ hlj => by simp [hlj])
        (fun hm => (hm (Finset.mem_univ j)).elim)).trans (by simp)
    rw [hsum] at h
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      have h' : (σ.mat i i : ℝ) = ((1 : ℚ) : ℝ) := by simpa using h
      exact_mod_cast h'
    · rw [Matrix.one_apply_ne hij]
      have h' : (σ.mat i j : ℝ) = ((0 : ℚ) : ℝ) := by simpa [hij] using h
      exact_mod_cast h'
  have hmat_eq : τ'.mat = τ.mat := by
    have h1 : τ.invMat * τ'.mat = 1 := by
      simpa only [σ, RatAffineEquiv.comp_mat, RatAffineEquiv.symm_mat] using hσ_mat
    calc τ'.mat = (τ.mat * τ.invMat) * τ'.mat := by rw [τ.mul_inv, Matrix.one_mul]
      _ = τ.mat * (τ.invMat * τ'.mat) := Matrix.mul_assoc _ _ _
      _ = τ.mat := by rw [h1, Matrix.mul_one]
  have hinv_eq : τ'.invMat = τ.invMat := by
    calc τ'.invMat = τ'.invMat * (τ.mat * τ.invMat) := by rw [τ.mul_inv, Matrix.mul_one]
      _ = (τ'.invMat * τ'.mat) * τ.invMat := by rw [hmat_eq, Matrix.mul_assoc]
      _ = τ.invMat := by rw [τ'.inv_mul, Matrix.one_mul]
  have htrans_eq : τ'.trans = τ.trans := by
    have h1 : τ.invMat.mulVec τ'.trans + -(τ.invMat.mulVec τ.trans) = 0 := by
      simpa only [σ, RatAffineEquiv.comp_trans, RatAffineEquiv.symm_mat,
        RatAffineEquiv.symm_trans] using hσ_trans
    have h2 : τ.invMat.mulVec (τ'.trans - τ.trans) = 0 := by
      rw [Matrix.mulVec_sub]
      simpa [sub_eq_add_neg] using h1
    have h3 : τ.mat.mulVec (τ.invMat.mulVec (τ'.trans - τ.trans)) = 0 := by
      rw [h2, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, τ.mul_inv, Matrix.one_mulVec] at h3
    exact sub_eq_zero.mp h3
  exact RatAffineEquiv.ext hmat_eq hinv_eq htrans_eq

end OrientedSimplex

end Papers.arxiv_2603_16308
