module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vuong Bui, Hamid Reza Daneshpajouh, Roman
   Karasev, "The mapping index through the lens of the cross-index", arXiv:2605.12909,
   https://arxiv.org/abs/2605.12909. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12909.Defs
public import Papers.arxiv_2605_12909.HeightCompactness
import Mathlib.Analysis.Convex.PathConnected

/-!
# The Three-Level Gap Poset and Its Simplicial Retraction (`arXiv:2605.12909`)

This module formalizes the `6|G|`-element three-level `G`-poset `P_G` (Example 3.3), its exact
cross-index `xind G P_G = 2` (Lemma 3.4), its `1`-dimensional equivariant retraction and exact
topological index `topInd G (orderComplex P_G) = 1` (Lemma 3.5), and path-connectedness of
connected geometric realizations from Section 3.2 of Vuong Bui, Hamid Reza Daneshpajouh, and
Roman Karasev, *"The mapping index through the lens of the cross-index"* (`arXiv:2605.12909v1`),
under standard Lean axioms.

## Main declarations

* `ExampleGapPoset`, `ExampleGapPoset.Lt`, `isFreeAction_exampleGapPoset`,
  `posetHeight_exampleGapPoset`: the three-level `G`-poset `G × Fin 6` twisted by `gStar : G`,
  together with freeness of its `G`-action and height `posetHeight = 2`.
* `xind_exampleGapPoset`: `xind G (ExampleGapPoset G gStar) = 2` whenever `gStar ≠ 1`.
* `gapSubcomplex`, `dimension_gapSubcomplex_le`, `isFreeAction_gapSubcomplex_face`,
  `exampleGapOrderComplexRetraction`, `topInd_exampleGapPoset`: explicit continuous
  `G`-equivariant retraction of `|(orderComplex (ExampleGapPoset G gStar))|` onto the
  `1`-dimensional subcomplex omitting simplices spanning levels `0` and `2`, yielding
  `topInd G (orderComplex (ExampleGapPoset G gStar)) = 1` for discrete groups `G`.
* `pathConnectedSpace_realization_of_connectedSpace`,
  `pathConnectedSpace_orderComplex_exampleGapPoset`,
  `pathConnectedSpace_orderComplex_crossTarget`: path-connectedness of connected simplicial
  realizations and of `Δ(ExampleGapPoset G gStar)` and `Δ(CrossTarget G (k + 1))`.

## Source correspondence

* `stabilmain.tex` Section 3.2, Example 3.3 (`ex:21`, lines 511–602): `ExampleGapPoset`,
  `ExampleGapPoset.Lt`, `isFreeAction_exampleGapPoset`, `posetHeight_exampleGapPoset`.
* `stabilmain.tex` Section 3.2, Lemma 3.4 (`lem: Xind P_G=2`, lines 604–615):
  `xind_exampleGapPoset`.
* `stabilmain.tex` Section 3.2, Lemma 3.5 (`lem: ind P_G=1`, lines 617–660): `gapSubcomplex`,
  `dimension_gapSubcomplex_le`, `exampleGapOrderComplexRetraction`, `topInd_exampleGapPoset`.
* `stabilmain.tex` Section 3.2 (lines 668, 705, 715–721):
  `pathConnectedSpace_realization_of_connectedSpace`,
  `pathConnectedSpace_orderComplex_exampleGapPoset`,
  `pathConnectedSpace_orderComplex_crossTarget`.

## Formalization Notes

None in Example 3.3, Lemma 3.4, or Lemma 3.5 (note that Lemma 3.4 and Lemma 3.5 hold for every
discrete group `G` and every `gStar ≠ 1`, without any torsion or finiteness hypothesis on `G`).
-/

public section

namespace Papers.arxiv_2605_12909

open Convexity
open TauCeti.SetLike (Face)
open TauCeti.AbstractSimplicialComplex (orderComplex)

universe u

/-! ### Three-level gap poset `ExampleGapPoset G gStar` -/

/-- Three-level `G`-poset carrier with elements `(sign, idx)` in `G × Fin 6`, parameterized by a
group element `gStar : G` twisting one middle-level comparability relation. -/
@[ext]
structure ExampleGapPoset (G : Type u) (_gStar : G) where
  /-- Group coordinate in `G`. -/
  sign : G
  /-- Vertex index `0..5` partitioned into levels `{0, 1}`, `{2, 3}`, and `{4, 5}`. -/
  idx : Fin 6

/-- Strict comparability relation on `ExampleGapPoset G gStar` across the three levels `{0, 1}`,
`{2, 3}`, and `{4, 5}`, twisting `(g, 0) < (g * gStar, 3)`. -/
def ExampleGapPoset.Lt {G : Type u} [Mul G] (gStar : G) (x y : ExampleGapPoset G gStar) : Prop :=
  (x.idx = 0 ∧ y.idx = 2 ∧ y.sign = x.sign) ∨
  (x.idx = 0 ∧ y.idx = 3 ∧ y.sign = x.sign * gStar) ∨
  (x.idx = 1 ∧ y.idx = 2 ∧ y.sign = x.sign) ∨
  (x.idx = 1 ∧ y.idx = 3 ∧ y.sign = x.sign) ∨
  (x.idx = 2 ∧ y.idx = 4) ∨
  (x.idx = 3 ∧ y.idx = 5) ∨
  ((x.idx = 0 ∨ x.idx = 1) ∧ (y.idx = 4 ∨ y.idx = 5))

/-- Unfolded characterization of `ExampleGapPoset.Lt`. -/
theorem ExampleGapPoset.lt_def {G : Type u} [Mul G] (gStar : G) (x y : ExampleGapPoset G gStar) :
    ExampleGapPoset.Lt gStar x y ↔
      (x.idx = 0 ∧ y.idx = 2 ∧ y.sign = x.sign) ∨
      (x.idx = 0 ∧ y.idx = 3 ∧ y.sign = x.sign * gStar) ∨
      (x.idx = 1 ∧ y.idx = 2 ∧ y.sign = x.sign) ∨
      (x.idx = 1 ∧ y.idx = 3 ∧ y.sign = x.sign) ∨
      (x.idx = 2 ∧ y.idx = 4) ∨
      (x.idx = 3 ∧ y.idx = 5) ∨
      ((x.idx = 0 ∨ x.idx = 1) ∧ (y.idx = 4 ∨ y.idx = 5)) :=
  Iff.rfl

private def gapLevel {G : Type u} {gStar : G} (x : ExampleGapPoset G gStar) : ℕ :=
  if x.idx.1 < 2 then 0 else if x.idx.1 < 4 then 1 else 2

private lemma gapLevel_eq_zero_of_lt_two {G : Type u} {gStar : G} {x : ExampleGapPoset G gStar}
    (h : x.idx.1 < 2) : gapLevel x = 0 := by
  simp [gapLevel, h]

private lemma gapLevel_eq_two_of_four_le {G : Type u} {gStar : G} {x : ExampleGapPoset G gStar}
    (h : 4 ≤ x.idx.1) : gapLevel x = 2 := by
  have h1 : ¬ x.idx.1 < 2 := by omega
  have h2 : ¬ x.idx.1 < 4 := by omega
  simp [gapLevel, h1, h2]

private lemma gapLevel_le_two {G : Type u} {gStar : G} (x : ExampleGapPoset G gStar) :
    gapLevel x ≤ 2 := by
  dsimp only [gapLevel]; split_ifs <;> omega

private lemma gapLevel_lt_of_lt {G : Type u} [Mul G] {gStar : G}
    {x y : ExampleGapPoset G gStar} (h : ExampleGapPoset.Lt gStar x y) :
    gapLevel x < gapLevel y := by
  dsimp only [gapLevel]
  rcases h with ⟨h0, h2, _⟩ | ⟨h0, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h3, _⟩ |
    ⟨h2, h4⟩ | ⟨h3, h5⟩ | ⟨hx, hy⟩
  · simp [h0, h2]
  · simp [h0, h3]
  · simp [h1, h2]
  · simp [h1, h3]
  · simp [h2, h4]
  · simp [h3, h5]
  · rcases hx with h | h <;> rcases hy with k | k <;> simp [h, k]

private lemma exampleGapPoset_idx_lt_of_lt {G : Type u} [Mul G] {gStar : G}
    {x y : ExampleGapPoset G gStar} (h : ExampleGapPoset.Lt gStar x y) :
    x.idx.1 < y.idx.1 := by
  rcases h with ⟨h0, h2, _⟩ | ⟨h0, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h3, _⟩ |
    ⟨h2, h4⟩ | ⟨h3, h5⟩ | ⟨hx, hy⟩
  · simp [h0, h2]
  · simp [h0, h3]
  · simp [h1, h2]
  · simp [h1, h3]
  · simp [h2, h4]
  · simp [h3, h5]
  · rcases hx with h | h <;> rcases hy with k | k <;> simp [h, k]

private lemma exampleGapPoset_lt_trans {G : Type u} [Mul G] {gStar : G}
    {x y z : ExampleGapPoset G gStar}
    (hxy : ExampleGapPoset.Lt gStar x y) (hyz : ExampleGapPoset.Lt gStar y z) :
    ExampleGapPoset.Lt gStar x z := by
  have h1 := gapLevel_lt_of_lt hxy
  have h2 := gapLevel_lt_of_lt hyz
  have h3 := gapLevel_le_two z
  have hx0 : gapLevel x = 0 := by omega
  have hz2 : gapLevel z = 2 := by omega
  have hxlt : x.idx.1 < 2 := by
    by_contra hge
    have : 1 ≤ gapLevel x := by dsimp only [gapLevel]; split_ifs <;> omega
    omega
  have hzge : 4 ≤ z.idx.1 := by
    by_contra hlt
    have : gapLevel z ≤ 1 := by dsimp only [gapLevel]; split_ifs <;> omega
    omega
  have hx : x.idx = 0 ∨ x.idx = 1 := by
    have h01 : x.idx.1 = 0 ∨ x.idx.1 = 1 := by omega
    rcases h01 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hz : z.idx = 4 ∨ z.idx = 5 := by
    have h45 : z.idx.1 = 4 ∨ z.idx.1 = 5 := by have := z.idx.isLt; omega
    rcases h45 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hz⟩)))))

/-- `Fintype` structure on `ExampleGapPoset G gStar` for finite groups `G`. -/
instance instFintypeExampleGapPoset (G : Type u) [Fintype G] (gStar : G) :
    Fintype (ExampleGapPoset G gStar) :=
  Fintype.ofEquiv (G × Fin 6)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.sign, x.idx)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `Finite` instance on `ExampleGapPoset G gStar` when `G` is finite. -/
instance instFiniteExampleGapPoset (G : Type u) [Finite G] (gStar : G) :
    Finite (ExampleGapPoset G gStar) :=
  Finite.of_equiv (G × Fin 6)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.sign, x.idx)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `Nonempty` instance on `ExampleGapPoset G gStar` when `G` is nonempty. -/
instance instNonemptyExampleGapPoset (G : Type u) [Nonempty G] (gStar : G) :
    Nonempty (ExampleGapPoset G gStar) :=
  ⟨⟨Classical.arbitrary G, 0⟩⟩

/-- Partial order on `ExampleGapPoset G gStar` whose strict part is `ExampleGapPoset.Lt gStar`. -/
instance instPartialOrderExampleGapPoset (G : Type u) [Mul G] (gStar : G) :
    PartialOrder (ExampleGapPoset G gStar) where
  le x y := x = y ∨ ExampleGapPoset.Lt gStar x y
  lt := ExampleGapPoset.Lt gStar
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (exampleGapPoset_lt_trans hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact False.elim (lt_asymm (exampleGapPoset_idx_lt_of_lt hxy)
          (exampleGapPoset_idx_lt_of_lt hyx))
  lt_iff_le_not_ge x y := by
    refine ⟨fun hlt ↦ ⟨Or.inr hlt, ?_⟩, fun ⟨hle, hnge⟩ ↦ ?_⟩
    · rintro (rfl | hgt)
      · exact lt_irrefl _ (exampleGapPoset_idx_lt_of_lt hlt)
      · exact lt_asymm (exampleGapPoset_idx_lt_of_lt hlt) (exampleGapPoset_idx_lt_of_lt hgt)
    · rcases hle with rfl | hlt
      · exact False.elim (hnge (Or.inl rfl))
      · exact hlt

@[simp]
theorem ExampleGapPoset.lt_iff {G : Type u} [Mul G] {gStar : G}
    {x y : ExampleGapPoset G gStar} :
    x < y ↔ ExampleGapPoset.Lt gStar x y :=
  Iff.rfl

/-- Characterization of `≤` on `ExampleGapPoset G gStar`. -/
theorem ExampleGapPoset.le_iff {G : Type u} [Mul G] {gStar : G}
    {x y : ExampleGapPoset G gStar} :
    x ≤ y ↔ x = y ∨ ExampleGapPoset.Lt gStar x y :=
  Iff.rfl

/-- Left scalar action of `G` on `ExampleGapPoset G gStar` by acting on the `sign` coordinate. -/
instance instSMulExampleGapPoset (G : Type u) (gStar : G) [SMul G G] :
    SMul G (ExampleGapPoset G gStar) where
  smul g x := ⟨g • x.sign, x.idx⟩

@[simp]
theorem ExampleGapPoset.smul_sign {G : Type u} {gStar : G} [SMul G G]
    (g : G) (x : ExampleGapPoset G gStar) :
    (g • x).sign = g • x.sign :=
  rfl

@[simp]
theorem ExampleGapPoset.smul_idx {G : Type u} {gStar : G} [SMul G G]
    (g : G) (x : ExampleGapPoset G gStar) :
    (g • x).idx = x.idx :=
  rfl

/-- Left `MulAction` of a monoid `G` on `ExampleGapPoset G gStar`. -/
instance instMulActionExampleGapPoset (G : Type u) (gStar : G) [Monoid G] :
    MulAction G (ExampleGapPoset G gStar) where
  one_smul x := by ext <;> simp
  mul_smul g h x := by ext <;> simp [mul_assoc]

/-- Order-preservation of the left `G`-action on `ExampleGapPoset G gStar`. -/
instance instCovariantLEExampleGapPoset (G : Type u) (gStar : G) [Monoid G] :
    CovariantClass G (ExampleGapPoset G gStar) (· • ·) (· ≤ ·) where
  elim g x y hxy := by
    rcases hxy with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases hlt with ⟨h0, h2, hsign⟩ | ⟨h0, h3, hsign⟩ | ⟨h1, h2, hsign⟩ | ⟨h1, h3, hsign⟩ |
        ⟨h2, h4⟩ | ⟨h3, h5⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨h0, h2, by simp [hsign]⟩
      · exact Or.inr (Or.inl ⟨h0, h3, by simp [hsign, mul_assoc]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by simp [hsign]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, by simp [hsign]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h5⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩)))))

/-- For any group `G`, the left action of `G` on `ExampleGapPoset G gStar` is free. -/
theorem isFreeAction_exampleGapPoset (G : Type u) [Group G] (gStar : G) :
    IsFreeAction G (ExampleGapPoset G gStar) := fun _ x hgx ↦
  mul_right_cancel ((congrArg ExampleGapPoset.sign hgx).trans (one_mul x.sign).symm)

private lemma gapLevel_strictMono_lt {G : Type u} [Mul G] {gStar : G}
    {x y : ExampleGapPoset G gStar} (h : x < y) : gapLevel x < gapLevel y :=
  gapLevel_lt_of_lt h

private lemma gapLevel_ge_of_ltSeries {G : Type u} [Mul G] {gStar : G}
    (s : LTSeries (ExampleGapPoset G gStar)) (k : ℕ) (hk : k < s.length + 1) :
    k ≤ gapLevel (s ⟨k, hk⟩) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hk' : k < s.length + 1 := Nat.lt_of_succ_lt hk
      have hlt : s ⟨k, hk'⟩ < s ⟨k + 1, hk⟩ :=
        s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt ((ih hk').trans_lt (gapLevel_strictMono_lt hlt))

/-- For any group `G` and `gStar : G`, the poset height of `ExampleGapPoset G gStar` is `2`. -/
@[simp]
theorem posetHeight_exampleGapPoset (G : Type u) [Group G] (gStar : G) :
    posetHeight (ExampleGapPoset G gStar) = 2 := by
  refine le_antisymm (posetHeight_le_iff.mpr fun s ↦ ?_) ?_
  · have hle := gapLevel_ge_of_ltSeries s s.length (Nat.lt_succ_self s.length)
    exact Nat.cast_le.mpr (hle.trans (gapLevel_le_two _))
  · let f : Fin 3 → ExampleGapPoset G gStar := ![⟨1, 0⟩, ⟨1, 2⟩, ⟨1, 4⟩]
    have hf : StrictMono f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact False.elim (lt_irrefl _ hij)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)))))
      · exact False.elim (Nat.not_lt_zero _ hij)
      · exact False.elim (lt_irrefl _ hij)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact False.elim (Nat.not_lt_zero _ hij)
      · exact absurd hij (by decide)
      · exact False.elim (lt_irrefl _ hij)
    let s : LTSeries (ExampleGapPoset G gStar) := LTSeries.mk 2 f hf
    exact length_le_posetHeight s

/-! ### Exact cross-index of `ExampleGapPoset G gStar` -/

private lemma fin2_eq_zero_or_eq_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma crossTarget_fin2_eq_of_le_zero {G : Type u}
    {a b : CrossTarget G 1} (hab : a ≤ b) (hb : b.val = 0) : a = b := by
  refine CrossTarget.eq_of_le_of_val_eq hab ?_
  have hle : a.val ≤ 0 := hb ▸ CrossTarget.val_mono hab
  exact (Fin.le_zero_iff.mp hle).trans hb.symm

private lemma crossTarget_fin2_eq_of_one_le {G : Type u}
    {a b : CrossTarget G 1} (hab : a ≤ b) (ha : a.val = 1) : a = b := by
  refine CrossTarget.eq_of_le_of_val_eq hab ?_
  have hle : (1 : Fin 2) ≤ b.val := ha ▸ CrossTarget.val_mono hab
  rcases fin2_eq_zero_or_eq_one b.val with hb0 | hb1
  · rw [hb0] at hle
    exact absurd hle (by decide)
  · exact ha.trans hb1.symm

/-- For every group `G` and every non-identity element `gStar ≠ 1`, the cross-index of
`ExampleGapPoset G gStar` equals `2`. -/
theorem xind_exampleGapPoset {G : Type u} [Group G] {gStar : G} (hg : gStar ≠ 1) :
    xind G (ExampleGapPoset G gStar) = 2 := by
  refine le_antisymm
    (xind_le_natCast_of_posetHeight_le (isFreeAction_exampleGapPoset G gStar)
      (posetHeight_exampleGapPoset G gStar).le) ?_
  by_contra! hlt
  have hle1 : xind G (ExampleGapPoset G gStar) ≤ (1 : ℕ∞) :=
    (ENat.lt_add_one_iff (ENat.natCast_ne_top 1)).mp hlt
  obtain ⟨ψ⟩ := (xind_le_natCast_iff 1).mp hle1
  have hsmul_val : ∀ (g : G) (i : Fin 6), (ψ ⟨g, i⟩).val = (ψ ⟨1, i⟩).val := fun g i ↦ by
    have hpt : (⟨g, i⟩ : ExampleGapPoset G gStar) = g • ⟨1, i⟩ := by ext <;> simp
    rw [hpt, ψ.map_smul, CrossTarget.smul_val]
  by_cases h2 : (ψ ⟨1, 2⟩).val = 0 ∧ (ψ ⟨1, 3⟩).val = 0
  · have h2g : (ψ ⟨gStar, 2⟩).val = 0 := (hsmul_val gStar 2).trans h2.1
    have h3g : (ψ ⟨gStar, 3⟩).val = 0 := (hsmul_val gStar 3).trans h2.2
    have h02 : (⟨gStar, 0⟩ : ExampleGapPoset G gStar) ≤ ⟨gStar, 2⟩ :=
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    have h12 : (⟨gStar, 1⟩ : ExampleGapPoset G gStar) ≤ ⟨gStar, 2⟩ :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have h13 : (⟨gStar, 1⟩ : ExampleGapPoset G gStar) ≤ ⟨gStar, 3⟩ :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    have h03 : (⟨1, 0⟩ : ExampleGapPoset G gStar) ≤ ⟨gStar, 3⟩ :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (one_mul gStar).symm⟩))
    have e02 : ψ ⟨gStar, 0⟩ = ψ ⟨gStar, 2⟩ := crossTarget_fin2_eq_of_le_zero (ψ.monotone h02) h2g
    have e12 : ψ ⟨gStar, 1⟩ = ψ ⟨gStar, 2⟩ := crossTarget_fin2_eq_of_le_zero (ψ.monotone h12) h2g
    have e13 : ψ ⟨gStar, 1⟩ = ψ ⟨gStar, 3⟩ := crossTarget_fin2_eq_of_le_zero (ψ.monotone h13) h3g
    have e03 : ψ ⟨1, 0⟩ = ψ ⟨gStar, 3⟩ := crossTarget_fin2_eq_of_le_zero (ψ.monotone h03) h3g
    have hfix : gStar • ψ ⟨1, 0⟩ = ψ ⟨1, 0⟩ := by
      have hpt : gStar • (⟨1, 0⟩ : ExampleGapPoset G gStar) = ⟨gStar, 0⟩ := by ext <;> simp
      rw [← ψ.map_smul, hpt, e02, ← e12, e13, ← e03]
    exact hg (isFreeAction_crossTarget G 1 hfix)
  · have hcases : (ψ ⟨1, 2⟩).val = 1 ∨ (ψ ⟨1, 3⟩).val = 1 := by
      rcases fin2_eq_zero_or_eq_one (ψ ⟨1, 2⟩).val with h2z | h2o
      · rcases fin2_eq_zero_or_eq_one (ψ ⟨1, 3⟩).val with h3z | h3o
        · exact False.elim (h2 ⟨h2z, h3z⟩)
        · exact Or.inr h3o
      · exact Or.inl h2o
    rcases hcases with hv2 | hv3
    · have h24 : (⟨1, 2⟩ : ExampleGapPoset G gStar) ≤ ⟨1, 4⟩ :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      have h24g : (⟨1, 2⟩ : ExampleGapPoset G gStar) ≤ ⟨gStar, 4⟩ :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      have e1 : ψ ⟨1, 2⟩ = ψ ⟨1, 4⟩ := crossTarget_fin2_eq_of_one_le (ψ.monotone h24) hv2
      have e2 : ψ ⟨1, 2⟩ = ψ ⟨gStar, 4⟩ := crossTarget_fin2_eq_of_one_le (ψ.monotone h24g) hv2
      have hfix : gStar • ψ ⟨1, 4⟩ = ψ ⟨1, 4⟩ := by
        have hpt : gStar • (⟨1, 4⟩ : ExampleGapPoset G gStar) = ⟨gStar, 4⟩ := by ext <;> simp
        rw [← ψ.map_smul, hpt, ← e2, e1]
      exact hg (isFreeAction_crossTarget G 1 hfix)
    · have h35 : (⟨1, 3⟩ : ExampleGapPoset G gStar) ≤ ⟨1, 5⟩ :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      have h35g : (⟨1, 3⟩ : ExampleGapPoset G gStar) ≤ ⟨gStar, 5⟩ :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      have e1 : ψ ⟨1, 3⟩ = ψ ⟨1, 5⟩ := crossTarget_fin2_eq_of_one_le (ψ.monotone h35) hv3
      have e2 : ψ ⟨1, 3⟩ = ψ ⟨gStar, 5⟩ := crossTarget_fin2_eq_of_one_le (ψ.monotone h35g) hv3
      have hfix : gStar • ψ ⟨1, 5⟩ = ψ ⟨1, 5⟩ := by
        have hpt : gStar • (⟨1, 5⟩ : ExampleGapPoset G gStar) = ⟨gStar, 5⟩ := by ext <;> simp
        rw [← ψ.map_smul, hpt, ← e2, e1]
      exact hg (isFreeAction_crossTarget G 1 hfix)

/-! ### Equivariant retraction and topological index of `Δ(ExampleGapPoset G gStar)` -/

/-- The `1`-dimensional `G`-invariant subcomplex of `orderComplex (ExampleGapPoset G gStar)`
omitting all simplices containing both a bottom-level vertex (`idx < 2`) and a top-level vertex
(`4 ≤ idx`). -/
noncomputable def gapSubcomplex (G : Type u) [Mul G] (gStar : G) :
    AbstractSimplicialComplex (ExampleGapPoset G gStar) where
  faces := { σ | σ ∈ orderComplex (ExampleGapPoset G gStar) ∧
    ¬ ((∃ x ∈ σ, x.idx.1 < 2) ∧ (∃ z ∈ σ, 4 ≤ z.idx.1)) }
  isRelLowerSet_faces := fun {σ} hσ ↦
    ⟨(orderComplex (ExampleGapPoset G gStar)).isRelLowerSet_faces.prop_of_mem hσ.1,
      fun {τ} hτσ hτne ↦
        ⟨(orderComplex (ExampleGapPoset G gStar)).isRelLowerSet_faces.mem_of_le hσ.1 hτσ hτne,
          fun ⟨⟨x, hx, hx2⟩, ⟨z, hz, hz4⟩⟩ ↦
            hσ.2 ⟨⟨x, hτσ hx, hx2⟩, ⟨z, hτσ hz, hz4⟩⟩⟩⟩
  singleton_mem v := ⟨(orderComplex (ExampleGapPoset G gStar)).singleton_mem v, by
    rintro ⟨⟨x, hx, hx2⟩, ⟨z, hz, hz4⟩⟩
    rw [Finset.mem_singleton] at hx hz
    subst hx; subst hz; omega⟩

@[simp]
theorem mem_gapSubcomplex_iff {G : Type u} [Mul G] {gStar : G}
    {σ : Finset (ExampleGapPoset G gStar)} :
    σ ∈ gapSubcomplex G gStar ↔
      σ ∈ orderComplex (ExampleGapPoset G gStar) ∧
        ¬ ((∃ x ∈ σ, x.idx.1 < 2) ∧ (∃ z ∈ σ, 4 ≤ z.idx.1)) :=
  Iff.rfl

/-- `gapSubcomplex G gStar` is a subcomplex of `orderComplex (ExampleGapPoset G gStar)`. -/
theorem gapSubcomplex_le (G : Type u) [Mul G] (gStar : G) :
    gapSubcomplex G gStar ≤ orderComplex (ExampleGapPoset G gStar) :=
  fun _ hσ ↦ hσ.1

/-- Simplicial `G`-action on `gapSubcomplex G gStar` inherited from `ExampleGapPoset G gStar`. -/
instance instIsSimplicialActionGapSubcomplex (G : Type u) [Group G] (gStar : G) :
    (gapSubcomplex G gStar).IsSimplicialAction G where
  smul_mem g σ hσ := by
    refine ⟨AbstractSimplicialComplex.IsSimplicialAction.smul_mem g hσ.1, ?_⟩
    rintro ⟨⟨x, hx, hx2⟩, ⟨z, hz, hz4⟩⟩
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_map.mp hz
    exact hσ.2 ⟨⟨x₀, hx₀, hx2⟩, ⟨z₀, hz₀, hz4⟩⟩

private lemma eq_of_mem_orderComplex_same_level {G : Type u} [Mul G] {gStar : G}
    {σ : Finset (ExampleGapPoset G gStar)} (hσ : σ ∈ orderComplex (ExampleGapPoset G gStar))
    {u v : ExampleGapPoset G gStar} (hu : u ∈ σ) (hv : v ∈ σ) (hl : gapLevel u = gapLevel v) :
    u = v := by
  rcases TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hu hv with h | h
  · rcases h with rfl | hlt
    · rfl
    · exact False.elim ((gapLevel_strictMono_lt hlt).ne hl)
  · rcases h with rfl | hlt
    · rfl
    · exact False.elim ((gapLevel_strictMono_lt hlt).ne hl.symm)

/-- Every simplex of `gapSubcomplex G gStar` has dimension at most `1`. -/
theorem dimension_gapSubcomplex_le (G : Type u) [Mul G] (gStar : G) :
    (gapSubcomplex G gStar).dimension ≤ (1 : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro σ hσ
  rw [mem_gapSubcomplex_iff] at hσ
  have hcard : σ.card ≤ 2 := by
    by_cases h1 : ∃ x ∈ σ, x.idx.1 < 2
    · obtain ⟨x, hx, hx2⟩ := h1
      have hno3 : ∀ z ∈ σ, z.idx.1 < 4 := fun z hz ↦ by
        by_contra! hz4
        exact hσ.2 ⟨⟨x, hx, hx2⟩, ⟨z, hz, hz4⟩⟩
      have hsub : σ.image gapLevel ⊆ {0, 1} := by
        intro n hn
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
        have hv4 := hno3 v hv
        dsimp only [gapLevel]; split_ifs <;> simp
      have hinj : Set.InjOn gapLevel (σ : Set (ExampleGapPoset G gStar)) := fun u hu v hv hl ↦
        eq_of_mem_orderComplex_same_level hσ.1 hu hv hl
      calc σ.card = (σ.image gapLevel).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := by decide
    · have hsub : σ.image gapLevel ⊆ {1, 2} := by
        intro n hn
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
        have hv2 : ¬ v.idx.1 < 2 := fun hv2 ↦ h1 ⟨v, hv, hv2⟩
        dsimp only [gapLevel]; split_ifs <;> simp
      have hinj : Set.InjOn gapLevel (σ : Set (ExampleGapPoset G gStar)) := fun u hu v hv hl ↦
        eq_of_mem_orderComplex_same_level hσ.1 hu hv hl
      calc σ.card = (σ.image gapLevel).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({1, 2} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := by decide
  exact_mod_cast Nat.sub_le_sub_right hcard 1

/-- For any group `G`, the simplicial `G`-action on faces of `gapSubcomplex G gStar` is free. -/
theorem isFreeAction_gapSubcomplex_face (G : Type u) [Group G] (gStar : G) :
    IsFreeAction G (Face (gapSubcomplex G gStar)) := by
  intro g σ hgσ
  have hg' : g • (⟨σ.1, gapSubcomplex_le G gStar σ.2⟩ : Face (orderComplex _)) =
      ⟨σ.1, gapSubcomplex_le G gStar σ.2⟩ := by
    apply Subtype.ext
    rw [coe_smul_face, ← coe_smul_face (K := gapSubcomplex G gStar), hgσ]
  exact isFreeAction_orderComplex_face (isFreeAction_exampleGapPoset G gStar) hg'

private def gapMid {G : Type u} [Mul G] (gStar : G) (x z : ExampleGapPoset G gStar) :
    ExampleGapPoset G gStar :=
  if z.idx = 5 ∧ x.idx = 0 then ⟨x.sign * gStar, 3⟩
  else if z.idx = 5 then ⟨x.sign, 3⟩
  else ⟨x.sign, 2⟩

private lemma gapMid_idx_range {G : Type u} [Mul G] (gStar : G) (x z : ExampleGapPoset G gStar) :
    2 ≤ (gapMid gStar x z).idx.1 ∧ (gapMid gStar x z).idx.1 < 4 := by
  dsimp only [gapMid]; split_ifs <;> norm_num

private lemma gapMid_lt_of_levels {G : Type u} [Mul G] {gStar : G}
    {x z : ExampleGapPoset G gStar} (hx : x.idx.1 < 2) (hz : 4 ≤ z.idx.1) :
    x < gapMid gStar x z ∧ gapMid gStar x z < z := by
  have hx' : x.idx = 0 ∨ x.idx = 1 := by
    have h01 : x.idx.1 = 0 ∨ x.idx.1 = 1 := by omega
    rcases h01 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hz' : z.idx = 4 ∨ z.idx = 5 := by
    have h45 : z.idx.1 = 4 ∨ z.idx.1 = 5 := by have := z.idx.isLt; omega
    rcases h45 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rw [ExampleGapPoset.lt_iff, ExampleGapPoset.lt_iff]
  rcases hx' with hx0 | hx1 <;> rcases hz' with hz4 | hz5
  · have hm : gapMid gStar x z = ⟨x.sign, 2⟩ := by simp [gapMid, hz4]
    rw [hm]
    exact ⟨Or.inl ⟨hx0, rfl, rfl⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hz4⟩))))⟩
  · have hm : gapMid gStar x z = ⟨x.sign * gStar, 3⟩ := by simp [gapMid, hx0, hz5]
    rw [hm]
    exact ⟨Or.inr (Or.inl ⟨hx0, rfl, rfl⟩),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hz5⟩)))))⟩
  · have hm : gapMid gStar x z = ⟨x.sign, 2⟩ := by simp [gapMid, hz4]
    rw [hm]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨hx1, rfl, rfl⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hz4⟩))))⟩
  · have hm : gapMid gStar x z = ⟨x.sign, 3⟩ := by simp [gapMid, hx1, hz5]
    rw [hm]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨hx1, rfl, rfl⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hz5⟩)))))⟩

private lemma gapMid_smul {G : Type u} [Monoid G] (gStar : G) (g : G)
    (x z : ExampleGapPoset G gStar) :
    gapMid gStar (g • x) (g • z) = g • gapMid gStar x z := by
  dsimp only [gapMid]
  simp only [ExampleGapPoset.smul_idx, ExampleGapPoset.smul_sign, smul_eq_mul]
  split_ifs <;> ext <;> simp [mul_assoc]

private lemma mem_orderComplex_subset_triple {G : Type u} [Mul G] {gStar : G}
    [DecidableEq (ExampleGapPoset G gStar)]
    {σ : Finset (ExampleGapPoset G gStar)} (hσ : σ ∈ orderComplex (ExampleGapPoset G gStar))
    {x z : ExampleGapPoset G gStar} (hx : x ∈ σ) (hx2 : x.idx.1 < 2)
    (hz : z ∈ σ) (hz4 : 4 ≤ z.idx.1) :
    σ ⊆ {x, gapMid gStar x z, z} := by
  intro v hv
  have hx' : x.idx = 0 ∨ x.idx = 1 := by
    have h01 : x.idx.1 = 0 ∨ x.idx.1 = 1 := by omega
    rcases h01 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hz' : z.idx = 4 ∨ z.idx = 5 := by
    have h45 : z.idx.1 = 4 ∨ z.idx.1 = 5 := by have := z.idx.isLt; omega
    rcases h45 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  by_cases hv2 : v.idx.1 < 2
  · have hvx : v = x := eq_of_mem_orderComplex_same_level hσ hv hx
      ((gapLevel_eq_zero_of_lt_two hv2).trans (gapLevel_eq_zero_of_lt_two hx2).symm)
    simp [hvx]
  · by_cases hv4 : 4 ≤ v.idx.1
    · have hvz : v = z := eq_of_mem_orderComplex_same_level hσ hv hz
        ((gapLevel_eq_two_of_four_le hv4).trans (gapLevel_eq_two_of_four_le hz4).symm)
      simp [hvz]
    · have hxv : x < v := by
        rcases TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hx hv with
          (rfl | hlt) | (rfl | hlt)
        · exfalso; omega
        · exact hlt
        · exfalso; omega
        · exfalso; exact absurd (exampleGapPoset_idx_lt_of_lt hlt) (by omega)
      have hvz : v < z := by
        rcases TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ hv hz with
          (rfl | hlt) | (rfl | hlt)
        · exfalso; omega
        · exact hlt
        · exfalso; omega
        · exfalso; exact absurd (exampleGapPoset_idx_lt_of_lt hlt) (by omega)
      have hvy : v = gapMid gStar x z := by
        rcases hz' with hz4e | hz5e
        · have hv2e : v.idx = 2 := by
            rcases hvz with ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ |
              ⟨h2, -⟩ | ⟨-, h5⟩ | ⟨hv01, _⟩
            · exfalso; simp [h2] at hz4e
            · exfalso; simp [h3] at hz4e
            · exfalso; simp [h2] at hz4e
            · exfalso; simp [h3] at hz4e
            · exact h2
            · exfalso; simp [h5] at hz4e
            · exfalso; rcases hv01 with h | h <;> simp [h] at hv2
          have hvs : v.sign = x.sign := by
            rcases hxv with ⟨_, _, hs⟩ | ⟨_, h3, _⟩ | ⟨_, _, hs⟩ | ⟨_, h3, _⟩ |
              ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, hy45⟩
            · exact hs
            · exfalso; simp [hv2e] at h3
            · exact hs
            · exfalso; simp [hv2e] at h3
            · exfalso; exact absurd h2 (Fin.ext_iff.not.mpr (by omega))
            · exfalso; exact absurd h3 (Fin.ext_iff.not.mpr (by omega))
            · exfalso; rcases hy45 with h | h <;> simp [hv2e] at h
          ext <;> simp [gapMid, hz4e, hv2e, hvs]
        · have hv3e : v.idx = 3 := by
            rcases hvz with ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ |
              ⟨-, h4⟩ | ⟨h3, -⟩ | ⟨hv01, _⟩
            · exfalso; simp [h2] at hz5e
            · exfalso; simp [h3] at hz5e
            · exfalso; simp [h2] at hz5e
            · exfalso; simp [h3] at hz5e
            · exfalso; simp [h4] at hz5e
            · exact h3
            · exfalso; rcases hv01 with h | h <;> simp [h] at hv2
          rcases hx' with hx0 | hx1
          · have hvs : v.sign = x.sign * gStar := by
              rcases hxv with ⟨_, h2, _⟩ | ⟨_, _, hs⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
                ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, hy45⟩
              · exfalso; simp [hv3e] at h2
              · exact hs
              · exfalso; simp [hx0] at h1
              · exfalso; simp [hx0] at h1
              · exfalso; simp [hx0] at h2
              · exfalso; simp [hx0] at h3
              · exfalso; rcases hy45 with h | h <;> simp [hv3e] at h
            ext <;> simp [gapMid, hz5e, hx0, hv3e, hvs]
          · have hvs : v.sign = x.sign := by
              rcases hxv with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, hs⟩ |
                ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, hy45⟩
              · exfalso; simp [hx1] at h0
              · exfalso; simp [hx1] at h0
              · exfalso; simp [hv3e] at h2
              · exact hs
              · exfalso; simp [hx1] at h2
              · exfalso; simp [hx1] at h3
              · exfalso; rcases hy45 with h | h <;> simp [hv3e] at h
            ext <;> simp [gapMid, hz5e, hx1, hv3e, hvs]
      simp [hvy]

private noncomputable def gapRetractFinsupp {G : Type u} (gStar : G)
    (p : ExampleGapPoset G gStar →₀ ℝ) (x y z : ExampleGapPoset G gStar) (m : ℝ) :
    ExampleGapPoset G gStar →₀ ℝ :=
  p - m • (Finsupp.single x 1 + Finsupp.single z 1) + (2 * m) • Finsupp.single y 1

private lemma gapRetractFinsupp_apply {G : Type u} (gStar : G)
    [DecidableEq (ExampleGapPoset G gStar)]
    (p : ExampleGapPoset G gStar →₀ ℝ) (x y z v : ExampleGapPoset G gStar) (m : ℝ) :
    gapRetractFinsupp gStar p x y z m v =
      p v - m * ((if x = v then 1 else 0) + (if z = v then 1 else 0)) +
        (2 * m) * (if y = v then 1 else 0) := by
  simp only [gapRetractFinsupp, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]

private lemma gapRetractFinsupp_mem_gapSubcomplex {G : Type u} [Mul G] {gStar : G}
    [DecidableEq (ExampleGapPoset G gStar)]
    {p : ExampleGapPoset G gStar →₀ ℝ} (hp_nn : ∀ v, 0 ≤ p v) (hp_sum : p.sum (fun _ r ↦ r) = 1)
    {x z : ExampleGapPoset G gStar} (hx2 : x.idx.1 < 2) (hz4 : 4 ≤ z.idx.1)
    (hsupp : p.support ⊆ {x, gapMid gStar x z, z}) :
    (∀ v, 0 ≤ gapRetractFinsupp gStar p x (gapMid gStar x z) z (min (p x) (p z)) v) ∧
      (gapRetractFinsupp gStar p x (gapMid gStar x z) z (min (p x) (p z))).sum (fun _ r ↦ r) = 1 ∧
      (p x ≤ p z →
        (gapRetractFinsupp gStar p x (gapMid gStar x z) z (min (p x) (p z))).support ⊆
          {gapMid gStar x z, z}) ∧
      (p z ≤ p x →
        (gapRetractFinsupp gStar p x (gapMid gStar x z) z (min (p x) (p z))).support ⊆
          {x, gapMid gStar x z}) := by
  set y := gapMid gStar x z
  set m := min (p x) (p z)
  set q := gapRetractFinsupp gStar p x y z m
  have hy_rng : 2 ≤ y.idx.1 ∧ y.idx.1 < 4 := gapMid_idx_range gStar x z
  have hxy : x ≠ y := fun h ↦ by
    have := congrArg (fun u : ExampleGapPoset G gStar ↦ u.idx.1) h; omega
  have hxz : x ≠ z := fun h ↦ by
    have := congrArg (fun u : ExampleGapPoset G gStar ↦ u.idx.1) h; omega
  have hyz : y ≠ z := fun h ↦ by
    have := congrArg (fun u : ExampleGapPoset G gStar ↦ u.idx.1) h; omega
  have hm_nn : 0 ≤ m := le_min (hp_nn x) (hp_nn z)
  have hm_x : m ≤ p x := min_le_left _ _
  have hm_z : m ≤ p z := min_le_right _ _
  have hqx : q x = p x - m := by simp [q, gapRetractFinsupp_apply, hxy.symm, hxz.symm]
  have hqy : q y = p y + 2 * m := by simp [q, gapRetractFinsupp_apply, hxy, hyz.symm]
  have hqz : q z = p z - m := by simp [q, gapRetractFinsupp_apply, hxz, hyz]
  have hq_out : ∀ v, v ∉ ({x, y, z} : Finset (ExampleGapPoset G gStar)) → q v = 0 := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hpv : p v = 0 := Finsupp.notMem_support_iff.mp fun h ↦ by
      rcases Finset.mem_insert.mp (hsupp h) with rfl | h'
      · exact hv.1 rfl
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact hv.2.1 rfl
        · exact hv.2.2 (Finset.mem_singleton.mp h'')
    simp [q, gapRetractFinsupp_apply, Ne.symm hv.1, Ne.symm hv.2.1, Ne.symm hv.2.2, hpv]
  have hq_nn : ∀ v, 0 ≤ q v := fun v ↦ by
    by_cases hv : v ∈ ({x, y, z} : Finset (ExampleGapPoset G gStar))
    · rcases Finset.mem_insert.mp hv with rfl | h'
      · linarith [hqx]
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · linarith [hqy, hp_nn y]
        · rw [Finset.mem_singleton.mp h'']; linarith [hqz]
    · rw [hq_out v hv]
  have hsupp_q : q.support ⊆ ({x, y, z} : Finset (ExampleGapPoset G gStar)) := fun v hv ↦ by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv) (hq_out v h)
  have hq_sum : q.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset q hsupp_q (fun _ r ↦ r) (fun _ _ ↦ rfl),
      Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, hqx, hqy, hqz]
    have hp_sum' : p.sum (fun _ r ↦ r) = p x + (p y + p z) := by
      rw [Finsupp.sum_of_support_subset p hsupp (fun _ r ↦ r) (fun _ _ ↦ rfl),
        Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton]
    linarith
  refine ⟨hq_nn, hq_sum, fun hle v hv ↦ ?_, fun hle v hv ↦ ?_⟩
  · have hvm := hsupp_q hv
    rcases Finset.mem_insert.mp hvm with rfl | h'
    · exfalso; exact (Finsupp.mem_support_iff.mp hv) (by simp [hqx, m, hle])
    · exact h'
  · have hvm := hsupp_q hv
    rcases Finset.mem_insert.mp hvm with rfl | h'
    · simp
    · rcases Finset.mem_insert.mp h' with rfl | h''
      · simp
      · exfalso; rw [Finset.mem_singleton.mp h''] at hv
        exact (Finsupp.mem_support_iff.mp hv) (by simp [hqz, m, hle])

private lemma mem_gapSubcomplex_pair_yz {G : Type u} [Mul G] {gStar : G}
    [DecidableEq (ExampleGapPoset G gStar)]
    {x z : ExampleGapPoset G gStar} (hx2 : x.idx.1 < 2) (hz4 : 4 ≤ z.idx.1) :
    ({gapMid gStar x z, z} : Finset (ExampleGapPoset G gStar)) ∈ gapSubcomplex G gStar := by
  have hyz := (gapMid_lt_of_levels hx2 hz4).2
  have hy_rng := gapMid_idx_range gStar x z
  rw [mem_gapSubcomplex_iff, TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff]
  refine ⟨Or.inl hyz.le, ?_⟩
  rintro ⟨⟨u, hu, hu2⟩, -⟩
  rcases Finset.mem_insert.mp hu with rfl | hu'
  · omega
  · rw [Finset.mem_singleton.mp hu'] at hu2; omega

private lemma mem_gapSubcomplex_pair_xy {G : Type u} [Mul G] {gStar : G}
    [DecidableEq (ExampleGapPoset G gStar)]
    {x z : ExampleGapPoset G gStar} (hx2 : x.idx.1 < 2) (hz4 : 4 ≤ z.idx.1) :
    ({x, gapMid gStar x z} : Finset (ExampleGapPoset G gStar)) ∈ gapSubcomplex G gStar := by
  have hxy := (gapMid_lt_of_levels hx2 hz4).1
  have hy_rng := gapMid_idx_range gStar x z
  rw [mem_gapSubcomplex_iff, TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff]
  refine ⟨Or.inl hxy.le, ?_⟩
  rintro ⟨-, ⟨w, hw, hw4⟩⟩
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · omega
  · rw [Finset.mem_singleton.mp hw'] at hw4; omega

private noncomputable def mkRealizationOfSupportMem {V : Type*} (K : AbstractSimplicialComplex V)
    (q : V →₀ ℝ) (hq_nn : ∀ v, 0 ≤ q v) (hq_sum : q.sum (fun _ r ↦ r) = 1)
    (hq_mem : q.support ∈ K) : K.Realization :=
  ⟨q, by
    classical
    refine AbstractSimplicialComplex.mem_realization_iff.mpr ⟨q.support, hq_mem, ?_⟩
    rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
    exact ⟨hq_nn, hq_sum, Finset.Subset.rfl⟩⟩

@[simp]
private lemma mkRealizationOfSupportMem_val {V : Type*} (K : AbstractSimplicialComplex V)
    (q : V →₀ ℝ) (hq_nn : ∀ v, 0 ≤ q v) (hq_sum : q.sum (fun _ r ↦ r) = 1)
    (hq_mem : q.support ∈ K) :
    (mkRealizationOfSupportMem K q hq_nn hq_sum hq_mem).1 = q :=
  rfl

private noncomputable def gapRetractPoint {G : Type u} [Mul G] (gStar : G)
    (p : (orderComplex (ExampleGapPoset G gStar)).Realization) :
    (gapSubcomplex G gStar).Realization := by
  classical
  by_cases h : (∃ x ∈ p.1.support, x.idx.1 < 2) ∧ (∃ z ∈ p.1.support, 4 ≤ z.idx.1)
  · let x := Classical.choose h.1
    let z := Classical.choose h.2
    have hx : x ∈ p.1.support ∧ x.idx.1 < 2 := Classical.choose_spec h.1
    have hz : z ∈ p.1.support ∧ 4 ≤ z.idx.1 := Classical.choose_spec h.2
    have hsupp : p.1.support ⊆ {x, gapMid gStar x z, z} :=
      mem_orderComplex_subset_triple
        (AbstractSimplicialComplex.support_mem _ p) hx.1 hx.2 hz.1 hz.2
    have hprop := gapRetractFinsupp_mem_gapSubcomplex
      (AbstractSimplicialComplex.Realization.nonneg _ p)
      (AbstractSimplicialComplex.Realization.sum_eq_one _ p) hx.2 hz.2 hsupp
    set q := gapRetractFinsupp gStar p.1 x (gapMid gStar x z) z (min (p.1 x) (p.1 z))
    have hq_mem : q.support ∈ gapSubcomplex G gStar := by
      have hq_ne : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
        have hs : q.sum (fun _ r ↦ r) = 1 := hprop.2.1
        rw [h0] at hs; simp at hs
      rcases le_total (p.1 x) (p.1 z) with hxz | hzx
      · exact (gapSubcomplex G gStar).isRelLowerSet_faces.mem_of_le
          (mem_gapSubcomplex_pair_yz hx.2 hz.2) (hprop.2.2.1 hxz) hq_ne
      · exact (gapSubcomplex G gStar).isRelLowerSet_faces.mem_of_le
          (mem_gapSubcomplex_pair_xy hx.2 hz.2) (hprop.2.2.2 hzx) hq_ne
    exact mkRealizationOfSupportMem _ q hprop.1 hprop.2.1 hq_mem
  · exact mkRealizationOfSupportMem _ p.1
      (AbstractSimplicialComplex.Realization.nonneg _ p)
      (AbstractSimplicialComplex.Realization.sum_eq_one _ p)
      (mem_gapSubcomplex_iff.mpr ⟨AbstractSimplicialComplex.support_mem _ p, h⟩)

private lemma gapRetractPoint_eq_of_face {G : Type u} [Mul G] {gStar : G}
    {σ : Face (orderComplex (ExampleGapPoset G gStar))}
    {x₀ z₀ : ExampleGapPoset G gStar} (hx₀ : x₀ ∈ σ.1) (hx₀2 : x₀.idx.1 < 2)
    (hz₀ : z₀ ∈ σ.1) (hz₀4 : 4 ≤ z₀.idx.1)
    (s : AbstractSimplicialComplex.StandardSimplex σ.1) :
    (gapRetractPoint gStar (AbstractSimplicialComplex.faceInclusion _ σ s)).1 =
      gapRetractFinsupp gStar s.1 x₀ (gapMid gStar x₀ z₀) z₀ (min (s.1 x₀) (s.1 z₀)) := by
  classical
  let p := AbstractSimplicialComplex.faceInclusion (orderComplex (ExampleGapPoset G gStar)) σ s
  have hp_val : p.1 = s.1 := AbstractSimplicialComplex.faceInclusion_val _ σ s
  have hsupp_s : s.1.support ⊆ σ.1 := AbstractSimplicialComplex.StandardSimplex.support_subset s
  dsimp only [gapRetractPoint]
  split_ifs with h
  · have hx_eq : Classical.choose h.1 = x₀ := by
      have hx := Classical.choose_spec h.1
      exact eq_of_mem_orderComplex_same_level σ.2 (hsupp_s (hp_val ▸ hx.1)) hx₀
        (by have := hx.2; dsimp only [gapLevel]; split_ifs; omega)
    have hz_eq : Classical.choose h.2 = z₀ := by
      have hz := Classical.choose_spec h.2
      exact eq_of_mem_orderComplex_same_level σ.2 (hsupp_s (hp_val ▸ hz.1)) hz₀
        (by have := hz.2; dsimp only [gapLevel]; split_ifs <;> omega)
    rw [mkRealizationOfSupportMem_val, hx_eq, hz_eq, AbstractSimplicialComplex.faceInclusion_val]
  · have hm0 : min (s.1 x₀) (s.1 z₀) = 0 := by
      rw [not_and_or] at h
      rcases h with hx_no | hz_no
      · have hs0 : s.1 x₀ = 0 := Finsupp.notMem_support_iff.mp fun hm ↦
          hx_no ⟨x₀, hp_val ▸ hm, hx₀2⟩
        have hz_nn := AbstractSimplicialComplex.StandardSimplex.nonneg s z₀
        rw [hs0]; exact min_eq_left hz_nn
      · have hs0 : s.1 z₀ = 0 := Finsupp.notMem_support_iff.mp fun hm ↦
          hz_no ⟨z₀, hp_val ▸ hm, hz₀4⟩
        have hx_nn := AbstractSimplicialComplex.StandardSimplex.nonneg s x₀
        rw [hs0]; exact min_eq_right hx_nn
    rw [mkRealizationOfSupportMem_val, AbstractSimplicialComplex.faceInclusion_val, hm0]
    ext v; simp [gapRetractFinsupp_apply]

private lemma continuous_gapRetractPoint (G : Type u) [Group G] (gStar : G) :
    Continuous (gapRetractPoint (G := G) gStar) := by
  classical
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  by_cases h : (∃ x ∈ σ.1, x.idx.1 < 2) ∧ (∃ z ∈ σ.1, 4 ≤ z.idx.1)
  · obtain ⟨x, hx, hx2⟩ := h.1
    obtain ⟨z, hz, hz4⟩ := h.2
    let y := gapMid gStar x z
    let C₁ : Set (AbstractSimplicialComplex.StandardSimplex σ.1) := { s | s.1 x ≤ s.1 z }
    let C₂ : Set (AbstractSimplicialComplex.StandardSimplex σ.1) := { s | s.1 z ≤ s.1 x }
    have hcoord : ∀ v, Continuous
        (fun s : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ s.1 v) := fun v ↦
      (continuous_apply v).comp continuous_induced_dom
    have hC₁ : IsClosed C₁ := isClosed_le (hcoord x) (hcoord z)
    have hC₂ : IsClosed C₂ := isClosed_le (hcoord z) (hcoord x)
    have hU : C₁ ∪ C₂ = Set.univ := Set.eq_univ_of_forall fun s ↦ le_total (s.1 x) (s.1 z)
    let τ₁ : Face (gapSubcomplex G gStar) := ⟨{y, z}, mem_gapSubcomplex_pair_yz hx2 hz4⟩
    let τ₂ : Face (gapSubcomplex G gStar) := ⟨{x, y}, mem_gapSubcomplex_pair_xy hx2 hz4⟩
    let g₁ : C₁ → AbstractSimplicialComplex.StandardSimplex τ₁.1 := fun s ↦ by
      have hs2 : s.1.1 x ≤ s.1.1 z := s.2
      have hsupp : s.1.1.support ⊆ {x, y, z} :=
        (AbstractSimplicialComplex.StandardSimplex.support_subset s.1).trans
          (mem_orderComplex_subset_triple σ.2 hx hx2 hz hz4)
      have hp := gapRetractFinsupp_mem_gapSubcomplex
        (AbstractSimplicialComplex.StandardSimplex.nonneg s.1)
        (AbstractSimplicialComplex.StandardSimplex.sum_eq_one s.1) hx2 hz4 hsupp
      have hm : min (s.1.1 x) (s.1.1 z) = s.1.1 x := min_eq_left hs2
      refine ⟨gapRetractFinsupp gStar s.1.1 x y z (s.1.1 x), ?_⟩
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      exact ⟨hm ▸ hp.1, hm ▸ hp.2.1, hm ▸ hp.2.2.1 hs2⟩
    let g₂ : C₂ → AbstractSimplicialComplex.StandardSimplex τ₂.1 := fun s ↦ by
      have hs2 : s.1.1 z ≤ s.1.1 x := s.2
      have hsupp : s.1.1.support ⊆ {x, y, z} :=
        (AbstractSimplicialComplex.StandardSimplex.support_subset s.1).trans
          (mem_orderComplex_subset_triple σ.2 hx hx2 hz hz4)
      have hp := gapRetractFinsupp_mem_gapSubcomplex
        (AbstractSimplicialComplex.StandardSimplex.nonneg s.1)
        (AbstractSimplicialComplex.StandardSimplex.sum_eq_one s.1) hx2 hz4 hsupp
      have hm : min (s.1.1 x) (s.1.1 z) = s.1.1 z := min_eq_right hs2
      refine ⟨gapRetractFinsupp gStar s.1.1 x y z (s.1.1 z), ?_⟩
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      exact ⟨hm ▸ hp.1, hm ▸ hp.2.1, hm ▸ hp.2.2.2 hs2⟩
    have hg₁ : Continuous g₁ := by
      refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
      have hEq : (fun s : C₁ ↦ (g₁ s).1 v) = fun s ↦ s.1.1 v -
          s.1.1 x * ((if x = v then 1 else 0) + (if z = v then 1 else 0)) +
          (2 * s.1.1 x) * (if y = v then 1 else 0) := by
        ext s; exact gapRetractFinsupp_apply gStar s.1.1 x y z v (s.1.1 x)
      change Continuous fun s : C₁ ↦ (g₁ s).1 v
      rw [hEq]
      exact (((hcoord v).comp continuous_subtype_val).sub
        (((hcoord x).comp continuous_subtype_val).mul continuous_const)).add
          ((continuous_const.mul ((hcoord x).comp continuous_subtype_val)).mul continuous_const)
    have hg₂ : Continuous g₂ := by
      refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
      have hEq : (fun s : C₂ ↦ (g₂ s).1 v) = fun s ↦ s.1.1 v -
          s.1.1 z * ((if x = v then 1 else 0) + (if z = v then 1 else 0)) +
          (2 * s.1.1 z) * (if y = v then 1 else 0) := by
        ext s; exact gapRetractFinsupp_apply gStar s.1.1 x y z v (s.1.1 z)
      change Continuous fun s : C₂ ↦ (g₂ s).1 v
      rw [hEq]
      exact (((hcoord v).comp continuous_subtype_val).sub
        (((hcoord z).comp continuous_subtype_val).mul continuous_const)).add
          ((continuous_const.mul ((hcoord z).comp continuous_subtype_val)).mul continuous_const)
    have hCont₁ : ContinuousOn
        (gapRetractPoint gStar ∘ AbstractSimplicialComplex.faceInclusion _ σ) C₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((AbstractSimplicialComplex.continuous_faceInclusion _ τ₁).comp hg₁).congr
        fun s ↦ Subtype.ext ?_
      have hs2 : s.1.1 x ≤ s.1.1 z := s.2
      rw [Function.comp_apply, AbstractSimplicialComplex.faceInclusion_val]
      exact ((gapRetractPoint_eq_of_face hx hx2 hz hz4 s.1).trans
        (by simp [y, g₁, min_eq_left hs2])).symm
    have hCont₂ : ContinuousOn
        (gapRetractPoint gStar ∘ AbstractSimplicialComplex.faceInclusion _ σ) C₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((AbstractSimplicialComplex.continuous_faceInclusion _ τ₂).comp hg₂).congr
        fun s ↦ Subtype.ext ?_
      have hs2 : s.1.1 z ≤ s.1.1 x := s.2
      rw [Function.comp_apply, AbstractSimplicialComplex.faceInclusion_val]
      exact ((gapRetractPoint_eq_of_face hx hx2 hz hz4 s.1).trans
        (by simp [y, g₂, min_eq_right hs2])).symm
    rw [← continuousOn_univ, ← hU]
    exact hCont₁.union_of_isClosed hCont₂ hC₁ hC₂
  · let σ' : Face (gapSubcomplex G gStar) :=
      ⟨σ.1, mem_gapSubcomplex_iff.mpr ⟨σ.2, h⟩⟩
    refine (AbstractSimplicialComplex.continuous_faceInclusion _ σ').congr fun s ↦ Subtype.ext ?_
    have hs : ¬ ((∃ x ∈ (AbstractSimplicialComplex.faceInclusion _ σ s).1.support, x.idx.1 < 2) ∧
        (∃ z ∈ (AbstractSimplicialComplex.faceInclusion _ σ s).1.support, 4 ≤ z.idx.1)) := by
      rintro ⟨⟨x, hx, hx2⟩, ⟨z, hz, hz4⟩⟩
      rw [AbstractSimplicialComplex.faceInclusion_val] at hx hz
      have hsub := AbstractSimplicialComplex.StandardSimplex.support_subset s
      exact h ⟨⟨x, hsub hx, hx2⟩, ⟨z, hsub hz, hz4⟩⟩
    change (AbstractSimplicialComplex.faceInclusion _ σ' s).1 =
      (gapRetractPoint gStar (AbstractSimplicialComplex.faceInclusion _ σ s)).1
    dsimp only [gapRetractPoint]
    split_ifs
    rw [mkRealizationOfSupportMem_val, AbstractSimplicialComplex.faceInclusion_val,
      AbstractSimplicialComplex.faceInclusion_val]

private lemma gapRetractPoint_val_of_pos {G : Type u} [Mul G] (gStar : G)
    (q : (orderComplex (ExampleGapPoset G gStar)).Realization)
    (hq : (∃ x ∈ q.1.support, x.idx.1 < 2) ∧ (∃ z ∈ q.1.support, 4 ≤ z.idx.1)) :
    (gapRetractPoint gStar q).1 =
      gapRetractFinsupp gStar q.1 (Classical.choose hq.1)
        (gapMid gStar (Classical.choose hq.1) (Classical.choose hq.2))
        (Classical.choose hq.2)
        (min (q.1 (Classical.choose hq.1)) (q.1 (Classical.choose hq.2))) := by
  classical
  dsimp only [gapRetractPoint]
  split_ifs
  rfl

private lemma gapRetractPoint_val_of_neg {G : Type u} [Mul G] (gStar : G)
    (q : (orderComplex (ExampleGapPoset G gStar)).Realization)
    (hq : ¬ ((∃ x ∈ q.1.support, x.idx.1 < 2) ∧ (∃ z ∈ q.1.support, 4 ≤ z.idx.1))) :
    (gapRetractPoint gStar q).1 = q.1 := by
  classical
  dsimp only [gapRetractPoint]
  split_ifs
  rfl

private lemma gapLevel_eq_zero_of_lt {G : Type u} {gStar : G} {x : ExampleGapPoset G gStar}
    (hx : x.idx.1 < 2) : gapLevel x = 0 := by
  dsimp only [gapLevel]
  split_ifs
  rfl

private lemma gapLevel_eq_two_of_le {G : Type u} {gStar : G} {z : ExampleGapPoset G gStar}
    (hz : 4 ≤ z.idx.1) : gapLevel z = 2 := by
  dsimp only [gapLevel]
  split_ifs <;> omega

private lemma gapRetractPoint_smul {G : Type u} [Group G] (gStar : G) (g : G)
    (p : (orderComplex (ExampleGapPoset G gStar)).Realization) :
    gapRetractPoint gStar (g • p) = g • gapRetractPoint gStar p := by
  classical
  have hmap : ∀ (k : G) (f : ExampleGapPoset G gStar →₀ ℝ) (v : ExampleGapPoset G gStar),
      Finsupp.mapDomain (k • ·) f v = f (k⁻¹ • v) := fun k f v ↦ by
    conv_lhs => rw [← smul_inv_smul k v]
    exact Finsupp.mapDomain_apply_of_injective (MulAction.injective k) f (k⁻¹ • v)
  have hsupp_g : ∀ v : ExampleGapPoset G gStar,
      v ∈ (g • p).1.support ↔ g⁻¹ • v ∈ p.1.support := fun v ↦ by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, smul_realization_val, hmap]
  have hiff : ((∃ x ∈ (g • p).1.support, x.idx.1 < 2) ∧
        (∃ z ∈ (g • p).1.support, 4 ≤ z.idx.1)) ↔
      ((∃ x ∈ p.1.support, x.idx.1 < 2) ∧ (∃ z ∈ p.1.support, 4 ≤ z.idx.1)) := by
    constructor
    · rintro ⟨⟨x, hx, hx2⟩, ⟨z, hz, hz4⟩⟩
      exact ⟨⟨g⁻¹ • x, (hsupp_g x).mp hx, hx2⟩, ⟨g⁻¹ • z, (hsupp_g z).mp hz, hz4⟩⟩
    · rintro ⟨⟨x, hx, hx2⟩, ⟨z, hz, hz4⟩⟩
      exact ⟨⟨g • x, (hsupp_g (g • x)).mpr (by simpa using hx), hx2⟩,
        ⟨g • z, (hsupp_g (g • z)).mpr (by simpa using hz), hz4⟩⟩
  apply Subtype.ext
  rw [smul_realization_val]
  by_cases hp : (∃ x ∈ p.1.support, x.idx.1 < 2) ∧ (∃ z ∈ p.1.support, 4 ≤ z.idx.1)
  · have hgp : (∃ x ∈ (g • p).1.support, x.idx.1 < 2) ∧
        (∃ z ∈ (g • p).1.support, 4 ≤ z.idx.1) := hiff.mpr hp
    rw [gapRetractPoint_val_of_pos gStar (g • p) hgp, gapRetractPoint_val_of_pos gStar p hp]
    set x₀ := Classical.choose hp.1
    set z₀ := Classical.choose hp.2
    set x₁ := Classical.choose hgp.1
    set z₁ := Classical.choose hgp.2
    have hx₀ : x₀ ∈ p.1.support ∧ x₀.idx.1 < 2 := Classical.choose_spec hp.1
    have hz₀ : z₀ ∈ p.1.support ∧ 4 ≤ z₀.idx.1 := Classical.choose_spec hp.2
    have hx₁ : x₁ ∈ (g • p).1.support ∧ x₁.idx.1 < 2 := Classical.choose_spec hgp.1
    have hz₁ : z₁ ∈ (g • p).1.support ∧ 4 ≤ z₁.idx.1 := Classical.choose_spec hgp.2
    have hx_eq : x₁ = g • x₀ := eq_of_mem_orderComplex_same_level
      (AbstractSimplicialComplex.support_mem _ (g • p)) hx₁.1
      ((hsupp_g (g • x₀)).mpr (by simpa using hx₀.1))
      ((gapLevel_eq_zero_of_lt hx₁.2).trans (gapLevel_eq_zero_of_lt (x := g • x₀) hx₀.2).symm)
    have hz_eq : z₁ = g • z₀ := eq_of_mem_orderComplex_same_level
      (AbstractSimplicialComplex.support_mem _ (g • p)) hz₁.1
      ((hsupp_g (g • z₀)).mpr (by simpa using hz₀.1))
      ((gapLevel_eq_two_of_le hz₁.2).trans (gapLevel_eq_two_of_le (z := g • z₀) hz₀.2).symm)
    have hm_eq : min ((g • p).1 x₁) ((g • p).1 z₁) = min (p.1 x₀) (p.1 z₀) := by
      rw [hx_eq, hz_eq, smul_realization_val, hmap, hmap, inv_smul_smul, inv_smul_smul]
    ext v
    rw [hm_eq, hmap, gapRetractFinsupp_apply, gapRetractFinsupp_apply, smul_realization_val, hmap,
      hx_eq, hz_eq, gapMid_smul]
    have h_inj : ∀ a : ExampleGapPoset G gStar, (g • a = v) ↔ (a = g⁻¹ • v) :=
      fun a ↦ ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩
    simp only [h_inj]
  · have hgp : ¬ ((∃ x ∈ (g • p).1.support, x.idx.1 < 2) ∧
        (∃ z ∈ (g • p).1.support, 4 ≤ z.idx.1)) := mt hiff.mp hp
    rw [gapRetractPoint_val_of_neg gStar (g • p) hgp, gapRetractPoint_val_of_neg gStar p hp,
      smul_realization_val]

/-- Continuous `G`-equivariant retraction from `|(orderComplex (ExampleGapPoset G gStar))|` onto
`|(gapSubcomplex G gStar)|` pushing each `2`-simplex `{x, y, z}` linearly from the `(x, z)` edge
onto `{x, y} ∪ {y, z}` via its unique middle-level vertex `y`. -/
noncomputable def exampleGapOrderComplexRetraction (G : Type u) [Group G] (gStar : G) :
    EquivariantMap G (orderComplex (ExampleGapPoset G gStar)).Realization
      (gapSubcomplex G gStar).Realization where
  toContinuousMap := ⟨gapRetractPoint gStar, continuous_gapRetractPoint G gStar⟩
  map_smul' := gapRetractPoint_smul gStar

/-- For every discrete group `G` and every non-identity element `gStar ≠ 1`, the topological
mapping index of `orderComplex (ExampleGapPoset G gStar)` equals `1`. -/
theorem topInd_exampleGapPoset {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {gStar : G} (hg : gStar ≠ 1) :
    topInd G (orderComplex (ExampleGapPoset G gStar)) = 1 := by
  have hfree_sub : IsFreeAction G (gapSubcomplex G gStar).Realization :=
    (isFreeAction_realization_iff_face (gapSubcomplex G gStar)).mpr
      (isFreeAction_gapSubcomplex_face G gStar)
  have hle_sub : topInd G (gapSubcomplex G gStar) ≤ 1 :=
    topInd_le_of_dimension_le G (gapSubcomplex G gStar) hfree_sub
      (dimension_gapSubcomplex_le G gStar)
  have hle1 : topInd G (orderComplex (ExampleGapPoset G gStar)) ≤ 1 := by
    rw [topInd_def]
    rw [topInd_def] at hle_sub
    exact (EquivariantMap.topIndex_le_of_equivariantMap
      (exampleGapOrderComplexRetraction G gStar)).trans hle_sub
  have hne0 : topInd G (orderComplex (ExampleGapPoset G gStar)) ≠ 0 := by
    intro h0
    rw [topInd_orderComplex_eq_zero_iff_xind_eq_zero, xind_exampleGapPoset hg] at h0
    norm_num at h0
  lift topInd G (orderComplex (ExampleGapPoset G gStar)) to ℕ using
    (hle1.trans_lt (ENat.natCast_lt_top 1)).ne with k hk
  have hk1 : k ≤ 1 := Nat.cast_le.mp hle1
  have hk0 : k ≠ 0 := fun h ↦ hne0 (by simp [h])
  exact Nat.cast_inj.mpr (by omega)

/-! ### Path-connectedness of connected realizations and order complexes -/

private lemma joined_standardSimplex {V : Type*} {σ : Finset V}
    (a b : AbstractSimplicialComplex.StandardSimplex σ) : Joined a b := by
  refine ⟨⟨⟨fun t ↦ AbstractSimplicialComplex.StandardSimplex.lineMap a b t,
    continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)⟩, ?_, ?_⟩⟩
  · have hEq : (fun t : unitInterval ↦
        (AbstractSimplicialComplex.StandardSimplex.lineMap a b t : V →₀ ℝ) v) =
        fun t : unitInterval ↦ (1 - (t : ℝ)) * a.1 v + (t : ℝ) * b.1 v := by
      ext t
      simp [AffineMap.lineMap_apply_module, smul_eq_mul]
    change Continuous fun t : unitInterval ↦
      (AbstractSimplicialComplex.StandardSimplex.lineMap a b t : V →₀ ℝ) v
    rw [hEq]
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  · simp
  · simp

/-- If the geometric realization of an abstract simplicial complex `K` is connected, then it is
path-connected. -/
theorem pathConnectedSpace_realization_of_connectedSpace {V : Type*}
    (K : AbstractSimplicialComplex V) [ConnectedSpace K.Realization] :
    PathConnectedSpace K.Realization := by
  let x₀ : K.Realization := Classical.arbitrary K.Realization
  let S : Set K.Realization := { y | Joined x₀ y }
  have hconst_face : ∀ σ : Face K,
      AbstractSimplicialComplex.faceInclusion K σ ⁻¹' S = ∅ ∨
        AbstractSimplicialComplex.faceInclusion K σ ⁻¹' S = Set.univ := by
    intro σ
    by_cases hne : (AbstractSimplicialComplex.faceInclusion K σ ⁻¹' S).Nonempty
    · refine Or.inr (Set.eq_univ_of_forall fun b ↦ ?_)
      obtain ⟨a, ha⟩ := hne
      have hab : Joined (AbstractSimplicialComplex.faceInclusion K σ a)
          (AbstractSimplicialComplex.faceInclusion K σ b) :=
        (joined_standardSimplex a b).map (K.continuous_faceInclusion σ)
      exact ha.trans hab
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  have hS_closed : IsClosed S := K.isClosed_iff_faceInclusion.mpr fun σ ↦ by
    rcases hconst_face σ with h | h <;> rw [h] <;> simp
  have hSc_closed : IsClosed Sᶜ := K.isClosed_iff_faceInclusion.mpr fun σ ↦ by
    rw [Set.preimage_compl]
    rcases hconst_face σ with h | h <;> rw [h] <;> simp
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, isClosed_compl_iff.mp hSc_closed⟩ ⟨x₀, Joined.refl x₀⟩
  refine { nonempty := inferInstance, joined := fun x y ↦ ?_ }
  have hx : x ∈ S := hS_univ ▸ trivial
  have hy : y ∈ S := hS_univ ▸ trivial
  exact hx.symm.trans hy

private lemma joined_vertices_of_le {P : Type*} [Preorder P] {a b : P} (h : a ≤ b) :
    Joined ((orderComplex P).vertex a) ((orderComplex P).vertex b) := by
  classical
  have hmem : ({a, b} : Finset P) ∈ orderComplex P :=
    (TauCeti.AbstractSimplicialComplex.pair_mem_orderComplex_iff a b).mpr (Or.inl h)
  let σ : Face (orderComplex P) := ⟨{a, b}, hmem⟩
  let sa : AbstractSimplicialComplex.StandardSimplex σ.1 :=
    ⟨Finsupp.single a 1, subset_convexHull ℝ _ (by simp [σ])⟩
  let sb : AbstractSimplicialComplex.StandardSimplex σ.1 :=
    ⟨Finsupp.single b 1, subset_convexHull ℝ _ (by simp [σ])⟩
  have ha : AbstractSimplicialComplex.faceInclusion _ σ sa = (orderComplex P).vertex a :=
    Subtype.ext ((AbstractSimplicialComplex.faceInclusion_val _ σ sa).trans
      ((orderComplex P).vertex_val a).symm)
  have hb : AbstractSimplicialComplex.faceInclusion _ σ sb = (orderComplex P).vertex b :=
    Subtype.ext ((AbstractSimplicialComplex.faceInclusion_val _ σ sb).trans
      ((orderComplex P).vertex_val b).symm)
  rw [← ha, ← hb]
  exact (joined_standardSimplex sa sb).map ((orderComplex P).continuous_faceInclusion σ)

private lemma exists_vertex_joined {V : Type*} (K : AbstractSimplicialComplex V)
    (x : K.Realization) : ∃ v : V, Joined x (K.vertex v) := by
  classical
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (K.carrier x).2).1
  let sx : AbstractSimplicialComplex.StandardSimplex (K.carrier x).1 :=
    ⟨x.1, K.mem_convexHull_carrier x⟩
  let sv : AbstractSimplicialComplex.StandardSimplex (K.carrier x).1 :=
    ⟨Finsupp.single v 1, subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))⟩
  have hx_eq : AbstractSimplicialComplex.faceInclusion K (K.carrier x) sx = x :=
    Subtype.ext (AbstractSimplicialComplex.faceInclusion_val K (K.carrier x) sx)
  have hv_eq : AbstractSimplicialComplex.faceInclusion K (K.carrier x) sv = K.vertex v :=
    Subtype.ext ((AbstractSimplicialComplex.faceInclusion_val K (K.carrier x) sv).trans
      (K.vertex_val v).symm)
  refine ⟨v, ?_⟩
  rw [← hx_eq, ← hv_eq]
  exact (joined_standardSimplex sx sv).map (K.continuous_faceInclusion (K.carrier x))

/-- For any monoid `G` and `gStar : G`, the geometric realization of
`orderComplex (ExampleGapPoset G gStar)` is path-connected. -/
theorem pathConnectedSpace_orderComplex_exampleGapPoset (G : Type u) [Monoid G]
    (gStar : G) :
    PathConnectedSpace (orderComplex (ExampleGapPoset G gStar)).Realization := by
  let K := orderComplex (ExampleGapPoset G gStar)
  let base : K.Realization := K.vertex ⟨1, 4⟩
  have hbase_vert : ∀ v : ExampleGapPoset G gStar, Joined (K.vertex v) base := fun v ↦ by
    rcases v with ⟨s, idx⟩
    fin_cases idx
    · exact joined_vertices_of_le (le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt]))
    · exact joined_vertices_of_le (le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt]))
    · exact joined_vertices_of_le (le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt]))
    · exact (joined_vertices_of_le (show (⟨s, 1⟩ : ExampleGapPoset G gStar) ≤ ⟨s, 3⟩ from
          le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt]))).symm.trans
        (joined_vertices_of_le (le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt])))
    · exact (joined_vertices_of_le (show (⟨1, 2⟩ : ExampleGapPoset G gStar) ≤ ⟨s, 4⟩ from
          le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt]))).symm.trans
        (joined_vertices_of_le (le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt])))
    · exact (joined_vertices_of_le (show (⟨1, 1⟩ : ExampleGapPoset G gStar) ≤ ⟨s, 5⟩ from
          le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt]))).symm.trans
        (joined_vertices_of_le (le_of_lt (by simp [ExampleGapPoset.lt_iff, ExampleGapPoset.Lt])))
  have hbase : ∀ x : K.Realization, Joined x base := fun x ↦ by
    obtain ⟨v, hxv⟩ := exists_vertex_joined K x
    exact hxv.trans (hbase_vert v)
  exact { nonempty := ⟨base⟩, joined := fun x y ↦ (hbase x).trans (hbase y).symm }

/-- For any monoid `G` and `k : ℕ`, the geometric realization of
`orderComplex (CrossTarget G (k + 1))` is path-connected. -/
theorem pathConnectedSpace_orderComplex_crossTarget (G : Type u) [Monoid G] (k : ℕ) :
    PathConnectedSpace (orderComplex (CrossTarget G (k + 1))).Realization := by
  let K := orderComplex (CrossTarget G (k + 1))
  let v₀ : CrossTarget G (k + 1) := ⟨1, 0⟩
  let v₁ : CrossTarget G (k + 1) := ⟨1, Fin.last (k + 1)⟩
  have hv₀₁ : Joined (K.vertex v₀) (K.vertex v₁) :=
    joined_vertices_of_le (le_of_lt (CrossTarget.lt_iff.mpr Fin.last_pos))
  have hbase_vert : ∀ v : CrossTarget G (k + 1), Joined (K.vertex v) (K.vertex v₁) := fun v ↦ by
    rcases lt_or_eq_of_le (Fin.le_last v.val) with hlt | heq
    · exact joined_vertices_of_le (le_of_lt (CrossTarget.lt_iff.mpr hlt))
    · have hv₀v : v₀ ≤ v := le_of_lt (CrossTarget.lt_iff.mpr (heq ▸ Fin.last_pos))
      exact (joined_vertices_of_le hv₀v).symm.trans hv₀₁
  have hbase : ∀ x : K.Realization, Joined x (K.vertex v₁) := fun x ↦ by
    obtain ⟨v, hxv⟩ := exists_vertex_joined K x
    exact hxv.trans (hbase_vert v)
  exact { nonempty := ⟨K.vertex v₁⟩, joined := fun x y ↦ (hbase x).trans (hbase y).symm }

end Papers.arxiv_2605_12909
