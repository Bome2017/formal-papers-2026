module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihide Hanaki, Yuto Sakata, Hiroki
   Yoshino, "Classification of skew left braces with additive group isomorphic to the infinite
   dihedral group", arXiv:2606.29641, https://arxiv.org/abs/2606.29641. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29641.Equivalence

/-!
# Main Results: Classification of Skew Left Braces with Additive Group $D_\infty$

This module completes the classification of skew left braces whose additive group is isomorphic to
the infinite dihedral group $D_\infty$ (`DihedralGroup 0`), together with the determination of the
multiplicative group structures of all ten isomorphism classes, proved under standard Lean axioms:

1. **Explicit coordinate multiplications and canonical skew left braces**: for each tag
   `i : DInfBraceTag`, we define the explicit $(a, s)$-coordinate circle operation
   `dInfCircleMul i` on $D_\infty$, prove `dInfCircleMul i x y = x * repGammaMap i x y`, and equip
   the dedicated carrier `DInfSkewBrace i` with additive operation $(a, s) + (b, t) = (a, s)(b, t)$
   and multiplicative operation `dInfCircleMul i`, obtaining ten canonical skew left braces with
   `SkewLeftBrace.IsTrivial (DInfSkewBrace i) ↔ i = .c1`.
2. **Classification and exact count $10$**: we prove that the ten skew left braces `DInfSkewBrace i`
   are pairwise non-isomorphic, that every skew left brace $A$ with additive group isomorphic to
   `Additive (DihedralGroup 0)` is isomorphic as a skew left brace to `DInfSkewBrace i` for a unique
   `i : DInfBraceTag`, and that both `SkewLeftBraceIsoClass (Additive (DihedralGroup 0))` and
   `Holomorph.RegularSubgroupConjClass (Additive (DihedralGroup 0))` have cardinality $10$.
3. **Multiplicative group structures**: we construct explicit multiplicative group isomorphisms
   identifying `(DInfSkewBrace i, *)` with `Multiplicative ℤ` for `.c21, .c41`, with
   `Multiplicative ℤ × Multiplicative (ZMod 2)` for `.c20, .c40`, with `DihedralGroup 0` for
   `.c1, .c3, .c50, .c60`, and with `DihedralGroup 0 × Multiplicative (ZMod 2)` for `.c51, .c61`,
   matching the explicit generator mappings on $x, y, z$, and prove that these four target groups
   are pairwise non-isomorphic.

## Main declarations

* `Papers.arxiv_2606_29641.dInfCircleMul`,
  `Papers.arxiv_2606_29641.dInfCircleMul_eq_mul_repGammaMap`: explicit coordinate circle
  multiplication formulas for all ten classes and agreement with $a \cdot \gamma(a)(b)$.
* `Papers.arxiv_2606_29641.DInfSkewBrace`, `Papers.arxiv_2606_29641.DInfSkewBrace.mkCoord`,
  `Papers.arxiv_2606_29641.DInfSkewBrace.equivGammaMapBrace`,
  `Papers.arxiv_2606_29641.DInfSkewBrace.addEquiv`,
  `Papers.arxiv_2606_29641.isTrivial_dInfSkewBrace_iff`: the ten canonical skew left braces on
  $D_\infty$, coordinate constructors, and triviality characterization.
* `Papers.arxiv_2606_29641.nonempty_skewLeftBraceEquiv_dInfSkewBrace_iff`,
  `Papers.arxiv_2606_29641.pairwise_isEmpty_skewLeftBraceEquiv_dInfSkewBrace`,
  `Papers.arxiv_2606_29641.existsUnique_dInfSkewBrace_of_addEquiv`,
  `Papers.arxiv_2606_29641.existsUnique_dInfSkewBrace_equiv`,
  `Papers.arxiv_2606_29641.existsUnique_dInfSkewBrace_of_skewLeftBraceOn`,
  `Papers.arxiv_2606_29641.dInfSkewBraceIsoClassEquivTag`,
  `Papers.arxiv_2606_29641.natCard_skewLeftBraceIsoClass_dInf`,
  `Papers.arxiv_2606_29641.natCard_regularSubgroupConjClass_dInf`: complete classification and
  exact count $10$.
* `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC21`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC41`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC20`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC40`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC1`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC3`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC50`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC60`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC51`,
  `Papers.arxiv_2606_29641.mulEquivDInfSkewBraceC61`,
  `Papers.arxiv_2606_29641.DInfMulGroupModel`,
  `Papers.arxiv_2606_29641.dInfSkewBraceMulEquivModel`,
  `Papers.arxiv_2606_29641.multiplicative_group_classification`: explicit multiplicative group
  isomorphisms for all ten classes and four-group classification.

## Source correspondence

* `hsyB20260814.tex`, Section 3, Theorem 3.1 (,
  lines 167–201 and 732–733): `dInfCircleMul`, `dInfCircleMul_eq_mul_repGammaMap`, `DInfSkewBrace`,
  `isTrivial_dInfSkewBrace_iff`, `nonempty_skewLeftBraceEquiv_dInfSkewBrace_iff`,
  `pairwise_isEmpty_skewLeftBraceEquiv_dInfSkewBrace`, `existsUnique_dInfSkewBrace_of_addEquiv`,
  `existsUnique_dInfSkewBrace_equiv`, `dInfSkewBraceIsoClassEquivTag`,
  `natCard_skewLeftBraceIsoClass_dInf`, `natCard_regularSubgroupConjClass_dInf`.
* `hsyB20260814.tex`, Section 3, Corollary 3.2 (lines 205–235):
  `mulEquivDInfSkewBraceC21`, `mulEquivDInfSkewBraceC41`, `mulEquivDInfSkewBraceC20`,
  `mulEquivDInfSkewBraceC40`, `mulEquivDInfSkewBraceC1`, `mulEquivDInfSkewBraceC3`,
  `mulEquivDInfSkewBraceC50`, `mulEquivDInfSkewBraceC60`, `mulEquivDInfSkewBraceC51`,
  `mulEquivDInfSkewBraceC61`, `dInfSkewBraceC21MulEquiv`, `dInfSkewBraceC41MulEquiv`,
  `dInfSkewBraceC20MulEquiv`, `dInfSkewBraceC40MulEquiv`, `dInfSkewBraceC1MulEquiv`,
  `dInfSkewBraceC3MulEquiv`, `dInfSkewBraceC50MulEquiv`, `dInfSkewBraceC60MulEquiv`,
  `dInfSkewBraceC51MulEquiv`, `dInfSkewBraceC61MulEquiv`, `dInfSkewBraceMulEquivModel`,
  `multiplicative_group_classification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_29641

open PaperLib (SkewLeftBraceEquiv)

/-! ### 1. Explicit Circle Multiplication Formulas on $D_\infty$ -/

@[simp] private theorem zmod2_one_add_one_eq : ((1 : ZMod 2) + 1) = 0 := by decide

private theorem intCast_zmod2_eq_zero_of_emod {a : ℤ} (h : a % 2 = 0) : (a : ZMod 2) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr (Int.dvd_of_emod_eq_zero h)

private theorem intCast_zmod2_eq_one_of_emod {a : ℤ} (h : a % 2 = 1) : (a : ZMod 2) = 1 := by
  have h0 : ((a - 1 : ℤ) : ZMod 2) = 0 := intCast_zmod2_eq_zero_of_emod (by omega)
  rw [Int.cast_sub, Int.cast_one] at h0
  exact sub_eq_zero.mp h0

private theorem intCast_zmod2_zmod2Sign (u : ZMod 2) : ((zmod2Sign u : ℤ) : ZMod 2) = 1 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> decide

private theorem intCast_zmod2_add_sign_mul (m n : ℤ) (u : ZMod 2) :
    ((m + zmod2Sign u * n : ℤ) : ZMod 2) = (m : ZMod 2) + (n : ZMod 2) := by
  simp only [Int.cast_add, Int.cast_mul, intCast_zmod2_zmod2Sign, one_mul]

private theorem even_of_emod_two_eq_zero {a : ℤ} (h : a % 2 = 0) : Even a :=
  even_iff_two_dvd.mpr (Int.dvd_of_emod_eq_zero h)

private theorem not_even_of_emod_two_eq_one {a : ℤ} (h : a % 2 = 1) : ¬Even a := by
  rw [even_iff_two_dvd]; omega

/-- Explicit coordinate circle multiplication $(a, s) \circ_i (b, t)$ on $D_\infty$
(`DihedralGroup 0`) for each of the ten classification tags `i : DInfBraceTag`, written in terms of
`(a, s) = (dInfFst x, dInfSnd x)` and `(b, t) = (dInfFst y, dInfSnd y)`. -/
def dInfCircleMul (i : DInfBraceTag) (x y : DihedralGroup 0) : DihedralGroup 0 :=
  let a := dInfFst x
  let s := dInfSnd x
  let b := dInfFst y
  let t := dInfSnd y
  match i with
  | .c1 => dInfMk (a + zmod2Sign s * b) (s + t)
  | .c20 => dInfMk (a + zmod2Sign s * b - 2 * a * zmod2ToInt t) (s + t)
  | .c21 =>
    dInfMk (a + zmod2Sign s * b - 2 * a * zmod2ToInt t +
      zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t)
  | .c3 => dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t)
  | .c40 => dInfMk (a + b) (s + t)
  | .c41 => dInfMk (a + b + zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t)
  | .c50 =>
    if Even a then dInfMk (a + zmod2Sign s * b) (s + t)
    else dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b) (s + t)
  | .c51 =>
    if Even a then dInfMk (a + zmod2Sign s * b) (s + t)
    else dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b + zmod2Sign s * 2 * zmod2ToInt t) (s + t)
  | .c60 =>
    if Even (a + zmod2ToInt s) then dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t)
    else dInfMk (a - b - 2 * a * zmod2ToInt t + 2 * zmod2ToInt t) (s + t)
  | .c61 =>
    if Even a then
      dInfMk (a - 2 * a * zmod2ToInt t + zmod2Sign s * b +
        4 * zmod2ToInt s * zmod2ToInt t) (s + t)
    else
      dInfMk (a - 2 * (a - 1) * zmod2ToInt t + (-1 : ℤ) ^ (s.val + 1) * b +
        zmod2Sign s * 2 * zmod2ToInt t) (s + t)

/-- Definitional equality for `dInfCircleMul`. -/
theorem dInfCircleMul_def (i : DInfBraceTag) (x y : DihedralGroup 0) :
    dInfCircleMul i x y =
      let a := dInfFst x; let s := dInfSnd x; let b := dInfFst y; let t := dInfSnd y
      match i with
      | .c1 => dInfMk (a + zmod2Sign s * b) (s + t)
      | .c20 => dInfMk (a + zmod2Sign s * b - 2 * a * zmod2ToInt t) (s + t)
      | .c21 => dInfMk (a + zmod2Sign s * b - 2 * a * zmod2ToInt t +
          zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t)
      | .c3 => dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t)
      | .c40 => dInfMk (a + b) (s + t)
      | .c41 => dInfMk (a + b + zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t)
      | .c50 => if Even a then dInfMk (a + zmod2Sign s * b) (s + t)
          else dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b) (s + t)
      | .c51 => if Even a then dInfMk (a + zmod2Sign s * b) (s + t)
          else dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b + zmod2Sign s * 2 * zmod2ToInt t) (s + t)
      | .c60 => if Even (a + zmod2ToInt s) then dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t)
          else dInfMk (a - b - 2 * a * zmod2ToInt t + 2 * zmod2ToInt t) (s + t)
      | .c61 => if Even a then dInfMk (a - 2 * a * zmod2ToInt t + zmod2Sign s * b +
            4 * zmod2ToInt s * zmod2ToInt t) (s + t)
          else dInfMk (a - 2 * (a - 1) * zmod2ToInt t + (-1 : ℤ) ^ (s.val + 1) * b +
            zmod2Sign s * 2 * zmod2ToInt t) (s + t) := rfl

/-- Explicit coordinate formulas for `dInfCircleMul` across all ten tags. -/
@[simp, grind =] theorem dInfCircleMul_c1 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c1 (dInfMk a s) (dInfMk b t) = dInfMk (a + zmod2Sign s * b) (s + t) := by
  simp [dInfCircleMul]

/-- For class `(1)`, `dInfCircleMul .c1` coincides with the group operation of $D_\infty$. -/
theorem dInfCircleMul_c1_eq_mul (x y : DihedralGroup 0) : dInfCircleMul .c1 x y = x * y := by
  rw [← dInfMk_dInfFst_dInfSnd x, ← dInfMk_dInfFst_dInfSnd y, dInfCircleMul_c1, dInfMk_mul]

@[simp, grind =] theorem dInfCircleMul_c20 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c20 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + zmod2Sign s * b - 2 * a * zmod2ToInt t) (s + t) := by simp [dInfCircleMul]
@[simp, grind =] theorem dInfCircleMul_c21 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c21 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + zmod2Sign s * b - 2 * a * zmod2ToInt t +
        zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t) := by simp [dInfCircleMul]
@[simp, grind =] theorem dInfCircleMul_c3 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c3 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t) := by simp [dInfCircleMul]
@[simp, grind =] theorem dInfCircleMul_c40 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c40 (dInfMk a s) (dInfMk b t) = dInfMk (a + b) (s + t) := by simp [dInfCircleMul]
@[simp, grind =] theorem dInfCircleMul_c41 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c41 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + b + zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t) := by simp [dInfCircleMul]
@[simp, grind =] theorem dInfCircleMul_c50 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c50 (dInfMk a s) (dInfMk b t) =
      if Even a then dInfMk (a + zmod2Sign s * b) (s + t)
      else dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b) (s + t) := by simp [dInfCircleMul]
theorem dInfCircleMul_c50_of_even {a : ℤ} (ha : Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c50 (dInfMk a s) (dInfMk b t) = dInfMk (a + zmod2Sign s * b) (s + t) := by
  rw [dInfCircleMul_c50, ite_eq_left ha]
theorem dInfCircleMul_c50_of_not_even {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c50 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b) (s + t) := by rw [dInfCircleMul_c50, ite_eq_right ha]
theorem dInfCircleMul_c50_of_not_even' {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c50 (dInfMk a s) (dInfMk b t) = dInfMk (a - zmod2Sign s * b) (s + t) := by
  rw [dInfCircleMul_c50_of_not_even ha, neg_one_pow_val_add_one]
  exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
@[simp, grind =] theorem dInfCircleMul_c51 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c51 (dInfMk a s) (dInfMk b t) =
      if Even a then dInfMk (a + zmod2Sign s * b) (s + t)
      else dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b + zmod2Sign s * 2 * zmod2ToInt t) (s + t) := by
  simp [dInfCircleMul]
theorem dInfCircleMul_c51_of_even {a : ℤ} (ha : Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c51 (dInfMk a s) (dInfMk b t) = dInfMk (a + zmod2Sign s * b) (s + t) := by
  rw [dInfCircleMul_c51, ite_eq_left ha]
theorem dInfCircleMul_c51_of_not_even {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c51 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + (-1 : ℤ) ^ (s.val + 1) * b + zmod2Sign s * 2 * zmod2ToInt t) (s + t) := by
  rw [dInfCircleMul_c51, ite_eq_right ha]
theorem dInfCircleMul_c51_of_not_even' {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c51 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - zmod2Sign s * b + zmod2Sign s * 2 * zmod2ToInt t) (s + t) := by
  rw [dInfCircleMul_c51_of_not_even ha, neg_one_pow_val_add_one]
  exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
@[simp, grind =] theorem dInfCircleMul_c60 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c60 (dInfMk a s) (dInfMk b t) =
      if Even (a + zmod2ToInt s) then dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t)
      else dInfMk (a - b - 2 * a * zmod2ToInt t + 2 * zmod2ToInt t) (s + t) := by
  simp [dInfCircleMul]
theorem dInfCircleMul_c60_of_even_add (a : ℤ) (s : ZMod 2) (h : Even (a + zmod2ToInt s))
    (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c60 (dInfMk a s) (dInfMk b t) =
      dInfMk (a + b - 2 * a * zmod2ToInt t) (s + t) := by rw [dInfCircleMul_c60, ite_eq_left h]
theorem dInfCircleMul_c60_of_not_even_add (a : ℤ) (s : ZMod 2) (h : ¬Even (a + zmod2ToInt s))
    (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c60 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - b - 2 * a * zmod2ToInt t + 2 * zmod2ToInt t) (s + t) := by
  rw [dInfCircleMul_c60, ite_eq_right h]
@[simp, grind =] theorem dInfCircleMul_c61 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c61 (dInfMk a s) (dInfMk b t) =
      if Even a then
        dInfMk (a - 2 * a * zmod2ToInt t + zmod2Sign s * b +
          4 * zmod2ToInt s * zmod2ToInt t) (s + t)
      else
        dInfMk (a - 2 * (a - 1) * zmod2ToInt t + (-1 : ℤ) ^ (s.val + 1) * b +
          zmod2Sign s * 2 * zmod2ToInt t) (s + t) := by simp [dInfCircleMul]
theorem dInfCircleMul_c61_of_even {a : ℤ} (ha : Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c61 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - 2 * a * zmod2ToInt t + zmod2Sign s * b +
        4 * zmod2ToInt s * zmod2ToInt t) (s + t) := by rw [dInfCircleMul_c61, ite_eq_left ha]
theorem dInfCircleMul_c61_of_not_even {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c61 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - 2 * (a - 1) * zmod2ToInt t + (-1 : ℤ) ^ (s.val + 1) * b +
        zmod2Sign s * 2 * zmod2ToInt t) (s + t) := by rw [dInfCircleMul_c61, ite_eq_right ha]
theorem dInfCircleMul_c61_of_not_even' {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    dInfCircleMul .c61 (dInfMk a s) (dInfMk b t) =
      dInfMk (a - 2 * (a - 1) * zmod2ToInt t - zmod2Sign s * b +
        zmod2Sign s * 2 * zmod2ToInt t) (s + t) := by
  rw [dInfCircleMul_c61_of_not_even ha, neg_one_pow_val_add_one]
  exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)

/-- Each of the ten explicit coordinate circle operations `dInfCircleMul i` coincides with
$x \cdot \gamma_i(x)(y)$ for the canonical representative $\gamma$-map `repGammaMap i`. -/
theorem dInfCircleMul_eq_mul_repGammaMap (i : DInfBraceTag) (x y : DihedralGroup 0) :
    dInfCircleMul i x y = x * repGammaMap i x y := by
  rw [← dInfMk_dInfFst_dInfSnd x, ← dInfMk_dInfFst_dInfSnd y]
  generalize dInfFst x = a, dInfSnd x = s, dInfFst y = b, dInfSnd y = t
  cases i with
  | c1 => rw [dInfCircleMul_c1, repGammaMap_c1, dInfMk_mul_gamma1_apply]
  | c20 =>
    rw [dInfCircleMul_c20, repGammaMap_c20, dInfMk_mul_gamma2_apply]
    exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
  | c21 =>
    rw [dInfCircleMul_c21, repGammaMap_c21, dInfMk_mul_gamma2_apply]
    exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
  | c3 => rw [dInfCircleMul_c3, repGammaMap_c3, dInfMk_mul_gamma3_apply]
  | c40 =>
    rw [dInfCircleMul_c40, repGammaMap_c40, dInfMk_mul_gamma4_apply]
    exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
  | c41 =>
    rw [dInfCircleMul_c41, repGammaMap_c41, dInfMk_mul_gamma4_apply]
    exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
  | c50 =>
    rw [repGammaMap_c50]
    by_cases ha : Even a
    · rw [dInfCircleMul_c50_of_even ha, dInfMk_mul_gamma5_apply_of_even 0 ha]
    · rw [dInfCircleMul_c50_of_not_even' ha, dInfMk_mul_gamma5_apply_of_not_even 0 ha]
      exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
  | c51 =>
    rw [repGammaMap_c51]
    by_cases ha : Even a
    · rw [dInfCircleMul_c51_of_even ha, dInfMk_mul_gamma5_apply_of_even 1 ha]
    · rw [dInfCircleMul_c51_of_not_even' ha, dInfMk_mul_gamma5_apply_of_not_even 1 ha]
      exact congrArg (fun z ↦ dInfMk z (s + t)) (by ring)
  | c60 =>
    rw [repGammaMap_c60]
    by_cases h : Even (a + zmod2ToInt s)
    · rw [dInfCircleMul_c60_of_even_add a s h, dInfMk_mul_gamma6_zero_apply_of_even_add a s h]
    · rw [dInfCircleMul_c60_of_not_even_add a s h,
        dInfMk_mul_gamma6_zero_apply_of_not_even_add a s h]
  | c61 =>
    rw [repGammaMap_c61]
    by_cases ha : Even a
    · rw [dInfCircleMul_c61_of_even ha, dInfMk_mul_gamma6_one_apply_of_even ha]
    · rw [dInfCircleMul_c61_of_not_even' ha, dInfMk_mul_gamma6_one_apply_of_not_even ha]

/-! ### 2. The Ten Canonical Skew Left Braces on $D_\infty$ -/

/-- Carrier of the $i$-th canonical skew left brace (`i : DInfBraceTag`) with additive group
$(D_\infty, \cdot)$ and explicit circle multiplication `dInfCircleMul i`. -/
structure DInfSkewBrace (i : DInfBraceTag) where
  /-- Wrap an element of `DihedralGroup 0` into `DInfSkewBrace i`. -/
  ofMul ::
  /-- Extract the underlying element of `DihedralGroup 0`. -/
  toMul : DihedralGroup 0
  deriving DecidableEq

namespace DInfSkewBrace

section InstancesAndAPI

variable {i : DInfBraceTag}

/-- Extensionality for `DInfSkewBrace i`. -/
@[ext] theorem ext {x y : DInfSkewBrace i} (h : x.toMul = y.toMul) : x = y := by
  cases x; cases y; cases h; rfl

@[simp, grind =] theorem ofMul_toMul (x : DInfSkewBrace i) : ofMul x.toMul = x := rfl

/-- Additive group structure on `DInfSkewBrace i` inherited from the group operation of
`DihedralGroup 0`. -/
instance instAddGroup (i : DInfBraceTag) : AddGroup (DInfSkewBrace i) where
  zero := ⟨1⟩; add x y := ⟨x.toMul * y.toMul⟩; neg x := ⟨x.toMul⁻¹⟩
  sub x y := ⟨x.toMul * y.toMul⁻¹⟩; nsmul n x := ⟨x.toMul ^ n⟩; zsmul n x := ⟨x.toMul ^ n⟩
  add_assoc x y z := by exact ext (mul_assoc x.toMul y.toMul z.toMul)
  zero_add x := by exact ext (one_mul x.toMul)
  add_zero x := by exact ext (mul_one x.toMul)
  neg_add_cancel x := by exact ext (inv_mul_cancel x.toMul)
  sub_eq_add_neg _ _ := by rfl
  nsmul_zero x := by exact ext (pow_zero x.toMul)
  nsmul_succ n x := by exact ext (pow_succ x.toMul n)
  zsmul_zero' x := by exact ext (zpow_zero x.toMul)
  zsmul_succ' n x := by exact ext (DivInvMonoid.zpow_succ' n x.toMul)
  zsmul_neg' n x := by exact ext (DivInvMonoid.zpow_neg' n x.toMul)

@[simp, grind =] theorem toMul_zero : (0 : DInfSkewBrace i).toMul = 1 := rfl
@[simp, grind =] theorem toMul_add (x y : DInfSkewBrace i) : (x + y).toMul = x.toMul * y.toMul :=
  rfl
@[simp, grind =] theorem toMul_neg (x : DInfSkewBrace i) : (-x).toMul = x.toMul⁻¹ := rfl
@[simp, grind =] theorem toMul_sub (x y : DInfSkewBrace i) :
    (x - y).toMul = x.toMul * y.toMul⁻¹ := rfl
theorem ofMul_add_ofMul (a b : DihedralGroup 0) :
    (ofMul a : DInfSkewBrace i) + ofMul b = ofMul (a * b) := rfl

/-- Multiplicative group structure on `DInfSkewBrace i` whose multiplication is definitionally
`⟨dInfCircleMul i x.toMul y.toMul⟩`. -/
instance instGroup (i : DInfBraceTag) : Group (DInfSkewBrace i) where
  one := ⟨1⟩
  mul x y := ⟨dInfCircleMul i x.toMul y.toMul⟩
  inv x := ⟨(repGammaMap i x.toMul)⁻¹ x.toMul⁻¹⟩
  mul_assoc x y z := by
    apply ext
    change dInfCircleMul i (dInfCircleMul i x.toMul y.toMul) z.toMul =
      dInfCircleMul i x.toMul (dInfCircleMul i y.toMul z.toMul)
    simp only [dInfCircleMul_eq_mul_repGammaMap]
    exact congrArg GammaMapBrace.toMul
      (mul_assoc (⟨x.toMul⟩ : GammaMapBrace (repGammaMap i)) ⟨y.toMul⟩ ⟨z.toMul⟩)
  one_mul x := by
    apply ext; change dInfCircleMul i 1 x.toMul = x.toMul; rw [dInfCircleMul_eq_mul_repGammaMap]
    exact congrArg GammaMapBrace.toMul (one_mul (⟨x.toMul⟩ : GammaMapBrace (repGammaMap i)))
  mul_one x := by
    apply ext; change dInfCircleMul i x.toMul 1 = x.toMul; rw [dInfCircleMul_eq_mul_repGammaMap]
    exact congrArg GammaMapBrace.toMul (mul_one (⟨x.toMul⟩ : GammaMapBrace (repGammaMap i)))
  inv_mul_cancel x := by
    apply ext
    change dInfCircleMul i ((repGammaMap i x.toMul)⁻¹ x.toMul⁻¹) x.toMul = 1
    rw [dInfCircleMul_eq_mul_repGammaMap]
    exact congrArg GammaMapBrace.toMul (inv_mul_cancel (⟨x.toMul⟩ : GammaMapBrace (repGammaMap i)))

@[simp, grind =] theorem toMul_one : (1 : DInfSkewBrace i).toMul = 1 := rfl
@[simp, grind =] theorem toMul_mul (x y : DInfSkewBrace i) :
    (x * y).toMul = dInfCircleMul i x.toMul y.toMul := rfl
@[simp, grind =] theorem toMul_inv (x : DInfSkewBrace i) :
    x⁻¹.toMul = (repGammaMap i x.toMul)⁻¹ x.toMul⁻¹ := rfl
theorem ofMul_mul_ofMul (a b : DihedralGroup 0) :
    (ofMul a : DInfSkewBrace i) * ofMul b = ofMul (dInfCircleMul i a b) := rfl

/-- `DInfSkewBrace i` is a skew left brace for each `i : DInfBraceTag`. -/
instance instSkewLeftBrace (i : DInfBraceTag) : SkewLeftBrace (DInfSkewBrace i) where
  mul_add x y z := by
    apply ext
    simp only [toMul_mul, toMul_add, toMul_sub, dInfCircleMul_eq_mul_repGammaMap]
    exact congrArg GammaMapBrace.toMul
      (SkewLeftBrace.mul_add (⟨x.toMul⟩ : GammaMapBrace (repGammaMap i)) ⟨y.toMul⟩ ⟨z.toMul⟩)

instance instInhabited (i : DInfBraceTag) : Inhabited (DInfSkewBrace i) := ⟨1⟩

/-- Canonical skew left brace isomorphism between `DInfSkewBrace i` and
`GammaMapBrace (repGammaMap i)` acting as the identity on underlying elements of $D_\infty$. -/
def equivGammaMapBrace (i : DInfBraceTag) :
    SkewLeftBraceEquiv (DInfSkewBrace i) (GammaMapBrace (repGammaMap i)) where
  toFun x := ⟨x.toMul⟩; invFun y := ⟨y.toMul⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := GammaMapBrace.ext (dInfCircleMul_eq_mul_repGammaMap i x.toMul y.toMul)

@[simp, grind =] theorem toMul_equivGammaMapBrace (i : DInfBraceTag) (x : DInfSkewBrace i) :
    (equivGammaMapBrace i x).toMul = x.toMul := rfl
@[simp, grind =] theorem toMul_equivGammaMapBrace_symm (i : DInfBraceTag)
    (y : GammaMapBrace (repGammaMap i)) : ((equivGammaMapBrace i).symm y).toMul = y.toMul := rfl

/-- Canonical additive group isomorphism `(DInfSkewBrace i, +) ≃+ Additive (DihedralGroup 0)`. -/
def addEquiv (i : DInfBraceTag) : DInfSkewBrace i ≃+ Additive (DihedralGroup 0) :=
  ⟨⟨fun x ↦ Additive.ofMul x.toMul, fun g ↦ ofMul (Additive.toMul g), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩

@[simp, grind =] theorem addEquiv_apply (i : DInfBraceTag) (x : DInfSkewBrace i) :
    addEquiv i x = Additive.ofMul x.toMul := rfl
@[simp, grind =] theorem addEquiv_symm_apply (i : DInfBraceTag) (g : Additive (DihedralGroup 0)) :
    (addEquiv i).symm g = ofMul (Additive.toMul g) := rfl

/-- Coordinate constructor $(a, s) = x^a y^s$ in `DInfSkewBrace i` for $a \in \mathbb{Z}$ and
$s \in \mathbb{Z}_2$. -/
def mkCoord {i : DInfBraceTag} (a : ℤ) (s : ZMod 2) : DInfSkewBrace i := ofMul (dInfMk a s)

/-- Definitional equality for `DInfSkewBrace.mkCoord`. -/
theorem mkCoord_def {i : DInfBraceTag} (a : ℤ) (s : ZMod 2) :
    mkCoord (i := i) a s = ofMul (dInfMk a s) := rfl
@[simp, grind =] theorem toMul_mkCoord {i : DInfBraceTag} (a : ℤ) (s : ZMod 2) :
    (mkCoord (i := i) a s).toMul = dInfMk a s := rfl
@[simp, grind =] theorem mkCoord_dInfFst_dInfSnd (x : DInfSkewBrace i) :
    mkCoord (dInfFst x.toMul) (dInfSnd x.toMul) = x :=
  ext (dInfMk_dInfFst_dInfSnd x.toMul)

/-- Coordinate bijection $\mathbb{Z} \times \mathbb{Z}_2 \simeq \mathtt{DInfSkewBrace\ i}$. -/
def coordEquiv (i : DInfBraceTag) : ℤ × ZMod 2 ≃ DInfSkewBrace i :=
  ⟨fun p ↦ mkCoord p.1 p.2, fun x ↦ (dInfFst x.toMul, dInfSnd x.toMul),
    fun p ↦ Prod.ext (dInfFst_dInfMk p.1 p.2) (dInfSnd_dInfMk p.1 p.2), mkCoord_dInfFst_dInfSnd⟩

@[simp, grind =] theorem coordEquiv_apply (i : DInfBraceTag) (p : ℤ × ZMod 2) :
    coordEquiv i p = mkCoord p.1 p.2 := rfl
@[simp, grind =] theorem coordEquiv_symm_apply (i : DInfBraceTag) (x : DInfSkewBrace i) :
    (coordEquiv i).symm x = (dInfFst x.toMul, dInfSnd x.toMul) := rfl
@[simp, grind =] theorem mkCoord_inj {a b : ℤ} {s t : ZMod 2} :
    mkCoord (i := i) a s = mkCoord b t ↔ a = b ∧ s = t := by
  rw [DInfSkewBrace.ext_iff, toMul_mkCoord, toMul_mkCoord, dInfMk_inj]
@[simp, grind =] theorem mkCoord_zero_zero : mkCoord (i := i) 0 0 = 1 := rfl
theorem mkCoord_zero_zero_eq_zero : mkCoord (i := i) 0 0 = 0 := rfl

/-- Universal quantification over `DInfSkewBrace i` in $(a, s)$ coordinates. -/
theorem forall_mkCoord_iff {P : DInfSkewBrace i → Prop} :
    (∀ x : DInfSkewBrace i, P x) ↔ ∀ (a : ℤ) (s : ZMod 2), P (mkCoord a s) :=
  ⟨fun h a s ↦ h (mkCoord a s),
   fun h x ↦ mkCoord_dInfFst_dInfSnd x ▸ h (dInfFst x.toMul) (dInfSnd x.toMul)⟩

/-- Addition and negation in `DInfSkewBrace i` in $(a, s)$ coordinates. -/
@[simp, grind =] theorem mkCoord_add (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := i) a s + mkCoord b t = mkCoord (a + zmod2Sign s * b) (s + t) :=
  ext (dInfMk_mul a s b t)

@[simp, grind =] theorem mkCoord_neg (a : ℤ) (s : ZMod 2) :
    -mkCoord (i := i) a s = mkCoord (-zmod2Sign s * a) s :=
  ext (dInfMk_inv a s)

/-- Circle multiplication on `mkCoord` wraps `dInfCircleMul i`. -/
theorem mkCoord_mul (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := i) a s * mkCoord b t = ofMul (dInfCircleMul i (dInfMk a s) (dInfMk b t)) := rfl

/-- Explicit multiplication formulas on `mkCoord` for all ten classes. -/
@[simp, grind =] theorem mkCoord_mul_c1 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c1) a s * mkCoord b t = mkCoord (a + zmod2Sign s * b) (s + t) :=
  ext (dInfCircleMul_c1 a s b t)
@[simp, grind =] theorem mkCoord_mul_c20 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c20) a s * mkCoord b t =
      mkCoord (a + zmod2Sign s * b - 2 * a * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c20 a s b t)
@[simp, grind =] theorem mkCoord_mul_c21 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c21) a s * mkCoord b t =
      mkCoord (a + zmod2Sign s * b - 2 * a * zmod2ToInt t +
        zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c21 a s b t)
@[simp, grind =] theorem mkCoord_mul_c3 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c3) a s * mkCoord b t = mkCoord (a + b - 2 * a * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c3 a s b t)
@[simp, grind =] theorem mkCoord_mul_c40 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c40) a s * mkCoord b t = mkCoord (a + b) (s + t) :=
  ext (dInfCircleMul_c40 a s b t)
@[simp, grind =] theorem mkCoord_mul_c41 (a : ℤ) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c41) a s * mkCoord b t =
      mkCoord (a + b + zmod2Sign s * zmod2ToInt s * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c41 a s b t)
theorem mkCoord_mul_c50_of_even {a : ℤ} (ha : Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c50) a s * mkCoord b t = mkCoord (a + zmod2Sign s * b) (s + t) :=
  ext (dInfCircleMul_c50_of_even ha s b t)
theorem mkCoord_mul_c50_of_not_even {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c50) a s * mkCoord b t = mkCoord (a + (-1 : ℤ) ^ (s.val + 1) * b) (s + t) :=
  ext (dInfCircleMul_c50_of_not_even ha s b t)
theorem mkCoord_mul_c51_of_even {a : ℤ} (ha : Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c51) a s * mkCoord b t = mkCoord (a + zmod2Sign s * b) (s + t) :=
  ext (dInfCircleMul_c51_of_even ha s b t)
theorem mkCoord_mul_c51_of_not_even {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c51) a s * mkCoord b t =
      mkCoord (a + (-1 : ℤ) ^ (s.val + 1) * b + zmod2Sign s * 2 * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c51_of_not_even ha s b t)
theorem mkCoord_mul_c60_of_even_add (a : ℤ) (s : ZMod 2) (h : Even (a + zmod2ToInt s))
    (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c60) a s * mkCoord b t = mkCoord (a + b - 2 * a * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c60_of_even_add a s h b t)
theorem mkCoord_mul_c60_of_not_even_add (a : ℤ) (s : ZMod 2) (h : ¬Even (a + zmod2ToInt s))
    (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c60) a s * mkCoord b t =
      mkCoord (a - b - 2 * a * zmod2ToInt t + 2 * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c60_of_not_even_add a s h b t)
theorem mkCoord_mul_c61_of_even {a : ℤ} (ha : Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c61) a s * mkCoord b t =
      mkCoord (a - 2 * a * zmod2ToInt t + zmod2Sign s * b +
        4 * zmod2ToInt s * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c61_of_even ha s b t)
theorem mkCoord_mul_c61_of_not_even {a : ℤ} (ha : ¬Even a) (s : ZMod 2) (b : ℤ) (t : ZMod 2) :
    mkCoord (i := .c61) a s * mkCoord b t =
      mkCoord (a - 2 * (a - 1) * zmod2ToInt t + (-1 : ℤ) ^ (s.val + 1) * b +
        zmod2Sign s * 2 * zmod2ToInt t) (s + t) :=
  ext (dInfCircleMul_c61_of_not_even ha s b t)

/-- Isomorphism class in `SkewLeftBraceIsoClass (Additive (DihedralGroup 0))` represented by
`DInfSkewBrace i`. -/
def toIsoClass (i : DInfBraceTag) : SkewLeftBraceIsoClass (Additive (DihedralGroup 0)) :=
  SkewLeftBraceIsoClass.ofAddEquiv (addEquiv i)

/-- Definitional equality for `DInfSkewBrace.toIsoClass`. -/
theorem toIsoClass_def (i : DInfBraceTag) :
    toIsoClass i = SkewLeftBraceIsoClass.ofAddEquiv (addEquiv i) := rfl

/-- `DInfSkewBrace.toIsoClass i` coincides with `(repGammaMap i).toIsoClass`. -/
theorem toIsoClass_eq_repGammaMap (i : DInfBraceTag) :
    toIsoClass i = (repGammaMap i).toIsoClass := by
  rw [toIsoClass_def, GammaMap.toIsoClass_def, SkewLeftBraceIsoClass.ofAddEquiv_eq_iff]
  exact ⟨equivGammaMapBrace i⟩

end InstancesAndAPI

end DInfSkewBrace

/-- Class `.c1` defines the trivial skew left brace on $D_\infty$. -/
theorem isTrivial_dInfSkewBrace_c1 : SkewLeftBrace.IsTrivial (DInfSkewBrace .c1) :=
  SkewLeftBrace.isTrivial_iff.mpr fun x y ↦
    DInfSkewBrace.ext (dInfCircleMul_c1_eq_mul x.toMul y.toMul)

/-- Among the ten canonical skew left braces `DInfSkewBrace i`, only `.c1` is trivial. -/
@[grind =] theorem isTrivial_dInfSkewBrace_iff (i : DInfBraceTag) :
    SkewLeftBrace.IsTrivial (DInfSkewBrace i) ↔ i = .c1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isTrivial_dInfSkewBrace_c1⟩
  rw [SkewLeftBrace.isTrivial_iff] at h
  apply repGammaMap_inj.mp
  ext g b
  have hi : g * repGammaMap i g b = g * b := by
    rw [← dInfCircleMul_eq_mul_repGammaMap]
    exact congrArg DInfSkewBrace.toMul (h ⟨g⟩ ⟨b⟩)
  have hc1 : g * repGammaMap .c1 g b = g * b := by
    rw [← dInfCircleMul_eq_mul_repGammaMap, dInfCircleMul_c1_eq_mul]
  exact mul_left_cancel (hi.trans hc1.symm)

/-! ### 3. Main Classification and Exact Count $10$ -/

/-- The ten skew left braces `DInfSkewBrace i` are pairwise non-isomorphic: `DInfSkewBrace i` and
`DInfSkewBrace j` are isomorphic as skew left braces if and only if `i = j`. -/
@[simp, grind =] theorem nonempty_skewLeftBraceEquiv_dInfSkewBrace_iff {i j : DInfBraceTag} :
    Nonempty (SkewLeftBraceEquiv (DInfSkewBrace i) (DInfSkewBrace j)) ↔ i = j := by
  rw [← repGammaMap_equiv_iff, ← nonempty_skewLeftBraceEquiv_gammaMapBrace_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(DInfSkewBrace.equivGammaMapBrace i).symm.trans
      (e.trans (DInfSkewBrace.equivGammaMapBrace j))⟩,
    fun ⟨e⟩ ↦ ⟨(DInfSkewBrace.equivGammaMapBrace i).trans
      (e.trans (DInfSkewBrace.equivGammaMapBrace j).symm)⟩⟩

/-- Pairwise emptiness of skew left brace isomorphisms between distinct `DInfSkewBrace i` and
`DInfSkewBrace j`. -/
theorem pairwise_isEmpty_skewLeftBraceEquiv_dInfSkewBrace :
    Pairwise fun i j : DInfBraceTag ↦
      IsEmpty (SkewLeftBraceEquiv (DInfSkewBrace i) (DInfSkewBrace j)) :=
  fun _ _ hij ↦ ⟨fun e ↦ hij (nonempty_skewLeftBraceEquiv_dInfSkewBrace_iff.mp ⟨e⟩)⟩

/-- Every skew left brace $A$ equipped with an additive isomorphism
$e : A \simeq_+ \mathrm{Additive}(D_\infty)$ is isomorphic as a skew left brace to `DInfSkewBrace i`
for a unique tag `i : DInfBraceTag`. -/
theorem existsUnique_dInfSkewBrace_of_addEquiv {A : Type*} [SkewLeftBrace A]
    (e : A ≃+ Additive (DihedralGroup 0)) :
    ∃! i : DInfBraceTag, Nonempty (SkewLeftBraceEquiv A (DInfSkewBrace i)) := by
  obtain ⟨γ, ⟨eγ⟩⟩ := exists_gammaMap_skewLeftBraceEquiv e
  obtain ⟨i, hi, _⟩ := existsUnique_dInfBraceTag_equiv γ
  obtain ⟨eRep⟩ := nonempty_skewLeftBraceEquiv_gammaMapBrace_iff.mpr hi
  let ei : SkewLeftBraceEquiv A (DInfSkewBrace i) :=
    eγ.trans (eRep.trans (DInfSkewBrace.equivGammaMapBrace i).symm)
  exact ⟨i, ⟨ei⟩, fun j ⟨ej⟩ ↦
    nonempty_skewLeftBraceEquiv_dInfSkewBrace_iff.mp ⟨ej.symm.trans ei⟩⟩

/-- Complete classification of skew left braces with additive group isomorphic to the infinite
dihedral group $D_\infty$: if $(A, +) \simeq_+ \mathrm{Additive}(D_\infty)$, then $A$ is isomorphic
as a skew left brace to `DInfSkewBrace i` for a unique `i : DInfBraceTag`. -/
theorem existsUnique_dInfSkewBrace_equiv {A : Type*} [SkewLeftBrace A]
    (hA : Nonempty (A ≃+ Additive (DihedralGroup 0))) :
    ∃! i : DInfBraceTag, Nonempty (SkewLeftBraceEquiv A (DInfSkewBrace i)) := by
  obtain ⟨e⟩ := hA; exact existsUnique_dInfSkewBrace_of_addEquiv e

/-- Every skew left brace structure `B : SkewLeftBraceOn (Additive (DihedralGroup 0))` directly on
`Additive (DihedralGroup 0)` is isomorphic to `DInfSkewBrace i` for a unique `i : DInfBraceTag`. -/
theorem existsUnique_dInfSkewBrace_of_skewLeftBraceOn
    (B : SkewLeftBraceOn (Additive (DihedralGroup 0))) :
    ∃! i : DInfBraceTag, Nonempty (SkewLeftBraceEquiv B.Carrier (DInfSkewBrace i)) :=
  existsUnique_dInfSkewBrace_of_addEquiv B.addEquiv

/-- Bijection between isomorphism classes of skew left braces with additive group $D_\infty$ and the
ten-element tag type `DInfBraceTag`. -/
noncomputable def dInfSkewBraceIsoClassEquivTag :
    SkewLeftBraceIsoClass (Additive (DihedralGroup 0)) ≃ DInfBraceTag :=
  (isoClassEquivGammaMapClass (DihedralGroup 0)).trans gammaMapEquivClassEquivTag

/-- Bijection from `DInfBraceTag` to `SkewLeftBraceIsoClass (Additive (DihedralGroup 0))` sending
`i` to `DInfSkewBrace.toIsoClass i`. -/
noncomputable def tagEquivDInfSkewBraceIsoClass :
    DInfBraceTag ≃ SkewLeftBraceIsoClass (Additive (DihedralGroup 0)) :=
  dInfSkewBraceIsoClassEquivTag.symm

@[simp, grind =] theorem tagEquivDInfSkewBraceIsoClass_apply (i : DInfBraceTag) :
    tagEquivDInfSkewBraceIsoClass i = DInfSkewBrace.toIsoClass i := by
  change (isoClassEquivGammaMapClass (DihedralGroup 0)).symm (gammaMapEquivClassEquivTag.symm i) = _
  rw [gammaMapEquivClassEquivTag_symm_apply, isoClassEquivGammaMapClass_symm_mk,
    DInfSkewBrace.toIsoClass_eq_repGammaMap]

@[simp, grind =] theorem dInfSkewBraceIsoClassEquivTag_symm_apply (i : DInfBraceTag) :
    dInfSkewBraceIsoClassEquivTag.symm i = DInfSkewBrace.toIsoClass i :=
  tagEquivDInfSkewBraceIsoClass_apply i

@[simp, grind =] theorem dInfSkewBraceIsoClassEquivTag_toIsoClass (i : DInfBraceTag) :
    dInfSkewBraceIsoClassEquivTag (DInfSkewBrace.toIsoClass i) = i := by
  rw [← dInfSkewBraceIsoClassEquivTag_symm_apply]
  exact dInfSkewBraceIsoClassEquivTag.apply_symm_apply i

/-- Finite enumeration of `SkewLeftBraceIsoClass (Additive (DihedralGroup 0))`. -/
noncomputable instance instFintypeSkewLeftBraceIsoClassDInf :
    Fintype (SkewLeftBraceIsoClass (Additive (DihedralGroup 0))) :=
  Fintype.ofEquiv DInfBraceTag tagEquivDInfSkewBraceIsoClass

/-- There are `Fintype.card = 10` isomorphism classes of skew left braces with additive group
$D_\infty$. -/
@[simp, grind =] theorem card_skewLeftBraceIsoClass_dInf :
    Fintype.card (SkewLeftBraceIsoClass (Additive (DihedralGroup 0))) = 10 :=
  Fintype.card_congr dInfSkewBraceIsoClassEquivTag

/-- Exact count: there are precisely $10$ isomorphism classes of skew left braces with additive
group isomorphic to the infinite dihedral group $D_\infty$. -/
theorem natCard_skewLeftBraceIsoClass_dInf :
    Nat.card (SkewLeftBraceIsoClass (Additive (DihedralGroup 0))) = 10 := by
  rw [Nat.card_congr dInfSkewBraceIsoClassEquivTag, natCard_dInfBraceTag]

/-- Bijection between conjugacy classes of regular subgroups of $\mathrm{Hol}(D_\infty)$ and
`DInfBraceTag`. -/
noncomputable def regularSubgroupConjClassDInfEquivTag :
    Holomorph.RegularSubgroupConjClass (Additive (DihedralGroup 0)) ≃ DInfBraceTag :=
  (regularSubgroupConjClassEquivGammaMapClass (DihedralGroup 0)).trans gammaMapEquivClassEquivTag

/-- Finite enumeration of `Holomorph.RegularSubgroupConjClass (Additive (DihedralGroup 0))`. -/
noncomputable instance instFintypeRegularSubgroupConjClassDInf :
    Fintype (Holomorph.RegularSubgroupConjClass (Additive (DihedralGroup 0))) :=
  Fintype.ofEquiv DInfBraceTag regularSubgroupConjClassDInfEquivTag.symm

/-- There are `Fintype.card = 10` conjugacy classes of regular subgroups of
$\mathrm{Hol}(D_\infty)$. -/
@[simp, grind =] theorem card_regularSubgroupConjClass_dInf :
    Fintype.card (Holomorph.RegularSubgroupConjClass (Additive (DihedralGroup 0))) = 10 :=
  Fintype.card_congr regularSubgroupConjClassDInfEquivTag

/-- Exact count: there are precisely $10$ conjugacy classes of regular subgroups of
$\mathrm{Hol}(D_\infty)$. -/
theorem natCard_regularSubgroupConjClass_dInf :
    Nat.card (Holomorph.RegularSubgroupConjClass (Additive (DihedralGroup 0))) = 10 := by
  rw [Nat.card_congr regularSubgroupConjClassDInfEquivTag, natCard_dInfBraceTag]

/-! ### 4. Multiplicative Group Structures of the Ten Skew Left Braces -/

section MultiplicativeGroups

open DInfSkewBrace

/-! #### Cases `(2, 1)` and `(4, 1)`: Multiplicative Group Isomorphic to $\mathbb{Z}$ -/

/-- Multiplicative group isomorphism `(DInfSkewBrace .c21, *) ≃* Multiplicative ℤ` sending
`(a, s)` to `-2 * (-1)^s * a + s`, whose inverse sends the generator `ofAdd 1` to `(0, 1)`. -/
def dInfSkewBraceC21MulEquiv : DInfSkewBrace .c21 ≃* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd
    (-2 * zmod2Sign (dInfSnd x.toMul) * dInfFst x.toMul + zmod2ToInt (dInfSnd x.toMul))
  invFun n := mkCoord (-zmod2Sign (n.toAdd : ZMod 2) * (n.toAdd / 2)) (n.toAdd : ZMod 2)
  left_inv x := by
    rw [← mkCoord_dInfFst_dInfSnd x]
    generalize dInfFst x.toMul = a, dInfSnd x.toMul = s
    simp only [toMul_mkCoord, dInfFst_dInfMk, dInfSnd_dInfMk, toAdd_ofAdd]
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · have hm : (-2 * 1 * a + 0) % 2 = 0 := by omega
      rw [zmod2Sign_zero, zmod2ToInt_zero, intCast_zmod2_eq_zero_of_emod hm]
      exact congrArg (fun z ↦ mkCoord z 0) (by simp; omega)
    · have hm : (-2 * -1 * a + 1) % 2 = 1 := by omega
      rw [zmod2Sign_one, zmod2ToInt_one, intCast_zmod2_eq_one_of_emod hm]
      exact congrArg (fun z ↦ mkCoord z 1) (by simp; omega)
  right_inv n := by
    apply Multiplicative.toAdd.injective
    dsimp only
    rcases Int.emod_two_eq_zero_or_one n.toAdd with hn | hn
    · rw [intCast_zmod2_eq_zero_of_emod hn]; simp; omega
    · rw [intCast_zmod2_eq_one_of_emod hn]; simp; omega
  map_mul' x y := by
    rw [← mkCoord_dInfFst_dInfSnd x, ← mkCoord_dInfFst_dInfSnd y]
    generalize dInfFst x.toMul = a, dInfSnd x.toMul = s, dInfFst y.toMul = b, dInfSnd y.toMul = t
    apply Multiplicative.toAdd.injective
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp <;> ring

/-- Multiplicative group isomorphism `Multiplicative ℤ ≃* DInfSkewBrace .c21` sending `ofAdd 1` to
`(0, 1)`. -/
def mulEquivDInfSkewBraceC21 : Multiplicative ℤ ≃* DInfSkewBrace .c21 :=
  dInfSkewBraceC21MulEquiv.symm

@[simp, grind =] theorem dInfSkewBraceC21MulEquiv_mkCoord (a : ℤ) (s : ZMod 2) :
    dInfSkewBraceC21MulEquiv (mkCoord a s) =
      Multiplicative.ofAdd (-2 * zmod2Sign s * a + zmod2ToInt s) := by
  simp [dInfSkewBraceC21MulEquiv]
@[simp, grind =] theorem mulEquivDInfSkewBraceC21_ofAdd_one :
    mulEquivDInfSkewBraceC21 (Multiplicative.ofAdd 1) = mkCoord 0 1 := rfl

/-- Multiplicative group isomorphism `(DInfSkewBrace .c41, *) ≃* Multiplicative ℤ` sending
`(a, s)` to `-2 * a + s`, whose inverse sends the generator `ofAdd 1` to `(0, 1)`. -/
def dInfSkewBraceC41MulEquiv : DInfSkewBrace .c41 ≃* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (-2 * dInfFst x.toMul + zmod2ToInt (dInfSnd x.toMul))
  invFun n := mkCoord (-(n.toAdd / 2)) (n.toAdd : ZMod 2)
  left_inv x := by
    rw [← mkCoord_dInfFst_dInfSnd x]
    generalize dInfFst x.toMul = a, dInfSnd x.toMul = s
    simp only [toMul_mkCoord, dInfFst_dInfMk, dInfSnd_dInfMk, toAdd_ofAdd]
    rcases zmod2_eq_zero_or_one s with rfl | rfl
    · have hm : (-2 * a + 0) % 2 = 0 := by omega
      rw [zmod2ToInt_zero, intCast_zmod2_eq_zero_of_emod hm]
      exact congrArg (fun z ↦ mkCoord z 0) (by omega)
    · have hm : (-2 * a + 1) % 2 = 1 := by omega
      rw [zmod2ToInt_one, intCast_zmod2_eq_one_of_emod hm]
      exact congrArg (fun z ↦ mkCoord z 1) (by omega)
  right_inv n := by
    apply Multiplicative.toAdd.injective
    dsimp only
    rcases Int.emod_two_eq_zero_or_one n.toAdd with hn | hn
    · rw [intCast_zmod2_eq_zero_of_emod hn]; simp; omega
    · rw [intCast_zmod2_eq_one_of_emod hn]; simp; omega
  map_mul' x y := by
    rw [← mkCoord_dInfFst_dInfSnd x, ← mkCoord_dInfFst_dInfSnd y]
    generalize dInfFst x.toMul = a, dInfSnd x.toMul = s, dInfFst y.toMul = b, dInfSnd y.toMul = t
    apply Multiplicative.toAdd.injective
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp <;> ring

/-- Multiplicative group isomorphism `Multiplicative ℤ ≃* DInfSkewBrace .c41` sending `ofAdd 1` to
`(0, 1)`. -/
def mulEquivDInfSkewBraceC41 : Multiplicative ℤ ≃* DInfSkewBrace .c41 :=
  dInfSkewBraceC41MulEquiv.symm

@[simp, grind =] theorem dInfSkewBraceC41MulEquiv_mkCoord (a : ℤ) (s : ZMod 2) :
    dInfSkewBraceC41MulEquiv (mkCoord a s) = Multiplicative.ofAdd (-2 * a + zmod2ToInt s) := by
  simp [dInfSkewBraceC41MulEquiv]
@[simp, grind =] theorem mulEquivDInfSkewBraceC41_ofAdd_one :
    mulEquivDInfSkewBraceC41 (Multiplicative.ofAdd 1) = mkCoord 0 1 := rfl

/-! #### Cases `(2, 0)` and `(4, 0)`: Multiplicative Group $\mathbb{Z} \times \mathbb{Z}_2$ -/

/-- Multiplicative group isomorphism
`Multiplicative ℤ × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c20` sending `(ofAdd 1, 1) ↦ (1, 0)`
and `(1, ofAdd 1) ↦ (0, 1)`. -/
def mulEquivDInfSkewBraceC20 :
    Multiplicative ℤ × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c20 where
  toFun p := mkCoord (zmod2Sign p.2.toAdd * p.1.toAdd) p.2.toAdd
  invFun x :=
    (Multiplicative.ofAdd (zmod2Sign (dInfSnd x.toMul) * dInfFst x.toMul),
     Multiplicative.ofAdd (dInfSnd x.toMul))
  left_inv p := Prod.ext (Multiplicative.toAdd.injective (by simp [← mul_assoc])) (by simp)
  right_inv x := by rw [← mkCoord_dInfFst_dInfSnd x]; simp [← mul_assoc]
  map_mul' p q := by
    rcases p with ⟨m, s⟩; rcases q with ⟨n, t⟩
    rcases zmod2_eq_zero_or_one s.toAdd with hs | hs <;>
      rcases zmod2_eq_zero_or_one t.toAdd with ht | ht <;> simp [hs, ht] <;> ring

/-- Multiplicative group isomorphism
`DInfSkewBrace .c20 ≃* Multiplicative ℤ × Multiplicative (ZMod 2)`. -/
def dInfSkewBraceC20MulEquiv :
    DInfSkewBrace .c20 ≃* Multiplicative ℤ × Multiplicative (ZMod 2) :=
  mulEquivDInfSkewBraceC20.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC20_gen_x :
    mulEquivDInfSkewBraceC20 (Multiplicative.ofAdd 1, 1) = mkCoord 1 0 := by
  simp [mulEquivDInfSkewBraceC20]
@[simp, grind =] theorem mulEquivDInfSkewBraceC20_gen_y :
    mulEquivDInfSkewBraceC20 (1, Multiplicative.ofAdd 1) = mkCoord 0 1 := by
  simp [mulEquivDInfSkewBraceC20]
@[simp, grind =] theorem dInfSkewBraceC20MulEquiv_mkCoord (a : ℤ) (s : ZMod 2) :
    dInfSkewBraceC20MulEquiv (mkCoord a s) =
      (Multiplicative.ofAdd (zmod2Sign s * a), Multiplicative.ofAdd s) := by
  simp [dInfSkewBraceC20MulEquiv, mulEquivDInfSkewBraceC20]

/-- Multiplicative group isomorphism
`Multiplicative ℤ × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c40` sending `(ofAdd 1, 1) ↦ (1, 0)`
and `(1, ofAdd 1) ↦ (0, 1)`. -/
def mulEquivDInfSkewBraceC40 :
    Multiplicative ℤ × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c40 where
  toFun p := mkCoord p.1.toAdd p.2.toAdd
  invFun x := (Multiplicative.ofAdd (dInfFst x.toMul), Multiplicative.ofAdd (dInfSnd x.toMul))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv x := by rw [← mkCoord_dInfFst_dInfSnd x]; simp
  map_mul' p q := by simp

/-- Multiplicative group isomorphism
`DInfSkewBrace .c40 ≃* Multiplicative ℤ × Multiplicative (ZMod 2)`. -/
def dInfSkewBraceC40MulEquiv :
    DInfSkewBrace .c40 ≃* Multiplicative ℤ × Multiplicative (ZMod 2) :=
  mulEquivDInfSkewBraceC40.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC40_gen_x :
    mulEquivDInfSkewBraceC40 (Multiplicative.ofAdd 1, 1) = mkCoord 1 0 := by
  simp [mulEquivDInfSkewBraceC40]
@[simp, grind =] theorem mulEquivDInfSkewBraceC40_gen_y :
    mulEquivDInfSkewBraceC40 (1, Multiplicative.ofAdd 1) = mkCoord 0 1 := by
  simp [mulEquivDInfSkewBraceC40]
@[simp, grind =] theorem dInfSkewBraceC40MulEquiv_mkCoord (a : ℤ) (s : ZMod 2) :
    dInfSkewBraceC40MulEquiv (mkCoord a s) =
      (Multiplicative.ofAdd a, Multiplicative.ofAdd s) := by
  simp [dInfSkewBraceC40MulEquiv, mulEquivDInfSkewBraceC40]

/-! #### Cases `(1)`, `(3)`, `(5, 0)`, `(6, 0)`: Multiplicative Group Isomorphic to $D_\infty$ -/

/-- Multiplicative group isomorphism `DihedralGroup 0 ≃* DInfSkewBrace .c1` sending
`dInfMk 1 0 ↦ (1, 0)` and `dInfMk 0 1 ↦ (0, 1)`. -/
def mulEquivDInfSkewBraceC1 : DihedralGroup 0 ≃* DInfSkewBrace .c1 where
  toFun g := ofMul g; invFun x := x.toMul; left_inv _ := rfl; right_inv _ := rfl
  map_mul' a b := DInfSkewBrace.ext (dInfCircleMul_c1_eq_mul a b).symm

/-- Multiplicative group isomorphism `DInfSkewBrace .c1 ≃* DihedralGroup 0`. -/
def dInfSkewBraceC1MulEquiv : DInfSkewBrace .c1 ≃* DihedralGroup 0 :=
  mulEquivDInfSkewBraceC1.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC1_gen_x :
    mulEquivDInfSkewBraceC1 (dInfMk 1 0) = mkCoord 1 0 := rfl
@[simp, grind =] theorem mulEquivDInfSkewBraceC1_gen_y :
    mulEquivDInfSkewBraceC1 (dInfMk 0 1) = mkCoord 0 1 := rfl
@[simp, grind =] theorem dInfSkewBraceC1MulEquiv_mkCoord (a : ℤ) (s : ZMod 2) :
    dInfSkewBraceC1MulEquiv (mkCoord a s) = dInfMk a s := rfl

/-- Multiplicative group isomorphism `DihedralGroup 0 ≃* DInfSkewBrace .c3` sending
`dInfMk 1 0 ↦ (1, 0)` and `dInfMk 0 1 ↦ (0, 1)`. -/
def mulEquivDInfSkewBraceC3 : DihedralGroup 0 ≃* DInfSkewBrace .c3 where
  toFun g := mkCoord (zmod2Sign (dInfSnd g) * dInfFst g) (dInfSnd g)
  invFun x := dInfMk (zmod2Sign (dInfSnd x.toMul) * dInfFst x.toMul) (dInfSnd x.toMul)
  left_inv g := by rw [← dInfMk_dInfFst_dInfSnd g]; simp [← mul_assoc]
  right_inv x := by rw [← mkCoord_dInfFst_dInfSnd x]; simp [← mul_assoc]
  map_mul' g h := by
    rw [← dInfMk_dInfFst_dInfSnd g, ← dInfMk_dInfFst_dInfSnd h]
    generalize dInfFst g = a, dInfSnd g = s, dInfFst h = b, dInfSnd h = t
    rcases zmod2_eq_zero_or_one s with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp <;> ring

/-- Multiplicative group isomorphism `DInfSkewBrace .c3 ≃* DihedralGroup 0`. -/
def dInfSkewBraceC3MulEquiv : DInfSkewBrace .c3 ≃* DihedralGroup 0 :=
  mulEquivDInfSkewBraceC3.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC3_gen_x :
    mulEquivDInfSkewBraceC3 (dInfMk 1 0) = mkCoord 1 0 := by simp [mulEquivDInfSkewBraceC3]
@[simp, grind =] theorem mulEquivDInfSkewBraceC3_gen_y :
    mulEquivDInfSkewBraceC3 (dInfMk 0 1) = mkCoord 0 1 := by simp [mulEquivDInfSkewBraceC3]
@[simp, grind =] theorem dInfSkewBraceC3MulEquiv_mkCoord (a : ℤ) (s : ZMod 2) :
    dInfSkewBraceC3MulEquiv (mkCoord a s) = dInfMk (zmod2Sign s * a) s := by
  simp [dInfSkewBraceC3MulEquiv, mulEquivDInfSkewBraceC3]

/-- Multiplicative group isomorphism `DihedralGroup 0 ≃* DInfSkewBrace .c50` sending
`dInfMk 1 0 ↦ (1, 1)` and `dInfMk 0 1 ↦ (0, 1)`. -/
def mulEquivDInfSkewBraceC50 : DihedralGroup 0 ≃* DInfSkewBrace .c50 where
  toFun g := mkCoord (dInfFst g) ((dInfFst g : ZMod 2) + dInfSnd g)
  invFun x := dInfMk (dInfFst x.toMul) (dInfSnd x.toMul - (dInfFst x.toMul : ZMod 2))
  left_inv g := by rw [← dInfMk_dInfFst_dInfSnd g]; simp
  right_inv x := by rw [← mkCoord_dInfFst_dInfSnd x]; simp
  map_mul' g h := by
    rw [← dInfMk_dInfFst_dInfSnd g, ← dInfMk_dInfFst_dInfSnd h]
    generalize dInfFst g = m, dInfSnd g = u, dInfFst h = n, dInfSnd h = v
    simp only [dInfMk_mul, dInfFst_dInfMk, dInfSnd_dInfMk, intCast_zmod2_add_sign_mul]
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · rw [mkCoord_mul_c50_of_even (even_of_emod_two_eq_zero hm),
        intCast_zmod2_eq_zero_of_emod hm, zero_add, zero_add]
      exact congrArg (mkCoord (m + zmod2Sign u * n)) (by ring)
    · rw [DInfSkewBrace.ext_iff, toMul_mkCoord, toMul_mul, toMul_mkCoord, toMul_mkCoord,
        dInfCircleMul_c50_of_not_even' (not_even_of_emod_two_eq_one hm),
        intCast_zmod2_eq_one_of_emod hm, add_comm (1 : ZMod 2) u, zmod2Sign_add_one]
      exact congrArg₂ dInfMk (by ring) (by ring)

/-- Multiplicative group isomorphism `DInfSkewBrace .c50 ≃* DihedralGroup 0`. -/
def dInfSkewBraceC50MulEquiv : DInfSkewBrace .c50 ≃* DihedralGroup 0 :=
  mulEquivDInfSkewBraceC50.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC50_gen_x :
    mulEquivDInfSkewBraceC50 (dInfMk 1 0) = mkCoord 1 1 := by simp [mulEquivDInfSkewBraceC50]
@[simp, grind =] theorem mulEquivDInfSkewBraceC50_gen_y :
    mulEquivDInfSkewBraceC50 (dInfMk 0 1) = mkCoord 0 1 := by simp [mulEquivDInfSkewBraceC50]
@[simp, grind =] theorem dInfSkewBraceC50MulEquiv_mkCoord (a : ℤ) (s : ZMod 2) :
    dInfSkewBraceC50MulEquiv (mkCoord a s) = dInfMk a (s - (a : ZMod 2)) := by
  simp [dInfSkewBraceC50MulEquiv, mulEquivDInfSkewBraceC50]

/-- Multiplicative group isomorphism `DihedralGroup 0 ≃* DInfSkewBrace .c60` sending
`dInfMk 1 0 ↦ (0, 1)` and `dInfMk 0 1 ↦ (1, 0)`. -/
def mulEquivDInfSkewBraceC60 : DihedralGroup 0 ≃* DInfSkewBrace .c60 where
  toFun g :=
    let n := dInfFst g; let u := dInfSnd g; let s : ZMod 2 := (n : ZMod 2)
    mkCoord (zmod2Sign s * (n - zmod2ToInt s + zmod2ToInt u)) s
  invFun x :=
    let a := dInfFst x.toMul; let s := dInfSnd x.toMul
    dInfMk (zmod2Sign s * a - zmod2ToInt (a : ZMod 2) + zmod2ToInt s) (a : ZMod 2)
  left_inv g := by
    rw [← dInfMk_dInfFst_dInfSnd g]
    generalize dInfFst g = n, dInfSnd g = u
    simp only [dInfFst_dInfMk, dInfSnd_dInfMk, toMul_mkCoord]
    rcases Int.emod_two_eq_zero_or_one n with hn | hn <;>
      rcases zmod2_eq_zero_or_one u with rfl | rfl
    · rw [intCast_zmod2_eq_zero_of_emod hn]; simp [intCast_zmod2_eq_zero_of_emod hn]
    · have ha : (n + 1) % 2 = 1 := by omega
      rw [intCast_zmod2_eq_zero_of_emod hn]; simp [intCast_zmod2_eq_one_of_emod ha]
    · have ha : (-1 * (n - 1)) % 2 = 0 := by omega
      rw [intCast_zmod2_eq_one_of_emod hn]
      simp only [zmod2Sign_one, zmod2ToInt_one, zmod2ToInt_zero, add_zero]
      rw [intCast_zmod2_eq_zero_of_emod ha]; exact congrArg (fun z ↦ dInfMk z 0) (by simp)
    · have ha : (-1 * (n - 1 + 1)) % 2 = 1 := by omega
      rw [intCast_zmod2_eq_one_of_emod hn]
      simp only [zmod2Sign_one, zmod2ToInt_one]
      rw [intCast_zmod2_eq_one_of_emod ha]; exact congrArg (fun z ↦ dInfMk z 1) (by simp)
  right_inv x := by
    rw [← mkCoord_dInfFst_dInfSnd x]
    generalize dInfFst x.toMul = a, dInfSnd x.toMul = s
    simp only [toMul_mkCoord, dInfFst_dInfMk, dInfSnd_dInfMk]
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases zmod2_eq_zero_or_one s with rfl | rfl
    · rw [intCast_zmod2_eq_zero_of_emod ha]; simp [intCast_zmod2_eq_zero_of_emod ha]
    · have hn : (-1 * a - 0 + 1) % 2 = 1 := by omega
      rw [intCast_zmod2_eq_zero_of_emod ha]
      simp only [zmod2Sign_one, zmod2ToInt_zero, zmod2ToInt_one]
      rw [intCast_zmod2_eq_one_of_emod hn]; exact congrArg (fun z ↦ mkCoord z 1) (by simp)
    · have hn : (1 * a - 1 + 0) % 2 = 0 := by omega
      rw [intCast_zmod2_eq_one_of_emod ha]
      simp only [zmod2Sign_zero, zmod2ToInt_one, zmod2ToInt_zero]
      rw [intCast_zmod2_eq_zero_of_emod hn]; exact congrArg (fun z ↦ mkCoord z 0) (by simp)
    · have hn : (-1 * a - 1 + 1) % 2 = 1 := by omega
      rw [intCast_zmod2_eq_one_of_emod ha]; simp only [zmod2Sign_one, zmod2ToInt_one]
      rw [intCast_zmod2_eq_one_of_emod hn]; exact congrArg (fun z ↦ mkCoord z 1) (by simp)
  map_mul' g h := by
    rw [← dInfMk_dInfFst_dInfSnd g, ← dInfMk_dInfFst_dInfSnd h]
    generalize dInfFst g = m, dInfSnd g = u, dInfFst h = n, dInfSnd h = v
    simp only [dInfMk_mul, dInfFst_dInfMk, dInfSnd_dInfMk, DInfSkewBrace.ext_iff, toMul_mkCoord,
      toMul_mul, intCast_zmod2_add_sign_mul]
    (rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
      rcases zmod2_eq_zero_or_one u with rfl | rfl) <;>
      [rw [intCast_zmod2_eq_zero_of_emod hm, dInfCircleMul_c60_of_even_add _ _
          (even_of_emod_two_eq_zero (by simp [hm]))];
       rw [intCast_zmod2_eq_zero_of_emod hm, dInfCircleMul_c60_of_not_even_add _ _
          (not_even_of_emod_two_eq_one (by simp; omega))];
       rw [intCast_zmod2_eq_one_of_emod hm, dInfCircleMul_c60_of_not_even_add _ _
          (not_even_of_emod_two_eq_one (by simp; omega))];
       rw [intCast_zmod2_eq_one_of_emod hm, dInfCircleMul_c60_of_even_add _ _
          (even_of_emod_two_eq_zero (by simp; omega))]] <;>
      (rcases Int.emod_two_eq_zero_or_one n with hn | hn <;>
        [rw [intCast_zmod2_eq_zero_of_emod hn]; rw [intCast_zmod2_eq_one_of_emod hn]]) <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
      exact congrArg₂ dInfMk (by
        simp only [zero_add, add_zero, zmod2_one_add_one_eq, zmod2Sign_zero, zmod2Sign_one,
          zmod2ToInt_zero, zmod2ToInt_one]
        ring) rfl

/-- Multiplicative group isomorphism `DInfSkewBrace .c60 ≃* DihedralGroup 0`. -/
def dInfSkewBraceC60MulEquiv : DInfSkewBrace .c60 ≃* DihedralGroup 0 :=
  mulEquivDInfSkewBraceC60.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC60_gen_x :
    mulEquivDInfSkewBraceC60 (dInfMk 1 0) = mkCoord 0 1 := by simp [mulEquivDInfSkewBraceC60]
@[simp, grind =] theorem mulEquivDInfSkewBraceC60_gen_y :
    mulEquivDInfSkewBraceC60 (dInfMk 0 1) = mkCoord 1 0 := by simp [mulEquivDInfSkewBraceC60]

/-! #### Cases `(5, 1)` and `(6, 1)`: Multiplicative Group $D_\infty \times \mathbb{Z}_2$ -/

/-- Multiplicative group isomorphism
`DihedralGroup 0 × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c51` sending
`(dInfMk 1 0, 1) ↦ (2, 0)`, `(dInfMk 0 1, 1) ↦ (1, 0)`, and `(1, ofAdd 1) ↦ (1, 1)`. -/
def mulEquivDInfSkewBraceC51 :
    DihedralGroup 0 × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c51 where
  toFun p :=
    mkCoord (2 * dInfFst p.1 + zmod2ToInt (dInfSnd p.1) + zmod2ToInt p.2.toAdd) p.2.toAdd
  invFun x :=
    let m := dInfFst x.toMul - zmod2ToInt (dInfSnd x.toMul)
    (dInfMk (m / 2) (m : ZMod 2), Multiplicative.ofAdd (dInfSnd x.toMul))
  left_inv p := by
    rcases p with ⟨g, v⟩
    rw [← dInfMk_dInfFst_dInfSnd g]
    generalize dInfFst g = n, dInfSnd g = u
    refine Prod.ext ?_ (by simp)
    simp only [toMul_mkCoord, dInfFst_dInfMk, dInfSnd_dInfMk, add_sub_cancel_right]
    rcases zmod2_eq_zero_or_one u with rfl | rfl
    · have hm : (2 * n + 0) % 2 = 0 := by omega
      rw [zmod2ToInt_zero, intCast_zmod2_eq_zero_of_emod hm]
      exact congrArg (fun z ↦ dInfMk z 0) (by omega)
    · have hm : (2 * n + 1) % 2 = 1 := by omega
      rw [zmod2ToInt_one, intCast_zmod2_eq_one_of_emod hm]
      exact congrArg (fun z ↦ dInfMk z 1) (by omega)
  right_inv x := by
    rw [← mkCoord_dInfFst_dInfSnd x]
    generalize dInfFst x.toMul = a, dInfSnd x.toMul = s
    simp only [toMul_mkCoord, dInfFst_dInfMk, dInfSnd_dInfMk, toAdd_ofAdd]
    rcases Int.emod_two_eq_zero_or_one (a - zmod2ToInt s) with hm | hm
    · rw [intCast_zmod2_eq_zero_of_emod hm, zmod2ToInt_zero]
      exact congrArg (fun z ↦ mkCoord z s) (by omega)
    · rw [intCast_zmod2_eq_one_of_emod hm, zmod2ToInt_one]
      exact congrArg (fun z ↦ mkCoord z s) (by omega)
  map_mul' p q := by
    rcases p with ⟨g, v₁⟩; rcases q with ⟨h, v₂⟩
    rw [← dInfMk_dInfFst_dInfSnd g, ← dInfMk_dInfFst_dInfSnd h]
    generalize dInfFst g = n₁, dInfSnd g = u₁, dInfFst h = n₂, dInfSnd h = u₂
    simp only [Prod.mk_mul_mk, dInfMk_mul, dInfFst_dInfMk, dInfSnd_dInfMk, toAdd_mul,
      DInfSkewBrace.ext_iff, toMul_mkCoord, toMul_mul]
    (rcases zmod2_eq_zero_or_one u₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v₁.toAdd with hv₁ | hv₁) <;>
      [rw [hv₁, dInfCircleMul_c51_of_even ⟨n₁, by simp; ring⟩];
       rw [hv₁, dInfCircleMul_c51_of_not_even' (not_even_of_emod_two_eq_one (by simp))];
       rw [hv₁, dInfCircleMul_c51_of_not_even' (not_even_of_emod_two_eq_one (by simp))];
       rw [hv₁, dInfCircleMul_c51_of_even ⟨n₁ + 1, by simp; ring⟩]] <;>
      rcases zmod2_eq_zero_or_one u₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v₂.toAdd with hv₂ | hv₂ <;>
      exact congrArg₂ dInfMk (by
        simp only [hv₂, zero_add, add_zero, zmod2_one_add_one_eq, zmod2Sign_zero, zmod2Sign_one,
          zmod2ToInt_zero, zmod2ToInt_one]
        ring) rfl

/-- Multiplicative group isomorphism
`DInfSkewBrace .c51 ≃* DihedralGroup 0 × Multiplicative (ZMod 2)`. -/
def dInfSkewBraceC51MulEquiv :
    DInfSkewBrace .c51 ≃* DihedralGroup 0 × Multiplicative (ZMod 2) :=
  mulEquivDInfSkewBraceC51.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC51_gen_x :
    mulEquivDInfSkewBraceC51 (dInfMk 1 0, 1) = mkCoord 2 0 := by simp [mulEquivDInfSkewBraceC51]
@[simp, grind =] theorem mulEquivDInfSkewBraceC51_gen_y :
    mulEquivDInfSkewBraceC51 (dInfMk 0 1, 1) = mkCoord 1 0 := by simp [mulEquivDInfSkewBraceC51]
@[simp, grind =] theorem mulEquivDInfSkewBraceC51_gen_z :
    mulEquivDInfSkewBraceC51 (1, Multiplicative.ofAdd 1) = mkCoord 1 1 := by
  simp [mulEquivDInfSkewBraceC51]

/-- Multiplicative group isomorphism
`DihedralGroup 0 × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c61` sending
`(dInfMk 1 0, 1) ↦ (0, 1)`, `(dInfMk 0 1, 1) ↦ (1, 0)`, and `(1, ofAdd 1) ↦ (2, 1)`. -/
def mulEquivDInfSkewBraceC61 :
    DihedralGroup 0 × Multiplicative (ZMod 2) ≃* DInfSkewBrace .c61 where
  toFun p :=
    let n := dInfFst p.1; let u := dInfSnd p.1; let s : ZMod 2 := (n : ZMod 2) + p.2.toAdd
    mkCoord (zmod2Sign s * (2 * n + zmod2ToInt u) + 2 * zmod2ToInt s) s
  invFun x :=
    let a := dInfFst x.toMul; let s := dInfSnd x.toMul
    let m := zmod2Sign s * a + 2 * zmod2ToInt s; let n := m / 2
    (dInfMk n (m : ZMod 2), Multiplicative.ofAdd (s - (n : ZMod 2)))
  left_inv p := by
    rcases p with ⟨g, v⟩
    rw [← dInfMk_dInfFst_dInfSnd g]
    generalize dInfFst g = n, dInfSnd g = u
    simp only [toMul_mkCoord, dInfFst_dInfMk, dInfSnd_dInfMk]
    have hm : zmod2Sign ((n : ZMod 2) + v.toAdd) *
        (zmod2Sign ((n : ZMod 2) + v.toAdd) * (2 * n + zmod2ToInt u) +
          2 * zmod2ToInt ((n : ZMod 2) + v.toAdd)) +
        2 * zmod2ToInt ((n : ZMod 2) + v.toAdd) = 2 * n + zmod2ToInt u := by
      rcases zmod2_eq_zero_or_one ((n : ZMod 2) + v.toAdd) with hs | hs <;> simp [hs]
    rw [hm]
    rcases zmod2_eq_zero_or_one u with rfl | rfl
    · have hdiv : (2 * n + zmod2ToInt 0) / 2 = n := by simp
      have hrem : (2 * n + zmod2ToInt 0) % 2 = 0 := by simp
      rw [hdiv, intCast_zmod2_eq_zero_of_emod hrem, add_sub_cancel_left, ofAdd_toAdd]
    · have hdiv : (2 * n + zmod2ToInt 1) / 2 = n := by simp; omega
      have hrem : (2 * n + zmod2ToInt 1) % 2 = 1 := by simp
      rw [hdiv, intCast_zmod2_eq_one_of_emod hrem, add_sub_cancel_left, ofAdd_toAdd]
  right_inv x := by
    rw [← mkCoord_dInfFst_dInfSnd x]
    generalize dInfFst x.toMul = a, dInfSnd x.toMul = s
    simp only [toMul_mkCoord, dInfFst_dInfMk, dInfSnd_dInfMk, toAdd_ofAdd, add_sub_cancel]
    set m := zmod2Sign s * a + 2 * zmod2ToInt s
    have hm : 2 * (m / 2) + zmod2ToInt (m : ZMod 2) = m := by
      rcases Int.emod_two_eq_zero_or_one m with h | h
      · rw [intCast_zmod2_eq_zero_of_emod h, zmod2ToInt_zero]; omega
      · rw [intCast_zmod2_eq_one_of_emod h, zmod2ToInt_one]; omega
    rw [hm]; rcases zmod2_eq_zero_or_one s with rfl | rfl <;> simp [m]
  map_mul' p q := by
    rcases p with ⟨g, v₁⟩; rcases q with ⟨h, v₂⟩
    rw [← dInfMk_dInfFst_dInfSnd g, ← dInfMk_dInfFst_dInfSnd h]
    generalize dInfFst g = n₁, dInfSnd g = u₁, dInfFst h = n₂, dInfSnd h = u₂
    simp only [Prod.mk_mul_mk, dInfMk_mul, dInfFst_dInfMk, dInfSnd_dInfMk, toAdd_mul,
      DInfSkewBrace.ext_iff, toMul_mkCoord, toMul_mul]
    have hs : ((n₁ + zmod2Sign u₁ * n₂ : ℤ) : ZMod 2) + (v₁.toAdd + v₂.toAdd) =
        ((n₁ : ZMod 2) + v₁.toAdd) + ((n₂ : ZMod 2) + v₂.toAdd) := by
      rw [intCast_zmod2_add_sign_mul]; ring
    rw [hs]
    generalize (n₁ : ZMod 2) + v₁.toAdd = s₁, (n₂ : ZMod 2) + v₂.toAdd = s₂
    rcases zmod2_eq_zero_or_one u₁ with rfl | rfl
    · have hev : Even (zmod2Sign s₁ * (2 * n₁ + zmod2ToInt 0) + 2 * zmod2ToInt s₁) := by
        rcases zmod2_eq_zero_or_one s₁ with rfl | rfl <;>
          exact even_of_emod_two_eq_zero (by simp)
      rw [dInfCircleMul_c61_of_even hev]
      rcases zmod2_eq_zero_or_one s₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one s₂ with rfl | rfl <;> simp <;> ring
    · have hodd : ¬Even (zmod2Sign s₁ * (2 * n₁ + zmod2ToInt 1) + 2 * zmod2ToInt s₁) := by
        rcases zmod2_eq_zero_or_one s₁ with rfl | rfl <;>
          exact not_even_of_emod_two_eq_one (by simp)
      rw [dInfCircleMul_c61_of_not_even' hodd]
      rcases zmod2_eq_zero_or_one s₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one s₂ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one u₂ with rfl | rfl <;> simp <;> ring

/-- Multiplicative group isomorphism
`DInfSkewBrace .c61 ≃* DihedralGroup 0 × Multiplicative (ZMod 2)`. -/
def dInfSkewBraceC61MulEquiv :
    DInfSkewBrace .c61 ≃* DihedralGroup 0 × Multiplicative (ZMod 2) :=
  mulEquivDInfSkewBraceC61.symm

@[simp, grind =] theorem mulEquivDInfSkewBraceC61_gen_x :
    mulEquivDInfSkewBraceC61 (dInfMk 1 0, 1) = mkCoord 0 1 := by simp [mulEquivDInfSkewBraceC61]
@[simp, grind =] theorem mulEquivDInfSkewBraceC61_gen_y :
    mulEquivDInfSkewBraceC61 (dInfMk 0 1, 1) = mkCoord 1 0 := by simp [mulEquivDInfSkewBraceC61]
@[simp, grind =] theorem mulEquivDInfSkewBraceC61_gen_z :
    mulEquivDInfSkewBraceC61 (1, Multiplicative.ofAdd 1) = mkCoord 2 1 := by
  simp [mulEquivDInfSkewBraceC61]

/-! #### Semidirect Product Forms and Unified Four-Model Summary -/

/-- Semidirect product presentation of $D_\infty = \mathbb{Z} \rtimes \mathbb{Z}_2$ specialized at
$n = 0$. -/
def dInfSemidirectMulEquiv :
    DihedralGroup 0 ≃*
      Multiplicative (ZMod 0) ⋊[DihedralGroup.semidirectAction 0] Multiplicative (ZMod 2) :=
  DihedralGroup.semidirectMulEquiv 0

/-- Canonical multiplicative model group assigned to each of the ten classification tags in
`DInfBraceTag`. -/
def DInfMulGroupModel : DInfBraceTag → Type
  | .c21 | .c41 => Multiplicative ℤ
  | .c20 | .c40 => Multiplicative ℤ × Multiplicative (ZMod 2)
  | .c1 | .c3 | .c50 | .c60 => DihedralGroup 0
  | .c51 | .c61 => DihedralGroup 0 × Multiplicative (ZMod 2)

/-- Group instance on `DInfMulGroupModel i` for every `i : DInfBraceTag`. -/
instance instGroupDInfMulGroupModel (i : DInfBraceTag) : Group (DInfMulGroupModel i) :=
  match i with
  | .c1 | .c3 | .c50 | .c60 => inferInstanceAs (Group (DihedralGroup 0))
  | .c20 | .c40 => inferInstanceAs (Group (Multiplicative ℤ × Multiplicative (ZMod 2)))
  | .c21 | .c41 => inferInstanceAs (Group (Multiplicative ℤ))
  | .c51 | .c61 => inferInstanceAs (Group (DihedralGroup 0 × Multiplicative (ZMod 2)))

/-- Explicit multiplicative group isomorphism `(DInfSkewBrace i, *) ≃* DInfMulGroupModel i`
assembling the ten group isomorphisms across all `i : DInfBraceTag`. -/
def dInfSkewBraceMulEquivModel (i : DInfBraceTag) : DInfSkewBrace i ≃* DInfMulGroupModel i :=
  match i with
  | .c1 => dInfSkewBraceC1MulEquiv | .c20 => dInfSkewBraceC20MulEquiv
  | .c21 => dInfSkewBraceC21MulEquiv | .c3 => dInfSkewBraceC3MulEquiv
  | .c40 => dInfSkewBraceC40MulEquiv | .c41 => dInfSkewBraceC41MulEquiv
  | .c50 => dInfSkewBraceC50MulEquiv | .c51 => dInfSkewBraceC51MulEquiv
  | .c60 => dInfSkewBraceC60MulEquiv | .c61 => dInfSkewBraceC61MulEquiv

/-- Every skew left brace $A$ with additive group isomorphic to `Additive (DihedralGroup 0)` has
multiplicative group isomorphic to $\mathbb{Z}$, $\mathbb{Z} \times \mathbb{Z}_2$, $D_\infty$, or
$D_\infty \times \mathbb{Z}_2$. -/
theorem multiplicative_group_classification {A : Type*} [SkewLeftBrace A]
    (hA : Nonempty (A ≃+ Additive (DihedralGroup 0))) :
    Nonempty (A ≃* Multiplicative ℤ) ∨
      Nonempty (A ≃* Multiplicative ℤ × Multiplicative (ZMod 2)) ∨
      Nonempty (A ≃* DihedralGroup 0) ∨
      Nonempty (A ≃* DihedralGroup 0 × Multiplicative (ZMod 2)) := by
  obtain ⟨i, ⟨e⟩, _⟩ := existsUnique_dInfSkewBrace_equiv hA
  cases i with
  | c21 | c41 => exact Or.inl ⟨e.toMulEquiv.trans (dInfSkewBraceMulEquivModel _)⟩
  | c20 | c40 => exact Or.inr (Or.inl ⟨e.toMulEquiv.trans (dInfSkewBraceMulEquivModel _)⟩)
  | c1 | c3 | c50 | c60 =>
    exact Or.inr (Or.inr (Or.inl ⟨e.toMulEquiv.trans (dInfSkewBraceMulEquivModel _)⟩))
  | c51 | c61 =>
    exact Or.inr (Or.inr (Or.inr ⟨e.toMulEquiv.trans (dInfSkewBraceMulEquivModel _)⟩))

/-! #### Pairwise Non-Isomorphism of the Four Multiplicative Model Groups -/

private theorem not_comm_dInf : ¬∀ x y : DihedralGroup 0, x * y = y * x := by
  intro h
  have h1 := h (dInfMk 1 0) (dInfMk 0 1)
  rw [dInfMk_mul, dInfMk_mul, dInfMk_inj] at h1
  revert h1; decide

private theorem center_dInf_eq_one {z : DihedralGroup 0}
    (hz : ∀ g : DihedralGroup 0, z * g = g * z) : z = 1 := by
  rw [← dInfMk_dInfFst_dInfSnd z] at hz ⊢
  generalize dInfFst z = a, dInfSnd z = s at hz ⊢
  have h1 := hz (dInfMk 1 0)
  have h2 := hz (dInfMk 0 1)
  rw [dInfMk_mul, dInfMk_mul, dInfMk_inj] at h1 h2
  rcases zmod2_eq_zero_or_one s with rfl | rfl
  · rcases h2 with ⟨h2a, _⟩
    simp only [zmod2Sign_zero, zmod2Sign_one, mul_zero, add_zero] at h2a
    have ha : a = 0 := by omega
    rw [ha, dInfMk_zero_zero]
  · rcases h1 with ⟨h1a, _⟩
    simp only [zmod2Sign_one, zmod2Sign_zero, one_mul, mul_one] at h1a
    omega

/-- `Multiplicative ℤ` and `Multiplicative ℤ × Multiplicative (ZMod 2)` are not isomorphic as
groups, separated by the order-$2$ element `(1, ofAdd 1)`. -/
theorem isEmpty_mulEquiv_int_intProdZMod2 :
    IsEmpty (Multiplicative ℤ ≃* Multiplicative ℤ × Multiplicative (ZMod 2)) := by
  refine ⟨fun e ↦ ?_⟩
  let u : Multiplicative ℤ := e.symm (1, Multiplicative.ofAdd 1)
  have hsq : u * u = 1 := e.injective <| by
    rw [map_mul, e.apply_symm_apply, _root_.map_one e, Prod.mk_mul_mk, one_mul, ← ofAdd_add,
      zmod2_one_add_one_eq, ofAdd_zero]
    rfl
  have hu1 : u = 1 := Multiplicative.toAdd.injective (by
    have hadd : u.toAdd + u.toAdd = 0 := by
      simpa only [toAdd_mul, toAdd_one] using congrArg Multiplicative.toAdd hsq
    rw [toAdd_one]; omega)
  have hne : e u = e 1 := congrArg e hu1
  rw [e.apply_symm_apply, _root_.map_one e] at hne
  have h01 : (1 : ZMod 2) = 0 := congrArg (fun p ↦ p.2.toAdd) hne
  revert h01; decide

/-- `Multiplicative ℤ` and `DihedralGroup 0` are not isomorphic as groups. -/
theorem isEmpty_mulEquiv_int_dInf : IsEmpty (Multiplicative ℤ ≃* DihedralGroup 0) :=
  ⟨fun e ↦ not_comm_dInf fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm])⟩

/-- `Multiplicative ℤ` and `DihedralGroup 0 × Multiplicative (ZMod 2)` are not isomorphic as
groups. -/
theorem isEmpty_mulEquiv_int_dInfProdZMod2 :
    IsEmpty (Multiplicative ℤ ≃* DihedralGroup 0 × Multiplicative (ZMod 2)) :=
  ⟨fun e ↦ not_comm_dInf fun x y ↦ by
    have h' := congrArg e (mul_comm (e.symm (x, 1)) (e.symm (y, 1)))
    simp only [map_mul, e.apply_symm_apply, Prod.mk_mul_mk] at h'
    exact congrArg Prod.fst h'⟩

/-- `Multiplicative ℤ × Multiplicative (ZMod 2)` and `DihedralGroup 0` are not isomorphic as
groups. -/
theorem isEmpty_mulEquiv_intProdZMod2_dInf :
    IsEmpty (Multiplicative ℤ × Multiplicative (ZMod 2) ≃* DihedralGroup 0) :=
  ⟨fun e ↦ not_comm_dInf fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm])⟩

/-- `Multiplicative ℤ × Multiplicative (ZMod 2)` and `DihedralGroup 0 × Multiplicative (ZMod 2)`
are not isomorphic as groups. -/
theorem isEmpty_mulEquiv_intProdZMod2_dInfProdZMod2 :
    IsEmpty
      (Multiplicative ℤ × Multiplicative (ZMod 2) ≃* DihedralGroup 0 × Multiplicative (ZMod 2)) :=
  ⟨fun e ↦ not_comm_dInf fun x y ↦ by
    have h' := congrArg e (mul_comm (e.symm (x, 1)) (e.symm (y, 1)))
    simp only [map_mul, e.apply_symm_apply, Prod.mk_mul_mk] at h'
    exact congrArg Prod.fst h'⟩

/-- `DihedralGroup 0` and `DihedralGroup 0 × Multiplicative (ZMod 2)` are not isomorphic as groups,
separated by their centers (`1` vs nontrivial `(1, ofAdd 1)`). -/
theorem isEmpty_mulEquiv_dInf_dInfProdZMod2 :
    IsEmpty (DihedralGroup 0 ≃* DihedralGroup 0 × Multiplicative (ZMod 2)) := by
  refine ⟨fun e ↦ ?_⟩
  let z : DihedralGroup 0 := e.symm (1, Multiplicative.ofAdd 1)
  have hz : ∀ g : DihedralGroup 0, z * g = g * z := fun g ↦ e.injective <| by
    rw [map_mul, map_mul, e.apply_symm_apply]; exact Prod.ext (by simp) (mul_comm _ _)
  have hz1 : z = 1 := center_dInf_eq_one hz
  have hne : e z = e 1 := congrArg e hz1
  rw [e.apply_symm_apply, _root_.map_one e] at hne
  have h01 : (1 : ZMod 2) = 0 := congrArg (fun p ↦ p.2.toAdd) hne
  revert h01; decide

private theorem nonempty_mulEquiv_iff_model {H : Type} [Group H] (i : DInfBraceTag) :
    Nonempty (DInfSkewBrace i ≃* H) ↔ Nonempty (DInfMulGroupModel i ≃* H) :=
  ⟨fun ⟨e⟩ ↦ ⟨(dInfSkewBraceMulEquivModel i).symm.trans e⟩,
   fun ⟨e⟩ ↦ ⟨(dInfSkewBraceMulEquivModel i).trans e⟩⟩

/-- `(DInfSkewBrace i, *)` is isomorphic to `Multiplicative ℤ` iff `i = .c21 ∨ i = .c41`. -/
@[simp, grind =] theorem nonempty_mulEquiv_int_iff (i : DInfBraceTag) :
    Nonempty (DInfSkewBrace i ≃* Multiplicative ℤ) ↔ i = .c21 ∨ i = .c41 := by
  rw [nonempty_mulEquiv_iff_model]
  cases i with
  | c21 | c41 => exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨MulEquiv.refl _⟩⟩
  | c20 | c40 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_int_intProdZMod2.false e.symm).elim,
      fun h ↦ absurd h (by decide)⟩
  | c1 | c3 | c50 | c60 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_int_dInf.false e.symm).elim, fun h ↦ absurd h (by decide)⟩
  | c51 | c61 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_int_dInfProdZMod2.false e.symm).elim,
      fun h ↦ absurd h (by decide)⟩

/-- `(DInfSkewBrace i, *)` is isomorphic to `Multiplicative ℤ × Multiplicative (ZMod 2)` iff
`i = .c20 ∨ i = .c40`. -/
@[simp, grind =] theorem nonempty_mulEquiv_intProdZMod2_iff (i : DInfBraceTag) :
    Nonempty (DInfSkewBrace i ≃* Multiplicative ℤ × Multiplicative (ZMod 2)) ↔
      i = .c20 ∨ i = .c40 := by
  rw [nonempty_mulEquiv_iff_model]
  cases i with
  | c20 | c40 => exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨MulEquiv.refl _⟩⟩
  | c21 | c41 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_int_intProdZMod2.false e).elim,
      fun h ↦ absurd h (by decide)⟩
  | c1 | c3 | c50 | c60 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_intProdZMod2_dInf.false e.symm).elim,
      fun h ↦ absurd h (by decide)⟩
  | c51 | c61 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_intProdZMod2_dInfProdZMod2.false e.symm).elim,
      fun h ↦ absurd h (by decide)⟩

/-- `(DInfSkewBrace i, *)` is isomorphic to `DihedralGroup 0` iff
`i = .c1 ∨ i = .c3 ∨ i = .c50 ∨ i = .c60`. -/
@[simp, grind =] theorem nonempty_mulEquiv_dInf_iff (i : DInfBraceTag) :
    Nonempty (DInfSkewBrace i ≃* DihedralGroup 0) ↔
      i = .c1 ∨ i = .c3 ∨ i = .c50 ∨ i = .c60 := by
  rw [nonempty_mulEquiv_iff_model]
  cases i with
  | c1 | c3 | c50 | c60 => exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨MulEquiv.refl _⟩⟩
  | c21 | c41 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_int_dInf.false e).elim, fun h ↦ absurd h (by decide)⟩
  | c20 | c40 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_intProdZMod2_dInf.false e).elim,
      fun h ↦ absurd h (by decide)⟩
  | c51 | c61 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_dInf_dInfProdZMod2.false e.symm).elim,
      fun h ↦ absurd h (by decide)⟩

/-- `(DInfSkewBrace i, *)` is isomorphic to `DihedralGroup 0 × Multiplicative (ZMod 2)` iff
`i = .c51 ∨ i = .c61`. -/
@[simp, grind =] theorem nonempty_mulEquiv_dInfProdZMod2_iff (i : DInfBraceTag) :
    Nonempty (DInfSkewBrace i ≃* DihedralGroup 0 × Multiplicative (ZMod 2)) ↔
      i = .c51 ∨ i = .c61 := by
  rw [nonempty_mulEquiv_iff_model]
  cases i with
  | c51 | c61 => exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨MulEquiv.refl _⟩⟩
  | c21 | c41 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_int_dInfProdZMod2.false e).elim,
      fun h ↦ absurd h (by decide)⟩
  | c20 | c40 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_intProdZMod2_dInfProdZMod2.false e).elim,
      fun h ↦ absurd h (by decide)⟩
  | c1 | c3 | c50 | c60 =>
    exact ⟨fun ⟨e⟩ ↦ (isEmpty_mulEquiv_dInf_dInfProdZMod2.false e).elim,
      fun h ↦ absurd h (by decide)⟩

end MultiplicativeGroups

/-! ### 5. Intended-Domain Non-Vacuity: Infinite Non-Abelian Additive Group -/

/-- Every `DInfSkewBrace i` is infinite, transported along `DInfSkewBrace.coordEquiv i`. -/
instance instInfiniteDInfSkewBrace (i : DInfBraceTag) : Infinite (DInfSkewBrace i) :=
  Infinite.of_injective (fun a : ℤ ↦ DInfSkewBrace.mkCoord a 0) fun _ _ h ↦
    (DInfSkewBrace.mkCoord_inj.mp h).1

/-- Every `DInfSkewBrace i` has a non-abelian additive group: `(1, 0) + (0, 1) ≠ (0, 1) + (1, 0)`.
-/
theorem exists_add_ne_add_comm_dInfSkewBrace (i : DInfBraceTag) :
    ∃ x y : DInfSkewBrace i, x + y ≠ y + x := by
  refine ⟨DInfSkewBrace.mkCoord 1 0, DInfSkewBrace.mkCoord 0 1, ?_⟩
  rw [DInfSkewBrace.mkCoord_add, DInfSkewBrace.mkCoord_add, ne_eq, DInfSkewBrace.mkCoord_inj]
  decide

/-- Concrete intended-domain non-vacuity witness: for every `i : DInfBraceTag`, `DInfSkewBrace i`
satisfies the hypothesis `Nonempty (DInfSkewBrace i ≃+ Additive (DihedralGroup 0))` of
`existsUnique_dInfSkewBrace_equiv` while being infinite and additively non-commutative. -/
theorem nonvacuity_dInfSkewBrace (i : DInfBraceTag) :
    Nonempty (DInfSkewBrace i ≃+ Additive (DihedralGroup 0)) ∧
      Infinite (DInfSkewBrace i) ∧
      (∃ x y : DInfSkewBrace i, x + y ≠ y + x) :=
  ⟨⟨DInfSkewBrace.addEquiv i⟩, inferInstance, exists_add_ne_add_comm_dInfSkewBrace i⟩

private theorem comm_model_iff (i : DInfBraceTag) :
    (∀ x y : DInfMulGroupModel i, x * y = y * x) ↔
      i = .c20 ∨ i = .c21 ∨ i = .c40 ∨ i = .c41 := by
  have hnot_prod : ¬∀ x y : DihedralGroup 0 × Multiplicative (ZMod 2), x * y = y * x := fun hc ↦
    not_comm_dInf fun x y ↦ congrArg Prod.fst (hc (x, 1) (y, 1))
  cases i with
  | c20 | c40 =>
    exact ⟨fun _ ↦ by decide,
      fun _ (x y : Multiplicative ℤ × Multiplicative (ZMod 2)) ↦ mul_comm x y⟩
  | c21 | c41 =>
    exact ⟨fun _ ↦ by decide, fun _ (x y : Multiplicative ℤ) ↦ mul_comm x y⟩
  | c1 | c3 | c50 | c60 =>
    exact ⟨fun hc ↦ (not_comm_dInf hc).elim, fun h ↦ absurd h (by decide)⟩
  | c51 | c61 =>
    exact ⟨fun hc ↦ (hnot_prod hc).elim, fun h ↦ absurd h (by decide)⟩

/-- Characterization of multiplicative commutativity among the ten skew left braces on $D_\infty$:
`(DInfSkewBrace i, *)` is abelian if and only if `i ∈ {.c20, .c21, .c40, .c41}`. -/
theorem mul_comm_dInfSkewBrace_iff (i : DInfBraceTag) :
    (∀ x y : DInfSkewBrace i, x * y = y * x) ↔
      i = .c20 ∨ i = .c21 ∨ i = .c40 ∨ i = .c41 := by
  rw [← comm_model_iff i]
  let e := dInfSkewBraceMulEquivModel i
  exact ⟨fun hc x y ↦ e.symm.injective (by rw [map_mul, map_mul, hc]),
    fun hc x y ↦ e.injective (by rw [map_mul, map_mul, hc])⟩

end Papers.arxiv_2606_29641

end
