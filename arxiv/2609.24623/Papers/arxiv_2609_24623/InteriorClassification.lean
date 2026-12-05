module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Jurga, Dmytro Karvatskyi, "From
   Dimension Drop to Aperiodic Order", arXiv:2609.24623 (v1), https://arxiv.org/abs/2609.24623v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24623.Defs
public import Papers.arxiv_2609_24623.VileDopey
public import Papers.arxiv_2609_24623.IntervalClassification
public import PaperLib.MeasureTheory.Geometric.FourCornerOverlap
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Trichotomy
public import PaperLib.Analysis.SequenceSpace.AchievementSet.Cantorval

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Empty-Interior, Nonempty-Interior, and Full Topological Classification of `E(x, y)`

This module formalizes the binary interior dichotomy and the complete topological classification of
the self-similar bi-geometric family $E(x, y)$ from Natalia Jurga and Dmytro Karvatskyi,
*"From Dimension Drop to Aperiodic Order"* (`arXiv:2609.24623v1`), inside
`namespace Papers.arxiv_2609_24623`, under standard Lean axioms:

1. **Coprime reduction for `V` and `D` (`div_gcd_same_class`,
   `xor_even_lastNonzeroQuatDigit_of_diff_class`)**:
   dividing $(x, y) \in \mathbb{N}_{>0}^2$ by $g = \gcd(x, y)$ yields coprime positive integers
   $p = x / g$ and $q = y / g$ with $x / y = p / q$ such that $x, y$ belong to the same class
   ($V \times V$ or $D \times D$) iff both last nonzero quaternary digits $p^*, q^*$ are odd, and
   belong to opposite classes ($V \times D$ or $D \times V$) iff at least one (and by coprimality
   exclusively one) of $p^*, q^*$ is even.
2. **Empty-interior and dimension-drop regime (`thm_empty_interior` and components)**:
   when $(x, y) \in (V \times V) \cup (D \times D)$, `biGeomSet x y` has empty interior, zero
   Lebesgue measure, Hausdorff dimension $1/2 \le \dim_{\mathrm{H}} E(x, y) < 1$ (in particular,
   non-integer Hausdorff dimension), and is homeomorphic to `cantorSet`.
3. **Nonempty-interior and regularity regime (`thm_nonempty_interior` and components)**:
   when $(x, y) \in (V \times D) \cup (D \times V)$, `biGeomSet x y` contains a nondegenerate
   closed interval $[a, b]$ ($a < b$), has nonempty interior, is regular closed
   ($E(x, y) = \overline{\mathrm{int}(E(x, y))}$), and is either a finite union of bounded closed
   intervals or an M-Cantorval.
4. **Binary parameter tiling classification (`main_interior_iff`, `main_cases`,
   `volume_biGeomSet_pos_iff`, `dimH_biGeomSet_eq_one_iff`)**:
   for all positive $x, y \in \mathbb{N}$, $T(x, y) = 1$ iff $\mathrm{int}(E(x, y)) \ne \emptyset$
   iff $\mathcal{L}^1(E(x, y)) > 0$ iff $\dim_{\mathrm{H}} E(x, y) = 1$.
5. **Full topological classification and concrete parameter witnesses (`thm_refinement` and
   components, `witness_cantor_one_one`, `witness_interval_one_two`,
   `witness_intervals_one_eight`, `witness_cantorval_one_six`)**:
   complete trichotomy into Cantor sets (same class), $2^\alpha$ disjoint closed intervals
   (opposite classes on $y = 2 \cdot 4^t \cdot x$, $t \in \mathbb{Z}$), and M-Cantorvals
   (opposite classes off those rays), illustrated at $(1, 1)$, $(1, 2)$, $(1, 8)$, and $(1, 6)$.

## Main declarations

- `Papers.arxiv_2609_24623.div_gcd_same_class`,
  `Papers.arxiv_2609_24623.xor_even_lastNonzeroQuatDigit_of_diff_class`
- `Papers.arxiv_2609_24623.interior_biGeomSet_eq_empty_of_same`,
  `Papers.arxiv_2609_24623.volume_biGeomSet_eq_zero_of_same`,
  `Papers.arxiv_2609_24623.dimH_biGeomSet_lt_one_of_same`,
  `Papers.arxiv_2609_24623.half_le_dimH_biGeomSet_of_same`,
  `Papers.arxiv_2609_24623.dimH_biGeomSet_not_nat_of_same`,
  `Papers.arxiv_2609_24623.homeomorph_cantorSet_of_same`,
  `Papers.arxiv_2609_24623.thm_empty_interior`
- `Papers.arxiv_2609_24623.exists_Icc_subset_biGeomSet_of_diff`,
  `Papers.arxiv_2609_24623.nonempty_interior_biGeomSet_of_diff`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_closure_interior_of_diff`,
  `Papers.arxiv_2609_24623.isFiniteUnionClosedIntervals_or_isMCantorval_of_diff`,
  `Papers.arxiv_2609_24623.thm_nonempty_interior`
- `Papers.arxiv_2609_24623.main_interior_iff`, `Papers.arxiv_2609_24623.main_cases`,
  `Papers.arxiv_2609_24623.volume_biGeomSet_pos_iff`,
  `Papers.arxiv_2609_24623.dimH_biGeomSet_eq_one_iff`
- `Papers.arxiv_2609_24623.refinement_cantor_of_same`,
  `Papers.arxiv_2609_24623.refinement_intervals_of_diff`,
  `Papers.arxiv_2609_24623.refinement_cantorval_of_diff`,
  `Papers.arxiv_2609_24623.thm_refinement`
- `Papers.arxiv_2609_24623.witness_cantor_one_one`,
  `Papers.arxiv_2609_24623.witness_interval_one_two`,
  `Papers.arxiv_2609_24623.witness_intervals_one_eight`,
  `Papers.arxiv_2609_24623.witness_cantorval_one_six`

## Source correspondence

- `aperiodic3.tex` (`arXiv:2609.24623v1`):
  - Theorem 1.2: `main_interior_iff`, `main_cases`.
  - Theorem 1.3: `refinement_cantor_of_same`,
    `refinement_intervals_of_diff`, `refinement_cantorval_of_diff`, `thm_refinement`.
  - Proposition 3.1 (`\label{tableprop}`, items 1–4): `volume_biGeomSet_pos_iff`,
    `dimH_biGeomSet_eq_one_iff`.
  - Section 3.2 & Theorem 3.3: `div_gcd_same_class`,
    `interior_biGeomSet_eq_empty_of_same`, `volume_biGeomSet_eq_zero_of_same`,
    `dimH_biGeomSet_lt_one_of_same`, `half_le_dimH_biGeomSet_of_same`,
    `dimH_biGeomSet_not_nat_of_same`, `homeomorph_cantorSet_of_same`, `thm_empty_interior`.
  - Section 3.3 & Theorem 3.4:
    `exists_Icc_subset_biGeomSet_of_diff`, `nonempty_interior_biGeomSet_of_diff`,
    `biGeomSet_eq_closure_interior_of_diff`,
    `isFiniteUnionClosedIntervals_or_isMCantorval_of_diff`, `thm_nonempty_interior`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24623

open Real PaperLib Topology
open scoped ENNReal NNReal Pointwise

/-! ### Coprime reduction for `V` and `D` -/

section CoprimeReduction

private lemma pos_of_same_class {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    0 < x ∧ 0 < y :=
  h.elim
    (fun ⟨hx, hy⟩ ↦ ⟨(mem_vileSet_iff.mp hx).1, (mem_vileSet_iff.mp hy).1⟩)
    (fun ⟨hx, hy⟩ ↦ ⟨(mem_dopeySet_iff.mp hx).1, (mem_dopeySet_iff.mp hy).1⟩)

private lemma pos_of_diff_class {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    0 < x ∧ 0 < y :=
  h.elim
    (fun ⟨hx, hy⟩ ↦ ⟨(mem_vileSet_iff.mp hx).1, (mem_dopeySet_iff.mp hy).1⟩)
    (fun ⟨hx, hy⟩ ↦ ⟨(mem_dopeySet_iff.mp hx).1, (mem_vileSet_iff.mp hy).1⟩)

private lemma mem_vileSet_or_dopeySet {n : ℕ} (hn : 0 < n) :
    n ∈ vileSet ∨ n ∈ dopeySet := by
  have hmem : n ∈ vileSet ∪ dopeySet := by rw [vileSet_union_dopeySet]; exact hn
  exact hmem

private lemma not_odd_padicValNat_two_both_of_coprime {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    ¬ (Odd (padicValNat 2 p) ∧ Odd (padicValNat 2 q)) := by
  rintro ⟨⟨kp, hkp⟩, ⟨kq, hkq⟩⟩
  have hdvd_p : 2 ∣ p := by
    have h1 : 2 ^ 1 ∣ p :=
      (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hp.ne').mpr
        (by rw [← Nat.padicValNat_def, hkp]; omega)
    simpa using h1
  have hdvd_q : 2 ∣ q := by
    have h1 : 2 ^ 1 ∣ q :=
      (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hq.ne').mpr
        (by rw [← Nat.padicValNat_def, hkq]; omega)
    simpa using h1
  have h2 : 2 ∣ Nat.gcd p q := Nat.dvd_gcd hdvd_p hdvd_q
  rw [hcop.gcd_eq_one] at h2
  omega

/-- Dividing two positive naturals `x, y` by `g = Nat.gcd x y` produces coprime positive
naturals `p = x / g` and `q = y / g` with `x * q = p * y`, such that `x, y` belong to the same
class (`vileSet` or `dopeySet`) iff both last nonzero quaternary digits `p*, q*` are odd, and to
opposite classes iff at least one of `p*, q*` is even. -/
theorem div_gcd_same_class {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    let g := Nat.gcd x y
    let p := x / g
    let q := y / g
    0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧ x * q = p * y ∧
      (((x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) ↔
        Odd (Nat.lastNonzeroQuatDigit p) ∧ Odd (Nat.lastNonzeroQuatDigit q)) ∧
      (((x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) ↔
        Even (Nat.lastNonzeroQuatDigit p) ∨ Even (Nat.lastNonzeroQuatDigit q)) := by
  dsimp only
  set g := Nat.gcd x y
  set p := x / g
  set q := y / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hx_eq : g * p = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hy_eq : g * q = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by rw [hp0, mul_zero] at hx_eq; omega
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hy_eq; omega
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrat : x * q = p * y := by
    calc x * q = (g * p) * q := by rw [hx_eq]
      _ = p * (g * q) := by ring
      _ = p * y := by rw [hy_eq]
  have hvx : padicValNat 2 x = padicValNat 2 g + padicValNat 2 p := by
    rw [← hx_eq, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
    exact @Nat.multiplicity_mul 2 g p ⟨Nat.prime_two⟩ hg_pos.ne' hp_pos.ne'
  have hvy : padicValNat 2 y = padicValNat 2 g + padicValNat 2 q := by
    rw [← hy_eq, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
    exact @Nat.multiplicity_mul 2 g q ⟨Nat.prime_two⟩ hg_pos.ne' hq_pos.ne'
  have hnot_odd := not_odd_padicValNat_two_both_of_coprime hp_pos hq_pos hcop
  have hsame_iff :
      ((x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) ↔
        Odd (Nat.lastNonzeroQuatDigit p) ∧ Odd (Nat.lastNonzeroQuatDigit q) := by
    rw [mem_vileSet_iff_even_padicValNat hx, mem_vileSet_iff_even_padicValNat hy,
      mem_dopeySet_iff_odd_padicValNat hx, mem_dopeySet_iff_odd_padicValNat hy,
      Nat.odd_lastNonzeroQuatDigit_iff_even_multiplicity hp_pos,
      Nat.odd_lastNonzeroQuatDigit_iff_even_multiplicity hq_pos, hvx, hvy]
    rcases Nat.even_or_odd (padicValNat 2 g) with ⟨kg, hkg⟩ | ⟨kg, hkg⟩ <;>
      rcases Nat.even_or_odd (padicValNat 2 p) with ⟨kp, hkp⟩ | ⟨kp, hkp⟩ <;>
      rcases Nat.even_or_odd (padicValNat 2 q) with ⟨kq, hkq⟩ | ⟨kq, hkq⟩
    · exact iff_of_true (Or.inl ⟨⟨kg + kp, by omega⟩, ⟨kg + kq, by omega⟩⟩)
        ⟨⟨kp, hkp⟩, ⟨kq, hkq⟩⟩
    · refine iff_of_false ?_ fun h ↦ by obtain ⟨_, ⟨m, hm⟩⟩ := h; omega
      rintro (⟨_, ⟨m, hm⟩⟩ | ⟨⟨m, hm⟩, _⟩) <;> omega
    · refine iff_of_false ?_ fun h ↦ by obtain ⟨⟨m, hm⟩, _⟩ := h; omega
      rintro (⟨⟨m, hm⟩, _⟩ | ⟨_, ⟨m, hm⟩⟩) <;> omega
    · exact absurd ⟨⟨kp, hkp⟩, ⟨kq, hkq⟩⟩ hnot_odd
    · exact iff_of_true (Or.inr ⟨⟨kg + kp, by omega⟩, ⟨kg + kq, by omega⟩⟩)
        ⟨⟨kp, hkp⟩, ⟨kq, hkq⟩⟩
    · refine iff_of_false ?_ fun h ↦ by obtain ⟨_, ⟨m, hm⟩⟩ := h; omega
      rintro (⟨⟨m, hm⟩, _⟩ | ⟨_, ⟨m, hm⟩⟩) <;> omega
    · refine iff_of_false ?_ fun h ↦ by obtain ⟨⟨m, hm⟩, _⟩ := h; omega
      rintro (⟨_, ⟨m, hm⟩⟩ | ⟨⟨m, hm⟩, _⟩) <;> omega
    · exact absurd ⟨⟨kp, hkp⟩, ⟨kq, hkq⟩⟩ hnot_odd
  have hdiff_iff :
      ((x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) ↔
        Even (Nat.lastNonzeroQuatDigit p) ∨ Even (Nat.lastNonzeroQuatDigit q) := by
    have hdisj (n : ℕ) : ¬ (n ∈ vileSet ∧ n ∈ dopeySet) :=
      fun ⟨hV, hD⟩ ↦ Set.disjoint_left.mp disjoint_vileSet_dopeySet hV hD
    have hnot_same :
        ((x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) ↔
          ¬ ((x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) := by
      rcases mem_vileSet_or_dopeySet hx with hxV | hxD <;>
        rcases mem_vileSet_or_dopeySet hy with hyV | hyD
      · refine iff_of_false ?_ fun hn ↦ hn (Or.inl ⟨hxV, hyV⟩)
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hdisj y ⟨hyV, h⟩
        · exact hdisj x ⟨hxV, h⟩
      · refine iff_of_true (Or.inl ⟨hxV, hyD⟩) ?_
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact hdisj y ⟨h, hyD⟩
        · exact hdisj x ⟨hxV, h⟩
      · refine iff_of_true (Or.inr ⟨hxD, hyV⟩) ?_
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hdisj x ⟨h, hxD⟩
        · exact hdisj y ⟨hyV, h⟩
      · refine iff_of_false ?_ fun hn ↦ hn (Or.inr ⟨hxD, hyD⟩)
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact hdisj x ⟨h, hxD⟩
        · exact hdisj y ⟨h, hyD⟩
    rw [hnot_same, hsame_iff, not_and_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even]
  exact ⟨hp_pos, hq_pos, hcop, hrat, hsame_iff, hdiff_iff⟩

/-- When `x` and `y` belong to opposite classes (`vileSet` and `dopeySet`), their coprime
quotients `p = x / gcd(x, y)` and `q = y / gcd(x, y)` satisfy `Xor (Even p*) (Even q*)`. -/
theorem xor_even_lastNonzeroQuatDigit_of_diff_class {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    let g := Nat.gcd x y
    let p := x / g
    let q := y / g
    Xor (Even (Nat.lastNonzeroQuatDigit p)) (Even (Nat.lastNonzeroQuatDigit q)) := by
  dsimp only
  obtain ⟨hx, hy⟩ := pos_of_diff_class h
  obtain ⟨hp, hq, hcop, _, _, hdiff⟩ := div_gcd_same_class hx hy
  have hnot_both : ¬ (Even (Nat.lastNonzeroQuatDigit (x / Nat.gcd x y)) ∧
      Even (Nat.lastNonzeroQuatDigit (y / Nat.gcd x y))) := by
    rw [Nat.even_lastNonzeroQuatDigit_iff_odd_multiplicity hp,
      Nat.even_lastNonzeroQuatDigit_iff_odd_multiplicity hq]
    exact not_odd_padicValNat_two_both_of_coprime hp hq hcop
  rcases hdiff.mp h with hpE | hqE
  · exact Or.inl ⟨hpE, fun hqE ↦ hnot_both ⟨hpE, hqE⟩⟩
  · exact Or.inr ⟨hqE, fun hpE ↦ hnot_both ⟨hpE, hqE⟩⟩

end CoprimeReduction

/-! ### Empty-interior and dimension-drop regime -/

section EmptyInterior

private lemma dimH_mul_image {c : ℝ} (hc : 0 < c) (A : Set ℝ) :
    dimH ((c * ·) '' A) = dimH A := by
  have hlip_le (r : ℝ) (B : Set ℝ) : dimH ((r * ·) '' B) ≤ dimH B := by
    have hlip : LipschitzWith ‖r‖₊ (fun z : ℝ ↦ r * z) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, ← Real.norm_eq_abs, coe_nnNorm]
    exact hlip.dimH_image_le B
  refine le_antisymm (hlip_le c A) ?_
  have hinv_eq : A = (c⁻¹ * ·) '' ((c * ·) '' A) := by
    ext z; simp only [Set.mem_image]
    constructor
    · intro hz; exact ⟨c * z, ⟨z, hz, rfl⟩, inv_mul_cancel_left₀ hc.ne' z⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [inv_mul_cancel_left₀ hc.ne']
  calc dimH A = dimH ((c⁻¹ * ·) '' ((c * ·) '' A)) := by conv_lhs => rw [hinv_eq]
    _ ≤ dimH ((c * ·) '' A) := hlip_le c⁻¹ ((c * ·) '' A)

private lemma dimH_biGeomSet_eq_slantProj {x y p q : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q) (hrat : x * q = p * y) :
    dimH (biGeomSet (x : ℝ) y) =
      dimH (Real.slantProj ((p : ℝ) / q) '' Real.fourCornerCantorSet) := by
  rw [biGeomSet_eq_div_three_mul_slantProj_fourCornerCantorSet hx hy hp hq hrat]
  exact dimH_mul_image (by positivity) _

private lemma half_le_dimH_biGeomSet {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (1 / 2 : ℝ≥0∞) ≤ dimH (biGeomSet (x : ℝ) y) := by
  rw [dimH_biGeomSet_eq_slantProj hx hy hx hy rfl]
  exact Real.half_le_dimH_slantProj_fourCornerCantorSet ((x : ℝ) / y)

/-- **Dimension drop for same-class parameters**: when `x` and `y` both belong to `vileSet` or
both belong to `dopeySet`, `dimH (biGeomSet x y) < 1`. -/
theorem dimH_biGeomSet_lt_one_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    dimH (biGeomSet (x : ℝ) y) < 1 := by
  obtain ⟨hx, hy⟩ := pos_of_same_class h
  obtain ⟨hp, hq, _, hrat, hsame, _⟩ := div_gcd_same_class hx hy
  obtain ⟨hp_odd, hq_odd⟩ := hsame.mp h
  rw [dimH_biGeomSet_eq_slantProj hx hy hp hq hrat]
  exact Real.dimH_slantProj_fourCornerCantorSet_lt_one hp hq hp_odd hq_odd

/-- **Zero Lebesgue measure for same-class parameters**: when `x` and `y` both belong to `vileSet`
or both belong to `dopeySet`, `MeasureTheory.volume (biGeomSet x y) = 0`. -/
theorem volume_biGeomSet_eq_zero_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    MeasureTheory.volume (biGeomSet (x : ℝ) y) = 0 := by
  have hdim := dimH_biGeomSet_lt_one_of_same h
  have hμ : (MeasureTheory.Measure.hausdorffMeasure ((1 : ℝ≥0) : ℝ) : MeasureTheory.Measure ℝ)
      (biGeomSet (x : ℝ) y) = 0 :=
    hausdorffMeasure_of_dimH_lt (d := (1 : ℝ≥0)) (by simpa using hdim)
  simpa [MeasureTheory.hausdorffMeasure_real] using hμ

/-- **Empty interior for same-class parameters**: when `x` and `y` both belong to `vileSet` or
both belong to `dopeySet`, `interior (biGeomSet x y) = ∅`. -/
theorem interior_biGeomSet_eq_empty_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    interior (biGeomSet (x : ℝ) y) = ∅ := by
  by_contra hne
  have hdim1 : dimH (biGeomSet (x : ℝ) y) = 1 := by
    simpa using Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr hne)
  exact (dimH_biGeomSet_lt_one_of_same h).ne hdim1

/-- **Lower Hausdorff dimension bound for same-class parameters**: `(1 / 2 : ℝ≥0∞) ≤ dimH
(biGeomSet x y)`. -/
theorem half_le_dimH_biGeomSet_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    (1 / 2 : ℝ≥0∞) ≤ dimH (biGeomSet (x : ℝ) y) := by
  obtain ⟨hx, hy⟩ := pos_of_same_class h
  exact half_le_dimH_biGeomSet hx hy

/-- **Non-integer Hausdorff dimension for same-class parameters**: `dimH (biGeomSet x y)` is
never a natural number. -/
theorem dimH_biGeomSet_not_nat_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) (n : ℕ) :
    dimH (biGeomSet (x : ℝ) y) ≠ (n : ℝ≥0∞) := by
  intro heq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hhalf := half_le_dimH_biGeomSet_of_same h
    rw [heq, Nat.cast_zero] at hhalf
    norm_num at hhalf
  · have hlt := dimH_biGeomSet_lt_one_of_same h
    have h1n : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
    exact not_lt_of_ge h1n (heq ▸ hlt)

/-- **Cantor set homeomorphism for same-class parameters**: when `x` and `y` both belong to
`vileSet` or both belong to `dopeySet`, `biGeomSet x y` is homeomorphic to `cantorSet`. -/
theorem homeomorph_cantorSet_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    Nonempty (↥(biGeomSet (x : ℝ) y) ≃ₜ cantorSet) := by
  obtain ⟨hx, hy⟩ := pos_of_same_class h
  have hemp := interior_biGeomSet_eq_empty_of_same h
  rw [biGeomSet_eq_achievementSet] at hemp ⊢
  exact Real.nonempty_homeomorph_cantorSet_of_interior_achievementSet_eq_empty
    (biGeomTerms_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy))
    (summable_biGeomTerms x y) hemp

/-- **Combined empty-interior theorem**: if `x` and `y` belong to the same class (`vileSet` or
`dopeySet`), then `biGeomSet x y` has empty interior, zero Lebesgue measure, Hausdorff dimension
strictly less than `1`, and is homeomorphic to `cantorSet`. -/
theorem thm_empty_interior {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    interior (biGeomSet (x : ℝ) y) = ∅ ∧
      MeasureTheory.volume (biGeomSet (x : ℝ) y) = 0 ∧
      dimH (biGeomSet (x : ℝ) y) < 1 ∧
      Nonempty (↥(biGeomSet (x : ℝ) y) ≃ₜ cantorSet) :=
  ⟨interior_biGeomSet_eq_empty_of_same h,
    volume_biGeomSet_eq_zero_of_same h,
    dimH_biGeomSet_lt_one_of_same h,
    homeomorph_cantorSet_of_same h⟩

end EmptyInterior

/-! ### Nonempty-interior and regularity regime -/

section NonemptyInterior

/-- **Nondegenerate closed interval for opposite-class parameters**: when one of `x, y` belongs
to `vileSet` and the other to `dopeySet`, `biGeomSet x y` contains `Set.Icc a b` with `a < b`. -/
theorem exists_Icc_subset_biGeomSet_of_diff {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ biGeomSet (x : ℝ) y := by
  obtain ⟨hx, hy⟩ := pos_of_diff_class h
  obtain ⟨hp, hq, hcop, hrat, _, hdiff⟩ := div_gcd_same_class hx hy
  obtain ⟨a₀, b₀, hab₀, hsub₀⟩ :=
    Real.exists_Icc_subset_slantProj_fourCornerCantorSet hp hq hcop (hdiff.mp h)
  set c : ℝ := (y : ℝ) / 3
  have hc : 0 < c := by positivity
  refine ⟨c * a₀, c * b₀, mul_lt_mul_of_pos_left hab₀ hc, fun z hz ↦ ?_⟩
  rw [biGeomSet_eq_div_three_mul_slantProj_fourCornerCantorSet hx hy hp hq hrat]
  refine ⟨c⁻¹ * z, hsub₀ ⟨?_, ?_⟩, mul_inv_cancel_left₀ hc.ne' z⟩
  · calc a₀ = c⁻¹ * (c * a₀) := (inv_mul_cancel_left₀ hc.ne' a₀).symm
      _ ≤ c⁻¹ * z := mul_le_mul_of_nonneg_left hz.1 (inv_nonneg.mpr hc.le)
  · calc c⁻¹ * z ≤ c⁻¹ * (c * b₀) := mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.mpr hc.le)
      _ = b₀ := inv_mul_cancel_left₀ hc.ne' b₀

/-- **Nonempty interior for opposite-class parameters**: when one of `x, y` belongs to `vileSet`
and the other to `dopeySet`, `(interior (biGeomSet x y)).Nonempty`. -/
theorem nonempty_interior_biGeomSet_of_diff {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    (interior (biGeomSet (x : ℝ) y)).Nonempty := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Icc_subset_biGeomSet_of_diff h
  exact ⟨(a + b) / 2, interior_maximal (Set.Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
    ⟨by linarith, by linarith⟩⟩

/-- **Regular-closed property for opposite-class parameters**: when one of `x, y` belongs to
`vileSet` and the other to `dopeySet`, `biGeomSet x y = closure (interior (biGeomSet x y))`. -/
theorem biGeomSet_eq_closure_interior_of_diff {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    biGeomSet (x : ℝ) y = closure (interior (biGeomSet (x : ℝ) y)) := by
  have hint := nonempty_interior_biGeomSet_of_diff h
  rw [biGeomSet_eq_achievementSet] at hint ⊢
  exact (Real.closure_interior_achievementSet (summable_biGeomTerms x y) hint).symm

/-- **Interval-or-Cantorval dichotomy for opposite-class parameters**: when one of `x, y` belongs
to `vileSet` and the other to `dopeySet`, `biGeomSet x y` is either a finite union of bounded
closed intervals or an M-Cantorval. -/
theorem isFiniteUnionClosedIntervals_or_isMCantorval_of_diff {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    Real.IsFiniteUnionClosedIntervals (biGeomSet (x : ℝ) y) ∨
      Real.IsMCantorval (biGeomSet (x : ℝ) y) := by
  by_cases hfin : Real.IsFiniteUnionClosedIntervals (biGeomSet (x : ℝ) y)
  · exact Or.inl hfin
  · right
    obtain ⟨hx, hy⟩ := pos_of_diff_class h
    have hint := nonempty_interior_biGeomSet_of_diff h
    rw [biGeomSet_eq_achievementSet] at hfin hint ⊢
    exact (Real.isMCantorval_achievementSet_iff
      (biGeomTerms_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy))
      (summable_biGeomTerms x y)).mpr ⟨hfin, hint⟩

/-- **Combined nonempty-interior theorem**: if one of `x, y` belongs to `vileSet` and the other
to `dopeySet`, then `biGeomSet x y` contains a nondegenerate closed interval, has nonempty
interior, equals the closure of its interior, and is either a finite union of closed intervals
or an M-Cantorval. -/
theorem thm_nonempty_interior {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) :
    (∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ biGeomSet (x : ℝ) y) ∧
      (interior (biGeomSet (x : ℝ) y)).Nonempty ∧
      biGeomSet (x : ℝ) y = closure (interior (biGeomSet (x : ℝ) y)) ∧
      (Real.IsFiniteUnionClosedIntervals (biGeomSet (x : ℝ) y) ∨
        Real.IsMCantorval (biGeomSet (x : ℝ) y)) :=
  ⟨exists_Icc_subset_biGeomSet_of_diff h,
    nonempty_interior_biGeomSet_of_diff h,
    biGeomSet_eq_closure_interior_of_diff h,
    isFiniteUnionClosedIntervals_or_isMCantorval_of_diff h⟩

end NonemptyInterior

/-! ### Binary parameter tiling classification -/

section TilingClassification

/-- **Binary interior classification**: for positive naturals `x, y`, `paramTiling x y = 1` if
and only if `biGeomSet x y` has nonempty interior. -/
theorem main_interior_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    paramTiling x y = 1 ↔ (interior (biGeomSet (x : ℝ) y)).Nonempty := by
  rcases mem_vileSet_or_dopeySet hx with hxV | hxD <;>
    rcases mem_vileSet_or_dopeySet hy with hyV | hyD
  · have hsame : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet) :=
      Or.inl ⟨hxV, hyV⟩
    rw [paramTiling_eq_zero_of_same hsame, interior_biGeomSet_eq_empty_of_same hsame]
    simp
  · have hdiff : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet) :=
      Or.inl ⟨hxV, hyD⟩
    exact iff_of_true (paramTiling_eq_one_of_mem hdiff) (nonempty_interior_biGeomSet_of_diff hdiff)
  · have hdiff : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet) :=
      Or.inr ⟨hxD, hyV⟩
    exact iff_of_true (paramTiling_eq_one_of_mem hdiff) (nonempty_interior_biGeomSet_of_diff hdiff)
  · have hsame : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet) :=
      Or.inr ⟨hxD, hyD⟩
    rw [paramTiling_eq_zero_of_same hsame, interior_biGeomSet_eq_empty_of_same hsame]
    simp

/-- **Explicit case split for interior**: for positive naturals `x, y`, same-class pairs yield
empty interior whereas opposite-class pairs yield nonempty interior. -/
theorem main_cases {x y : ℕ} (_hx : 0 < x) (_hy : 0 < y) :
    (((x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) →
      interior (biGeomSet (x : ℝ) y) = ∅) ∧
    (((x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) →
      (interior (biGeomSet (x : ℝ) y)).Nonempty) :=
  ⟨fun h ↦ interior_biGeomSet_eq_empty_of_same h,
    fun h ↦ nonempty_interior_biGeomSet_of_diff h⟩

/-- **Positive Lebesgue measure equivalence**: for positive naturals `x, y`,
`0 < MeasureTheory.volume (biGeomSet x y)` if and only if `paramTiling x y = 1`. -/
theorem volume_biGeomSet_pos_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    0 < MeasureTheory.volume (biGeomSet (x : ℝ) y) ↔ paramTiling x y = 1 := by
  have hvol_diff {a b : ℕ}
      (hd : (a ∈ vileSet ∧ b ∈ dopeySet) ∨ (a ∈ dopeySet ∧ b ∈ vileSet)) :
      0 < MeasureTheory.volume (biGeomSet (a : ℝ) b) := by
    obtain ⟨u, v, huv, hsub⟩ := exists_Icc_subset_biGeomSet_of_diff hd
    have hpos : 0 < MeasureTheory.volume (Set.Icc u v) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]
      linarith
    exact hpos.trans_le (MeasureTheory.measure_mono hsub)
  rcases mem_vileSet_or_dopeySet hx with hxV | hxD <;>
    rcases mem_vileSet_or_dopeySet hy with hyV | hyD
  · have hsame : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet) :=
      Or.inl ⟨hxV, hyV⟩
    rw [volume_biGeomSet_eq_zero_of_same hsame, paramTiling_eq_zero_of_same hsame]
    simp
  · have hdiff : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet) :=
      Or.inl ⟨hxV, hyD⟩
    exact iff_of_true (hvol_diff hdiff) (paramTiling_eq_one_of_mem hdiff)
  · have hdiff : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet) :=
      Or.inr ⟨hxD, hyV⟩
    exact iff_of_true (hvol_diff hdiff) (paramTiling_eq_one_of_mem hdiff)
  · have hsame : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet) :=
      Or.inr ⟨hxD, hyD⟩
    rw [volume_biGeomSet_eq_zero_of_same hsame, paramTiling_eq_zero_of_same hsame]
    simp

/-- **Full Hausdorff dimension equivalence**: for positive naturals `x, y`,
`dimH (biGeomSet x y) = 1` if and only if `paramTiling x y = 1`. -/
theorem dimH_biGeomSet_eq_one_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    dimH (biGeomSet (x : ℝ) y) = 1 ↔ paramTiling x y = 1 := by
  rw [main_interior_iff hx hy]
  refine ⟨fun hdim ↦ ?_, fun hint ↦ by simpa using Real.dimH_of_nonempty_interior hint⟩
  by_contra hnot
  rcases mem_vileSet_or_dopeySet hx with hxV | hxD <;>
    rcases mem_vileSet_or_dopeySet hy with hyV | hyD
  · exact (dimH_biGeomSet_lt_one_of_same (Or.inl ⟨hxV, hyV⟩)).ne hdim
  · exact hnot (nonempty_interior_biGeomSet_of_diff (Or.inl ⟨hxV, hyD⟩))
  · exact hnot (nonempty_interior_biGeomSet_of_diff (Or.inr ⟨hxD, hyV⟩))
  · exact (dimH_biGeomSet_lt_one_of_same (Or.inr ⟨hxD, hyD⟩)).ne hdim

end TilingClassification

/-! ### Full topological classification and concrete parameter witnesses -/

section TopologicalRefinement

/-- **Refinement part (a)**: if `x` and `y` belong to the same class (`vileSet` or `dopeySet`),
then `biGeomSet x y` is homeomorphic to `cantorSet` and has non-integer Hausdorff dimension
satisfying `1 / 2 ≤ dimH (biGeomSet x y) < 1`. -/
theorem refinement_cantor_of_same {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) :
    Nonempty (↥(biGeomSet (x : ℝ) y) ≃ₜ cantorSet) ∧
      (1 / 2 : ℝ≥0∞) ≤ dimH (biGeomSet (x : ℝ) y) ∧
      dimH (biGeomSet (x : ℝ) y) < 1 ∧
      ∀ n : ℕ, dimH (biGeomSet (x : ℝ) y) ≠ (n : ℝ≥0∞) :=
  ⟨homeomorph_cantorSet_of_same h,
    half_le_dimH_biGeomSet_of_same h,
    dimH_biGeomSet_lt_one_of_same h,
    dimH_biGeomSet_not_nat_of_same h⟩

/-- **Refinement part (b)(i)**: if one of `x, y` belongs to `vileSet` and the other to `dopeySet`,
and `y = 2 * 4^t * x` for some `t : ℤ`, then `biGeomSet x y` is a disjoint union of `2 ^ α`
nondegenerate closed intervals, where `α = t` if `t ≥ 0` and `α = -t - 1` if `t < 0`. -/
theorem refinement_intervals_of_diff {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet))
    {t : ℤ} (ht : (y : ℝ) = 2 * (4 : ℝ) ^ t * (x : ℝ)) :
    ∃ F : Finset (ℝ × ℝ),
      F.card = 2 ^ (if 0 ≤ t then t.toNat else (-t - 1).toNat) ∧
        (∀ p ∈ F, p.1 < p.2) ∧
        (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Set.Icc p.1 p.2) ∧
        biGeomSet (x : ℝ) y = ⋃ p ∈ F, Set.Icc p.1 p.2 := by
  obtain ⟨hx, hy⟩ := pos_of_diff_class h
  exact biGeomSet_eq_biUnion_disjoint_Icc_of_eq (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy) ht

/-- **Refinement part (b)(ii)**: if one of `x, y` belongs to `vileSet` and the other to `dopeySet`,
and `y ≠ 2 * 4^t * x` for all `t : ℤ`, then `biGeomSet x y` is an M-Cantorval. -/
theorem refinement_cantorval_of_diff {x y : ℕ}
    (h : (x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet))
    (hno : ¬ ∃ t : ℤ, (y : ℝ) = 2 * (4 : ℝ) ^ t * (x : ℝ)) :
    Real.IsMCantorval (biGeomSet (x : ℝ) y) := by
  obtain ⟨hx, hy⟩ := pos_of_diff_class h
  have hnot_fin : ¬ Real.IsFiniteUnionClosedIntervals (biGeomSet (x : ℝ) y) :=
    mt (isFiniteUnionClosedIntervals_biGeomSet_iff
      (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)).mp hno
  have hint := nonempty_interior_biGeomSet_of_diff h
  rw [biGeomSet_eq_achievementSet] at hnot_fin hint ⊢
  exact (Real.isMCantorval_achievementSet_iff
    (biGeomTerms_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy))
    (summable_biGeomTerms x y)).mpr ⟨hnot_fin, hint⟩

/-- **Full topological classification**: for every `(x, y)` with `0 < x` and `0 < y`,
`biGeomSet x y` is a Cantor set with non-integer Hausdorff dimension when `x, y` lie in the same
class, a union of `2 ^ α` pairwise disjoint closed intervals when `x, y` lie in opposite classes
with `y = 2 * 4^t * x`, and an M-Cantorval otherwise. -/
theorem thm_refinement {x y : ℕ} (_hx : 0 < x) (_hy : 0 < y) :
    (((x ∈ vileSet ∧ y ∈ vileSet) ∨ (x ∈ dopeySet ∧ y ∈ dopeySet)) →
      Nonempty (↥(biGeomSet (x : ℝ) y) ≃ₜ cantorSet) ∧
        (1 / 2 : ℝ≥0∞) ≤ dimH (biGeomSet (x : ℝ) y) ∧
        dimH (biGeomSet (x : ℝ) y) < 1 ∧
        ∀ n : ℕ, dimH (biGeomSet (x : ℝ) y) ≠ (n : ℝ≥0∞)) ∧
    (((x ∈ vileSet ∧ y ∈ dopeySet) ∨ (x ∈ dopeySet ∧ y ∈ vileSet)) →
      (Real.IsFiniteUnionClosedIntervals (biGeomSet (x : ℝ) y) ∨
        Real.IsMCantorval (biGeomSet (x : ℝ) y)) ∧
      (∀ t : ℤ, (y : ℝ) = 2 * (4 : ℝ) ^ t * (x : ℝ) →
        ∃ F : Finset (ℝ × ℝ),
          F.card = 2 ^ (if 0 ≤ t then t.toNat else (-t - 1).toNat) ∧
            (∀ p ∈ F, p.1 < p.2) ∧
            (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Set.Icc p.1 p.2) ∧
            biGeomSet (x : ℝ) y = ⋃ p ∈ F, Set.Icc p.1 p.2) ∧
      ((¬ ∃ t : ℤ, (y : ℝ) = 2 * (4 : ℝ) ^ t * (x : ℝ)) →
        Real.IsMCantorval (biGeomSet (x : ℝ) y))) :=
  ⟨fun h ↦ refinement_cantor_of_same h,
    fun h ↦ ⟨isFiniteUnionClosedIntervals_or_isMCantorval_of_diff h,
      fun _ ht ↦ refinement_intervals_of_diff h ht,
      fun hno ↦ refinement_cantorval_of_diff h hno⟩⟩

/-- Concrete Cantor-set witness `(1, 1)` (`1 ∈ vileSet`): `paramTiling 1 1 = 0`, empty interior,
zero Lebesgue measure, Hausdorff dimension `< 1`, and homeomorphic to `cantorSet`. -/
theorem witness_cantor_one_one :
    paramTiling 1 1 = 0 ∧
      interior (biGeomSet (1 : ℝ) 1) = ∅ ∧
      MeasureTheory.volume (biGeomSet (1 : ℝ) 1) = 0 ∧
      dimH (biGeomSet (1 : ℝ) 1) < 1 ∧
      Nonempty (↥(biGeomSet (1 : ℝ) 1) ≃ₜ cantorSet) := by
  have hsame : (1 ∈ vileSet ∧ 1 ∈ vileSet) ∨ (1 ∈ dopeySet ∧ 1 ∈ dopeySet) :=
    Or.inl ⟨one_mem_vileSet, one_mem_vileSet⟩
  have h1 := interior_biGeomSet_eq_empty_of_same hsame
  have h2 := volume_biGeomSet_eq_zero_of_same hsame
  have h3 := dimH_biGeomSet_lt_one_of_same hsame
  have h4 := homeomorph_cantorSet_of_same hsame
  rw [Nat.cast_one] at h1 h2 h3 h4
  exact ⟨paramTiling_eq_zero_of_same hsame, h1, h2, h3, h4⟩

/-- Concrete single-interval witness `(1, 2)` (`1 ∈ vileSet`, `2 ∈ dopeySet`, `t = 0`):
`paramTiling 1 2 = 1` and `biGeomSet 1 2 = Set.Icc 0 1`. -/
theorem witness_interval_one_two :
    paramTiling 1 2 = 1 ∧
      biGeomSet (1 : ℝ) 2 = Set.Icc 0 1 ∧
      Real.IsFiniteUnionClosedIntervals (biGeomSet (1 : ℝ) 2) := by
  have hdiff : (1 ∈ vileSet ∧ 2 ∈ dopeySet) ∨ (1 ∈ dopeySet ∧ 2 ∈ vileSet) :=
    Or.inl ⟨one_mem_vileSet, two_mem_dopeySet⟩
  have hIcc : biGeomSet (1 : ℝ) 2 = Set.Icc 0 1 := by
    have h := (biGeomSet_eq_Icc_iff zero_lt_one (by norm_num : (0 : ℝ) < 2)).mpr
      (Or.inl (by norm_num))
    simpa [show ((1 : ℝ) + 2) / 3 = 1 by norm_num] using h
  exact ⟨paramTiling_eq_one_of_mem hdiff, hIcc,
    hIcc ▸ Real.isFiniteUnionClosedIntervals_Icc zero_le_one⟩

/-- Concrete multi-interval witness `(1, 8)` (`1 ∈ vileSet`, `8 ∈ dopeySet`, `t = 1`):
`paramTiling 1 8 = 1` and `biGeomSet 1 8` is a union of `2 ^ 1 = 2` disjoint closed intervals. -/
theorem witness_intervals_one_eight :
    paramTiling 1 8 = 1 ∧
      ∃ F : Finset (ℝ × ℝ),
        F.card = 2 ∧
          (∀ p ∈ F, p.1 < p.2) ∧
          (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Set.Icc p.1 p.2) ∧
          biGeomSet (1 : ℝ) 8 = ⋃ p ∈ F, Set.Icc p.1 p.2 := by
  have hdiff : (1 ∈ vileSet ∧ 8 ∈ dopeySet) ∨ (1 ∈ dopeySet ∧ 8 ∈ vileSet) :=
    Or.inl ⟨one_mem_vileSet, eight_mem_dopeySet⟩
  have h8 : ((8 : ℕ) : ℝ) = 2 * (4 : ℝ) ^ (1 : ℤ) * ((1 : ℕ) : ℝ) := by norm_num
  have hreg := refinement_intervals_of_diff hdiff h8
  simp only [Nat.cast_one, Nat.cast_ofNat, zero_le_one, ↓reduceIte, Int.toNat_one, pow_one] at hreg
  exact ⟨paramTiling_eq_one_of_mem hdiff, hreg⟩

/-- Concrete M-Cantorval witness `(1, 6)` (`1 ∈ vileSet`, `6 ∈ dopeySet`, and `6 ≠ 2 * 4^t * 1`
for all `t : ℤ`): `paramTiling 1 6 = 1` and `Real.IsMCantorval (biGeomSet 1 6)`. -/
theorem witness_cantorval_one_six :
    paramTiling 1 6 = 1 ∧
      Real.IsMCantorval (biGeomSet (1 : ℝ) 6) := by
  have hdiff : (1 ∈ vileSet ∧ 6 ∈ dopeySet) ∨ (1 ∈ dopeySet ∧ 6 ∈ vileSet) :=
    Or.inl ⟨one_mem_vileSet, six_mem_dopeySet⟩
  have hno : ¬ ∃ t : ℤ, ((6 : ℕ) : ℝ) = 2 * (4 : ℝ) ^ t * ((1 : ℕ) : ℝ) := by
    rintro ⟨t, ht⟩
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one] at ht
    rcases le_or_gt t 0 with ht0 | ht0
    · have hpow : (4 : ℝ) ^ t ≤ (4 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) ht0
      have h0 : (4 : ℝ) ^ (0 : ℤ) = 1 := zpow_zero 4
      linarith
    · have hpow : (4 : ℝ) ^ (1 : ℤ) ≤ (4 : ℝ) ^ t :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h1 : (4 : ℝ) ^ (1 : ℤ) = 4 := zpow_one 4
      linarith
  have hM := refinement_cantorval_of_diff hdiff hno
  simp only [Nat.cast_one, Nat.cast_ofNat] at hM
  exact ⟨paramTiling_eq_one_of_mem hdiff, hM⟩

end TopologicalRefinement

end Papers.arxiv_2609_24623
