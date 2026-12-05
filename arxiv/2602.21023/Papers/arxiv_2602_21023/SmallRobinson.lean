module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import Papers.arxiv_2602_21023.Applications
public import Papers.arxiv_2602_21023.StrictReduction

/-!
# Small Robinson Spaces on at Most Five Elements

This module formalizes the exhaustive small-size result from Section 8 (`sn-article.tex:1222` of
`arXiv:2602.21023v1`): every finite Robinson space `(S, ρ)` with `Nat.card S ≤ 5` (whether strict
or non-strict) admits a valid drawing in a weighted caterpillar, and hence in a real tree.

## Main declarations

- `RobinsonSpace.admitsCaterpillarValidDrawing_fin_le_three_of_strictRobinsonWithOrder`:
  every strict Robinson space on `Fin n` with `n ≤ 3` admits a caterpillar valid drawing (via at
  most one non-redundant column in `Y_S`).
- `RobinsonSpace.admitsCaterpillarValidDrawing_fin4_of_strictRobinsonWithOrder`:
  every strict Robinson space on `Fin 4` admits a caterpillar valid drawing (via explicit
  spine-and-leg feasibility witnesses checked across all `8` valid left-center profiles).
- `RobinsonSpace.admitsCaterpillarValidDrawing_fin5_of_strictRobinsonWithOrder`:
  every strict Robinson space on `Fin 5` admits a caterpillar valid drawing (via explicit
  spine-and-leg feasibility witnesses checked across all `64` valid left-center profiles).
- `RobinsonSpace.admitsCaterpillarValidDrawing_of_isRobinson_card_le_five`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_of_isRobinson_card_four`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_of_isRobinson_card_five`,
  `RobinsonSpace.admitsRealTreeValidDrawing_of_isRobinson_card_le_five`:
  general (possibly non-strict) finite Robinson spaces of cardinality at most `5` admit valid
  drawings in caterpillars and in real trees, proved under standard Lean axioms.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 8,
  line 1222: exhaustive analysis of Robinson spaces on four and on five elements (and at most
  three elements), combined with the strict-mapping reduction (`Lemma 7`) and caterpillar
  inclusion (`Corollary 10`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

section SmallFin

/-- Every strict Robinson space on `Fin n` with `n ≤ 3` admits a valid drawing in a weighted
caterpillar. -/
theorem admitsCaterpillarValidDrawing_fin_le_three_of_strictRobinsonWithOrder
    {n : ℕ} (hn : n ≤ 3) {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·)) :
    AdmitsCaterpillarValidDrawing ρ := by
  refine admitsCaterpillarValidDrawing_of_atMostOne_nonRedundant hS hR (Or.inl ?_)
  rintro ⟨⟨a1, a2⟩, ha⟩ ⟨ha_lt, _⟩ ⟨⟨b1, b2⟩, hb⟩ ⟨hb_lt, _⟩
  dsimp only at ha hb ha_lt hb_lt
  have ha1 : a1.val < a2.val := Fin.lt_def.mp ha_lt
  have hb1 : b1.val < b2.val := Fin.lt_def.mp hb_lt
  have ha2 : a2.val < n := a2.isLt
  have hb2 : b2.val < n := b2.isLt
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
  · omega
  · omega
  · omega

private def vec4 (a b c d : ℤ) (i : Fin 4) : ℤ :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def at4 (f : Fin 4 → ℤ) (k : ℕ) : ℤ :=
  match k with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | _ => f 3

private lemma at4_val (f : Fin 4 → ℤ) (x : Fin 4) : at4 f x.val = f x := by
  rcases x with ⟨_ | _ | _ | _ | v, hv⟩ <;> first | rfl | omega

private def lcFun4 (c02 c03 c13 : ℕ) (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 0
  | 0, 2 => c02
  | 0, 3 => c03
  | 1, 2 => 1
  | 1, 3 => c13
  | _, _ => 2

private lemma leftCenter_val_eq_lcFun4 {ρ : Fin 4 → Fin 4 → ℝ}
    (hS : IsStrictDissimilarity ρ) {i j : Fin 4} (hij : i < j) :
    (leftCenter ρ i j).val =
      lcFun4 (leftCenter ρ 0 2).val (leftCenter ρ 0 3).val (leftCenter ρ 1 3).val i j := by
  have hge := Fin.le_def.mp (le_leftCenter ρ i j)
  have hlt := Fin.lt_def.mp (leftCenter_lt hS.1 hij)
  have hij' : i.val < j.val := Fin.lt_def.mp hij
  rcases i with ⟨_ | _ | _ | _ | iv, hi⟩ <;> rcases j with ⟨_ | _ | _ | _ | jv, hj⟩ <;>
    simp only [lcFun4] at * <;> first | rfl | omega

private def table4 (c02 c03 c13 : ℕ) : (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
  match c02, c03, c13 with
  | 0, 0, 1 => (vec4 0 22 39 50, vec4 0 (-11) (-17) (-17))
  | 0, 0, 2 => (vec4 0 25 35 50, vec4 0 (-15) (-15) (-10))
  | 0, 1, 1 => (vec4 0 15 35 50, vec4 0 (-5) (-15) (-10))
  | 0, 1, 2 => (vec4 0 19 31 50, vec4 0 (-6) (-6) 0)
  | 0, 2, 2 => (vec4 0 15 25 50, vec4 0 (-5) (-5) 10)
  | 1, 1, 1 => (vec4 0 12 37 50, vec4 0 0 0 0)
  | 1, 1, 2 => (vec4 0 15 35 50, vec4 0 (-5) 5 10)
  | 1, 2, 2 => (vec4 0 11 28 50, vec4 0 0 6 17)
  | _, _, _ => (vec4 0 0 0 0, vec4 0 0 0 0)

private lemma witness4_valid :
    ∀ (a02 : Fin 2) (a03 : Fin 3) (a13 : Fin 2),
      a02.val ≤ a03.val → a03.val ≤ a13.val + 1 →
      let p := table4 a02.val a03.val (a13.val + 1)
      p.1 0 = 0 ∧ p.2 0 = 0 ∧
      ∀ i j : Fin 4, i < j →
        0 < p.1 i + p.1 j - 2 * at4 p.1 (lcFun4 a02.val a03.val (a13.val + 1) i j) -
          p.2 i + p.2 j ∧
        0 < -p.1 i - p.1 j + 2 * at4 p.1 (lcFun4 a02.val a03.val (a13.val + 1) i j + 1) +
          p.2 i - p.2 j := by
  decide

/-- Every strict Robinson space on `Fin 4` admits a valid drawing in a weighted caterpillar. -/
theorem admitsCaterpillarValidDrawing_fin4_of_strictRobinsonWithOrder
    {ρ : Fin 4 → Fin 4 → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·)) :
    AdmitsCaterpillarValidDrawing ρ := by
  refine CenterFeasible.admitsCaterpillarValidDrawing hS hR ?_
  rw [centerFeasible_iff]
  have hc02_lt : (leftCenter ρ 0 2).val < 2 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (0 : Fin 4) < 2))
  have hc03_lt : (leftCenter ρ 0 3).val < 3 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (0 : Fin 4) < 3))
  have hc13_ge : 1 ≤ (leftCenter ρ 1 3).val := Fin.le_def.mp (le_leftCenter ρ 1 3)
  have hc13_lt : (leftCenter ρ 1 3).val < 3 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (1 : Fin 4) < 3))
  have hm02_03 : (leftCenter ρ 0 2).val ≤ (leftCenter ρ 0 3).val :=
    Fin.le_def.mp (leftCenter_mono_right hS.1 hR (by decide) (by decide))
  have hm03_13 : (leftCenter ρ 0 3).val ≤ (leftCenter ρ 1 3).val :=
    Fin.le_def.mp (leftCenter_mono_left hS.1 hR (by decide) (by decide))
  let a02 : Fin 2 := ⟨(leftCenter ρ 0 2).val, hc02_lt⟩
  let a03 : Fin 3 := ⟨(leftCenter ρ 0 3).val, hc03_lt⟩
  let a13 : Fin 2 := ⟨(leftCenter ρ 1 3).val - 1, by omega⟩
  have ha13 : a13.val + 1 = (leftCenter ρ 1 3).val := by dsimp [a13]; omega
  obtain ⟨hp0, hl0, hvalid⟩ := witness4_valid a02 a03 a13 hm02_03 (by dsimp [a03]; omega)
  let p := table4 a02.val a03.val (a13.val + 1)
  refine ⟨fun k ↦ (p.1 k : ℝ), fun k ↦ (p.2 k : ℝ), fun _ ↦ ?_, fun _ ↦ ?_, fun i j hij ↦ ?_⟩
  · change (p.1 0 : ℝ) = 0; exact_mod_cast hp0
  · change (p.2 0 : ℝ) = 0; exact_mod_cast hl0
  · have hlc : (leftCenter ρ i j).val = lcFun4 a02.val a03.val (a13.val + 1) i j := by
      dsimp [a02, a03]; rw [ha13]; exact leftCenter_val_eq_lcFun4 hS hij
    have hrc : (rightCenter ρ j i).val = lcFun4 a02.val a03.val (a13.val + 1) i j + 1 := by
      rw [← leftCenter_add_one_eq_rightCenter hS hR hij, hlc]
    obtain ⟨h1, h2⟩ := hvalid i j hij
    have h1' : (0 : ℝ) < ((p.1 i + p.1 j -
        2 * at4 p.1 (lcFun4 a02.val a03.val (a13.val + 1) i j) - p.2 i + p.2 j : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : (0 : ℝ) < ((-p.1 i - p.1 j +
        2 * at4 p.1 (lcFun4 a02.val a03.val (a13.val + 1) i j + 1) + p.2 i - p.2 j : ℤ) : ℝ) := by
      exact_mod_cast h2
    rw [← hlc, at4_val] at h1'
    rw [← hrc, at4_val] at h2'
    push_cast at h1' h2'
    exact ⟨h1', h2'⟩

private def vec5 (a b c d e : ℤ) (i : Fin 5) : ℤ :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private def at5 (f : Fin 5 → ℤ) (k : ℕ) : ℤ :=
  match k with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | _ => f 4

private lemma at5_val (f : Fin 5 → ℤ) (x : Fin 5) : at5 f x.val = f x := by
  rcases x with ⟨_ | _ | _ | _ | _ | v, hv⟩ <;> first | rfl | omega

private def lcFun5 (c02 c03 c04 c13 c14 c24 : ℕ) (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 1 => 0
  | 0, 2 => c02
  | 0, 3 => c03
  | 0, 4 => c04
  | 1, 2 => 1
  | 1, 3 => c13
  | 1, 4 => c14
  | 2, 3 => 2
  | 2, 4 => c24
  | _, _ => 3

private lemma leftCenter_val_eq_lcFun5 {ρ : Fin 5 → Fin 5 → ℝ}
    (hS : IsStrictDissimilarity ρ) {i j : Fin 5} (hij : i < j) :
    (leftCenter ρ i j).val =
      lcFun5 (leftCenter ρ 0 2).val (leftCenter ρ 0 3).val (leftCenter ρ 0 4).val
        (leftCenter ρ 1 3).val (leftCenter ρ 1 4).val (leftCenter ρ 2 4).val i j := by
  have hge := Fin.le_def.mp (le_leftCenter ρ i j)
  have hlt := Fin.lt_def.mp (leftCenter_lt hS.1 hij)
  have hij' : i.val < j.val := Fin.lt_def.mp hij
  rcases i with ⟨_ | _ | _ | _ | _ | iv, hi⟩ <;>
    rcases j with ⟨_ | _ | _ | _ | _ | jv, hj⟩ <;>
    simp only [lcFun5] at * <;> first | rfl | omega

private def table5 (c02 c03 c04 c13 c14 c24 : ℕ) : (Fin 5 → ℤ) × (Fin 5 → ℤ) :=
  match c02, c03, c04, c13, c14, c24 with
  | 0, 0, 0, 1, 1, 2 => (vec5 0 18 32 43 50, vec5 0 (-11) (-18) (-21) (-21))
  | 0, 0, 0, 1, 1, 3 => (vec5 0 19 34 41 50, vec5 0 (-13) (-22) (-22) (-19))
  | 0, 0, 0, 1, 2, 2 => (vec5 0 19 28 41 50, vec5 0 (-13) (-16) (-22) (-19))
  | 0, 0, 0, 1, 2, 3 => (vec5 0 21 32 39 50, vec5 0 (-14) (-18) (-18) (-14))
  | 0, 0, 0, 1, 3, 3 => (vec5 0 22 31 36 50, vec5 0 (-17) (-19) (-19) (-11))
  | 0, 0, 0, 2, 2, 2 => (vec5 0 21 29 43 50, vec5 0 (-14) (-14) (-14) (-14))
  | 0, 0, 0, 2, 2, 3 => (vec5 0 22 31 42 50, vec5 0 (-17) (-19) (-14) (-11))
  | 0, 0, 0, 2, 3, 3 => (vec5 0 24 29 38 50, vec5 0 (-18) (-18) (-15) (-9))
  | 0, 0, 1, 1, 1, 2 => (vec5 0 12 28 41 50, vec5 0 (-6) (-16) (-22) (-19))
  | 0, 0, 1, 1, 1, 3 => (vec5 0 14 32 39 50, vec5 0 (-7) (-18) (-18) (-14))
  | 0, 0, 1, 1, 2, 2 => (vec5 0 14 25 39 50, vec5 0 (-7) (-11) (-18) (-14))
  | 0, 0, 1, 1, 2, 3 => (vec5 0 17 29 38 50, vec5 0 (-8) (-13) (-13) (-8))
  | 0, 0, 1, 1, 3, 3 => (vec5 0 17 27 33 50, vec5 0 (-10) (-13) (-13) (-3))
  | 0, 0, 1, 2, 2, 2 => (vec5 0 17 23 40 50, vec5 0 (-10) (-10) (-13) (-10))
  | 0, 0, 1, 2, 2, 3 => (vec5 0 19 28 41 50, vec5 0 (-12) (-16) (-9) (-6))
  | 0, 0, 1, 2, 3, 3 => (vec5 0 20 27 37 50, vec5 0 (-13) (-13) (-10) (-3))
  | 0, 0, 2, 1, 2, 2 => (vec5 0 10 18 35 50, vec5 0 (-5) (-8) (-20) (-10))
  | 0, 0, 2, 1, 2, 3 => (vec5 0 11 19 33 50, vec5 0 (-6) (-8) (-17) (-6))
  | 0, 0, 2, 1, 3, 3 => (vec5 0 13 23 30 50, vec5 0 (-7) (-10) (-10) 3)
  | 0, 0, 2, 2, 2, 2 => (vec5 0 13 18 37 50, vec5 0 (-8) (-8) (-16) (-8))
  | 0, 0, 2, 2, 2, 3 => (vec5 0 14 20 36 50, vec5 0 (-9) (-11) (-14) (-5))
  | 0, 0, 2, 2, 3, 3 => (vec5 0 17 23 33 50, vec5 0 (-10) (-10) (-7) 3)
  | 0, 0, 3, 1, 3, 3 => (vec5 0 12 21 26 50, vec5 0 (-6) (-9) (-9) 9)
  | 0, 0, 3, 2, 3, 3 => (vec5 0 14 19 28 50, vec5 0 (-8) (-8) (-6) 11)
  | 0, 1, 1, 1, 1, 2 => (vec5 0 11 29 43 50, vec5 0 (-4) (-14) (-14) (-14))
  | 0, 1, 1, 1, 1, 3 => (vec5 0 10 30 40 50, vec5 0 (-3) (-17) (-13) (-10))
  | 0, 1, 1, 1, 2, 2 => (vec5 0 10 23 40 50, vec5 0 (-3) (-10) (-13) (-10))
  | 0, 1, 1, 1, 2, 3 => (vec5 0 12 27 38 50, vec5 0 (-4) (-12) (-8) (-4))
  | 0, 1, 1, 1, 3, 3 => (vec5 0 14 30 36 50, vec5 0 (-9) (-7) (-5) 5)
  | 0, 1, 1, 2, 2, 2 => (vec5 0 15 27 42 50, vec5 0 (-8) (-4) (-4) (-4))
  | 0, 1, 1, 2, 2, 3 => (vec5 0 16 28 41 50, vec5 0 (-9) (-9) (-3) 0)
  | 0, 1, 1, 2, 3, 3 => (vec5 0 17 31 39 50, vec5 0 (-11) (-3) 0 6)
  | 0, 1, 2, 1, 2, 2 => (vec5 0 8 18 37 50, vec5 0 (-3) (-8) (-16) (-8))
  | 0, 1, 2, 1, 2, 3 => (vec5 0 9 22 34 50, vec5 0 (-3) (-9) (-9) 0)
  | 0, 1, 2, 1, 3, 3 => (vec5 0 9 22 31 50, vec5 0 (-3) (-9) (-6) 6)
  | 0, 1, 2, 2, 2, 2 => (vec5 0 12 19 38 50, vec5 0 (-4) (-4) (-8) (-4))
  | 0, 1, 2, 2, 2, 3 => (vec5 0 12 23 38 50, vec5 0 (-4) (-8) 0 4)
  | 0, 1, 2, 2, 3, 3 => (vec5 0 13 21 33 50, vec5 0 (-4) (-4) 0 8)
  | 0, 1, 3, 1, 3, 3 => (vec5 0 8 19 28 50, vec5 0 (-3) (-8) (-6) 11)
  | 0, 1, 3, 2, 3, 3 => (vec5 0 11 18 29 50, vec5 0 (-4) (-4) 0 14)
  | 0, 2, 2, 2, 2, 2 => (vec5 0 12 19 42 50, vec5 0 (-4) (-4) 4 4)
  | 0, 2, 2, 2, 2, 3 => (vec5 0 10 20 40 50, vec5 0 (-3) (-7) 7 10)
  | 0, 2, 2, 2, 3, 3 => (vec5 0 11 18 36 50, vec5 0 (-4) (-4) 7 14)
  | 0, 2, 3, 2, 3, 3 => (vec5 0 9 16 31 50, vec5 0 (-3) (-3) 6 19)
  | 1, 1, 1, 1, 1, 2 => (vec5 0 8 29 42 50, vec5 0 0 (-4) (-8) (-8))
  | 1, 1, 1, 1, 1, 3 => (vec5 0 8 31 38 50, vec5 0 0 (-8) (-8) (-4))
  | 1, 1, 1, 1, 2, 2 => (vec5 0 10 27 40 50, vec5 0 (-3) 0 (-7) (-3))
  | 1, 1, 1, 1, 2, 3 => (vec5 0 12 31 38 50, vec5 0 (-4) 0 0 4)
  | 1, 1, 1, 1, 3, 3 => (vec5 0 13 32 37 50, vec5 0 (-8) 0 0 8)
  | 1, 1, 1, 2, 2, 2 => (vec5 0 13 30 43 50, vec5 0 (-7) 3 3 3)
  | 1, 1, 1, 2, 2, 3 => (vec5 0 13 32 42 50, vec5 0 (-8) 0 5 8)
  | 1, 1, 1, 2, 3, 3 => (vec5 0 15 32 40 50, vec5 0 (-10) 3 5 10)
  | 1, 1, 2, 1, 2, 2 => (vec5 0 7 20 37 50, vec5 0 0 0 (-10) (-3))
  | 1, 1, 2, 1, 2, 3 => (vec5 0 8 23 35 50, vec5 0 0 0 (-4) 4)
  | 1, 1, 2, 1, 3, 3 => (vec5 0 10 27 33 50, vec5 0 (-3) 0 0 10)
  | 1, 1, 2, 2, 2, 2 => (vec5 0 10 23 40 50, vec5 0 (-3) 3 0 3)
  | 1, 1, 2, 2, 2, 3 => (vec5 0 10 27 40 50, vec5 0 (-3) 0 7 10)
  | 1, 1, 2, 2, 3, 3 => (vec5 0 11 25 36 50, vec5 0 (-4) 4 7 14)
  | 1, 1, 3, 1, 3, 3 => (vec5 0 7 21 29 50, vec5 0 0 0 0 14)
  | 1, 1, 3, 2, 3, 3 => (vec5 0 9 22 31 50, vec5 0 (-3) 3 6 19)
  | 1, 2, 2, 2, 2, 2 => (vec5 0 8 21 42 50, vec5 0 0 4 8 8)
  | 1, 2, 2, 2, 2, 3 => (vec5 0 7 21 39 50, vec5 0 0 0 11 14)
  | 1, 2, 2, 2, 3, 3 => (vec5 0 9 22 38 50, vec5 0 (-3) 3 12 19)
  | 1, 2, 3, 2, 3, 3 => (vec5 0 7 18 32 50, vec5 0 0 4 11 21)
  | _, _, _, _, _, _ => (vec5 0 0 0 0 0, vec5 0 0 0 0 0)

private lemma witness5_valid :
    ∀ (a02 : Fin 2) (a03 : Fin 3) (a04 : Fin 4) (a13 : Fin 2) (a14 : Fin 3) (a24 : Fin 2),
      a02.val ≤ a03.val → a03.val ≤ a04.val →
      a03.val ≤ a13.val + 1 → a04.val ≤ a14.val + 1 →
      a13.val + 1 ≤ a14.val + 1 → a14.val + 1 ≤ a24.val + 2 →
      let p := table5 a02.val a03.val a04.val (a13.val + 1) (a14.val + 1) (a24.val + 2)
      p.1 0 = 0 ∧ p.2 0 = 0 ∧
      ∀ i j : Fin 5, i < j →
        0 < p.1 i + p.1 j -
          2 * at5 p.1 (lcFun5 a02.val a03.val a04.val (a13.val + 1) (a14.val + 1)
            (a24.val + 2) i j) - p.2 i + p.2 j ∧
        0 < -p.1 i - p.1 j +
          2 * at5 p.1 (lcFun5 a02.val a03.val a04.val (a13.val + 1) (a14.val + 1)
            (a24.val + 2) i j + 1) + p.2 i - p.2 j := by
  decide

/-- Every strict Robinson space on `Fin 5` admits a valid drawing in a weighted caterpillar. -/
theorem admitsCaterpillarValidDrawing_fin5_of_strictRobinsonWithOrder
    {ρ : Fin 5 → Fin 5 → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·)) :
    AdmitsCaterpillarValidDrawing ρ := by
  refine CenterFeasible.admitsCaterpillarValidDrawing hS hR ?_
  rw [centerFeasible_iff]
  have hc02_lt : (leftCenter ρ 0 2).val < 2 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (0 : Fin 5) < 2))
  have hc03_lt : (leftCenter ρ 0 3).val < 3 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (0 : Fin 5) < 3))
  have hc04_lt : (leftCenter ρ 0 4).val < 4 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (0 : Fin 5) < 4))
  have hc13_ge : 1 ≤ (leftCenter ρ 1 3).val := Fin.le_def.mp (le_leftCenter ρ 1 3)
  have hc13_lt : (leftCenter ρ 1 3).val < 3 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (1 : Fin 5) < 3))
  have hc14_ge : 1 ≤ (leftCenter ρ 1 4).val := Fin.le_def.mp (le_leftCenter ρ 1 4)
  have hc14_lt : (leftCenter ρ 1 4).val < 4 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (1 : Fin 5) < 4))
  have hc24_ge : 2 ≤ (leftCenter ρ 2 4).val := Fin.le_def.mp (le_leftCenter ρ 2 4)
  have hc24_lt : (leftCenter ρ 2 4).val < 4 :=
    Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (2 : Fin 5) < 4))
  have hm02_03 : (leftCenter ρ 0 2).val ≤ (leftCenter ρ 0 3).val :=
    Fin.le_def.mp (leftCenter_mono_right hS.1 hR (by decide) (by decide))
  have hm03_04 : (leftCenter ρ 0 3).val ≤ (leftCenter ρ 0 4).val :=
    Fin.le_def.mp (leftCenter_mono_right hS.1 hR (by decide) (by decide))
  have hm03_13 : (leftCenter ρ 0 3).val ≤ (leftCenter ρ 1 3).val :=
    Fin.le_def.mp (leftCenter_mono_left hS.1 hR (by decide) (by decide))
  have hm04_14 : (leftCenter ρ 0 4).val ≤ (leftCenter ρ 1 4).val :=
    Fin.le_def.mp (leftCenter_mono_left hS.1 hR (by decide) (by decide))
  have hm13_14 : (leftCenter ρ 1 3).val ≤ (leftCenter ρ 1 4).val :=
    Fin.le_def.mp (leftCenter_mono_right hS.1 hR (by decide) (by decide))
  have hm14_24 : (leftCenter ρ 1 4).val ≤ (leftCenter ρ 2 4).val :=
    Fin.le_def.mp (leftCenter_mono_left hS.1 hR (by decide) (by decide))
  let a02 : Fin 2 := ⟨(leftCenter ρ 0 2).val, hc02_lt⟩
  let a03 : Fin 3 := ⟨(leftCenter ρ 0 3).val, hc03_lt⟩
  let a04 : Fin 4 := ⟨(leftCenter ρ 0 4).val, hc04_lt⟩
  let a13 : Fin 2 := ⟨(leftCenter ρ 1 3).val - 1, by omega⟩
  let a14 : Fin 3 := ⟨(leftCenter ρ 1 4).val - 1, by omega⟩
  let a24 : Fin 2 := ⟨(leftCenter ρ 2 4).val - 2, by omega⟩
  have ha13 : a13.val + 1 = (leftCenter ρ 1 3).val := by dsimp [a13]; omega
  have ha14 : a14.val + 1 = (leftCenter ρ 1 4).val := by dsimp [a14]; omega
  have ha24 : a24.val + 2 = (leftCenter ρ 2 4).val := by dsimp [a24]; omega
  obtain ⟨hp0, hl0, hvalid⟩ := witness5_valid a02 a03 a04 a13 a14 a24
    hm02_03 hm03_04 (by dsimp [a03]; omega) (by dsimp [a04]; omega) (by omega) (by omega)
  let p := table5 a02.val a03.val a04.val (a13.val + 1) (a14.val + 1) (a24.val + 2)
  refine ⟨fun k ↦ (p.1 k : ℝ), fun k ↦ (p.2 k : ℝ), fun _ ↦ ?_, fun _ ↦ ?_, fun i j hij ↦ ?_⟩
  · change (p.1 0 : ℝ) = 0; exact_mod_cast hp0
  · change (p.2 0 : ℝ) = 0; exact_mod_cast hl0
  · have hlc : (leftCenter ρ i j).val =
        lcFun5 a02.val a03.val a04.val (a13.val + 1) (a14.val + 1) (a24.val + 2) i j := by
      dsimp [a02, a03, a04]; rw [ha13, ha14, ha24]; exact leftCenter_val_eq_lcFun5 hS hij
    have hrc : (rightCenter ρ j i).val =
        lcFun5 a02.val a03.val a04.val (a13.val + 1) (a14.val + 1) (a24.val + 2) i j + 1 := by
      rw [← leftCenter_add_one_eq_rightCenter hS hR hij, hlc]
    obtain ⟨h1, h2⟩ := hvalid i j hij
    have h1' : (0 : ℝ) < ((p.1 i + p.1 j -
        2 * at5 p.1 (lcFun5 a02.val a03.val a04.val
          (a13.val + 1) (a14.val + 1) (a24.val + 2) i j) - p.2 i + p.2 j : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : (0 : ℝ) < ((-p.1 i - p.1 j +
        2 * at5 p.1 (lcFun5 a02.val a03.val a04.val
          (a13.val + 1) (a14.val + 1) (a24.val + 2) i j + 1) + p.2 i - p.2 j : ℤ) : ℝ) := by
      exact_mod_cast h2
    rw [← hlc, at5_val] at h1'
    rw [← hrc, at5_val] at h2'
    push_cast at h1' h2'
    exact ⟨h1', h2'⟩

end SmallFin

section GeneralFinite

private lemma admitsCaterpillarValidDrawing_fin_eq {m n : ℕ} (h : m = n)
    {ρ : Fin m → Fin m → ℝ} (hS : IsStrictDissimilarity ρ)
    (hR : IsRobinsonWithOrder ρ (· < ·))
    (hdraw : ∀ {ρ' : Fin n → Fin n → ℝ},
      IsStrictDissimilarity ρ' → IsRobinsonWithOrder ρ' (· < ·) →
      AdmitsCaterpillarValidDrawing ρ') :
    AdmitsCaterpillarValidDrawing ρ := by
  subst h
  exact hdraw hS hR

/-- Every finite Robinson space `(S, ρ)` of cardinality at most `5` (whether strict or non-strict)
admits a valid drawing in a weighted caterpillar. -/
theorem admitsCaterpillarValidDrawing_of_isRobinson_card_le_five
    {S : Type*} [Finite S] (hcard : Nat.card S ≤ 5) {ρ : S → S → ℝ}
    (hR : IsRobinson ρ) : AdmitsCaterpillarValidDrawing ρ := by
  obtain ⟨ρ', hR', -, -, hcat, -⟩ := exists_strictRobinson_validDrawing_reduction hR
  obtain ⟨e, hS_fin, hR_fin⟩ := exists_orderIso_fin_of_isStrictRobinson hR'
  apply hcat
  rw [← admitsCaterpillarValidDrawing_comp_equiv_iff ρ' e]
  by_cases h3 : Nat.card S ≤ 3
  · exact admitsCaterpillarValidDrawing_fin_le_three_of_strictRobinsonWithOrder h3 hS_fin hR_fin
  · by_cases h4 : Nat.card S = 4
    · exact admitsCaterpillarValidDrawing_fin_eq h4 hS_fin hR_fin
        admitsCaterpillarValidDrawing_fin4_of_strictRobinsonWithOrder
    · have h5 : Nat.card S = 5 := by omega
      exact admitsCaterpillarValidDrawing_fin_eq h5 hS_fin hR_fin
        admitsCaterpillarValidDrawing_fin5_of_strictRobinsonWithOrder

/-- Every finite Robinson space `(S, ρ)` on four elements admits a valid drawing in a weighted
caterpillar. -/
theorem admitsCaterpillarValidDrawing_of_isRobinson_card_four
    {S : Type*} [Finite S] (hcard : Nat.card S = 4) {ρ : S → S → ℝ}
    (hR : IsRobinson ρ) : AdmitsCaterpillarValidDrawing ρ :=
  admitsCaterpillarValidDrawing_of_isRobinson_card_le_five (by omega) hR

/-- Every finite Robinson space `(S, ρ)` on five elements admits a valid drawing in a weighted
caterpillar. -/
theorem admitsCaterpillarValidDrawing_of_isRobinson_card_five
    {S : Type*} [Finite S] (hcard : Nat.card S = 5) {ρ : S → S → ℝ}
    (hR : IsRobinson ρ) : AdmitsCaterpillarValidDrawing ρ :=
  admitsCaterpillarValidDrawing_of_isRobinson_card_le_five (by omega) hR

/-- Every finite Robinson space `(S, ρ)` of cardinality at most `5` admits a valid drawing in a
real tree. -/
theorem admitsRealTreeValidDrawing_of_isRobinson_card_le_five
    {S : Type*} [Finite S] (hcard : Nat.card S ≤ 5) {ρ : S → S → ℝ}
    (hR : IsRobinson ρ) : AdmitsRealTreeValidDrawing ρ :=
  (admitsCaterpillarValidDrawing_of_isRobinson_card_le_five hcard hR).admitsRealTreeValidDrawing

end GeneralFinite

end RobinsonSpace

end Papers.arxiv_2602_21023
