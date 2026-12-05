module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Papers.arxiv_2610_38864.SixLineSetup
public import Papers.arxiv_2610_38864.Constructions.Cyclotomic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exclusion of Vertical Fiber Sets over the Regular Heptagon Minus One Vertex

Formalization of Section 8.1 of Kalmanovich and Nivasch,
*"All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$"* (`arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 894–957), verified under standard Lean
axioms on canonical `EuclideanGeometry` carriers:

* **Heptagon diagonal ratios (`heptagonRatioA`, `heptagonRatioB`)**: trigonometric identities
  $b = a + 1$, $1 < a$, and $2 < b$ for $a = \sin(3\pi/7)/\sin(2\pi/7)$ and
  $b = \sin(3\pi/7)/\sin(\pi/7)$.
* **Twice-determined secant vectors**: exact oriented vector ratios for the six twice-determined
  directions of $G = P_7 \setminus \{p_0\}$ (`cycSet 7 (Finset.univ.erase 0)`).
* **Crossed-trapezoid width relation (`heptagonMinus_crossed_trapezoid_width`)**: for every
  twice-determined direction $p_i p_j \parallel p_m p_n$ in $G$, the vertical fiber widths satisfy
  $w_i + w_j = (\|p_i - p_j\| / \|p_m - p_n\|)(w_m + w_n)$.
* **Linear width solve & second-lowest point descent (`heptagonMinus_widths_solution`,
  `heptagonMinus_all_widths_zero`)**: solving the six width equations gives $w_2 = w_5 = 0$,
  $w_1 = w_6$, and $w_3 = w_4 = w_1 / a$; inverted $a$-scaling and descent on the second-lowest
  fiber gaps force $w_1 = \cdots = w_6 = 0$.
* **Six-point contradiction (`not_isLineAllEven_verticalFiberSet_heptagonMinus`)**: no nonempty
  vertical fiber family over $G$ (or over any affine image of $G$) is line-all-even in
  $\mathbb{R}^3$.
-/

public section

open scoped LinearAlgebra.Projectivization RealInnerProductSpace

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Base Set $G = P_7 \setminus \{p_0\}$ and Heptagon Trigonometric Ratios -/

/-- The six-point planar set $G = \{p_1, \ldots, p_6\} \subset \mathbb{R}^2$ consisting of six out
of seven vertices of the regular heptagon $P_7$. -/
noncomputable def heptagonMinus : Finset (EuclideanSpace ℝ (Fin 2)) :=
  cycSet 7 ((Finset.univ : Finset (ZMod 7)).erase 0)

/-- Definitional unfolding of `heptagonMinus`. -/
theorem heptagonMinus_def :
    heptagonMinus = cycSet 7 ((Finset.univ : Finset (ZMod 7)).erase 0) := by
  rfl

/-- Membership characterization for `heptagonMinus`. -/
theorem mem_heptagonMinus_iff {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ heptagonMinus ↔ ∃ i : ZMod 7, i ≠ 0 ∧ regGonPt 7 i = q := by
  simp only [heptagonMinus_def, cycSet_def, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true]

/-- For every nonzero residue $i \in \mathrm{ZMod}\,7$, $p_i \in G$. -/
theorem regGonPt_mem_heptagonMinus {i : ZMod 7} (hi : i ≠ 0) :
    regGonPt 7 i ∈ heptagonMinus :=
  mem_heptagonMinus_iff.mpr ⟨i, hi, rfl⟩

/-- The set $G$ has cardinality $6$. -/
@[simp]
theorem card_heptagonMinus : heptagonMinus.card = 6 := by
  rw [heptagonMinus_def, card_cycSet]
  decide

/-- The heptagon secant ratio $a = \sin(3\pi/7) / \sin(2\pi/7)$. -/
noncomputable def heptagonRatioA : ℝ :=
  Real.sin (3 * Real.pi / 7) / Real.sin (2 * Real.pi / 7)

/-- Definitional unfolding of `heptagonRatioA`. -/
theorem heptagonRatioA_def :
    heptagonRatioA = Real.sin (3 * Real.pi / 7) / Real.sin (2 * Real.pi / 7) := by
  rfl

/-- The heptagon secant ratio $b = \sin(3\pi/7) / \sin(\pi/7)$. -/
noncomputable def heptagonRatioB : ℝ :=
  Real.sin (3 * Real.pi / 7) / Real.sin (Real.pi / 7)

/-- Definitional unfolding of `heptagonRatioB`. -/
theorem heptagonRatioB_def :
    heptagonRatioB = Real.sin (3 * Real.pi / 7) / Real.sin (Real.pi / 7) := by
  rfl

private theorem sin_pi_div_seven_pos : 0 < Real.sin (Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem sin_two_pi_div_seven_pos : 0 < Real.sin (2 * Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem sin_three_pi_div_seven_pos : 0 < Real.sin (3 * Real.pi / 7) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- The heptagon diagonal ratios satisfy $b = a + 1$. -/
theorem heptagonRatioB_eq_add_one : heptagonRatioB = heptagonRatioA + 1 := by
  rw [heptagonRatioA_def, heptagonRatioB_def]
  set θ : ℝ := Real.pi / 7
  have hs1 : 0 < Real.sin θ := sin_pi_div_seven_pos
  have hs2 : 0 < Real.sin (2 * Real.pi / 7) := sin_two_pi_div_seven_pos
  have h2θ : 2 * Real.pi / 7 = 2 * θ := by dsimp only [θ]; ring
  have h3θ : 3 * Real.pi / 7 = 3 * θ := by dsimp only [θ]; ring
  have h4θ : 4 * θ = Real.pi - 3 * θ := by dsimp only [θ]; ring
  have hsin4 : Real.sin (4 * θ) = Real.sin (3 * θ) := by rw [h4θ, Real.sin_pi_sub]
  have hprod : 2 * Real.sin (3 * θ) * Real.cos θ = Real.sin (3 * θ) + Real.sin (2 * θ) := by
    have hadd : Real.sin (4 * θ) =
        Real.sin (3 * θ) * Real.cos θ + Real.cos (3 * θ) * Real.sin θ := by
      rw [show 4 * θ = 3 * θ + θ by ring, Real.sin_add]
    have hsub : Real.sin (2 * θ) =
        Real.sin (3 * θ) * Real.cos θ - Real.cos (3 * θ) * Real.sin θ := by
      rw [show 2 * θ = 3 * θ - θ by ring, Real.sin_sub]
    linarith
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hmul : Real.sin (3 * θ) * Real.sin (2 * θ) =
      Real.sin (3 * θ) * Real.sin θ + Real.sin θ * Real.sin (2 * θ) := by
    calc Real.sin (3 * θ) * Real.sin (2 * θ)
        = (2 * Real.sin (3 * θ) * Real.cos θ) * Real.sin θ := by rw [hsin2]; ring
      _ = (Real.sin (3 * θ) + Real.sin (2 * θ)) * Real.sin θ := by rw [hprod]
      _ = Real.sin (3 * θ) * Real.sin θ + Real.sin θ * Real.sin (2 * θ) := by ring
  rw [h2θ] at hs2 ⊢
  rw [h3θ]
  have hs1_ne : Real.sin θ ≠ 0 := hs1.ne'
  have hs2_ne : Real.sin (2 * θ) ≠ 0 := hs2.ne'
  change Real.sin (3 * θ) / Real.sin θ = Real.sin (3 * θ) / Real.sin (2 * θ) + 1
  rw [div_add_one hs2_ne, div_eq_div_iff hs1_ne hs2_ne]
  linear_combination hmul

/-- The heptagon ratio $a$ strictly exceeds $1$. -/
theorem one_lt_heptagonRatioA : 1 < heptagonRatioA := by
  rw [heptagonRatioA_def, one_lt_div sin_two_pi_div_seven_pos]
  refine Real.strictMonoOn_sin ?_ ?_ (by linarith [Real.pi_pos])
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The heptagon ratio $b$ strictly exceeds $2$. -/
theorem two_lt_heptagonRatioB : 2 < heptagonRatioB := by
  linarith [heptagonRatioB_eq_add_one, one_lt_heptagonRatioA]

private theorem sin_two_div_sin_one_eq :
    Real.sin (2 * Real.pi / 7) / Real.sin (Real.pi / 7) =
      (heptagonRatioA + 1) / heptagonRatioA := by
  have ha_pos : 0 < heptagonRatioA := lt_trans zero_lt_one one_lt_heptagonRatioA
  have hratio : heptagonRatioB / heptagonRatioA =
      Real.sin (2 * Real.pi / 7) / Real.sin (Real.pi / 7) := by
    rw [heptagonRatioA_def, heptagonRatioB_def]
    have hs1 := sin_pi_div_seven_pos.ne'
    have hs2 := sin_two_pi_div_seven_pos.ne'
    have hs3 := sin_three_pi_div_seven_pos.ne'
    field_simp
  rw [← hratio, heptagonRatioB_eq_add_one]

/-! ### Oriented Secant Vector Identities in $G$ -/

private noncomputable def unitTang (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.sin φ, Real.cos φ]

private theorem unitTang_add_pi (φ : ℝ) : unitTang (φ + Real.pi) = -unitTang φ := by
  ext idx; fin_cases idx
  · change -Real.sin (φ + Real.pi) = -(-Real.sin φ)
    rw [Real.sin_add_pi, neg_neg]
  · change Real.cos (φ + Real.pi) = -Real.cos φ
    rw [Real.cos_add_pi]

private theorem regGonPt_seven_sub_nat (u v : ℕ) (hu : u < 7) (hv : v < 7) :
    regGonPt 7 (v : ZMod 7) - regGonPt 7 (u : ZMod 7) =
      (2 * Real.sin (((v : ℝ) - (u : ℝ)) * (Real.pi / 7))) •
        unitTang (((u : ℝ) + (v : ℝ)) * (Real.pi / 7)) := by
  have hu_val : ((u : ZMod 7).val : ℝ) = (u : ℝ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu]
  have hv_val : ((v : ZMod 7).val : ℝ) = (v : ℝ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  set α : ℝ := 2 * Real.pi * (v : ℝ) / 7
  set β : ℝ := 2 * Real.pi * (u : ℝ) / 7
  have hsum : (α + β) / 2 = ((u : ℝ) + (v : ℝ)) * (Real.pi / 7) := by dsimp only [α, β]; ring
  have hdiff : (α - β) / 2 = ((v : ℝ) - (u : ℝ)) * (Real.pi / 7) := by dsimp only [α, β]; ring
  ext idx; fin_cases idx
  · change regGonPt 7 (v : ZMod 7) 0 - regGonPt 7 (u : ZMod 7) 0 =
      2 * Real.sin (((v : ℝ) - (u : ℝ)) * (Real.pi / 7)) *
        (-Real.sin (((u : ℝ) + (v : ℝ)) * (Real.pi / 7)))
    rw [regGonPt_apply_zero, regGonPt_apply_zero, hv_val, hu_val]
    change Real.cos α - Real.cos β = _
    have hc := Real.cos_sub_cos α β
    rw [hsum, hdiff] at hc
    linarith
  · change regGonPt 7 (v : ZMod 7) 1 - regGonPt 7 (u : ZMod 7) 1 =
      2 * Real.sin (((v : ℝ) - (u : ℝ)) * (Real.pi / 7)) *
        Real.cos (((u : ℝ) + (v : ℝ)) * (Real.pi / 7))
    rw [regGonPt_apply_one, regGonPt_apply_one, hv_val, hu_val]
    change Real.sin α - Real.sin β = _
    have hs := Real.sin_sub_sin α β
    rw [hsum, hdiff] at hs
    linarith

/-- Oriented secant ratio for residue sum $1 \pmod 7$: $p_6 - p_2 = a (p_5 - p_3)$. -/
theorem heptagonVector_six_sub_two :
    regGonPt 7 6 - regGonPt 7 2 = heptagonRatioA • (regGonPt 7 5 - regGonPt 7 3) := by
  have h62 := regGonPt_seven_sub_nat 2 6 (by omega) (by omega)
  have h53 := regGonPt_seven_sub_nat 3 5 (by omega) (by omega)
  norm_num at h62 h53
  rw [h62, h53, smul_smul]
  congr 1
  have hsin4 : Real.sin (4 * (Real.pi / 7)) = Real.sin (3 * Real.pi / 7) := by
    rw [show 4 * (Real.pi / 7) = Real.pi - 3 * Real.pi / 7 by ring, Real.sin_pi_sub]
  have hsin2 : Real.sin (2 * (Real.pi / 7)) = Real.sin (2 * Real.pi / 7) := by ring_nf
  have h8 : (2 : ℝ) + 6 = 3 + 5 := by norm_num
  rw [hsin4, hsin2, heptagonRatioA_def]
  have hs2 := sin_two_pi_div_seven_pos.ne'
  field_simp

/-- Oriented secant ratio for residue sum $6 \pmod 7$: $p_1 - p_5 = a (p_2 - p_4)$. -/
theorem heptagonVector_one_sub_five :
    regGonPt 7 1 - regGonPt 7 5 = heptagonRatioA • (regGonPt 7 2 - regGonPt 7 4) := by
  have h15 := regGonPt_seven_sub_nat 5 1 (by omega) (by omega)
  have h24 := regGonPt_seven_sub_nat 4 2 (by omega) (by omega)
  norm_num at h15 h24
  rw [h15, h24, smul_neg, smul_smul]
  congr 2
  have hsin4 : Real.sin (4 * (Real.pi / 7)) = Real.sin (3 * Real.pi / 7) := by
    rw [show 4 * (Real.pi / 7) = Real.pi - 3 * Real.pi / 7 by ring, Real.sin_pi_sub]
  have hsin2 : Real.sin (2 * (Real.pi / 7)) = Real.sin (2 * Real.pi / 7) := by ring_nf
  rw [hsin4, hsin2, heptagonRatioA_def]
  have hs2 := sin_two_pi_div_seven_pos.ne'
  field_simp

/-- Oriented secant ratio for residue sum $2 \pmod 7$: $p_6 - p_3 = b (p_5 - p_4)$. -/
theorem heptagonVector_six_sub_three :
    regGonPt 7 6 - regGonPt 7 3 = heptagonRatioB • (regGonPt 7 5 - regGonPt 7 4) := by
  have h63 := regGonPt_seven_sub_nat 3 6 (by omega) (by omega)
  have h54 := regGonPt_seven_sub_nat 4 5 (by omega) (by omega)
  norm_num at h63 h54
  rw [h63, h54, smul_smul]
  congr 1
  have hsin3 : Real.sin (3 * (Real.pi / 7)) = Real.sin (3 * Real.pi / 7) := by ring_nf
  rw [hsin3, heptagonRatioB_def]
  have hs1 := sin_pi_div_seven_pos.ne'
  field_simp

/-- Oriented secant ratio for residue sum $5 \pmod 7$: $p_1 - p_4 = b (p_2 - p_3)$. -/
theorem heptagonVector_one_sub_four :
    regGonPt 7 1 - regGonPt 7 4 = heptagonRatioB • (regGonPt 7 2 - regGonPt 7 3) := by
  have h14 := regGonPt_seven_sub_nat 4 1 (by omega) (by omega)
  have h23 := regGonPt_seven_sub_nat 3 2 (by omega) (by omega)
  norm_num at h14 h23
  rw [h14, h23, smul_neg, smul_smul]
  congr 2
  have hsin3 : Real.sin (3 * (Real.pi / 7)) = Real.sin (3 * Real.pi / 7) := by ring_nf
  rw [hsin3, heptagonRatioB_def]
  have hs1 := sin_pi_div_seven_pos.ne'
  field_simp

/-- Oriented secant ratio for residue sum $3 \pmod 7$:
$p_4 - p_6 = ((a + 1) / a) (p_2 - p_1)$. -/
theorem heptagonVector_four_sub_six :
    regGonPt 7 4 - regGonPt 7 6 =
      ((heptagonRatioA + 1) / heptagonRatioA) • (regGonPt 7 2 - regGonPt 7 1) := by
  have h46 := regGonPt_seven_sub_nat 6 4 (by omega) (by omega)
  have h21 := regGonPt_seven_sub_nat 1 2 (by omega) (by omega)
  norm_num at h46 h21
  have h10 : unitTang (10 * (Real.pi / 7)) = -unitTang (3 * (Real.pi / 7)) := by
    rw [show 10 * (Real.pi / 7) = 3 * (Real.pi / 7) + Real.pi by ring, unitTang_add_pi]
  rw [h46, h21, h10, smul_neg, neg_neg, smul_smul, ← sin_two_div_sin_one_eq]
  congr 1
  have hsin2 : Real.sin (2 * (Real.pi / 7)) = Real.sin (2 * Real.pi / 7) := by ring_nf
  rw [hsin2]
  have hs1 := sin_pi_div_seven_pos.ne'
  field_simp

/-- Oriented secant ratio for residue sum $4 \pmod 7$:
$p_3 - p_1 = ((a + 1) / a) (p_5 - p_6)$. -/
theorem heptagonVector_three_sub_one :
    regGonPt 7 3 - regGonPt 7 1 =
      ((heptagonRatioA + 1) / heptagonRatioA) • (regGonPt 7 5 - regGonPt 7 6) := by
  have h31 := regGonPt_seven_sub_nat 1 3 (by omega) (by omega)
  have h56 := regGonPt_seven_sub_nat 6 5 (by omega) (by omega)
  norm_num at h31 h56
  have h11 : unitTang (11 * (Real.pi / 7)) = -unitTang (4 * (Real.pi / 7)) := by
    rw [show 11 * (Real.pi / 7) = 4 * (Real.pi / 7) + Real.pi by ring, unitTang_add_pi]
  rw [h31, h56, h11]
  simp only [smul_neg, neg_neg, smul_smul, ← sin_two_div_sin_one_eq]
  congr 1
  have hsin2 : Real.sin (2 * (Real.pi / 7)) = Real.sin (2 * Real.pi / 7) := by congr 1; ring
  rw [hsin2]
  have hs1 := sin_pi_div_seven_pos.ne'
  field_simp

/-! ### Pairwise Sum Classification in $\mathrm{ZMod}\,7 \setminus \{0\}$ -/

private theorem zmod7_ne_of_add_eq_left {i j m n : ZMod 7}
    (hin : i ≠ n) (hsum : i + j = m + n) : j ≠ m := by
  intro h; apply hin
  have : i + m = n + m := calc
    i + m = i + j := by rw [h]
    _ = m + n := hsum
    _ = n + m := add_comm m n
  exact add_right_cancel this

private theorem zmod7_ne_of_add_eq_right {i j m n : ZMod 7}
    (him : i ≠ m) (hsum : i + j = m + n) : j ≠ n := by
  intro h; apply him
  have : i + n = m + n := calc
    i + n = i + j := by rw [h]
    _ = m + n := hsum
  exact add_right_cancel this

private theorem zmod7_twice_determined_pairs
    {i j m n : ZMod 7}
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hij : i ≠ j) (hmn : m ≠ n) (him : i ≠ m) (hin : i ≠ n)
    (hsum : i + j = m + n) (hs0 : m + n ≠ 0) :
    ∀ u v : ZMod 7, u ≠ 0 → v ≠ 0 → u ≠ v → u + v = m + n →
      (u = i ∧ v = j) ∨ (u = j ∧ v = i) ∨ (u = m ∧ v = n) ∨ (u = n ∧ v = m) := by
  intro u v hu0 hv0 huv huv_sum
  set s : ZMod 7 := m + n
  let r : ZMod 7 := 4 * s
  have h2r : r + r = s := by
    change 4 * s + 4 * s = s
    ring_nf
    have h8 : (8 : ZMod 7) = 1 := by decide
    rw [mul_comm, h8, one_mul]
  have hr0 : r ≠ 0 := by
    intro h
    apply hs0
    rw [← h2r, h, add_zero]
  have hrs : r ≠ s := by
    intro h
    apply hr0
    have : r + r = 0 + r := by rw [h2r, zero_add, h]
    exact add_right_cancel this
  have hnot_s : ∀ {x y : ZMod 7}, y ≠ 0 → x + y = s → x ≠ s := by
    intro x y hy hxy hxs
    apply hy
    have : s + y = s + 0 := calc
      s + y = x + y := by rw [hxs]
      _ = s + 0 := by rw [hxy, add_zero]
    exact add_left_cancel this
  have hnot_r : ∀ {x y : ZMod 7}, x ≠ y → x + y = s → x ≠ r := by
    intro x y hxy hxy_s hxr
    apply hxy
    have : r + y = r + r := calc
      r + y = x + y := by rw [hxr]
      _ = s := hxy_s
      _ = r + r := h2r.symm
    rw [hxr, add_left_cancel this]
  have hjm : j ≠ m := zmod7_ne_of_add_eq_left hin hsum
  have hjn : j ≠ n := zmod7_ne_of_add_eq_right him hsum
  let F : Finset (ZMod 7) := {0, s, r, i, j, m, n}
  have hcard : F.card = 7 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hmn]
    · simp [hjm, hjn]
    · simp [hij, him, hin]
    · simp [Ne.symm (hnot_r hij hsum), Ne.symm (hnot_r hij.symm (by rw [add_comm, hsum])),
        Ne.symm (hnot_r hmn rfl), Ne.symm (hnot_r hmn.symm (add_comm n m))]
    · simp [hrs.symm, Ne.symm (hnot_s hj0 hsum),
        Ne.symm (hnot_s hi0 (by rw [add_comm, hsum])),
        Ne.symm (hnot_s hn0 rfl), Ne.symm (hnot_s hm0 (add_comm n m))]
    · simp [hs0.symm, hr0.symm, hi0.symm, hj0.symm, hm0.symm, hn0.symm]
  have hF_univ : F = Finset.univ := Finset.eq_univ_of_card F hcard
  have hu_mem : u ∈ F := by rw [hF_univ]; exact Finset.mem_univ u
  have hus : u ≠ s := hnot_s hv0 huv_sum
  have hur : u ≠ r := hnot_r huv huv_sum
  simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hu0
  · exact absurd rfl hus
  · exact absurd rfl hur
  · exact Or.inl ⟨rfl, add_left_cancel (huv_sum.trans hsum.symm)⟩
  · exact Or.inr (Or.inl ⟨rfl, add_left_cancel ((huv_sum.trans hsum.symm).trans (add_comm i u))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, add_left_cancel huv_sum⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, add_left_cancel (huv_sum.trans (add_comm m u))⟩))

private theorem zmod7_sum_zero_pairs :
    ∀ u v : ZMod 7, u ≠ 0 → v ≠ 0 → u ≠ v → u + v = 0 →
      (u = 1 ∧ v = 6) ∨ (u = 6 ∧ v = 1) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
  intro u v hu0 hv0 _ huv_sum
  fin_cases u <;> fin_cases v <;>
    first
    | exact absurd rfl hu0
    | exact absurd rfl hv0
    | exact absurd huv_sum (by decide)
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-! ### Vertical Fiber Widths and the Crossed-Trapezoid Lemma -/

/-- The vertical width $\max T(p) - \min T(p)$ of the fiber above $p$, defaulting to $0$ when
$T(p)$ is empty. -/
noncomputable def fiberWidth (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : (T p).Nonempty then (T p).max' h - (T p).min' h else 0

/-- Definitional unfolding of `fiberWidth`. -/
theorem fiberWidth_def (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    fiberWidth T p = if h : (T p).Nonempty then (T p).max' h - (T p).min' h else 0 := by
  rfl

/-- Evaluation of `fiberWidth` on a nonempty fiber. -/
theorem fiberWidth_of_nonempty {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h : (T p).Nonempty) :
    fiberWidth T p = (T p).max' h - (T p).min' h := by
  rw [fiberWidth_def]
  split_ifs
  rfl

/-- Every vertical fiber width is nonnegative. -/
theorem fiberWidth_nonneg (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ fiberWidth T p := by
  rw [fiberWidth_def]
  split_ifs with h
  · exact sub_nonneg.mpr (Finset.min'_le (T p) _ (Finset.max'_mem (T p) h))
  · exact le_rfl

/-- A nonempty finite subset of $\mathbb{R}$ has zero width if and only if it is a singleton. -/
theorem fiberWidth_eq_zero_iff_singleton {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h : (T p).Nonempty) :
    fiberWidth T p = 0 ↔ ∃ z : ℝ, T p = {z} := by
  rw [fiberWidth_of_nonempty h, sub_eq_zero]
  constructor
  · intro heq
    refine ⟨(T p).min' h, ?_⟩
    ext x
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ Finset.min'_mem (T p) h⟩
    have hle1 : (T p).min' h ≤ x := Finset.min'_le (T p) x hx
    have hle2 : x ≤ (T p).max' h := Finset.le_max' (T p) x hx
    linarith
  · rintro ⟨z, hz⟩
    have hmin : (T p).min' h = z := by
      have hm : (T p).min' h ∈ ({z} : Finset ℝ) := hz ▸ Finset.min'_mem (T p) h
      exact Finset.mem_singleton.mp hm
    have hmax : (T p).max' h = z := by
      have hm : (T p).max' h ∈ ({z} : Finset ℝ) := hz ▸ Finset.max'_mem (T p) h
      exact Finset.mem_singleton.mp hm
    rw [hmax, hmin]

private theorem exists_other_secant_in_heptagonMinus_verticalFiberSet
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T))
    {i j : ZMod 7} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j)
    {zi zj : ℝ} (hzi : zi ∈ T (regGonPt 7 i)) (hzj : zj ∈ T (regGonPt 7 j)) :
    ∃ (u v : ZMod 7) (zu zv : ℝ) (s : ℝ),
      u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      zu ∈ T (regGonPt 7 u) ∧ zv ∈ T (regGonPt 7 v) ∧
      u + v = i + j ∧ s ≠ 0 ∧
      regGonPt 7 v - regGonPt 7 u = s • (regGonPt 7 j - regGonPt 7 i) ∧
      zv - zu = s * (zj - zi) ∧
      ¬ ((u = i ∧ v = j ∧ zu = zi ∧ zv = zj) ∨ (u = j ∧ v = i ∧ zu = zj ∧ zv = zi)) := by
  let x₀ := liftPoint (regGonPt 7 i) zi
  let y₀ := liftPoint (regGonPt 7 j) zj
  have hx₀ : x₀ ∈ verticalFiberSet heptagonMinus T :=
    mem_verticalFiberSet_iff.mpr ⟨regGonPt 7 i, regGonPt_mem_heptagonMinus hi0, zi, hzi, rfl⟩
  have hy₀ : y₀ ∈ verticalFiberSet heptagonMinus T :=
    mem_verticalFiberSet_iff.mpr ⟨regGonPt 7 j, regGonPt_mem_heptagonMinus hj0, zj, hzj, rfl⟩
  have hxy₀ : x₀ ≠ y₀ := fun h ↦ hij (regGonPt_injective (liftPoint_injective h).1)
  let ℓ_hat := Projectivization.mk ℝ (y₀ - x₀) (sub_ne_zero.mpr hxy₀.symm)
  have hnot_SD : ¬ SinglyDetermines (verticalFiberSet heptagonMinus T) ℓ_hat :=
    fun hSD ↦ hSD.not_isLineAllEven hLAE
  rw [singlyDetermines_iff] at hnot_SD
  push Not at hnot_SD
  obtain ⟨x', hx', y', hy', hxy', hmk', hnot_eq⟩ := hnot_SD x₀ hx₀ y₀ hy₀ hxy₀ rfl
  rcases mem_verticalFiberSet_iff.mp hx' with ⟨pu, hpu, zu, hzu, rfl⟩
  rcases mem_verticalFiberSet_iff.mp hy' with ⟨pv, hpv, zv, hzv, rfl⟩
  rcases mem_heptagonMinus_iff.mp hpu with ⟨u, hu0, rfl⟩
  rcases mem_heptagonMinus_iff.mp hpv with ⟨v, hv0, rfl⟩
  rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hmk'
  rcases hmk' with ⟨s, hs0, hvec⟩
  have hbase : regGonPt 7 v - regGonPt 7 u = s • (regGonPt 7 j - regGonPt 7 i) := by
    ext idx; fin_cases idx
    · have h0 := congrArg (· (0 : Fin 3)) hvec
      simpa [x₀, y₀] using h0
    · have h1 := congrArg (· (1 : Fin 3)) hvec
      simpa [x₀, y₀] using h1
  have hz_eq : zv - zu = s * (zj - zi) := by
    have h2 := congrArg (· (2 : Fin 3)) hvec
    simpa [x₀, y₀] using h2
  have huv : u ≠ v := by
    intro heq
    rw [heq, sub_self, eq_comm, smul_eq_zero] at hbase
    have hj_eq_i := sub_eq_zero.mp (hbase.resolve_left hs0)
    exact hij (regGonPt_injective hj_eq_i.symm)
  have hsum : u + v = i + j :=
    (areParallelVec_regGonPt_sub_iff huv hij).mp ⟨s, hs0, hbase⟩
  refine ⟨u, v, zu, zv, s, hu0, hv0, huv, hzu, hzv, hsum, hs0, hbase, hz_eq, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
  · exact absurd rfl (hnot_eq.1 rfl)
  · exact absurd rfl (hnot_eq.2 rfl)

private theorem scalar_eq_one_of_sub_eq_smul {n : ℕ} [NeZero n] {i j : ZMod n} (hij : i ≠ j)
    {s : ℝ} (h : regGonPt n j - regGonPt n i = s • (regGonPt n j - regGonPt n i)) :
    s = 1 := by
  have hne : regGonPt n j - regGonPt n i ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hij (regGonPt_injective heq.symm))
  have hdiff : (1 - s) • (regGonPt n j - regGonPt n i) = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  linarith [(smul_eq_zero.mp hdiff).resolve_right hne]

private theorem scalar_eq_neg_one_of_rev_sub_eq_smul {n : ℕ} [NeZero n] {i j : ZMod n}
    (hij : i ≠ j) {s : ℝ}
    (h : regGonPt n i - regGonPt n j = s • (regGonPt n j - regGonPt n i)) :
    s = -1 := by
  have hne : regGonPt n j - regGonPt n i ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hij (regGonPt_injective heq.symm))
  have hdiff : (1 + s) • (regGonPt n j - regGonPt n i) = 0 := by
    rw [add_smul, one_smul, ← h, sub_add_sub_cancel, sub_self]
  linarith [(smul_eq_zero.mp hdiff).resolve_right hne]

private theorem heptagonMinus_max_sub_min_eq
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ heptagonMinus, (T p).Nonempty)
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T))
    {i j m n : ZMod 7}
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hij : i ≠ j) (hmn : m ≠ n) (him : i ≠ m) (hin : i ≠ n)
    {c : ℝ} (hc_pos : 0 < c)
    (hvec : regGonPt 7 j - regGonPt 7 i = c • (regGonPt 7 n - regGonPt 7 m))
    (hs0 : m + n ≠ 0) :
    (T (regGonPt 7 j)).max' (hT _ (regGonPt_mem_heptagonMinus hj0)) -
      (T (regGonPt 7 i)).min' (hT _ (regGonPt_mem_heptagonMinus hi0)) =
    c * ((T (regGonPt 7 n)).max' (hT _ (regGonPt_mem_heptagonMinus hn0)) -
      (T (regGonPt 7 m)).min' (hT _ (regGonPt_mem_heptagonMinus hm0))) := by
  have hsum : i + j = m + n :=
    (areParallelVec_regGonPt_sub_iff hij hmn).mp ⟨c, hc_pos.ne', hvec⟩
  have hle_dir : ∀ {i' j' m' n' : ZMod 7} {c' : ℝ},
      (hi' : i' ≠ 0) → (hj' : j' ≠ 0) → (hm' : m' ≠ 0) → (hn' : n' ≠ 0) →
      i' ≠ j' → m' ≠ n' → i' ≠ m' → i' ≠ n' →
      0 < c' →
      regGonPt 7 j' - regGonPt 7 i' = c' • (regGonPt 7 n' - regGonPt 7 m') →
      m' + n' ≠ 0 →
      (T (regGonPt 7 j')).max' (hT _ (regGonPt_mem_heptagonMinus hj')) -
        (T (regGonPt 7 i')).min' (hT _ (regGonPt_mem_heptagonMinus hi')) ≤
      c' * ((T (regGonPt 7 n')).max' (hT _ (regGonPt_mem_heptagonMinus hn')) -
        (T (regGonPt 7 m')).min' (hT _ (regGonPt_mem_heptagonMinus hm'))) := by
    intro i' j' m' n' c' hi' hj' hm' hn' hij' hmn' him' hin' hc' hvec' hs0'
    have hsum' : i' + j' = m' + n' :=
      (areParallelVec_regGonPt_sub_iff hij' hmn').mp ⟨c', hc'.ne', hvec'⟩
    let min_i := (T (regGonPt 7 i')).min' (hT _ (regGonPt_mem_heptagonMinus hi'))
    let max_j := (T (regGonPt 7 j')).max' (hT _ (regGonPt_mem_heptagonMinus hj'))
    let min_m := (T (regGonPt 7 m')).min' (hT _ (regGonPt_mem_heptagonMinus hm'))
    let max_n := (T (regGonPt 7 n')).max' (hT _ (regGonPt_mem_heptagonMinus hn'))
    obtain ⟨u, v, zu, zv, s, hu0, hv0, huv, hzu, hzv, huv_sum, hs_ne, hbase, hz_eq, hnot_same⟩ :=
      exists_other_secant_in_heptagonMinus_verticalFiberSet hLAE hi' hj' hij'
        (Finset.min'_mem _ (hT _ (regGonPt_mem_heptagonMinus hi')))
        (Finset.max'_mem _ (hT _ (regGonPt_mem_heptagonMinus hj')))
    have hpairs := zmod7_twice_determined_pairs hi' hj' hm' hn' hij' hmn' him' hin' hsum' hs0'
      u v hu0 hv0 huv (huv_sum.trans hsum')
    rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hs1 := scalar_eq_one_of_sub_eq_smul hij' hbase
      rw [hs1, one_mul] at hz_eq
      have hzu_le : min_i ≤ zu := Finset.min'_le _ zu hzu
      have hzv_le : zv ≤ max_j := Finset.le_max' _ zv hzv
      have hz_eq' : zv - zu = max_j - min_i := hz_eq
      have hzu_eq : zu = min_i := by linarith
      have hzv_eq : zv = max_j := by linarith
      exact False.elim (hnot_same (Or.inl ⟨rfl, rfl, hzu_eq, hzv_eq⟩))
    · have hsn1 := scalar_eq_neg_one_of_rev_sub_eq_smul hij' hbase
      rw [hsn1, neg_one_mul] at hz_eq
      have hzu_le : zu ≤ max_j := Finset.le_max' _ zu hzu
      have hzv_le : min_i ≤ zv := Finset.min'_le _ zv hzv
      have hz_eq' : zv - zu = -(max_j - min_i) := hz_eq
      have hzu_eq : zu = max_j := by linarith
      have hzv_eq : zv = min_i := by linarith
      exact False.elim (hnot_same (Or.inr ⟨rfl, rfl, hzu_eq, hzv_eq⟩))
    · have hsc1 : s * c' = 1 := by
        rw [hvec', smul_smul] at hbase
        exact scalar_eq_one_of_sub_eq_smul hmn' hbase
      have hz_eq' : zv - zu = s * (max_j - min_i) := hz_eq
      have hmul : c' * (zv - zu) = max_j - min_i := by
        calc c' * (zv - zu) = c' * (s * (max_j - min_i)) := by rw [hz_eq']
          _ = (s * c') * (max_j - min_i) := by ring
          _ = max_j - min_i := by rw [hsc1, one_mul]
      have hzu_le : min_m ≤ zu := Finset.min'_le _ zu hzu
      have hzv_le : zv ≤ max_n := Finset.le_max' _ zv hzv
      nlinarith
    · have hsc1 : s * c' = -1 := by
        rw [hvec', smul_smul] at hbase
        exact scalar_eq_neg_one_of_rev_sub_eq_smul hmn' hbase
      have hz_eq' : zv - zu = s * (max_j - min_i) := hz_eq
      have hmul : c' * (zu - zv) = max_j - min_i := by
        calc c' * (zu - zv) = -(c' * (s * (max_j - min_i))) := by rw [← hz_eq']; ring
          _ = -(s * c') * (max_j - min_i) := by ring
          _ = max_j - min_i := by rw [hsc1]; ring
      have hzu_le : zu ≤ max_n := Finset.le_max' _ zu hzu
      have hzv_le : min_m ≤ zv := Finset.min'_le _ zv hzv
      nlinarith
  have hle1 := hle_dir hi0 hj0 hm0 hn0 hij hmn him hin hc_pos hvec hs0
  have hjm : j ≠ m := zmod7_ne_of_add_eq_left hin hsum
  have hvec_inv : regGonPt 7 n - regGonPt 7 m = c⁻¹ • (regGonPt 7 j - regGonPt 7 i) := by
    rw [hvec, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hle2 := hle_dir hm0 hn0 hi0 hj0 hmn hij him.symm hjm.symm (inv_pos.mpr hc_pos)
    hvec_inv (hsum.symm ▸ hs0)
  have hle2' : c * ((T (regGonPt 7 n)).max' (hT _ (regGonPt_mem_heptagonMinus hn0)) -
      (T (regGonPt 7 m)).min' (hT _ (regGonPt_mem_heptagonMinus hm0))) ≤
      (T (regGonPt 7 j)).max' (hT _ (regGonPt_mem_heptagonMinus hj0)) -
      (T (regGonPt 7 i)).min' (hT _ (regGonPt_mem_heptagonMinus hi0)) := by
    have hmul := mul_le_mul_of_nonneg_left hle2 hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
  exact le_antisymm hle1 hle2'

private theorem heptagonMinus_width_eq_of_pos_smul
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ heptagonMinus, (T p).Nonempty)
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T))
    {i j m n : ZMod 7}
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hij : i ≠ j) (hmn : m ≠ n) (him : i ≠ m) (hin : i ≠ n)
    {c : ℝ} (hc_pos : 0 < c)
    (hvec : regGonPt 7 j - regGonPt 7 i = c • (regGonPt 7 n - regGonPt 7 m))
    (hs0 : m + n ≠ 0) :
    fiberWidth T (regGonPt 7 i) + fiberWidth T (regGonPt 7 j) =
      c * (fiberWidth T (regGonPt 7 m) + fiberWidth T (regGonPt 7 n)) := by
  have hsum : i + j = m + n :=
    (areParallelVec_regGonPt_sub_iff hij hmn).mp ⟨c, hc_pos.ne', hvec⟩
  have hjm : j ≠ m := zmod7_ne_of_add_eq_left hin hsum
  have hjn : j ≠ n := zmod7_ne_of_add_eq_right him hsum
  have h1 := heptagonMinus_max_sub_min_eq hT hLAE hi0 hj0 hm0 hn0 hij hmn him hin hc_pos hvec hs0
  have hvec_rev : regGonPt 7 i - regGonPt 7 j = c • (regGonPt 7 m - regGonPt 7 n) := by
    rw [← neg_sub (regGonPt 7 j), ← neg_sub (regGonPt 7 n), hvec, smul_neg]
  have h2 := heptagonMinus_max_sub_min_eq hT hLAE hj0 hi0 hn0 hm0 hij.symm hmn.symm hjn hjm
    hc_pos hvec_rev (by rwa [add_comm])
  rw [fiberWidth_of_nonempty (hT _ (regGonPt_mem_heptagonMinus hi0)),
    fiberWidth_of_nonempty (hT _ (regGonPt_mem_heptagonMinus hj0)),
    fiberWidth_of_nonempty (hT _ (regGonPt_mem_heptagonMinus hm0)),
    fiberWidth_of_nonempty (hT _ (regGonPt_mem_heptagonMinus hn0))]
  linarith

/-- **Crossed-trapezoid width lemma**: for any twice-determined planar direction in $G$ spanned by
four distinct vertices $p_i, p_j, p_m, p_n \in G$ ($i + j = m + n \ne 0$ in $\mathrm{ZMod}\,7$), if
`verticalFiberSet heptagonMinus T` is line-all-even with nonempty fibers, then
$w_i + w_j = (\|p_i - p_j\| / \|p_m - p_n\|)(w_m + w_n)$. -/
theorem heptagonMinus_crossed_trapezoid_width
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ heptagonMinus, (T p).Nonempty)
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T))
    {i j m n : ZMod 7}
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hij : i ≠ j) (hmn : m ≠ n) (him : i ≠ m) (hin : i ≠ n)
    (hsum : i + j = m + n) (hs0 : m + n ≠ 0) :
    fiberWidth T (regGonPt 7 i) + fiberWidth T (regGonPt 7 j) =
      (‖regGonPt 7 i - regGonPt 7 j‖ / ‖regGonPt 7 m - regGonPt 7 n‖) *
        (fiberWidth T (regGonPt 7 m) + fiberWidth T (regGonPt 7 n)) := by
  obtain ⟨c, hc0, hpar⟩ := (areParallelVec_regGonPt_sub_iff hij hmn).mpr hsum
  have hmn_norm : ‖regGonPt 7 m - regGonPt 7 n‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h ↦ hmn (regGonPt_injective h)))
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · have hvec_pos : regGonPt 7 i - regGonPt 7 j = (-c) • (regGonPt 7 n - regGonPt 7 m) := by
      rw [← neg_sub (regGonPt 7 j), hpar, neg_smul]
    have hjm : j ≠ m := zmod7_ne_of_add_eq_left hin hsum
    have hjn : j ≠ n := zmod7_ne_of_add_eq_right him hsum
    have hw := heptagonMinus_width_eq_of_pos_smul hT hLAE hj0 hi0 hm0 hn0 hij.symm hmn
      hjm hjn (neg_pos.mpr hc_neg) hvec_pos hs0
    have hnorm_c : ‖regGonPt 7 i - regGonPt 7 j‖ / ‖regGonPt 7 m - regGonPt 7 n‖ = -c := by
      rw [hvec_pos, norm_smul, Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hc_neg),
        norm_sub_rev (regGonPt 7 n), mul_div_cancel_right₀ _ hmn_norm]
    rw [hnorm_c, add_comm (fiberWidth T (regGonPt 7 i))]
    exact hw
  · have hw := heptagonMinus_width_eq_of_pos_smul hT hLAE hi0 hj0 hm0 hn0 hij hmn
      him hin hc_pos hpar hs0
    have hnorm_c : ‖regGonPt 7 i - regGonPt 7 j‖ / ‖regGonPt 7 m - regGonPt 7 n‖ = c := by
      rw [norm_sub_rev (regGonPt 7 i), hpar, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
        norm_sub_rev (regGonPt 7 n), mul_div_cancel_right₀ _ hmn_norm]
    rwa [hnorm_c]

/-! ### Solving the Six Linear Width Equations -/

/-- For any line-all-even vertical fiber set over $G$ with nonempty fibers, the six
crossed-trapezoid equations force $w_1 = w_6$, $w_3 = w_1 / a$, $w_4 = w_1 / a$, $w_2 = 0$, and
$w_5 = 0$. -/
theorem heptagonMinus_widths_solution
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ heptagonMinus, (T p).Nonempty)
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T)) :
    fiberWidth T (regGonPt 7 1) = fiberWidth T (regGonPt 7 6) ∧
    fiberWidth T (regGonPt 7 3) = fiberWidth T (regGonPt 7 1) / heptagonRatioA ∧
    fiberWidth T (regGonPt 7 4) = fiberWidth T (regGonPt 7 1) / heptagonRatioA ∧
    fiberWidth T (regGonPt 7 2) = 0 ∧
    fiberWidth T (regGonPt 7 5) = 0 := by
  set a := heptagonRatioA
  have ha1 : 1 < a := one_lt_heptagonRatioA
  have ha_pos : 0 < a := lt_trans zero_lt_one ha1
  have hb_pos : 0 < heptagonRatioB := lt_trans zero_lt_two two_lt_heptagonRatioB
  have hc_pos : 0 < (a + 1) / a := div_pos (by linarith) ha_pos
  set w1 := fiberWidth T (regGonPt 7 1)
  set w2 := fiberWidth T (regGonPt 7 2)
  set w3 := fiberWidth T (regGonPt 7 3)
  set w4 := fiberWidth T (regGonPt 7 4)
  set w5 := fiberWidth T (regGonPt 7 5)
  set w6 := fiberWidth T (regGonPt 7 6)
  have eq1 : w2 + w6 = a * (w3 + w5) :=
    heptagonMinus_width_eq_of_pos_smul hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ha_pos heptagonVector_six_sub_two (by decide)
  have eq2 : w5 + w1 = a * (w4 + w2) :=
    heptagonMinus_width_eq_of_pos_smul hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ha_pos heptagonVector_one_sub_five (by decide)
  have eq3 : w3 + w6 = (a + 1) * (w4 + w5) := by
    rw [← heptagonRatioB_eq_add_one]
    exact heptagonMinus_width_eq_of_pos_smul hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hb_pos heptagonVector_six_sub_three (by decide)
  have eq4 : w4 + w1 = (a + 1) * (w3 + w2) := by
    rw [← heptagonRatioB_eq_add_one]
    exact heptagonMinus_width_eq_of_pos_smul hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hb_pos heptagonVector_one_sub_four (by decide)
  have eq5 : w6 + w4 = ((a + 1) / a) * (w1 + w2) :=
    heptagonMinus_width_eq_of_pos_smul hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hc_pos heptagonVector_four_sub_six (by decide)
  have eq6 : w1 + w3 = ((a + 1) / a) * (w6 + w5) :=
    heptagonMinus_width_eq_of_pos_smul hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hc_pos heptagonVector_three_sub_one (by decide)
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have eq5' : a * (w4 + w6) = (a + 1) * (w1 + w2) := by
    have h := congrArg (a * ·) eq5
    rw [← mul_assoc, mul_div_cancel₀ _ ha_ne] at h
    linarith
  have eq6' : a * (w1 + w3) = (a + 1) * (w5 + w6) := by
    have h := congrArg (a * ·) eq6
    rw [← mul_assoc, mul_div_cancel₀ _ ha_ne] at h
    linarith
  have hw34 : w3 = w4 := by
    have hdiff : 2 * (a + 1) * (w3 - w4) = 0 := by linarith
    nlinarith
  have hw25 : w2 = w5 := by
    have hd12 : w1 - w6 = (a + 1) * (w2 - w5) := by linarith
    have hd56 : (2 * a + 1) * (w1 - w6) + (a + 1) * (w2 - w5) = 0 := by linarith
    have hsq : 2 * (a + 1) ^ 2 * (w2 - w5) = 0 := by linear_combination hd56 - (2 * a + 1) * hd12
    have ha1_sq : 0 < (a + 1) ^ 2 := by positivity
    nlinarith
  have hw16 : w1 = w6 := by
    have hd12 : w1 - w6 = (a + 1) * (w2 - w5) := by linarith
    rw [hw25, sub_self, mul_zero, sub_eq_zero] at hd12
    exact hd12
  have hw2 : w2 = 0 := by linarith
  have hw5 : w5 = 0 := by linarith
  have hw3 : w3 = w1 / a := by
    rw [eq_div_iff ha_ne]
    linarith
  exact ⟨hw16, hw3, hw34.symm.trans hw3, hw2, hw5⟩

/-! ### Inverted $a$-Scaling and Second-Lowest Point Descent -/

private theorem inverted_fiber_characterization
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T))
    {i₃ i₅ i₂ i₆ : ZMod 7}
    (hi₃0 : i₃ ≠ 0) (hi₅0 : i₅ ≠ 0) (hi₂0 : i₂ ≠ 0) (hi₆0 : i₆ ≠ 0)
    (h35 : i₃ ≠ i₅) (h26 : i₂ ≠ i₆) (h23 : i₂ ≠ i₃) (h25 : i₂ ≠ i₅)
    (hs0 : i₃ + i₅ ≠ 0)
    (hvec : regGonPt 7 i₆ - regGonPt 7 i₂ = heptagonRatioA • (regGonPt 7 i₅ - regGonPt 7 i₃))
    {z₂ z₅ : ℝ} (hz₂ : T (regGonPt 7 i₂) = {z₂}) (hz₅ : T (regGonPt 7 i₅) = {z₅}) :
    ∀ z₆ : ℝ, z₆ ∈ T (regGonPt 7 i₆) ↔
      ∃ z₃ ∈ T (regGonPt 7 i₃), z₆ = z₂ + heptagonRatioA * (z₅ - z₃) := by
  have ha_pos : 0 < heptagonRatioA := lt_trans zero_lt_one one_lt_heptagonRatioA
  have hsum : i₂ + i₆ = i₃ + i₅ :=
    (areParallelVec_regGonPt_sub_iff h26 h35).mp ⟨heptagonRatioA, ha_pos.ne', hvec⟩
  intro z₆
  constructor
  · intro hz₆
    obtain ⟨u, v, zu, zv, s, hu0, hv0, huv, hzu, hzv, huv_sum, _, hbase, hz_eq, hnot_same⟩ :=
      exists_other_secant_in_heptagonMinus_verticalFiberSet hLAE hi₂0 hi₆0 h26
        (hz₂ ▸ Finset.mem_singleton_self z₂) hz₆
    have hpairs := zmod7_twice_determined_pairs hi₂0 hi₆0 hi₃0 hi₅0 h26 h35 h23 h25 hsum hs0
      u v hu0 hv0 huv (huv_sum.trans hsum)
    rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hs1 := scalar_eq_one_of_sub_eq_smul h26 hbase
      have hzu_eq : zu = z₂ := Finset.mem_singleton.mp (hz₂ ▸ hzu)
      rw [hs1, one_mul, hzu_eq] at hz_eq
      exact absurd (Or.inl ⟨rfl, rfl, hzu_eq, by linarith⟩) hnot_same
    · have hsn1 := scalar_eq_neg_one_of_rev_sub_eq_smul h26 hbase
      have hzv_eq : zv = z₂ := Finset.mem_singleton.mp (hz₂ ▸ hzv)
      rw [hsn1, neg_one_mul, hzv_eq] at hz_eq
      exact absurd (Or.inr ⟨rfl, rfl, by linarith, hzv_eq⟩) hnot_same
    · have hsa : s * heptagonRatioA = 1 := by
        rw [hvec, smul_smul] at hbase
        exact scalar_eq_one_of_sub_eq_smul h35 hbase
      have hzv_eq : zv = z₅ := Finset.mem_singleton.mp (hz₅ ▸ hzv)
      refine ⟨zu, hzu, ?_⟩
      rw [hzv_eq] at hz_eq
      have hmul : heptagonRatioA * (z₅ - zu) = z₆ - z₂ := by
        calc heptagonRatioA * (z₅ - zu) = heptagonRatioA * (s * (z₆ - z₂)) := by rw [hz_eq]
          _ = (s * heptagonRatioA) * (z₆ - z₂) := by ring
          _ = z₆ - z₂ := by rw [hsa, one_mul]
      linarith
    · have hsa : s * heptagonRatioA = -1 := by
        rw [hvec, smul_smul] at hbase
        exact scalar_eq_neg_one_of_rev_sub_eq_smul h35 hbase
      have hzu_eq : zu = z₅ := Finset.mem_singleton.mp (hz₅ ▸ hzu)
      refine ⟨zv, hzv, ?_⟩
      rw [hzu_eq] at hz_eq
      have hmul : heptagonRatioA * (z₅ - zv) = z₆ - z₂ := by
        calc heptagonRatioA * (z₅ - zv) = -(heptagonRatioA * (s * (z₆ - z₂))) := by
              rw [← hz_eq]; ring
          _ = -(s * heptagonRatioA) * (z₆ - z₂) := by ring
          _ = z₆ - z₂ := by rw [hsa]; ring
      linarith
  · rintro ⟨z₃, hz₃, rfl⟩
    have hsum' : i₃ + i₅ = i₂ + i₆ := hsum.symm
    have h32 : i₃ ≠ i₂ := h23.symm
    have h36 : i₃ ≠ i₆ := by
      intro h; apply h25
      have : i₂ + i₃ = i₅ + i₃ := calc
        i₂ + i₃ = i₂ + i₆ := by rw [h]
        _ = i₃ + i₅ := hsum
        _ = i₅ + i₃ := add_comm _ _
      exact add_right_cancel this
    obtain ⟨u, v, zu, zv, s, hu0, hv0, huv, hzu, hzv, huv_sum, _, hbase, hz_eq, hnot_same⟩ :=
      exists_other_secant_in_heptagonMinus_verticalFiberSet hLAE hi₃0 hi₅0 h35
        hz₃ (hz₅ ▸ Finset.mem_singleton_self z₅)
    have hpairs := zmod7_twice_determined_pairs hi₃0 hi₅0 hi₂0 hi₆0 h35 h26 h32 h36 hsum'
      (hsum ▸ hs0) u v hu0 hv0 huv (huv_sum.trans hsum')
    rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv⟩
    · have hs1 := scalar_eq_one_of_sub_eq_smul h35 hbase
      have hzv_eq : zv = z₅ := Finset.mem_singleton.mp (hz₅ ▸ hzv)
      rw [hs1, one_mul, hzv_eq] at hz_eq
      exact absurd (Or.inl ⟨rfl, rfl, by linarith, hzv_eq⟩) hnot_same
    · have hsn1 := scalar_eq_neg_one_of_rev_sub_eq_smul h35 hbase
      have hzu_eq : zu = z₅ := Finset.mem_singleton.mp (hz₅ ▸ hzu)
      rw [hsn1, neg_one_mul, hzu_eq] at hz_eq
      exact absurd (Or.inr ⟨rfl, rfl, hzu_eq, by linarith⟩) hnot_same
    · have hs_eq : s = heptagonRatioA := by
        rw [hvec] at hbase
        have h1 := scalar_eq_one_of_sub_eq_smul h35 (by
          calc regGonPt 7 i₅ - regGonPt 7 i₃
              = heptagonRatioA⁻¹ • (heptagonRatioA • (regGonPt 7 i₅ - regGonPt 7 i₃)) := by
                  rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
            _ = (heptagonRatioA⁻¹ * s) • (regGonPt 7 i₅ - regGonPt 7 i₃) := by
                  rw [hbase, smul_smul])
        have := congrArg (heptagonRatioA * ·) h1
        rwa [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, mul_one] at this
      have hzu_eq : zu = z₂ := Finset.mem_singleton.mp (hz₂ ▸ hzu)
      have hzv_eq : zv = z₂ + heptagonRatioA * (z₅ - z₃) := by
        rw [hs_eq, hzu_eq] at hz_eq
        linarith
      rwa [← hzv_eq]
    · rw [hu] at hzu hbase
      rw [hv] at hzv hbase
      have hs_eq : s = -heptagonRatioA := by
        have hneg : regGonPt 7 i₆ - regGonPt 7 i₂ = (-s) • (regGonPt 7 i₅ - regGonPt 7 i₃) := by
          rw [← neg_sub (regGonPt 7 i₂), hbase, neg_smul]
        rw [hvec] at hneg
        have h1 := scalar_eq_one_of_sub_eq_smul h35 (by
          calc regGonPt 7 i₅ - regGonPt 7 i₃
              = heptagonRatioA⁻¹ • (heptagonRatioA • (regGonPt 7 i₅ - regGonPt 7 i₃)) := by
                  rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
            _ = (heptagonRatioA⁻¹ * (-s)) • (regGonPt 7 i₅ - regGonPt 7 i₃) := by
                  rw [hneg, smul_smul])
        have := congrArg (heptagonRatioA * ·) h1
        rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, mul_one] at this
        linarith
      have hzv_eq : zv = z₂ := Finset.mem_singleton.mp (hz₂ ▸ hzv)
      have hzu_eq : zu = z₂ + heptagonRatioA * (z₅ - z₃) := by
        rw [hs_eq, hzv_eq] at hz_eq
        linarith
      rwa [← hzu_eq]

private noncomputable def secondMinGap (S : Finset ℝ) : ℝ :=
  if h1 : S.Nonempty then
    if h2 : (S.erase (S.min' h1)).Nonempty then
      (S.erase (S.min' h1)).min' h2 - S.min' h1
    else 0
  else 0

private theorem secondMinGap_spec {S : Finset ℝ} (hcard : 1 < S.card) :
    ∃ h1 : S.Nonempty,
      0 < secondMinGap S ∧
      S.min' h1 + secondMinGap S ∈ S ∧
      (∀ x ∈ S, x = S.min' h1 ∨ S.min' h1 + secondMinGap S ≤ x) := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  have h2 : (S.erase (S.min' h1)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem S h1)]
    omega
  have hgap : secondMinGap S = (S.erase (S.min' h1)).min' h2 - S.min' h1 := by
    dsimp only [secondMinGap]
    split_ifs
    rfl
  let m' := (S.erase (S.min' h1)).min' h2
  have hm'_erase : m' ∈ S.erase (S.min' h1) := Finset.min'_mem _ h2
  have hm'_ne : m' ≠ S.min' h1 := (Finset.mem_erase.mp hm'_erase).1
  have hm'_mem : m' ∈ S := (Finset.mem_erase.mp hm'_erase).2
  have hm_le : S.min' h1 ≤ m' := Finset.min'_le S m' hm'_mem
  have hm_lt : S.min' h1 < m' := lt_of_le_of_ne hm_le hm'_ne.symm
  refine ⟨h1, by rw [hgap]; linarith, ?_, ?_⟩
  · rw [hgap, add_sub_cancel]
    exact hm'_mem
  · intro x hx
    by_cases hxm : x = S.min' h1
    · exact Or.inl hxm
    · right
      have hx_erase : x ∈ S.erase (S.min' h1) := Finset.mem_erase.mpr ⟨hxm, hx⟩
      have hle : m' ≤ x := Finset.min'_le _ x hx_erase
      rw [hgap]
      linarith

private theorem secondMinGap_le_of_gt_min {S : Finset ℝ} (h1 : S.Nonempty)
    {x B : ℝ} (hx : x ∈ S) (hgt : S.min' h1 < x) (hle : x - S.min' h1 ≤ B) :
    1 < S.card ∧ secondMinGap S ≤ B := by
  have hx_ne : x ≠ S.min' h1 := hgt.ne'
  have hx_erase : x ∈ S.erase (S.min' h1) := Finset.mem_erase.mpr ⟨hx_ne, hx⟩
  have h2 : (S.erase (S.min' h1)).Nonempty := ⟨x, hx_erase⟩
  have hcard : 1 < S.card := by
    have hpos : 0 < (S.erase (S.min' h1)).card := Finset.card_pos.mpr h2
    rw [Finset.card_erase_of_mem (Finset.min'_mem S h1)] at hpos
    omega
  have hgap : secondMinGap S = (S.erase (S.min' h1)).min' h2 - S.min' h1 := by
    dsimp only [secondMinGap]
    split_ifs
    rfl
  have hm'_le : (S.erase (S.min' h1)).min' h2 ≤ x := Finset.min'_le _ x hx_erase
  exact ⟨hcard, by rw [hgap]; linarith⟩

private theorem second_lowest_descent_step
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ heptagonMinus, (T p).Nonempty)
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T))
    {i₃ i₆ i₄ i₅ : ZMod 7}
    (hi₃0 : i₃ ≠ 0) (hi₆0 : i₆ ≠ 0) (hi₄0 : i₄ ≠ 0) (hi₅0 : i₅ ≠ 0)
    (h36 : i₃ ≠ i₆) (h45 : i₄ ≠ i₅) (h34 : i₃ ≠ i₄) (h35 : i₃ ≠ i₅)
    (hs0 : i₄ + i₅ ≠ 0)
    (hvec_b : regGonPt 7 i₆ - regGonPt 7 i₃ = heptagonRatioB • (regGonPt 7 i₅ - regGonPt 7 i₄))
    {z₅ c₀ : ℝ} (hz₅ : T (regGonPt 7 i₅) = {z₅})
    (hinv : ∀ z₆ : ℝ, z₆ ∈ T (regGonPt 7 i₆) ↔
      ∃ u₃ ∈ T (regGonPt 7 i₃), z₆ = c₀ - heptagonRatioA * u₃)
    (hcard3 : 1 < (T (regGonPt 7 i₃)).card) :
    1 < (T (regGonPt 7 i₄)).card ∧
      secondMinGap (T (regGonPt 7 i₄)) ≤ secondMinGap (T (regGonPt 7 i₃)) / heptagonRatioB := by
  have ha1 : 1 < heptagonRatioA := one_lt_heptagonRatioA
  have hb2 : 2 < heptagonRatioB := two_lt_heptagonRatioB
  have hb_pos : 0 < heptagonRatioB := lt_trans zero_lt_two hb2
  have hsum : i₃ + i₆ = i₄ + i₅ :=
    (areParallelVec_regGonPt_sub_iff h36 h45).mp ⟨heptagonRatioB, hb_pos.ne', hvec_b⟩
  obtain ⟨h1_3, hδ_pos, hz'₃_mem, hgap_3⟩ := secondMinGap_spec hcard3
  set δ := secondMinGap (T (regGonPt 7 i₃))
  set min₃ := (T (regGonPt 7 i₃)).min' h1_3
  let h1_6 := hT _ (regGonPt_mem_heptagonMinus hi₆0)
  let h1_4 := hT _ (regGonPt_mem_heptagonMinus hi₄0)
  let h1_5 := hT _ (regGonPt_mem_heptagonMinus hi₅0)
  set max₆ := (T (regGonPt 7 i₆)).max' h1_6
  set min₄ := (T (regGonPt 7 i₄)).min' h1_4
  have hmax₅ : (T (regGonPt 7 i₅)).max' h1_5 = z₅ := by
    have hm : (T (regGonPt 7 i₅)).max' h1_5 ∈ ({z₅} : Finset ℝ) := hz₅ ▸ Finset.max'_mem _ h1_5
    exact Finset.mem_singleton.mp hm
  have hmax₆_eq : max₆ = c₀ - heptagonRatioA * min₃ := by
    apply le_antisymm
    · refine Finset.max'_le (T (regGonPt 7 i₆)) h1_6 (c₀ - heptagonRatioA * min₃) fun z₆ hz₆ ↦ ?_
      rcases (hinv z₆).mp hz₆ with ⟨u₃, hu₃, rfl⟩
      have hle : min₃ ≤ u₃ := Finset.min'_le _ u₃ hu₃
      nlinarith
    · exact Finset.le_max' (T (regGonPt 7 i₆)) _
        ((hinv _).mpr ⟨min₃, Finset.min'_mem _ h1_3, rfl⟩)
  have hmax_sub_min : max₆ - min₃ = heptagonRatioB * (z₅ - min₄) := by
    have h := heptagonMinus_max_sub_min_eq hT hLAE hi₃0 hi₆0 hi₄0 hi₅0 h36 h45 h34 h35
      hb_pos hvec_b hs0
    rwa [hmax₅] at h
  obtain ⟨u, v, zu, zv, s, hu0, hv0, huv, hzu, hzv, huv_sum, _, hbase, hz_eq, hnot_same⟩ :=
    exists_other_secant_in_heptagonMinus_verticalFiberSet hLAE hi₃0 hi₆0 h36
      hz'₃_mem (Finset.max'_mem _ h1_6)
  have hpairs := zmod7_twice_determined_pairs hi₃0 hi₆0 hi₄0 hi₅0 h36 h45 h34 h35 hsum hs0
    u v hu0 hv0 huv (huv_sum.trans hsum)
  rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs1 := scalar_eq_one_of_sub_eq_smul h36 hbase
    rw [hs1, one_mul] at hz_eq
    rcases (hinv zv).mp hzv with ⟨u₃, hu₃, rfl⟩
    have hzu_le : min₃ ≤ zu := Finset.min'_le _ zu hzu
    rcases hgap_3 u₃ hu₃ with hu₃_eq | hu₃_ge
    · rw [hu₃_eq, ← hmax₆_eq] at hz_eq
      exact absurd (Or.inl ⟨rfl, rfl, by linarith, hu₃_eq ▸ hmax₆_eq.symm⟩) hnot_same
    · exfalso
      nlinarith [hmax₆_eq]
  · have hsn1 := scalar_eq_neg_one_of_rev_sub_eq_smul h36 hbase
    rw [hsn1, neg_one_mul] at hz_eq
    rcases (hinv zu).mp hzu with ⟨u₃, hu₃, rfl⟩
    have hzv_le : min₃ ≤ zv := Finset.min'_le _ zv hzv
    rcases hgap_3 u₃ hu₃ with hu₃_eq | hu₃_ge
    · rw [hu₃_eq, ← hmax₆_eq] at hz_eq
      exact absurd (Or.inr ⟨rfl, rfl, hu₃_eq ▸ hmax₆_eq.symm, by linarith⟩) hnot_same
    · exfalso
      nlinarith [hmax₆_eq]
  · have hsb : s * heptagonRatioB = 1 := by
      rw [hvec_b, smul_smul] at hbase
      exact scalar_eq_one_of_sub_eq_smul h45 hbase
    have hzv_eq : zv = z₅ := Finset.mem_singleton.mp (hz₅ ▸ hzv)
    rw [hzv_eq] at hz_eq
    have hmul : heptagonRatioB * (z₅ - zu) = max₆ - (min₃ + δ) := by
      calc heptagonRatioB * (z₅ - zu) = heptagonRatioB * (s * (max₆ - (min₃ + δ))) := by rw [hz_eq]
        _ = (s * heptagonRatioB) * (max₆ - (min₃ + δ)) := by ring
        _ = max₆ - (min₃ + δ) := by rw [hsb, one_mul]
    have hzu_diff : zu - min₄ = δ / heptagonRatioB := by
      rw [eq_div_iff hb_pos.ne']
      linarith
    have hzu_gt : min₄ < zu := by
      have : 0 < δ / heptagonRatioB := div_pos hδ_pos hb_pos
      linarith
    exact secondMinGap_le_of_gt_min h1_4 hzu hzu_gt hzu_diff.le
  · have hsb : s * heptagonRatioB = -1 := by
      rw [hvec_b, smul_smul] at hbase
      exact scalar_eq_neg_one_of_rev_sub_eq_smul h45 hbase
    have hzu_eq : zu = z₅ := Finset.mem_singleton.mp (hz₅ ▸ hzu)
    rw [hzu_eq] at hz_eq
    have hmul : heptagonRatioB * (z₅ - zv) = max₆ - (min₃ + δ) := by
      calc heptagonRatioB * (z₅ - zv) = -(heptagonRatioB * (s * (max₆ - (min₃ + δ)))) := by
            rw [← hz_eq]; ring
        _ = -(s * heptagonRatioB) * (max₆ - (min₃ + δ)) := by ring
        _ = max₆ - (min₃ + δ) := by rw [hsb]; ring
    have hzv_diff : zv - min₄ = δ / heptagonRatioB := by
      rw [eq_div_iff hb_pos.ne']
      linarith
    have hzv_gt : min₄ < zv := by
      have : 0 < δ / heptagonRatioB := div_pos hδ_pos hb_pos
      linarith
    exact secondMinGap_le_of_gt_min h1_4 hzv hzv_gt hzv_diff.le

/-- Every fiber of a line-all-even vertical fiber set over $G$ has zero width (hence is a
singleton). -/
theorem heptagonMinus_all_widths_zero
    {T : EuclideanSpace ℝ (Fin 2) → Finset ℝ}
    (hT : ∀ p ∈ heptagonMinus, (T p).Nonempty)
    (hLAE : IsLineAllEven (verticalFiberSet heptagonMinus T)) :
    ∀ i : ZMod 7, i ≠ 0 → fiberWidth T (regGonPt 7 i) = 0 := by
  obtain ⟨hw16, hw3, hw4, hw2, hw5⟩ := heptagonMinus_widths_solution hT hLAE
  obtain ⟨z₂, hz₂⟩ := (fiberWidth_eq_zero_iff_singleton
    (hT _ (regGonPt_mem_heptagonMinus (by decide)))).mp hw2
  obtain ⟨z₅, hz₅⟩ := (fiberWidth_eq_zero_iff_singleton
    (hT _ (regGonPt_mem_heptagonMinus (by decide)))).mp hw5
  have hinv6 : ∀ z₆ : ℝ, z₆ ∈ T (regGonPt 7 6) ↔
      ∃ u₃ ∈ T (regGonPt 7 3), z₆ = (z₂ + heptagonRatioA * z₅) - heptagonRatioA * u₃ := by
    intro z₆
    rw [inverted_fiber_characterization hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      heptagonVector_six_sub_two hz₂ hz₅]
    exact exists_congr fun u₃ ↦ and_congr_right fun _ ↦ by ring
  have hinv1 : ∀ z₁ : ℝ, z₁ ∈ T (regGonPt 7 1) ↔
      ∃ u₄ ∈ T (regGonPt 7 4), z₁ = (z₅ + heptagonRatioA * z₂) - heptagonRatioA * u₄ := by
    intro z₁
    rw [inverted_fiber_characterization hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      heptagonVector_one_sub_five hz₅ hz₂]
    exact exists_congr fun u₄ ↦ and_congr_right fun _ ↦ by ring
  have hcard3_le_one : (T (regGonPt 7 3)).card ≤ 1 := by
    by_contra hgt
    have hcard3 : 1 < (T (regGonPt 7 3)).card := by omega
    obtain ⟨hcard4, hle34⟩ := second_lowest_descent_step hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      heptagonVector_six_sub_three hz₅ hinv6 hcard3
    obtain ⟨_, hle43⟩ := second_lowest_descent_step hT hLAE
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      heptagonVector_one_sub_four hz₂ hinv1 hcard4
    obtain ⟨_, hδ₃_pos, _, _⟩ := secondMinGap_spec hcard3
    obtain ⟨_, hδ₄_pos, _, _⟩ := secondMinGap_spec hcard4
    have hb2 : 2 < heptagonRatioB := two_lt_heptagonRatioB
    have hb_pos : 0 < heptagonRatioB := lt_trans zero_lt_two hb2
    have hmul1 : heptagonRatioB * secondMinGap (T (regGonPt 7 4)) ≤
        secondMinGap (T (regGonPt 7 3)) := by
      have := mul_le_mul_of_nonneg_left hle34 hb_pos.le
      rwa [mul_div_cancel₀ _ hb_pos.ne'] at this
    have hmul2 : heptagonRatioB * secondMinGap (T (regGonPt 7 3)) ≤
        secondMinGap (T (regGonPt 7 4)) := by
      have := mul_le_mul_of_nonneg_left hle43 hb_pos.le
      rwa [mul_div_cancel₀ _ hb_pos.ne'] at this
    nlinarith
  have hw3_zero : fiberWidth T (regGonPt 7 3) = 0 := by
    have hne3 := hT _ (regGonPt_mem_heptagonMinus (by decide : (3 : ZMod 7) ≠ 0))
    have hpos3 := Finset.card_pos.mpr hne3
    obtain ⟨z₃, hz₃⟩ := Finset.card_eq_one.mp (by omega : (T (regGonPt 7 3)).card = 1)
    exact (fiberWidth_eq_zero_iff_singleton hne3).mpr ⟨z₃, hz₃⟩
  have ha_pos : 0 < heptagonRatioA := lt_trans zero_lt_one one_lt_heptagonRatioA
  have hw1_zero : fiberWidth T (regGonPt 7 1) = 0 := by
    rw [hw3_zero] at hw3
    exact ((div_eq_zero_iff.mp hw3.symm).resolve_right ha_pos.ne')
  have hw6_zero : fiberWidth T (regGonPt 7 6) = 0 := hw16.symm.trans hw1_zero
  have hw4_zero : fiberWidth T (regGonPt 7 4) = 0 := by rw [hw4, hw1_zero, zero_div]
  intro i hi0
  fin_cases i
  · exact absurd rfl hi0
  · exact hw1_zero
  · exact hw2
  · exact hw3_zero
  · exact hw4_zero
  · exact hw5
  · exact hw6_zero

/-! ### Final Six-Point Exclusion over $G$ -/

/-- **Section 8.1 main theorem**: for every assignment of nonempty vertical fibers $T$ over
$G = P_7 \setminus \{p_0\}$, `verticalFiberSet G T` is not line-all-even in $\mathbb{R}^3$. -/
theorem not_isLineAllEven_verticalFiberSet_heptagonMinus
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ)
    (hT : ∀ p ∈ cycSet 7 ((Finset.univ : Finset (ZMod 7)).erase 0), (T p).Nonempty) :
    ¬ IsLineAllEven
      (verticalFiberSet (cycSet 7 ((Finset.univ : Finset (ZMod 7)).erase 0)) T) := by
  rw [← heptagonMinus_def] at hT ⊢
  intro hLAE
  have hall_zero := heptagonMinus_all_widths_zero hT hLAE
  let z : ZMod 7 → ℝ := fun i ↦
    if hi : i = 0 then 0
    else (T (regGonPt 7 i)).min' (hT _ (regGonPt_mem_heptagonMinus hi))
  have hT_single : ∀ i : ZMod 7, i ≠ 0 → T (regGonPt 7 i) = {z i} := by
    intro i hi0
    obtain ⟨w, hw⟩ := (fiberWidth_eq_zero_iff_singleton
      (hT _ (regGonPt_mem_heptagonMinus hi0))).mp (hall_zero i hi0)
    have hmin : (T (regGonPt 7 i)).min' (hT _ (regGonPt_mem_heptagonMinus hi0)) = w := by
      have hm : (T (regGonPt 7 i)).min' (hT _ (regGonPt_mem_heptagonMinus hi0)) ∈
          ({w} : Finset ℝ) := hw ▸ Finset.min'_mem _ (hT _ (regGonPt_mem_heptagonMinus hi0))
      exact Finset.mem_singleton.mp hm
    have hzi : z i = w := by
      dsimp only [z]
      split_ifs with hi_zero
      · exact absurd hi_zero hi0
      · exact hmin
    rw [hw, hzi]
  let q : ZMod 7 → EuclideanSpace ℝ (Fin 3) := fun i ↦ liftPoint (regGonPt 7 i) (z i)
  have hq_inj : Function.Injective q := fun i j h ↦
    regGonPt_injective (liftPoint_injective h).1
  have hS_eq : verticalFiberSet heptagonMinus T =
      ((Finset.univ : Finset (ZMod 7)).erase 0).image q := by
    classical
    ext x
    simp only [mem_verticalFiberSet_iff, mem_heptagonMinus_iff, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨p, ⟨i, hi0, rfl⟩, t, ht, rfl⟩
      rw [hT_single i hi0, Finset.mem_singleton] at ht
      exact ⟨i, hi0, ht ▸ rfl⟩
    · rintro ⟨i, hi0, rfl⟩
      exact ⟨regGonPt 7 i, ⟨i, hi0, rfl⟩, z i, by simp [hT_single i hi0], rfl⟩
  let d : ∀ i j : ZMod 7, i ≠ j → ℙ ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun i j hij ↦ Projectivization.mk ℝ (q j - q i)
      (sub_ne_zero.mpr (fun h ↦ hij (hq_inj h.symm)))
  have hd_symm : ∀ (i j : ZMod 7) (hij : i ≠ j), d i j hij = d j i hij.symm := by
    intro i j hij
    exact (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mpr
      ⟨-1, by norm_num, by simp⟩
  let d16 := d 1 6 (by decide)
  let d25 := d 2 5 (by decide)
  let d34 := d 3 4 (by decide)
  have hsum0_of_eq : ∀ {u v a b : ZMod 7} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
      (hab : a ≠ b) (hab0 : a + b = 0),
      d u v huv = d a b hab →
      (u = 1 ∧ v = 6) ∨ (u = 6 ∧ v = 1) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
    intro u v a b hu0 hv0 huv hab hab0 hd_eq
    rw [projectivization_mk_eq_iff_areParallelVec, areParallelVec_iff] at hd_eq
    rcases hd_eq with ⟨s, hs0, hvec⟩
    have hbase : regGonPt 7 v - regGonPt 7 u = s • (regGonPt 7 b - regGonPt 7 a) := by
      ext idx; fin_cases idx
      · simpa [q] using congrArg (· (0 : Fin 3)) hvec
      · simpa [q] using congrArg (· (1 : Fin 3)) hvec
    have hsum : u + v = 0 :=
      ((areParallelVec_regGonPt_sub_iff huv hab).mp ⟨s, hs0, hbase⟩).trans hab0
    exact zmod7_sum_zero_pairs u v hu0 hv0 huv hsum
  by_cases hall_eq : d16 = d25 ∧ d16 = d34
  · -- All three directions coincide: `lineProjectionCount` equals 3 (odd!), contradicting `hLAE`
    rcases hall_eq with ⟨h12, h13⟩
    let π := d16.submodule.mkQ
    have hπ16 : π (q 1) = π (q 6) :=
      (mkQ_eq_iff_projectivization_mk_eq (q 1) (q 6) (fun h ↦ (by decide : (1 : ZMod 7) ≠ 6)
        (hq_inj h)) d16).mpr rfl
    have hπ25 : π (q 2) = π (q 5) :=
      (mkQ_eq_iff_projectivization_mk_eq (q 2) (q 5) (fun h ↦ (by decide : (2 : ZMod 7) ≠ 5)
        (hq_inj h)) d16).mpr h12.symm
    have hπ34 : π (q 3) = π (q 4) :=
      (mkQ_eq_iff_projectivization_mk_eq (q 3) (q 4) (fun h ↦ (by decide : (3 : ZMod 7) ≠ 4)
        (hq_inj h)) d16).mpr h13.symm
    have himg : π '' (verticalFiberSet heptagonMinus T : Set (EuclideanSpace ℝ (Fin 3))) =
        ({π (q 1), π (q 2), π (q 3)} : Set _) := by
      ext y
      rw [hS_eq]
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_univ, and_true, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨i, hi0, rfl⟩, rfl⟩
        fin_cases i
        · exact absurd rfl hi0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr (by change π (q 4) = π (q 3); exact hπ34.symm))
        · exact Or.inr (Or.inl (by change π (q 5) = π (q 2); exact hπ25.symm))
        · exact Or.inl (by change π (q 6) = π (q 1); exact hπ16.symm)
      · rintro (rfl | rfl | rfl)
        · exact ⟨q 1, ⟨1, by decide, rfl⟩, rfl⟩
        · exact ⟨q 2, ⟨2, by decide, rfl⟩, rfl⟩
        · exact ⟨q 3, ⟨3, by decide, rfl⟩, rfl⟩
    have hne_π : ∀ {i j : ZMod 7}, i ≠ 0 → j ≠ 0 → i ≠ j → i + j ≠ 0 → π (q i) ≠ π (q j) := by
      intro i j hi0 hj0 hij hsum_ne hπ_eq
      have hd_eq : d i j hij = d16 :=
        (mkQ_eq_iff_projectivization_mk_eq (q i) (q j) (fun h ↦ hij (hq_inj h)) d16).mp hπ_eq
      have hpairs := hsum0_of_eq hi0 hj0 hij (by decide) (by decide) hd_eq
      rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hsum_ne (by decide)
    have h12_ne : π (q 1) ≠ π (q 2) := hne_π (by decide) (by decide) (by decide) (by decide)
    have h13_ne : π (q 1) ≠ π (q 3) := hne_π (by decide) (by decide) (by decide) (by decide)
    have h23_ne : π (q 2) ≠ π (q 3) := hne_π (by decide) (by decide) (by decide) (by decide)
    have hcnt3 : lineProjectionCount (verticalFiberSet heptagonMinus T) d16 = 3 := by
      rw [lineProjectionCount_def]
      change (π '' (verticalFiberSet heptagonMinus T : Set _)).ncard = 3
      rw [himg, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [h23_ne]
      · simp [h12_ne, h13_ne]
    have heven := (isLineAllEven_iff.mp hLAE).2 d16
    rw [hcnt3] at heven
    rcases heven with ⟨k, hk⟩
    omega
  · -- At least one of `{d16, d25, d34}` is distinct from both others, hence singly-determined!
    have hsingly_case : ∀ (a b c₁ c₂ e₁ e₂ : ZMod 7)
        (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (hc : c₁ ≠ c₂) (he : e₁ ≠ e₂)
        (hab0 : a + b = 0)
        (h_exhaust : ∀ u v : ZMod 7,
          ((u = 1 ∧ v = 6) ∨ (u = 6 ∧ v = 1) ∨
           (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
           (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) →
          (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨
          (u = c₁ ∧ v = c₂) ∨ (u = c₂ ∧ v = c₁) ∨
          (u = e₁ ∧ v = e₂) ∨ (u = e₂ ∧ v = e₁)),
        d a b hab ≠ d c₁ c₂ hc → d a b hab ≠ d e₁ e₂ he →
        SinglyDetermines (verticalFiberSet heptagonMinus T) (d a b hab) := by
      intro a b c₁ c₂ e₁ e₂ ha0 hb0 hab hc he hab0 h_exhaust hne_c hne_e
      have hqa : q a ∈ verticalFiberSet heptagonMinus T := by
        rw [hS_eq]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩, rfl⟩
      have hqb : q b ∈ verticalFiberSet heptagonMinus T := by
        rw [hS_eq]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩, rfl⟩
      have hqab : q a ≠ q b := fun h ↦ hab (hq_inj h)
      refine singlyDetermines_iff.mpr ⟨q a, hqa, q b, hqb, hqab, rfl, ?_⟩
      intro x hx y hy hxy hmk
      rw [hS_eq] at hx hy
      rcases Finset.mem_image.mp hx with ⟨u, hu_er, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv_er, rfl⟩
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu_er).1
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv_er).1
      have huv : u ≠ v := fun h ↦ hxy (congrArg q h)
      have hpairs := h_exhaust u v (hsum0_of_eq hu0 hv0 huv hab hab0 hmk)
      rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hmk.symm hne_c
      · exact absurd ((hd_symm _ _ hc).trans hmk).symm hne_c
      · exact absurd hmk.symm hne_e
      · exact absurd ((hd_symm _ _ he).trans hmk).symm hne_e
    by_cases h12 : d16 = d25
    · have h13 : d16 ≠ d34 := fun h ↦ hall_eq ⟨h12, h⟩
      have hSD := hsingly_case 3 4 1 6 2 5
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) h13.symm (h12.symm.trans_ne h13).symm
      exact hSD.not_isLineAllEven hLAE
    · by_cases h13 : d16 = d34
      · have hSD := hsingly_case 2 5 1 6 3 4
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (Ne.symm h12) (h13.symm.trans_ne h12).symm
        exact hSD.not_isLineAllEven hLAE
      · have hSD := hsingly_case 1 6 2 5 3 4
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) h12 h13
        exact hSD.not_isLineAllEven hLAE

/-- Affine-invariant form of `not_isLineAllEven_verticalFiberSet_heptagonMinus`: no nonempty
vertical fiber set over an affine image of $G = P_7 \setminus \{p_0\}$ is line-all-even. -/
theorem not_isLineAllEven_verticalFiberSet_of_affineEquiv_heptagonMinus
    (φ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P = heptagonMinus.map φ.toEquiv.toEmbedding)
    (T : EuclideanSpace ℝ (Fin 2) → Finset ℝ)
    (hT : ∀ p ∈ P, (T p).Nonempty) :
    ¬ IsLineAllEven (verticalFiberSet P T) := by
  subst hP
  have hmap := isLineAllEven_verticalFiberSet_map_base_affineEquiv φ heptagonMinus
    (fun p ↦ T (φ p))
  simp only [AffineEquiv.apply_symm_apply] at hmap
  rw [hmap]
  refine not_isLineAllEven_verticalFiberSet_heptagonMinus _ fun p hp ↦ ?_
  rw [← heptagonMinus_def] at hp
  exact hT (φ p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)

end Papers.arxiv_2610_38864
