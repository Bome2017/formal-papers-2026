module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Tambara, "The space of
   two-dimensional vectors over a four-dimensional division algebra over $F_2$",
   arXiv:2607.20932, https://arxiv.org/abs/2607.20932. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20932.SplitTypeV.Setup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Split Type V Necessity: Cases (2) and (3)

Proof of Cases (2) and (3) of Theorem 4.1 (`arXiv:2607.20932`, Section 4): when
$M_{c,d}^{-1} M_{a,b} = M_{c',d'}^{-1} M_{a',b'}$ under condition $(\star)$ with
$(h_{21} = 0, h_{12} \ne 0)$ or $(h_{21} \ne 0, h_{12} = 0)$, condition `(i)` holds.

## Main declarations

- `splitTypeV_necessity_case2`: necessity of condition `(i)` when $h_{21} = 0$ and $h_{12} \ne 0$
  (Case (2) of Theorem 4.1).
- `splitTypeVSwapMat`, `splitTypeVSwapMat_apply`, `splitTypeVSwapMat_mul_self`,
  `splitTypeVSwapMat_mul_splitTypeVMat`, `splitTypeVHMat_swap`: the $4 \times 4$ coordinate-swap
  matrix $T$ and its conjugation action on $M_{c,d}$ and $H = M_{c,d}^{-1} M_{a,b}$.
- `splitTypeV_necessity_case3`: necessity of condition `(i)` when $h_{21} \ne 0$ and $h_{12} = 0$
  (Case (3) of Theorem 4.1, reduced to Case (2) via conjugation by $T$).

## Source correspondence

- `fddaf2.tex`, Section 4 (`Computation in the split algebra of
  type V`, lines 781–1190): equations `(16)`–`(36)`, Cases (2.1.1), (2.1.2), (2.2), and Case (3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20932

section NecessityCase2

variable {F : Type*} [Field F]

private theorem splitTypeVCond1_of_cd_proportional
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d))
    (t : Fˣ)
    (hc' : c' = (t : F) • c) (hd' : d' = (t : F) • d) :
    ∃ s : Fˣ, a' = (s : F) • a ∧ b' = (s : F) • b ∧ c' = (s : F) • c ∧ d' = (s : F) • d := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hMcd : splitTypeVMat c' d' = (t : F) • splitTypeVMat c d := by
    rw [hc', hd', splitTypeVMat_smul]
  have hMab : splitTypeVMat a' b' = (t : F) • splitTypeVMat a b := by
    calc splitTypeVMat a' b'
        = splitTypeVMat c' d' * splitTypeVHMat a' b' c' d' := by
            rw [splitTypeVHMat_def, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ (by
                rw [hMcd, Matrix.det_smul, Fintype.card_fin]
                exact (mul_ne_zero (pow_ne_zero 4 t.ne_zero) hdet).isUnit),
              Matrix.one_mul]
      _ = ((t : F) • splitTypeVMat c d) * splitTypeVHMat a b c d := by rw [hMcd, hH]
      _ = (t : F) • splitTypeVMat a b := by
            rw [smul_mul_assoc, splitTypeVHMat_def, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mul]
  refine ⟨t, ?_, ?_, hc', hd'⟩
  · ext
    · simpa using congrFun (congrFun hMab 0) 0
    · simpa using congrFun (congrFun hMab 1) 1
  · ext
    · simpa using congrFun (congrFun hMab 1) 2
    · simpa using congrFun (congrFun hMab 0) 3

/-- Simplified determinant and entries `(16)` of $K$ when $(b_1, d_1) = l(a_1, c_1)$
(`fddaf2.tex:793-819`). -/
private theorem splitTypeVKMat_case2_entries
    {a b c d : F × F} {l : F}
    (hb1 : b.1 = l * a.1) (hd1 : d.1 = l * c.1) :
    (splitTypeVMat c d).det = c.1 ^ 2 * (c.2 ^ 2 - 3 * l * c.2 * d.2 + l ^ 2 * d.2 ^ 2) ∧
      splitTypeVKMat a b c d 0 0 =
        a.1 * c.1 * (c.2 ^ 2 - 3 * l * c.2 * d.2 + l ^ 2 * d.2 ^ 2) ∧
      splitTypeVKMat a b c d 1 1 =
        c.1 ^ 2 * (a.2 * c.2 - l * b.2 * c.2 - 2 * l * a.2 * d.2 + l ^ 2 * b.2 * d.2) ∧
      splitTypeVKMat a b c d 2 1 = -c.1 * (a.2 * d.2 - b.2 * c.2) * (c.2 - l * d.2) ∧
      splitTypeVKMat a b c d 0 2 = d.2 * (a.1 * d.2 - b.2 * c.1) * (c.2 - l * d.2) ∧
      splitTypeVKMat a b c d 1 2 = -l ^ 2 * c.1 ^ 2 * (a.1 * d.2 - b.2 * c.1) ∧
      splitTypeVKMat a b c d 2 2 =
        c.1 * (a.1 * c.2 ^ 2 - l * b.2 * c.1 * c.2 -
          2 * l * a.1 * c.2 * d.2 + l ^ 2 * a.1 * d.2 ^ 2) ∧
      splitTypeVKMat a b c d 3 2 = -c.1 * (a.1 * d.2 - b.2 * c.1) * (c.2 - l * d.2) ∧
      splitTypeVKMat a b c d 1 3 =
        -l ^ 2 * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1 - l * (a.1 * d.2 - b.2 * c.1)) ∧
      splitTypeVKMat a b c d 2 3 =
        l * c.1 * c.2 * (a.1 * c.2 - a.2 * c.1 - l * (a.1 * d.2 - b.2 * c.1)) ∧
      splitTypeVKMat a b c d 3 3 =
        c.1 * (a.2 * c.1 * c.2 - l * d.2 * (a.1 * c.2 + a.2 * c.1) -
          l * b.2 * c.1 * (c.2 - l * d.2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [det_splitTypeVMat, hd1]; ring
  · simp only [splitTypeVKMat_0_0, hb1, hd1]; ring
  · simp only [splitTypeVKMat_1_1, hd1]; ring
  · simp only [splitTypeVKMat_2_1, hd1]; ring
  · simp only [splitTypeVKMat_0_2, hb1, hd1]; ring
  · simp only [splitTypeVKMat_1_2, hb1, hd1]; ring
  · simp only [splitTypeVKMat_2_2, hb1, hd1]; ring
  · simp only [splitTypeVKMat_3_2, hb1, hd1]; ring
  · simp only [splitTypeVKMat_1_3, hb1, hd1]; ring
  · simp only [splitTypeVKMat_2_3, hb1, hd1]; ring
  · simp only [splitTypeVKMat_3_3, hb1, hd1]; ring

private theorem splitTypeVHMat_case2_1_1_pos_entries
    {a b c d : F × F} {l m n : F}
    (hb1 : b.1 = l * a.1) (hd1 : d.1 = l * c.1) (hd2 : d.2 = m * c.1) (hc2 : c.2 = n * c.1)
    (hdet : (splitTypeVMat c d).det ≠ 0) (hc1 : c.1 ≠ 0) (hm : m ≠ 0) :
    let P := l ^ 2 * m ^ 2 - 3 * l * m * n + n ^ 2
    P ≠ 0 ∧
      splitTypeVHMat a b c d 0 0 = a.1 / c.1 ∧
      splitTypeVHMat a b c d 3 1 = (m / P) * ((m * a.2 - n * b.2) / c.1) ∧
      m * splitTypeVHMat a b c d 1 1 + ((2 * l * m - n) / m) * splitTypeVHMat a b c d 3 1 =
        b.2 / c.1 := by
  intro P
  have hdet_eq : (splitTypeVMat c d).det = P * c.1 ^ 4 := by
    simp only [det_splitTypeVMat, hd1, hd2, hc2, P]; ring
  have hP : P ≠ 0 := fun h0 ↦ hdet (by rw [hdet_eq, h0, zero_mul])
  refine ⟨hP, ?_, ?_, ?_⟩
  · have hk00 : splitTypeVKMat a b c d 0 0 = P * a.1 * c.1 ^ 3 := by
      simp only [splitTypeVKMat_0_0, hb1, hd1, hd2, hc2, P]; ring
    rw [splitTypeVHMat_apply, hdet_eq, hk00]; field_simp
  · have hk31 : splitTypeVKMat a b c d 3 1 = m * c.1 ^ 3 * (m * a.2 - n * b.2) := by
      simp only [splitTypeVKMat_3_1, hd2, hc2]; ring
    rw [splitTypeVHMat_apply, hdet_eq, hk31]; field_simp
  · have hk11 : splitTypeVKMat a b c d 1 1 =
        -c.1 ^ 3 * ((2 * l * m - n) * a.2 - (l * m - n) * l * b.2) := by
      simp only [splitTypeVKMat_1_1, hd1, hd2, hc2]; ring
    have hk31 : splitTypeVKMat a b c d 3 1 = m * c.1 ^ 3 * (m * a.2 - n * b.2) := by
      simp only [splitTypeVKMat_3_1, hd2, hc2]; ring
    simp only [splitTypeVHMat_apply, hdet_eq, hk11, hk31]; field_simp; ring

private theorem splitTypeV_necessity_case2_1_1
    {a b c d a' b' c' d' : F × F} {l l' m : F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hm : m ≠ 0)
    (hc1 : c.1 ≠ 0) (hd2 : d.2 ≠ 0)
    (hc1' : c'.1 ≠ 0) (hd2' : d'.2 ≠ 0)
    (hb1 : b.1 = l * a.1) (hd1 : d.1 = l * c.1) (hd2_eq : d.2 = m * c.1)
    (hb1' : b'.1 = l' * a'.1) (hd1' : d'.1 = l' * c'.1) (hd2'_eq : d'.2 = m * c'.1)
    (heq19 : -m⁻¹ * (c.2 / c.1) + l = -m⁻¹ * (c'.2 / c'.1) + l')
    (hh23 : splitTypeVHMat a b c d 1 2 ≠ 0) (hh32 : splitTypeVHMat a b c d 2 1 ≠ 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hdet : (splitTypeVMat c d).det ≠ 0 := (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hdet' : (splitTypeVMat c' d').det ≠ 0 := (isUnit_splitTypeVMat_iff_det_ne_zero c' d').mp hc'
  have hk23 : splitTypeVKMat a b c d 1 2 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc a b 1 2).mp hh23
  have hk23' : splitTypeVKMat a' b' c' d' 1 2 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc' a' b' 1 2).mp (hH ▸ hh23)
  have hk32 : splitTypeVKMat a b c d 2 1 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc a b 2 1).mp hh32
  obtain ⟨_, _, _, hk21_f, hk02_f, hk12_f, hk22_f, _, hk13_f, hk23_f, hk33_f⟩ :=
    splitTypeVKMat_case2_entries (a := a) (b := b) hb1 hd1
  obtain ⟨_, _, _, _, hk02'_f, hk12'_f, hk22'_f, _, hk13'_f, hk23'_f, hk33'_f⟩ :=
    splitTypeVKMat_case2_entries (a := a') (b := b') hb1' hd1'
  have hc2_ld2 : c.2 - l * d.2 ≠ 0 := fun h0 ↦ hk32 (by rw [hk21_f, h0, mul_zero])
  have hratio_ne : -c.2 / d.2 + l ≠ 0 := by
    have heq : -c.2 / d.2 + l = -(c.2 - l * d.2) / d.2 := by field_simp; ring
    rw [heq]; exact div_ne_zero (neg_ne_zero.mpr hc2_ld2) hd2
  have hdiv13_23 : splitTypeVKMat a b c d 0 2 / splitTypeVKMat a b c d 1 2 =
      splitTypeVKMat a' b' c' d' 0 2 / splitTypeVKMat a' b' c' d' 1 2 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 0 2 1 2 hh23,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 0 2 1 2 (hH ▸ hh23), hH]
  have ha1d2 : a.1 * d.2 - b.2 * c.1 ≠ 0 := fun h0 ↦ hk23 (by rw [hk12_f, h0, mul_zero])
  have ha1d2' : a'.1 * d'.2 - b'.2 * c'.1 ≠ 0 := fun h0 ↦ hk23' (by rw [hk12'_f, h0, mul_zero])
  have hratio_02 : ∀ {u v w k x : F}, k ≠ 0 → u ≠ 0 → v ≠ 0 → x ≠ 0 → v = m * u →
      (v * x * (w - k * v)) / (-k ^ 2 * u ^ 2 * x) = (m ^ 2 / k ^ 2) * (-w / v + k) := by
    intro u v w k x hk hu hv hx hvu
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hk))
      (pow_ne_zero 2 hu)) hx)]
    have hdw : w / v * v = w := div_mul_cancel₀ _ hv
    have hdk : m ^ 2 / k ^ 2 * k ^ 2 = m ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hk)
    calc v * x * (w - k * v)
        = (m * u) * x * (w / v * v - k * v) := by rw [hdw, hvu]
      _ = ((m ^ 2 / k ^ 2 * k ^ 2) * u ^ 2) * x * (w / v - k) := by rw [hvu, hdk]; ring
      _ = (m ^ 2 / k ^ 2) * (-w / v + k) * (-k ^ 2 * u ^ 2 * x) := by ring
  have hlhs : splitTypeVKMat a b c d 0 2 / splitTypeVKMat a b c d 1 2 =
      (m ^ 2 / l ^ 2) * (-c.2 / d.2 + l) := by
    rw [hk02_f, hk12_f]; exact hratio_02 hl hc1 hd2 ha1d2 hd2_eq
  have hrhs : splitTypeVKMat a' b' c' d' 0 2 / splitTypeVKMat a' b' c' d' 1 2 =
      (m ^ 2 / l' ^ 2) * (-c'.2 / d'.2 + l') := by
    rw [hk02'_f, hk12'_f]; exact hratio_02 hl' hc1' hd2' ha1d2' hd2'_eq
  have heq18 : -c.2 / d.2 + l = -c'.2 / d'.2 + l' := by
    have h1 : -c.2 / d.2 + l = -m⁻¹ * (c.2 / c.1) + l := by rw [hd2_eq]; field_simp
    have h2 : -c'.2 / d'.2 + l' = -m⁻¹ * (c'.2 / c'.1) + l' := by rw [hd2'_eq]; field_simp
    rw [h1, h2, heq19]
  have hl_sq : l ^ 2 = l' ^ 2 := by
    rw [hlhs, hrhs, ← heq18] at hdiv13_23
    have hmul : m ^ 2 / l ^ 2 = m ^ 2 / l' ^ 2 := mul_right_cancel₀ hratio_ne hdiv13_23
    have hcross : m ^ 2 * l' ^ 2 = m ^ 2 * l ^ 2 :=
      (div_eq_div_iff (pow_ne_zero 2 hl) (pow_ne_zero 2 hl')).mp hmul
    exact (mul_left_cancel₀ (pow_ne_zero 2 hm) hcross).symm
  have hpos_branch : l = l' →
      SplitTypeVCond1 a b c d a' b' c' d' := by
    intro hl_eq
    have hc2_div : c.2 / c.1 = c'.2 / c'.1 :=
      mul_left_cancel₀ (inv_ne_zero hm) (by linear_combination -heq19 + hl_eq)
    let n : F := c.2 / c.1
    have hc2_eq : c.2 = n * c.1 := (div_mul_cancel₀ _ hc1).symm
    have hc2'_eq : c'.2 = n * c'.1 := by
      dsimp [n]; rw [hc2_div]; exact (div_mul_cancel₀ _ hc1').symm
    obtain ⟨hP, hh00, hh31, hhcombo⟩ :=
      splitTypeVHMat_case2_1_1_pos_entries hb1 hd1 hd2_eq hc2_eq hdet hc1 hm
    obtain ⟨_, hh00', hh31', hhcombo'⟩ :=
      splitTypeVHMat_case2_1_1_pos_entries hb1' hd1' hd2'_eq hc2'_eq hdet' hc1' hm
    have heq22 : a.1 / c.1 = a'.1 / c'.1 := by rw [← hh00, ← hh00', hH]
    have heq23 : (m * a.2 - n * b.2) / c.1 = (m * a'.2 - n * b'.2) / c'.1 := by
      have h1 : (m / (l ^ 2 * m ^ 2 - 3 * l * m * n + n ^ 2)) * ((m * a.2 - n * b.2) / c.1) =
          (m / (l' ^ 2 * m ^ 2 - 3 * l' * m * n + n ^ 2)) * ((m * a'.2 - n * b'.2) / c'.1) := by
        rw [← hh31, ← hh31', hH]
      rw [← hl_eq] at h1
      exact mul_left_cancel₀ (div_ne_zero hm hP) h1
    have heq24 : b.2 / c.1 = b'.2 / c'.1 := by rw [← hhcombo, ← hhcombo', ← hl_eq, hH]
    let t : Fˣ := Units.mk0 (c'.1 / c.1) (div_ne_zero hc1' hc1)
    have ht_c1 : c'.1 = (t : F) * c.1 := by simp [t, div_mul_cancel₀ _ hc1]
    refine splitTypeVCond1_of_cd_proportional hH hc t ?_ ?_
    · ext <;> simp [ht_c1, hc2_eq, hc2'_eq]; ring
    · ext
      · simp [ht_c1, hd1, hd1', hl_eq]; ring
      · simp [ht_c1, hd2_eq, hd2'_eq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl_sq with hl_eq | hl_neg
  · exact hpos_branch hl_eq
  · by_cases htwo : (2 : F) = 0
    · apply hpos_branch
      calc l = -l' := hl_neg
        _ = -l' + (2 : F) * l' := by simp [htwo]
        _ = l' := by ring
    · exfalso
      have hc2_neg : c.2 / c.1 = -(c'.2 / c'.1) := by
        have hratio_cancel : ∀ {k k' x x' : F}, k ≠ 0 → k' ≠ 0 → x ≠ 0 → x' ≠ 0 →
            (k * c.1 * c.2 * x) / (-k ^ 2 * c.1 ^ 2 * x) =
              (k' * c'.1 * c'.2 * x') / (-k' ^ 2 * c'.1 ^ 2 * x') →
            -(c.2 / (k * c.1)) = -(c'.2 / (k' * c'.1)) := by
          intro k k' x x' hk hk' hx hx' hq
          have hl_c : (k * c.1 * c.2 * x) / (-k ^ 2 * c.1 ^ 2 * x) = -(c.2 / (k * c.1)) := by
            rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hk))
              (pow_ne_zero 2 hc1)) hx)]
            have hd : c.2 / (k * c.1) * (k * c.1) = c.2 := div_mul_cancel₀ _ (mul_ne_zero hk hc1)
            calc k * c.1 * c.2 * x = k * c.1 * (c.2 / (k * c.1) * (k * c.1)) * x := by rw [hd]
              _ = -(c.2 / (k * c.1)) * (-k ^ 2 * c.1 ^ 2 * x) := by ring
          have hr_c : (k' * c'.1 * c'.2 * x') / (-k' ^ 2 * c'.1 ^ 2 * x') =
              -(c'.2 / (k' * c'.1)) := by
            rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hk'))
              (pow_ne_zero 2 hc1')) hx')]
            have hd : c'.2 / (k' * c'.1) * (k' * c'.1) = c'.2 :=
              div_mul_cancel₀ _ (mul_ne_zero hk' hc1')
            calc k' * c'.1 * c'.2 * x' = k' * c'.1 * (c'.2 / (k' * c'.1) * (k' * c'.1)) * x' := by
                  rw [hd]
              _ = -(c'.2 / (k' * c'.1)) * (-k' ^ 2 * c'.1 ^ 2 * x') := by ring
          rwa [hl_c, hr_c] at hq
        have hfrom_ratio : -(c.2 / (l * c.1)) = -(c'.2 / (l' * c'.1)) →
            c.2 / c.1 = -(c'.2 / c'.1) := by
          intro h1; rw [hl_neg] at h1
          have h2 : c.2 / (-l' * c.1) = c'.2 / (l' * c'.1) := neg_inj.mp h1
          have h3 : c.2 * (l' * c'.1) = c'.2 * (-l' * c.1) :=
            (div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hl') hc1)
              (mul_ne_zero hl' hc1')).mp h2
          rw [← neg_div]
          exact (div_eq_div_iff hc1 hc1').mpr (mul_left_cancel₀ hl'
            (by linear_combination h3 : l' * (c.2 * c'.1) = l' * (-c'.2 * c.1)))
        by_cases hh24 : splitTypeVHMat a b c d 1 3 = 0
        · have hk24 : splitTypeVKMat a b c d 1 3 = 0 :=
            (splitTypeVHMat_entry_eq_zero_iff hc a b 1 3).mp hh24
          have hk24' : splitTypeVKMat a' b' c' d' 1 3 = 0 :=
            (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 3).mp (hH ▸ hh24)
          have hrel : a.1 * c.2 - a.2 * c.1 = l * (a.1 * d.2 - b.2 * c.1) := by
            rw [hk13_f] at hk24
            exact sub_eq_zero.mp ((mul_eq_zero.mp hk24).resolve_left
              (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hl)) (pow_ne_zero 2 hc1)))
          have hrel' : a'.1 * c'.2 - a'.2 * c'.1 = l' * (a'.1 * d'.2 - b'.2 * c'.1) := by
            rw [hk13'_f] at hk24'
            exact sub_eq_zero.mp ((mul_eq_zero.mp hk24').resolve_left
              (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hl')) (pow_ne_zero 2 hc1')))
          have hk_sub : splitTypeVKMat a b c d 2 2 - splitTypeVKMat a b c d 3 3 =
              l * c.1 * c.2 * (a.1 * d.2 - b.2 * c.1) := by
            calc splitTypeVKMat a b c d 2 2 - splitTypeVKMat a b c d 3 3
                = c.1 * ((a.1 * c.2 - a.2 * c.1) * (c.2 - l * d.2) +
                    l ^ 2 * (a.1 * d.2 - b.2 * c.1) * d.2) := by rw [hk22_f, hk33_f]; ring
              _ = l * c.1 * c.2 * (a.1 * d.2 - b.2 * c.1) := by rw [hrel]; ring
          have hk_sub' : splitTypeVKMat a' b' c' d' 2 2 - splitTypeVKMat a' b' c' d' 3 3 =
              l' * c'.1 * c'.2 * (a'.1 * d'.2 - b'.2 * c'.1) := by
            calc splitTypeVKMat a' b' c' d' 2 2 - splitTypeVKMat a' b' c' d' 3 3
                = c'.1 * ((a'.1 * c'.2 - a'.2 * c'.1) * (c'.2 - l' * d'.2) +
                    l' ^ 2 * (a'.1 * d'.2 - b'.2 * c'.1) * d'.2) := by
                      rw [hk22'_f, hk33'_f]; ring
              _ = l' * c'.1 * c'.2 * (a'.1 * d'.2 - b'.2 * c'.1) := by rw [hrel']; ring
          have hdiv_sub : (splitTypeVKMat a b c d 2 2 - splitTypeVKMat a b c d 3 3) /
              splitTypeVKMat a b c d 1 2 =
              (splitTypeVKMat a' b' c' d' 2 2 - splitTypeVKMat a' b' c' d' 3 3) /
                splitTypeVKMat a' b' c' d' 1 2 := by
            have h1 : (splitTypeVHMat a b c d 2 2 - splitTypeVHMat a b c d 3 3) /
                splitTypeVHMat a b c d 1 2 =
                (splitTypeVHMat a' b' c' d' 2 2 - splitTypeVHMat a' b' c' d' 3 3) /
                  splitTypeVHMat a' b' c' d' 1 2 := by rw [hH]
            simp only [splitTypeVHMat_apply, ← mul_sub] at h1
            rwa [mul_div_mul_left _ _ (inv_ne_zero hdet),
              mul_div_mul_left _ _ (inv_ne_zero hdet')] at h1
          rw [hk_sub, hk12_f, hk_sub', hk12'_f] at hdiv_sub
          exact hfrom_ratio (hratio_cancel hl hl' ha1d2 ha1d2' hdiv_sub)
        · have hk24 : splitTypeVKMat a b c d 1 3 ≠ 0 :=
            (splitTypeVHMat_entry_ne_zero_iff hc a b 1 3).mp hh24
          have hk24' : splitTypeVKMat a' b' c' d' 1 3 ≠ 0 :=
            (splitTypeVHMat_entry_ne_zero_iff hc' a' b' 1 3).mp (hH ▸ hh24)
          have hdiv34_24 : splitTypeVKMat a b c d 2 3 / splitTypeVKMat a b c d 1 3 =
              splitTypeVKMat a' b' c' d' 2 3 / splitTypeVKMat a' b' c' d' 1 3 := by
            rw [← splitTypeVHMat_entry_div_eq a b c d 2 3 1 3 hh24,
              ← splitTypeVHMat_entry_div_eq a' b' c' d' 2 3 1 3 (hH ▸ hh24), hH]
          have hfac_ne : a.1 * c.2 - a.2 * c.1 - l * (a.1 * d.2 - b.2 * c.1) ≠ 0 :=
            fun h0 ↦ hk24 (by rw [hk13_f, h0, mul_zero])
          have hfac_ne' : a'.1 * c'.2 - a'.2 * c'.1 - l' * (a'.1 * d'.2 - b'.2 * c'.1) ≠ 0 :=
            fun h0 ↦ hk24' (by rw [hk13'_f, h0, mul_zero])
          rw [hk23_f, hk13_f, hk23'_f, hk13'_f] at hdiv34_24
          exact hfrom_ratio (hratio_cancel hl hl' hfac_ne hfac_ne' hdiv34_24)
      have hzero : (2 : F) * (-m⁻¹ * (c.2 / c.1) + l) = 0 := by
        have hsum : (-m⁻¹ * (c.2 / c.1) + l) + (-m⁻¹ * (c'.2 / c'.1) + l') = 0 := by
          rw [hc2_neg, hl_neg]; ring
        rw [← heq19] at hsum; linear_combination hsum
      have h1 : -m⁻¹ * (c.2 / c.1) + l = 0 := (mul_eq_zero.mp hzero).resolve_left htwo
      apply hc2_ld2
      have h2 : -(c.2 - l * d.2) / (m * c.1) = 0 := by
        calc -(c.2 - l * d.2) / (m * c.1) = -m⁻¹ * (c.2 / c.1) + l := by
              rw [hd2_eq]; field_simp; ring
          _ = 0 := h1
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right (mul_ne_zero hm hc1))

private theorem splitTypeVHMat_case2_1_2_entries
    {a b c d : F × F} {l m : F}
    (hb1 : b.1 = l * a.1) (hd1 : d.1 = l * c.1) (hd2 : d.2 = m * c.1) (hc2 : c.2 = l * m * c.1)
    (hl : l ≠ 0) (hm : m ≠ 0) (hc1 : c.1 ≠ 0) :
    splitTypeVKMat a b c d 0 1 = -m ^ 3 * c.1 ^ 3 * (a.2 - l * b.2) ∧
      splitTypeVKMat a b c d 1 3 = l ^ 2 * c.1 ^ 3 * (a.2 - l * b.2) ∧
      splitTypeVHMat a b c d 0 0 = a.1 / c.1 ∧
      splitTypeVHMat a b c d 1 1 = a.2 / (l * m * c.1) ∧
      splitTypeVHMat a b c d 2 2 = b.2 / (m * c.1) ∧
      splitTypeVHMat a b c d 0 1 = (m / l ^ 2) * (a.2 / c.1 - l * (b.2 / c.1)) := by
  have hdet_eq : (splitTypeVMat c d).det = -l ^ 2 * m ^ 2 * c.1 ^ 4 := by
    simp only [det_splitTypeVMat, hd1, hd2, hc2]; ring
  have hk01 : splitTypeVKMat a b c d 0 1 = -m ^ 3 * c.1 ^ 3 * (a.2 - l * b.2) := by
    simp only [splitTypeVKMat_0_1, hd2, hc2]; ring
  refine ⟨hk01, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [splitTypeVKMat_1_3, hb1, hd1, hd2, hc2]; ring
  · simp only [splitTypeVHMat_apply, hdet_eq, splitTypeVKMat_0_0, hb1, hd1, hd2, hc2]
    field_simp; ring
  · simp only [splitTypeVHMat_apply, hdet_eq, splitTypeVKMat_1_1, hd1, hd2, hc2]
    field_simp; ring
  · simp only [splitTypeVHMat_apply, hdet_eq, splitTypeVKMat_2_2, hb1, hd1, hd2, hc2]
    field_simp; ring
  · rw [splitTypeVHMat_apply, hdet_eq, hk01]; field_simp

private theorem splitTypeV_necessity_case2_1_2
    {a b c d a' b' c' d' : F × F} {l l' m : F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hm : m ≠ 0)
    (hc1 : c.1 ≠ 0) (hc1' : c'.1 ≠ 0)
    (ha2d2 : a.2 * d.2 - b.2 * c.2 ≠ 0)
    (hb1 : b.1 = l * a.1) (hd1 : d.1 = l * c.1) (hd2_eq : d.2 = m * c.1)
    (hb1' : b'.1 = l' * a'.1) (hd1' : d'.1 = l' * c'.1) (hd2'_eq : d'.2 = m * c'.1)
    (hh12 : splitTypeVHMat a b c d 0 1 ≠ 0) (hh32 : splitTypeVHMat a b c d 2 1 = 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hk32 : splitTypeVKMat a b c d 2 1 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 2 1).mp hh32
  have hk32' : splitTypeVKMat a' b' c' d' 2 1 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 2 1).mp (hH ▸ hh32)
  obtain ⟨_, _, _, hk21_f, _, _, _, _, _, _, _⟩ :=
    splitTypeVKMat_case2_entries (a := a) (b := b) hb1 hd1
  obtain ⟨_, _, _, hk21'_f, _, _, _, _, _, _, _⟩ :=
    splitTypeVKMat_case2_entries (a := a') (b := b') hb1' hd1'
  have hc2_ld2 : c.2 - l * d.2 = 0 := by
    rw [hk21_f] at hk32
    exact (mul_eq_zero.mp hk32).resolve_left (mul_ne_zero (neg_ne_zero.mpr hc1) ha2d2)
  have ha2d2' : a'.2 * d'.2 - b'.2 * c'.2 ≠ 0 :=
    ((k12_ne_zero_iff a' b' c' d').mp
      ((splitTypeVHMat_entry_ne_zero_iff hc' a' b' 0 1).mp (hH ▸ hh12))).1
  have hc2'_ld2' : c'.2 - l' * d'.2 = 0 := by
    rw [hk21'_f] at hk32'
    exact (mul_eq_zero.mp hk32').resolve_left (mul_ne_zero (neg_ne_zero.mpr hc1') ha2d2')
  have hc2_eq : c.2 = l * m * c.1 := by linear_combination hc2_ld2 + l * hd2_eq
  have hc2'_eq : c'.2 = l' * m * c'.1 := by linear_combination hc2'_ld2' + l' * hd2'_eq
  have ha2_lb2 : a.2 - l * b.2 ≠ 0 := fun h0 ↦ ha2d2 (by
    calc a.2 * d.2 - b.2 * c.2 = (a.2 - l * b.2) * d.2 := by rw [sub_eq_zero.mp hc2_ld2]; ring
      _ = 0 := by rw [h0, zero_mul])
  have ha2'_lb2' : a'.2 - l' * b'.2 ≠ 0 := fun h0 ↦ ha2d2' (by
    calc a'.2 * d'.2 - b'.2 * c'.2 = (a'.2 - l' * b'.2) * d'.2 := by
          rw [sub_eq_zero.mp hc2'_ld2']; ring
      _ = 0 := by rw [h0, zero_mul])
  obtain ⟨hk01, hk13, _hh00, hh11, hh22, hh01⟩ :=
    splitTypeVHMat_case2_1_2_entries hb1 hd1 hd2_eq hc2_eq hl hm hc1
  obtain ⟨hk01', hk13', _hh00', hh11', hh22', hh01'⟩ :=
    splitTypeVHMat_case2_1_2_entries hb1' hd1' hd2'_eq hc2'_eq hl' hm hc1'
  have hh24 : splitTypeVHMat a b c d 1 3 ≠ 0 := by
    refine (splitTypeVHMat_entry_ne_zero_iff hc a b 1 3).mpr ?_
    rw [hk13]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 3 hc1)) ha2_lb2
  have hdiv12_24 : splitTypeVKMat a b c d 0 1 / splitTypeVKMat a b c d 1 3 =
      splitTypeVKMat a' b' c' d' 0 1 / splitTypeVKMat a' b' c' d' 1 3 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 0 1 1 3 hh24,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 0 1 1 3 (hH ▸ hh24), hH]
  have hl_sq : l ^ 2 = l' ^ 2 := by
    rw [hk01, hk13, hk01', hk13'] at hdiv12_24
    have h1 : -m ^ 3 / l ^ 2 = -m ^ 3 / l' ^ 2 := by convert hdiv12_24 using 1 <;> field_simp
    have h2 : -m ^ 3 * l' ^ 2 = -m ^ 3 * l ^ 2 :=
      (div_eq_div_iff (pow_ne_zero 2 hl) (pow_ne_zero 2 hl')).mp h1
    exact (mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 3 hm)) h2).symm
  have heq29 : a.2 / (l * m * c.1) = a'.2 / (l' * m * c'.1) := by rw [← hh11, ← hh11', hH]
  have heq30 : b.2 / c.1 = b'.2 / c'.1 := by
    have h1 : b.2 / (m * c.1) = b'.2 / (m * c'.1) := by rw [← hh22, ← hh22', hH]
    have h2 : m⁻¹ * (b.2 / c.1) = m⁻¹ * (b'.2 / c'.1) := by convert h1 using 1 <;> field_simp
    exact mul_left_cancel₀ (inv_ne_zero hm) h2
  have hpos_branch : l = l' →
      SplitTypeVCond1 a b c d a' b' c' d' := by
    intro hl_eq
    let t : Fˣ := Units.mk0 (c'.1 / c.1) (div_ne_zero hc1' hc1)
    have ht_c1 : c'.1 = (t : F) * c.1 := by simp [t, div_mul_cancel₀ _ hc1]
    refine splitTypeVCond1_of_cd_proportional hH hc t ?_ ?_
    · ext <;> simp [ht_c1, hc2_eq, hc2'_eq, hl_eq]; ring
    · ext
      · simp [ht_c1, hd1, hd1', hl_eq]; ring
      · simp [ht_c1, hd2_eq, hd2'_eq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl_sq with hl_eq | hl_neg
  · exact hpos_branch hl_eq
  · by_cases htwo : (2 : F) = 0
    · apply hpos_branch
      calc l = -l' := hl_neg
        _ = -l' + (2 : F) * l' := by simp [htwo]
        _ = l' := by ring
    · exfalso
      have heq32 : a.2 / c.1 - l * (b.2 / c.1) = a'.2 / c'.1 - l' * (b'.2 / c'.1) := by
        have h1 : (m / l ^ 2) * (a.2 / c.1 - l * (b.2 / c.1)) =
            (m / l' ^ 2) * (a'.2 / c'.1 - l' * (b'.2 / c'.1)) := by rw [← hh01, ← hh01', hH]
        rw [hl_sq] at h1
        exact mul_left_cancel₀ (div_ne_zero hm (pow_ne_zero 2 hl')) h1
      have ha2_neg : a.2 / c.1 = -(a'.2 / c'.1) := by
        rw [hl_neg] at heq29
        have h1 : (-l' * m)⁻¹ * (a.2 / c.1) = (-l' * m)⁻¹ * (-(a'.2 / c'.1)) := by
          calc (-l' * m)⁻¹ * (a.2 / c.1) = a.2 / (-l' * m * c.1) := by field_simp
            _ = a'.2 / (l' * m * c'.1) := heq29
            _ = (-l' * m)⁻¹ * (-(a'.2 / c'.1)) := by field_simp
        exact mul_left_cancel₀ (inv_ne_zero (mul_ne_zero (neg_ne_zero.mpr hl') hm)) h1
      have hneg : a.2 / c.1 - l * (b.2 / c.1) = -(a'.2 / c'.1 - l' * (b'.2 / c'.1)) := by
        rw [ha2_neg, hl_neg, heq30]; ring
      have hzero : (2 : F) * (a.2 / c.1 - l * (b.2 / c.1)) = 0 := by
        have hsum : (a.2 / c.1 - l * (b.2 / c.1)) + (a'.2 / c'.1 - l' * (b'.2 / c'.1)) = 0 := by
          rw [hneg]; ring
        rw [← heq32] at hsum; linear_combination hsum
      have h1 : a.2 / c.1 - l * (b.2 / c.1) = 0 := (mul_eq_zero.mp hzero).resolve_left htwo
      apply ha2_lb2
      have h2 : (a.2 - l * b.2) / c.1 = 0 := by
        calc (a.2 - l * b.2) / c.1 = a.2 / c.1 - l * (b.2 / c.1) := by ring
          _ = 0 := h1
      exact (div_eq_zero_iff.mp h2).resolve_right hc1

private theorem splitTypeVKMat_case2_2_entries
    {a b c d : F × F} {l m : F}
    (hb1 : b.1 = l * a.1) (hd1 : d.1 = l * c.1) (hb2 : b.2 = m * a.1) (hd2 : d.2 = m * c.1) :
    (splitTypeVMat c d).det =
        c.1 ^ 2 * (c.2 ^ 2 - 3 * l * m * c.1 * c.2 + l ^ 2 * m ^ 2 * c.1 ^ 2) ∧
      splitTypeVKMat a b c d 0 0 =
        a.1 * c.1 * (c.2 ^ 2 - 3 * l * m * c.1 * c.2 + l ^ 2 * m ^ 2 * c.1 ^ 2) ∧
      splitTypeVKMat a b c d 0 1 = m ^ 3 * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 3 1 = -m ^ 2 * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 1 3 = -l ^ 2 * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 2 3 = l * c.1 * c.2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 1 1 - splitTypeVKMat a b c d 3 3 =
        l * m * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [det_splitTypeVMat, hd1, hd2]; ring
  · simp only [splitTypeVKMat_0_0, hb1, hd1, hd2]; ring
  · simp only [splitTypeVKMat_0_1, hb2, hd2]; ring
  · simp only [splitTypeVKMat_3_1, hb2, hd2]; ring
  · simp only [splitTypeVKMat_1_3, hb1, hd1, hb2, hd2]; ring
  · simp only [splitTypeVKMat_2_3, hb1, hd1, hb2, hd2]; ring
  · simp only [splitTypeVKMat_1_1, splitTypeVKMat_3_3, hb1, hd1, hb2, hd2]; ring

private theorem splitTypeV_necessity_case2_2
    {a b c d a' b' c' d' : F × F} {l l' m : F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hm : m ≠ 0)
    (hc1 : c.1 ≠ 0) (hc1' : c'.1 ≠ 0)
    (ha2d2 : a.2 * d.2 - b.2 * c.2 ≠ 0)
    (hb1 : b.1 = l * a.1) (hd1 : d.1 = l * c.1) (hd2_eq : d.2 = m * c.1)
    (hb1' : b'.1 = l' * a'.1) (hd1' : d'.1 = l' * c'.1) (hd2'_eq : d'.2 = m * c'.1)
    (hh12 : splitTypeVHMat a b c d 0 1 ≠ 0) (hh23 : splitTypeVHMat a b c d 1 2 = 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hk23 : splitTypeVKMat a b c d 1 2 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 1 2).mp hh23
  have hk23' : splitTypeVKMat a' b' c' d' 1 2 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 2).mp (hH ▸ hh23)
  obtain ⟨_, _, _, _, _, hk12_f, _, _, _, _, _⟩ :=
    splitTypeVKMat_case2_entries (a := a) (b := b) hb1 hd1
  obtain ⟨_, _, _, _, _, hk12'_f, _, _, _, _, _⟩ :=
    splitTypeVKMat_case2_entries (a := a') (b := b') hb1' hd1'
  have ha1d2 : a.1 * d.2 - b.2 * c.1 = 0 := by
    rw [hk12_f] at hk23; exact (mul_eq_zero.mp hk23).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hl)) (pow_ne_zero 2 hc1))
  have ha1d2' : a'.1 * d'.2 - b'.2 * c'.1 = 0 := by
    rw [hk12'_f] at hk23'; exact (mul_eq_zero.mp hk23').resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hl')) (pow_ne_zero 2 hc1'))
  have hb2 : b.2 = m * a.1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -ha1d2 + a.1 * hd2_eq : (b.2 - m * a.1) * c.1 = 0)).resolve_right hc1)
  have hb2' : b'.2 = m * a'.1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination -ha1d2' + a'.1 * hd2'_eq : (b'.2 - m * a'.1) * c'.1 = 0)).resolve_right hc1')
  have ha2c1 : a.2 * c.1 - a.1 * c.2 ≠ 0 := fun h0 ↦ ha2d2 (by
    calc a.2 * d.2 - b.2 * c.2 = m * (a.2 * c.1 - a.1 * c.2) := by rw [hd2_eq, hb2]; ring
      _ = 0 := by rw [h0, mul_zero])
  have ha2d2' : a'.2 * d'.2 - b'.2 * c'.2 ≠ 0 := ((k12_ne_zero_iff a' b' c' d').mp
    ((splitTypeVHMat_entry_ne_zero_iff hc' a' b' 0 1).mp (hH ▸ hh12))).1
  have ha2c1' : a'.2 * c'.1 - a'.1 * c'.2 ≠ 0 := fun h0 ↦ ha2d2' (by
    calc a'.2 * d'.2 - b'.2 * c'.2 = m * (a'.2 * c'.1 - a'.1 * c'.2) := by
          rw [hd2'_eq, hb2']; ring
      _ = 0 := by rw [h0, mul_zero])
  obtain ⟨_, _, _, hk31, hk13, hk23_alt, hk23_33⟩ :=
    splitTypeVKMat_case2_2_entries hb1 hd1 hb2 hd2_eq
  obtain ⟨_, _, _, hk31', hk13', hk23_alt', hk23_33'⟩ :=
    splitTypeVKMat_case2_2_entries hb1' hd1' hb2' hd2'_eq
  have ha1c2_ne : a.1 * c.2 - a.2 * c.1 ≠ 0 := fun h ↦ ha2c1 (by linear_combination -h)
  have ha1c2'_ne : a'.1 * c'.2 - a'.2 * c'.1 ≠ 0 := fun h ↦ ha2c1' (by linear_combination -h)
  have hh24 : splitTypeVHMat a b c d 1 3 ≠ 0 := by
    refine (splitTypeVHMat_entry_ne_zero_iff hc a b 1 3).mpr ?_
    rw [hk13]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hl))
      (pow_ne_zero 2 hc1)) ha1c2_ne
  have hdet : (splitTypeVMat c d).det ≠ 0 := (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hdet' : (splitTypeVMat c' d').det ≠ 0 := (isUnit_splitTypeVMat_iff_det_ne_zero c' d').mp hc'
  have heq34 : l = l' := by
    have h1 : (splitTypeVHMat a b c d 1 1 - splitTypeVHMat a b c d 3 3) /
        splitTypeVHMat a b c d 1 3 =
        (splitTypeVHMat a' b' c' d' 1 1 - splitTypeVHMat a' b' c' d' 3 3) /
          splitTypeVHMat a' b' c' d' 1 3 := by rw [hH]
    simp only [splitTypeVHMat_apply, ← mul_sub] at h1
    rw [mul_div_mul_left _ _ (inv_ne_zero hdet), mul_div_mul_left _ _ (inv_ne_zero hdet'),
      hk23_33, hk13, hk23_33', hk13'] at h1
    have hratio : ∀ {k u x : F}, k ≠ 0 → u ≠ 0 → x ≠ 0 →
        (k * m * u ^ 2 * x) / (-k ^ 2 * u ^ 2 * x) = -m / k := by
      intro k u x hk hu hx
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hk))
        (pow_ne_zero 2 hu)) hx)]
      have hdl : -m / k * k = -m := div_mul_cancel₀ _ hk
      calc k * m * u ^ 2 * x = -k * (-m) * u ^ 2 * x := by ring
        _ = -k * (-m / k * k) * u ^ 2 * x := by rw [hdl]
        _ = -m / k * (-k ^ 2 * u ^ 2 * x) := by ring
    rw [hratio hl hc1 ha1c2_ne, hratio hl' hc1' ha1c2'_ne] at h1
    exact (mul_left_cancel₀ (neg_ne_zero.mpr hm) ((div_eq_div_iff hl hl').mp h1)).symm
  have hh42 : splitTypeVHMat a b c d 3 1 ≠ 0 := by
    refine (splitTypeVHMat_entry_ne_zero_iff hc a b 3 1).mpr ?_
    rw [hk31]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hm))
      (pow_ne_zero 2 hc1)) ha1c2_ne
  have heq35 : c.2 / c.1 = c'.2 / c'.1 := by
    have h1 : splitTypeVKMat a b c d 2 3 / splitTypeVKMat a b c d 3 1 =
        splitTypeVKMat a' b' c' d' 2 3 / splitTypeVKMat a' b' c' d' 3 1 := by
      rw [← splitTypeVHMat_entry_div_eq a b c d 2 3 3 1 hh42,
        ← splitTypeVHMat_entry_div_eq a' b' c' d' 2 3 3 1 (hH ▸ hh42), hH]
    rw [hk23_alt, hk31, hk23_alt', hk31', ← heq34] at h1
    have hdiv_m : l / m ^ 2 * m ^ 2 = l := div_mul_cancel₀ _ (pow_ne_zero 2 hm)
    have hratio : ∀ {u v x : F}, u ≠ 0 → x ≠ 0 →
        (l * u * v * x) / (-m ^ 2 * u ^ 2 * x) = -(l / m ^ 2) * (v / u) := by
      intro u v x hu hx
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hm))
        (pow_ne_zero 2 hu)) hx)]
      have hdc : v / u * u = v := div_mul_cancel₀ _ hu
      calc l * u * v * x = (l / m ^ 2 * m ^ 2) * u * (v / u * u) * x := by rw [hdiv_m, hdc]
        _ = -(l / m ^ 2) * (v / u) * (-m ^ 2 * u ^ 2 * x) := by ring
    rw [hratio hc1 ha1c2_ne, hratio hc1' ha1c2'_ne] at h1
    exact mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hl (pow_ne_zero 2 hm))) h1
  let t : Fˣ := Units.mk0 (c'.1 / c.1) (div_ne_zero hc1' hc1)
  have ht_c1 : c'.1 = (t : F) * c.1 := by simp [t, div_mul_cancel₀ _ hc1]
  have ht_c2 : c'.2 = (t : F) * c.2 := by
    have : c'.2 = (c.2 / c.1) * c'.1 := by rw [heq35]; exact (div_mul_cancel₀ _ hc1').symm
    rw [this, ht_c1]; field_simp
  refine splitTypeVCond1_of_cd_proportional hH hc t ?_ ?_
  · ext <;> simp [ht_c1, ht_c2]
  · ext
    · simp [ht_c1, hd1, hd1', heq34]; ring
    · simp [ht_c1, hd2_eq, hd2'_eq]; ring

/-- Necessity Case (2) of Theorem 4.1 (`fddaf2.tex:781-1166`): if $M_{c,d}^{-1} M_{a,b} =
M_{c',d'}^{-1} M_{a',b'}$ under condition $(\star)$ with $h_{21} = 0$ and $h_{12} \ne 0$,
then Condition `(i)` holds. -/
theorem splitTypeV_necessity_case2
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (ha : starCond a) (hc_star : starCond c) (hd : starCond d)
    (ha' : starCond a') (hc'_star : starCond c') (hd' : starCond d')
    (hh21 : splitTypeVHMat a b c d 1 0 = 0) (hh12 : splitTypeVHMat a b c d 0 1 ≠ 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  obtain ⟨hc1, _, hd1, hd2, hc1', _, hd1', hd2'⟩ :=
    h12_ne_zero_h21_eq_zero_imp hH hc hc' ha hc_star hd ha' hc'_star hd' hh12 hh21
  have hk21 : splitTypeVKMat a b c d 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 1 0).mp hh21
  have hk21' : splitTypeVKMat a' b' c' d' 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 0).mp (hH ▸ hh21)
  have hk12 : splitTypeVKMat a b c d 0 1 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc a b 0 1).mp hh12
  have hk12' : splitTypeVKMat a' b' c' d' 0 1 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc' a' b' 0 1).mp (hH ▸ hh12)
  have ha1d1 : a.1 * d.1 - b.1 * c.1 = 0 := by
    by_contra hne; exact absurd hk21 ((k21_ne_zero_iff a b c d).mpr ⟨hne, hd1⟩)
  have ha1d1' : a'.1 * d'.1 - b'.1 * c'.1 = 0 := by
    by_contra hne; exact absurd hk21' ((k21_ne_zero_iff a' b' c' d').mpr ⟨hne, hd1'⟩)
  obtain ⟨ha2d2, _⟩ := (k12_ne_zero_iff a b c d).mp hk12
  obtain ⟨ha2d2', _⟩ := (k12_ne_zero_iff a' b' c' d').mp hk12'
  let l : F := d.1 / c.1
  let l' : F := d'.1 / c'.1
  have hl : l ≠ 0 := div_ne_zero hd1 hc1
  have hl' : l' ≠ 0 := div_ne_zero hd1' hc1'
  have hd1_eq : d.1 = l * c.1 := (div_mul_cancel₀ _ hc1).symm
  have hd1'_eq : d'.1 = l' * c'.1 := (div_mul_cancel₀ _ hc1').symm
  have hb1_eq : b.1 = l * a.1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -ha1d1 + a.1 * hd1_eq : (b.1 - l * a.1) * c.1 = 0)).resolve_right hc1)
  have hb1'_eq : b'.1 = l' * a'.1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -ha1d1' + a'.1 * hd1'_eq :
      (b'.1 - l' * a'.1) * c'.1 = 0)).resolve_right hc1')
  have hdiv42_12 : splitTypeVKMat a b c d 3 1 / splitTypeVKMat a b c d 0 1 =
      splitTypeVKMat a' b' c' d' 3 1 / splitTypeVKMat a' b' c' d' 0 1 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 3 1 0 1 hh12,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 3 1 0 1 (hH ▸ hh12), hH]
  have heq17 : c.1 / d.2 = c'.1 / d'.2 := by
    have hratio : ∀ {u v x : F}, v ≠ 0 → x ≠ 0 → (u * v * x) / (-v ^ 2 * x) = -(u / v) := by
      intro u v x hv hx
      rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hv)) hx)]
      have hdv : u / v * v = u := div_mul_cancel₀ _ hv
      calc u * v * x = (u / v * v) * v * x := by rw [hdv]
        _ = -(u / v) * (-v ^ 2 * x) := by ring
    simp only [splitTypeVKMat_3_1, splitTypeVKMat_0_1] at hdiv42_12
    rw [hratio hd2 ha2d2, hratio hd2' ha2d2'] at hdiv42_12
    exact neg_inj.mp hdiv42_12
  let m : F := d.2 / c.1
  have hm : m ≠ 0 := div_ne_zero hd2 hc1
  have hd2_eq : d.2 = m * c.1 := (div_mul_cancel₀ _ hc1).symm
  have hd2'_eq : d'.2 = m * c'.1 := by
    have h1 : c.1 * d'.2 = c'.1 * d.2 := (div_eq_div_iff hd2 hd2').mp heq17
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination h1 + c'.1 * hd2_eq : (d'.2 - m * c'.1) * c.1 = 0)).resolve_right hc1)
  have hh42 : splitTypeVHMat a b c d 3 1 ≠ 0 := by
    refine (splitTypeVHMat_entry_ne_zero_iff hc a b 3 1).mpr ?_
    rw [splitTypeVKMat_3_1]; exact mul_ne_zero (mul_ne_zero hc1 hd2) ha2d2
  have hdiv32_42 : splitTypeVKMat a b c d 2 1 / splitTypeVKMat a b c d 3 1 =
      splitTypeVKMat a' b' c' d' 2 1 / splitTypeVKMat a' b' c' d' 3 1 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 2 1 3 1 hh42,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 2 1 3 1 (hH ▸ hh42), hH]
  obtain ⟨_, _, _, hk21_f, _, _, _, _, _, _, _⟩ :=
    splitTypeVKMat_case2_entries (a := a) (b := b) hb1_eq hd1_eq
  obtain ⟨_, _, _, hk21'_f, _, _, _, _, _, _, _⟩ :=
    splitTypeVKMat_case2_entries (a := a') (b := b') hb1'_eq hd1'_eq
  have heq19 : -m⁻¹ * (c.2 / c.1) + l = -m⁻¹ * (c'.2 / c'.1) + l' := by
    have hinv_m : m⁻¹ * m = 1 := inv_mul_cancel₀ hm
    have hratio : ∀ {u1 u2 v1 v2 k : F}, u1 ≠ 0 → (u2 * (m * u1) - v1 * v2) ≠ 0 →
        (-u1 * (u2 * (m * u1) - v1 * v2) * (v2 - k * (m * u1))) /
          (u1 * (m * u1) * (u2 * (m * u1) - v1 * v2)) = -m⁻¹ * (v2 / u1) + k := by
      intro u1 u2 v1 v2 k hu1 hdet_x
      have hdc : v2 / u1 * u1 = v2 := div_mul_cancel₀ _ hu1
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero hu1 (mul_ne_zero hm hu1)) hdet_x)]
      calc -u1 * (u2 * (m * u1) - v1 * v2) * (v2 - k * (m * u1))
          = (-(1 * (v2 / u1 * u1)) + k * m * u1) * (u1 * (u2 * (m * u1) - v1 * v2)) := by
              rw [hdc]; ring
        _ = (-m⁻¹ * (v2 / u1) + k) * (u1 * (m * u1) * (u2 * (m * u1) - v1 * v2)) := by
              rw [← hinv_m]; ring
    rw [hk21_f, splitTypeVKMat_3_1, hd2_eq, hk21'_f, splitTypeVKMat_3_1, hd2'_eq] at hdiv32_42
    rwa [hratio hc1 (hd2_eq ▸ ha2d2), hratio hc1' (hd2'_eq ▸ ha2d2')] at hdiv32_42
  by_cases hh23 : splitTypeVHMat a b c d 1 2 = 0
  · exact splitTypeV_necessity_case2_2 hH hc hc' hl hl' hm hc1 hc1' ha2d2
      hb1_eq hd1_eq hd2_eq hb1'_eq hd1'_eq hd2'_eq hh12 hh23
  · by_cases hh32 : splitTypeVHMat a b c d 2 1 = 0
    · exact splitTypeV_necessity_case2_1_2 hH hc hc' hl hl' hm hc1 hc1' ha2d2
        hb1_eq hd1_eq hd2_eq hb1'_eq hd1'_eq hd2'_eq hh12 hh32
    · exact splitTypeV_necessity_case2_1_1 hH hc hc' hl hl' hm hc1 hd2 hc1' hd2'
        hb1_eq hd1_eq hd2_eq hb1'_eq hd1'_eq hd2'_eq heq19 hh23 hh32

end NecessityCase2

section NecessityCase3

variable {F : Type*} [Field F]

/-- The $4 \times 4$ coordinate-swap matrix $T$ swapping $0 \leftrightarrow 1$ and
$2 \leftrightarrow 3$ (`fddaf2.tex:1173-1180`). -/
@[expose] def splitTypeVSwapMat : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
    | _, _ => 0

@[simp]
theorem splitTypeVSwapMat_apply (i j : Fin 4) :
    (splitTypeVSwapMat : Matrix (Fin 4) (Fin 4) F) i j =
      match i, j with
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
      | _, _ => 0 := rfl

@[simp]
theorem splitTypeVSwapMat_mul_self :
    (splitTypeVSwapMat : Matrix (Fin 4) (Fin 4) F) * splitTypeVSwapMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Conjugation relation $T M_{c^\sigma, d^\sigma} = M_{c, d} T$ (`fddaf2.tex:1182`). -/
theorem splitTypeVSwapMat_mul_splitTypeVMat (c d : F × F) :
    splitTypeVSwapMat * splitTypeVMat c.swap d.swap = splitTypeVMat c d * splitTypeVSwapMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private theorem det_splitTypeVMat_swap (c d : F × F) :
    (splitTypeVMat c.swap d.swap).det = (splitTypeVMat c d).det := by
  simp only [det_splitTypeVMat, Prod.fst_swap, Prod.snd_swap]; ring

private theorem isUnit_splitTypeVMat_swap_iff (c d : F × F) :
    IsUnit (splitTypeVMat c.swap d.swap) ↔ IsUnit (splitTypeVMat c d) := by
  simp only [isUnit_splitTypeVMat_iff_det_ne_zero, det_splitTypeVMat_swap]

/-- Conjugation action on $H$: $H(a^\sigma, b^\sigma, c^\sigma, d^\sigma) = T H(a, b, c, d) T$
(`fddaf2.tex:1183-1185`). -/
theorem splitTypeVHMat_swap {a b c d : F × F} (hc : IsUnit (splitTypeVMat c d)) :
    splitTypeVHMat a.swap b.swap c.swap d.swap =
      splitTypeVSwapMat * splitTypeVHMat a b c d * splitTypeVSwapMat := by
  have hdet : (splitTypeVMat c d).det ≠ 0 := (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hdet_swap : (splitTypeVMat c.swap d.swap).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c.swap d.swap).mp
      ((isUnit_splitTypeVMat_swap_iff c d).mpr hc)
  have hMcd : splitTypeVMat c.swap d.swap * splitTypeVSwapMat =
      splitTypeVSwapMat * splitTypeVMat c d :=
    (splitTypeVSwapMat_mul_splitTypeVMat c.swap d.swap).symm
  have hmul : splitTypeVMat c.swap d.swap *
      (splitTypeVSwapMat * splitTypeVHMat a b c d * splitTypeVSwapMat) =
      splitTypeVMat a.swap b.swap := by
    calc splitTypeVMat c.swap d.swap *
            (splitTypeVSwapMat * splitTypeVHMat a b c d * splitTypeVSwapMat)
        = splitTypeVSwapMat * (splitTypeVMat c d * splitTypeVHMat a b c d) *
            splitTypeVSwapMat := by
              simp only [← Matrix.mul_assoc]; rw [hMcd]
      _ = splitTypeVSwapMat * splitTypeVMat a b * splitTypeVSwapMat := by
            rw [splitTypeVHMat_def, ← Matrix.mul_assoc (splitTypeVMat c d),
              Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mul]
      _ = splitTypeVMat a.swap b.swap := by
            rw [Matrix.mul_assoc, ← splitTypeVSwapMat_mul_splitTypeVMat,
              ← Matrix.mul_assoc, splitTypeVSwapMat_mul_self, Matrix.one_mul]
  rw [splitTypeVHMat_def, ← hmul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet_swap.isUnit, Matrix.one_mul]

private theorem starCond_swap (x : F × F) : starCond x.swap ↔ starCond x := by
  simp only [starCond_def, Prod.fst_swap, Prod.snd_swap]; tauto

private theorem splitTypeVCond1_swap_iff (a b c d a' b' c' d' : F × F) :
    SplitTypeVCond1 a.swap b.swap c.swap d.swap a'.swap b'.swap c'.swap d'.swap ↔
      SplitTypeVCond1 a b c d a' b' c' d' := by
  refine ⟨fun ⟨t, ha, hb, hc, hd⟩ ↦ ⟨t, ?_, ?_, ?_, ?_⟩,
    fun ⟨t, ha, hb, hc, hd⟩ ↦ ⟨t, ha ▸ Prod.smul_swap _ _, hb ▸ Prod.smul_swap _ _,
      hc ▸ Prod.smul_swap _ _, hd ▸ Prod.smul_swap _ _⟩⟩
  · exact Prod.swap_inj.mp (ha.trans (Prod.smul_swap (t : F) a).symm)
  · exact Prod.swap_inj.mp (hb.trans (Prod.smul_swap (t : F) b).symm)
  · exact Prod.swap_inj.mp (hc.trans (Prod.smul_swap (t : F) c).symm)
  · exact Prod.swap_inj.mp (hd.trans (Prod.smul_swap (t : F) d).symm)

/-- Necessity Case (3) of Theorem 4.1 (`fddaf2.tex:1168-1190`): if $M_{c,d}^{-1} M_{a,b} =
M_{c',d'}^{-1} M_{a',b'}$ under condition $(\star)$ with $h_{21} \ne 0$ and $h_{12} = 0$,
then Condition `(i)` holds (reduced to Case (2) via conjugation by $T$). -/
theorem splitTypeV_necessity_case3
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (ha : starCond a) (hc_star : starCond c) (hd : starCond d)
    (ha' : starCond a') (hc'_star : starCond c') (hd' : starCond d')
    (hh21 : splitTypeVHMat a b c d 1 0 ≠ 0) (hh12 : splitTypeVHMat a b c d 0 1 = 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hH_swap : splitTypeVHMat a.swap b.swap c.swap d.swap =
      splitTypeVHMat a'.swap b'.swap c'.swap d'.swap := by
    rw [splitTypeVHMat_swap hc, splitTypeVHMat_swap hc', hH]
  have hh21_swap : splitTypeVHMat a.swap b.swap c.swap d.swap 1 0 = 0 := by
    rw [splitTypeVHMat_swap hc]
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using hh12
  have hh12_swap : splitTypeVHMat a.swap b.swap c.swap d.swap 0 1 ≠ 0 := by
    rw [splitTypeVHMat_swap hc]
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using hh21
  exact (splitTypeVCond1_swap_iff a b c d a' b' c' d').mp
    (splitTypeV_necessity_case2 hH_swap
      ((isUnit_splitTypeVMat_swap_iff c d).mpr hc)
      ((isUnit_splitTypeVMat_swap_iff c' d').mpr hc')
      ((starCond_swap a).mpr ha) ((starCond_swap c).mpr hc_star) ((starCond_swap d).mpr hd)
      ((starCond_swap a').mpr ha') ((starCond_swap c').mpr hc'_star) ((starCond_swap d').mpr hd')
      hh21_swap hh12_swap)

end NecessityCase3

end Papers.arxiv_2607_20932
