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
# Split Type V Necessity Case (4) and Symmetrical Condition (iv)

Formalization of Case (4) ($h_{21} = h_{12} = 0$) in the necessity proof of Theorem 4.1,
together with the symmetrical reformulation of condition `(iv)` (Propositions 4.6 and 4.7) in
`arXiv:2607.20932`, Section 4.

## Main declarations

- `splitTypeV_necessity_case4_I`: necessity of conditions `(i)`, `(ii)`, or `(iv)` when
  $h_{21} = h_{12} = 0$ and $c_1 c_2 d_1 d_2 \ne 0$ (Case `(4-I)`).
- `splitTypeV_necessity_case4`: necessity of one of conditions `(i)`–`(iv)` when
  $h_{21} = h_{12} = 0$ under condition $(\star)$ (Case (4) of Theorem 4.1).
- `SplitTypeVCond4Symm`, `splitTypeVCond4Symm_mul_eq`: symmetrical form `(Y)` of condition `(iv)`
  and the relation $l t_2 = m t_1$ (`fddaf2.tex:1599-1606`).
- `splitTypeVCond4_all_ne_zero`, `splitTypeVCond4Symm_all_ne_zero`: nonvanishing of all 16
  coordinates under either form of condition `(iv)` (Proposition 4.6).
- `splitTypeVCond4_iff_symm`: equivalence of the two forms of condition `(iv)` when all
  coordinates are nonzero (Proposition 4.7).

## Source correspondence

- `fddaf2.tex`, Section 4 (`Computation in the split algebra of
  type V`, lines 1192–1575 and 1615–1757): Case (4) of Theorem 4.1 and Propositions 4.6–4.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20932

section CaseFour

variable {F : Type*} [Field F]

private theorem eq_mul_of_ratio_eq {x y x' y' t : F}
    (hy : y ≠ 0) (hy' : y' ≠ 0) (hr : x / y = x' / y') (hy_eq : y' = t * y) : x' = t * x := by
  have h1 : x' = (x / y) * y' := by rw [hr]; exact (div_mul_cancel₀ _ hy').symm
  rw [h1, hy_eq]; field_simp [hy]

private theorem eq_mul_of_det_zero {x y u v l : F}
    (hv : v ≠ 0) (hdet : x * y - u * v = 0) (hy : y = l * v) : u = l * x := by
  have h1 : (u - l * x) * v = 0 := by linear_combination -hdet + x * hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hv)

private theorem cond1_elim {a b c d a' b' c' d' : F × F}
    (h : SplitTypeVCond1 a b c d a' b' c' d') :
    ∃ t : Fˣ, a' = (t : F) • a ∧ b' = (t : F) • b ∧ c' = (t : F) • c ∧ d' = (t : F) • d := by
  change ∃ t : Fˣ, _ at h; exact h

private theorem cond1_intro {a b c d a' b' c' d' : F × F}
    (h : ∃ t : Fˣ, a' = (t : F) • a ∧ b' = (t : F) • b ∧ c' = (t : F) • c ∧ d' = (t : F) • d) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  change ∃ t : Fˣ, _; exact h

private theorem cond2_elim {a b c d a' b' c' d' : F × F}
    (h : SplitTypeVCond2 a b c d a' b' c' d') :
    ∃ m : F, a = m • c ∧ b = m • d ∧ a' = m • c' ∧ b' = m • d' := by
  change ∃ m : F, _ at h; exact h

private theorem cond2_intro {a b c d a' b' c' d' : F × F}
    (h : ∃ m : F, a = m • c ∧ b = m • d ∧ a' = m • c' ∧ b' = m • d') :
    SplitTypeVCond2 a b c d a' b' c' d' := by
  change ∃ m : F, _; exact h

private theorem cond3_intro {a b c d a' b' c' d' : F × F}
    (h : b = 0 ∧ b' = 0 ∧ d = 0 ∧ d' = 0 ∧ ∃ t₁ t₂ : Fˣ,
      a'.1 = (t₁ : F) * a.1 ∧ c'.1 = (t₁ : F) * c.1 ∧
      a'.2 = (t₂ : F) * a.2 ∧ c'.2 = (t₂ : F) * c.2) :
    SplitTypeVCond3 a b c d a' b' c' d' := by
  change b = 0 ∧ _; exact h

private theorem cond4_elim {a b c d a' b' c' d' : F × F}
    (h : SplitTypeVCond4 a b c d a' b' c' d') :
    ∃ l l' t₁ t₂ : Fˣ,
      (a.2 = (l : F) * b.2 ∧ b.1 = (l : F) * a.1 ∧
        c.2 = (l : F) * d.2 ∧ d.1 = (l : F) * c.1) ∧
      (a'.2 = (l' : F) * b'.2 ∧ b'.1 = (l' : F) * a'.1 ∧
        c'.2 = (l' : F) * d'.2 ∧ d'.1 = (l' : F) * c'.1) ∧
      (a'.1 = (t₁ : F) * a.1 ∧ b'.2 = (t₁ : F) * b.2 ∧
        c'.1 = (t₁ : F) * c.1 ∧ d'.2 = (t₁ : F) * d.2) ∧
      (a'.2 = (t₂ : F) * a.2 ∧ b'.1 = (t₂ : F) * b.1 ∧
        c'.2 = (t₂ : F) * c.2 ∧ d'.1 = (t₂ : F) * d.1) := by
  change ∃ l l' t₁ t₂ : Fˣ, _ at h; exact h

private theorem cond4_intro {a b c d a' b' c' d' : F × F}
    (h : ∃ l l' t₁ t₂ : Fˣ,
      (a.2 = (l : F) * b.2 ∧ b.1 = (l : F) * a.1 ∧
        c.2 = (l : F) * d.2 ∧ d.1 = (l : F) * c.1) ∧
      (a'.2 = (l' : F) * b'.2 ∧ b'.1 = (l' : F) * a'.1 ∧
        c'.2 = (l' : F) * d'.2 ∧ d'.1 = (l' : F) * c'.1) ∧
      (a'.1 = (t₁ : F) * a.1 ∧ b'.2 = (t₁ : F) * b.2 ∧
        c'.1 = (t₁ : F) * c.1 ∧ d'.2 = (t₁ : F) * d.2) ∧
      (a'.2 = (t₂ : F) * a.2 ∧ b'.1 = (t₂ : F) * b.1 ∧
        c'.2 = (t₂ : F) * c.2 ∧ d'.1 = (t₂ : F) * d.1)) :
    SplitTypeVCond4 a b c d a' b' c' d' := by
  change ∃ l l' t₁ t₂ : Fˣ, _; exact h

private theorem splitTypeVCond1_symm {a b c d a' b' c' d' : F × F}
    (h : SplitTypeVCond1 a b c d a' b' c' d') :
    SplitTypeVCond1 a' b' c' d' a b c d := by
  obtain ⟨t, ha, hb, hc, hd⟩ := cond1_elim h
  exact cond1_intro ⟨t⁻¹, by rw [ha, ← mul_smul]; simp, by rw [hb, ← mul_smul]; simp,
    by rw [hc, ← mul_smul]; simp, by rw [hd, ← mul_smul]; simp⟩

private theorem splitTypeVCond2_symm {a b c d a' b' c' d' : F × F}
    (h : SplitTypeVCond2 a b c d a' b' c' d') :
    SplitTypeVCond2 a' b' c' d' a b c d := by
  obtain ⟨m, ha, hb, ha', hb'⟩ := cond2_elim h
  exact cond2_intro ⟨m, ha', hb', ha, hb⟩

private theorem splitTypeVCond4_symm {a b c d a' b' c' d' : F × F}
    (h : SplitTypeVCond4 a b c d a' b' c' d') :
    SplitTypeVCond4 a' b' c' d' a b c d := by
  obtain ⟨l, l', t₁, t₂, h1, h2, h3, h4⟩ := cond4_elim h
  refine cond4_intro ⟨l', l, t₁⁻¹, t₂⁻¹, h2, h1, ?_, ?_⟩
  · exact ⟨by rw [h3.1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₁.ne_zero],
      by rw [h3.2.1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₁.ne_zero],
      by rw [h3.2.2.1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₁.ne_zero],
      by rw [h3.2.2.2, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₁.ne_zero]⟩
  · exact ⟨by rw [h4.1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₂.ne_zero],
      by rw [h4.2.1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₂.ne_zero],
      by rw [h4.2.2.1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₂.ne_zero],
      by rw [h4.2.2.2, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ t₂.ne_zero]⟩

private theorem starCond_cd_cases {c d : F × F}
    (hc : IsUnit (splitTypeVMat c d)) (hc_star : starCond c) (hd : starCond d) :
    (c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ d.1 ≠ 0 ∧ d.2 ≠ 0) ∨
      (c.1 = 0 ∧ c.2 = 0 ∧ d.1 ≠ 0 ∧ d.2 ≠ 0) ∨
      (c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ d.1 = 0 ∧ d.2 = 0) := by
  rcases hc_star with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · exact Or.inl ⟨hc1, hc2, hd1, hd2⟩
    · exact Or.inr (Or.inr ⟨hc1, hc2, hd1, hd2⟩)
  · rcases hd with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
    · exact Or.inr (Or.inl ⟨hc1, hc2, hd1, hd2⟩)
    · exfalso
      apply (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
      simp [det_splitTypeVMat, hc1, hc2, hd1, hd2]

private theorem splitTypeVKMat_case4_I_formulas
    {a b c d : F × F} {l₁ l₂ : F}
    (hb1 : b.1 = l₁ * a.1) (hd1 : d.1 = l₁ * c.1)
    (hb2 : b.2 = l₂ * a.2) (hd2 : d.2 = l₂ * c.2) :
    (splitTypeVMat c d).det = (1 - 3 * l₁ * l₂ + l₁ ^ 2 * l₂ ^ 2) * c.1 ^ 2 * c.2 ^ 2 ∧
      splitTypeVKMat a b c d 0 0 =
        (1 - 3 * l₁ * l₂ + l₁ ^ 2 * l₂ ^ 2) * a.1 * c.1 * c.2 ^ 2 ∧
      splitTypeVKMat a b c d 1 1 =
        (1 - 3 * l₁ * l₂ + l₁ ^ 2 * l₂ ^ 2) * a.2 * c.1 ^ 2 * c.2 ∧
      splitTypeVKMat a b c d 0 2 =
        l₂ ^ 2 * (1 - l₁ * l₂) * c.2 ^ 2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 1 2 =
        -l₁ ^ 2 * l₂ * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 3 2 =
        -l₂ * (1 - l₁ * l₂) * c.1 * c.2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 1 3 =
        -l₁ ^ 2 * (1 - l₁ * l₂) * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) ∧
      splitTypeVKMat a b c d 2 3 =
        l₁ * (1 - l₁ * l₂) * c.1 * c.2 * (a.1 * c.2 - a.2 * c.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [det_splitTypeVMat, hd1, hd2]; ring
  · simp [hb1, hd1, hd2]; ring
  · simp [hd1, hb2, hd2]; ring
  · simp [hb1, hd1, hb2, hd2]; ring
  · simp [hb1, hd1, hb2, hd2]; ring
  · simp [hb1, hd1, hb2, hd2]; ring
  · simp [hb1, hd1, hb2, hd2]; ring
  · simp [hb1, hd1, hb2, hd2]; ring

private theorem splitTypeV_case4_I_1_1_ratios
    {a b c d : F × F} (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0)
    {l₁ l₂ : Fˣ}
    (hb1 : b.1 = (l₁ : F) * a.1) (hd1 : d.1 = (l₁ : F) * c.1)
    (hb2 : b.2 = (l₂ : F) * a.2) (hd2 : d.2 = (l₂ : F) * c.2)
    (hα : a.1 * c.2 - a.2 * c.1 ≠ 0)
    (hh24 : splitTypeVHMat a b c d 1 3 ≠ 0) :
    splitTypeVHMat a b c d 2 3 ≠ 0 ∧ splitTypeVHMat a b c d 3 2 ≠ 0 ∧
      1 - (l₁ : F) * (l₂ : F) ≠ 0 ∧
      splitTypeVKMat a b c d 3 2 / splitTypeVKMat a b c d 2 3 = -((l₂ : F) / (l₁ : F)) ∧
      splitTypeVKMat a b c d 0 2 / splitTypeVKMat a b c d 3 2 = -((l₂ : F) * (c.2 / c.1)) ∧
      splitTypeVKMat a b c d 1 3 / splitTypeVKMat a b c d 2 3 = -((l₁ : F) * (c.1 / c.2)) ∧
      splitTypeVKMat a b c d 0 2 / splitTypeVKMat a b c d 1 3 =
        -(((l₂ : F) / (l₁ : F)) ^ 2 * (c.2 / c.1) ^ 2) := by
  obtain ⟨_, _, _, hk13, _, hk43, hk24, hk34⟩ :=
    splitTypeVKMat_case4_I_formulas hb1 hd1 hb2 hd2
  have h1l : 1 - (l₁ : F) * (l₂ : F) ≠ 0 := by intro h0; apply hh24; simp [hk24, h0]
  have hdet_inv : ((splitTypeVMat c d).det)⁻¹ ≠ 0 := by intro hi; apply hh24; simp [hi]
  have hh34 : splitTypeVHMat a b c d 2 3 ≠ 0 := by
    intro h0; rw [splitTypeVHMat_apply, hk34] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hdet_inv h
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero l₁.ne_zero h1l) hc1) hc2) hα h
  have hh43 : splitTypeVHMat a b c d 3 2 ≠ 0 := by
    intro h0; rw [splitTypeVHMat_apply, hk43] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hdet_inv h
    · exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr l₂.ne_zero) h1l) hc1) hc2) hα h
  have hC : (1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1) ≠ 0 := mul_ne_zero h1l hα
  refine ⟨hh34, hh43, h1l, ?_, ?_, ?_, ?_⟩
  · rw [hk43, hk34]
    calc _ = (-(l₂ : F) * c.1 * c.2 * ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) /
          ((l₁ : F) * c.1 * c.2 * ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) := by ring
      _ = (-(l₂ : F) * c.1 * c.2) / ((l₁ : F) * c.1 * c.2) := mul_div_mul_right _ _ hC
      _ = -((l₂ : F) / (l₁ : F)) := by field_simp
  · rw [hk13, hk43]
    calc _ = ((l₂ : F) ^ 2 * c.2 ^ 2 * ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) /
          (-(l₂ : F) * c.1 * c.2 * ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) := by ring
      _ = ((l₂ : F) ^ 2 * c.2 ^ 2) / (-(l₂ : F) * c.1 * c.2) := mul_div_mul_right _ _ hC
      _ = -((l₂ : F) * (c.2 / c.1)) := by field_simp
  · rw [hk24, hk34]
    calc _ = (-(l₁ : F) ^ 2 * c.1 ^ 2 * ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) /
          ((l₁ : F) * c.1 * c.2 * ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) := by ring
      _ = (-(l₁ : F) ^ 2 * c.1 ^ 2) / ((l₁ : F) * c.1 * c.2) := mul_div_mul_right _ _ hC
      _ = -((l₁ : F) * (c.1 / c.2)) := by field_simp
  · rw [hk13, hk24]
    calc _ = ((l₂ : F) ^ 2 * c.2 ^ 2 * ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) /
          (-(l₁ : F) ^ 2 * c.1 ^ 2 *
            ((1 - (l₁ : F) * (l₂ : F)) * (a.1 * c.2 - a.2 * c.1))) := by ring
      _ = ((l₂ : F) ^ 2 * c.2 ^ 2) / (-(l₁ : F) ^ 2 * c.1 ^ 2) := mul_div_mul_right _ _ hC
      _ = -(((l₂ : F) / (l₁ : F)) ^ 2 * (c.2 / c.1) ^ 2) := by field_simp

private theorem splitTypeV_case4_I_1_1_pos
    {a b c d a' b' c' d' : F × F}
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hc'1 : c'.1 ≠ 0) (hc'2 : c'.2 ≠ 0)
    {l₁ l₂ l'₁ l'₂ : Fˣ}
    (hb1 : b.1 = (l₁ : F) * a.1) (hd1 : d.1 = (l₁ : F) * c.1)
    (hb2 : b.2 = (l₂ : F) * a.2) (hd2 : d.2 = (l₂ : F) * c.2)
    (hb'1 : b'.1 = (l'₁ : F) * a'.1) (hd'1 : d'.1 = (l'₁ : F) * c'.1)
    (hb'2 : b'.2 = (l'₂ : F) * a'.2) (hd'2 : d'.2 = (l'₂ : F) * c'.2)
    (heq40 : a.1 / c.1 = a'.1 / c'.1) (heq41 : a.2 / c.2 = a'.2 / c'.2)
    (heq43 : (l₂ : F) * (c.2 / c.1) = (l'₂ : F) * (c'.2 / c'.1))
    (heq44 : (l₁ : F) * (c.1 / c.2) = (l'₁ : F) * (c'.1 / c'.2))
    (heq45 : c.2 / c.1 = c'.2 / c'.1) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hl2 : (l₂ : F) = (l'₂ : F) := by
    rw [heq45] at heq43; exact mul_right_cancel₀ (div_ne_zero hc'2 hc'1) heq43
  have hl1 : (l₁ : F) = (l'₁ : F) := by
    have h45_inv : c.1 / c.2 = c'.1 / c'.2 := by simpa [inv_div] using congrArg Inv.inv heq45
    rw [h45_inv] at heq44; exact mul_right_cancel₀ (div_ne_zero hc'1 hc'2) heq44
  let t : Fˣ := Units.mk0 (c'.1 / c.1) (div_ne_zero hc'1 hc1)
  have ht_c1 : c'.1 = (t : F) * c.1 := (div_mul_cancel₀ _ hc1).symm
  have ht_c2 : c'.2 = (t : F) * c.2 := eq_mul_of_ratio_eq hc1 hc'1 heq45 ht_c1
  have ht_a1 : a'.1 = (t : F) * a.1 := eq_mul_of_ratio_eq hc1 hc'1 heq40 ht_c1
  have ht_a2 : a'.2 = (t : F) * a.2 := eq_mul_of_ratio_eq hc2 hc'2 heq41 ht_c2
  refine cond1_intro ⟨t, by ext <;> simp [ht_a1, ht_a2],
    by ext <;> simp [hb'1, hb'2, ← hl1, ← hl2, ht_a1, ht_a2, hb1, hb2] <;> ring,
    by ext <;> simp [ht_c1, ht_c2],
    by ext <;> simp [hd'1, hd'2, ← hl1, ← hl2, ht_c1, ht_c2, hd1, hd2] <;> ring⟩

private theorem splitTypeV_case4_I_1_1
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hc'1 : c'.1 ≠ 0) (hc'2 : c'.2 ≠ 0)
    {l₁ l₂ l'₁ l'₂ : Fˣ}
    (hb1 : b.1 = (l₁ : F) * a.1) (hd1 : d.1 = (l₁ : F) * c.1)
    (hb2 : b.2 = (l₂ : F) * a.2) (hd2 : d.2 = (l₂ : F) * c.2)
    (hb'1 : b'.1 = (l'₁ : F) * a'.1) (hd'1 : d'.1 = (l'₁ : F) * c'.1)
    (hb'2 : b'.2 = (l'₂ : F) * a'.2) (hd'2 : d'.2 = (l'₂ : F) * c'.2)
    (hα : a.1 * c.2 - a.2 * c.1 ≠ 0) (hα' : a'.1 * c'.2 - a'.2 * c'.1 ≠ 0)
    (heq37 : (l₂ : F)⁻¹ - (l₁ : F) = (l'₂ : F)⁻¹ - (l'₁ : F))
    (heq40 : a.1 / c.1 = a'.1 / c'.1) (heq41 : a.2 / c.2 = a'.2 / c'.2)
    (hh24 : splitTypeVHMat a b c d 1 3 ≠ 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  obtain ⟨hh34, hh43, _, hr1, hr2, hr3, hr4⟩ :=
    splitTypeV_case4_I_1_1_ratios hc1 hc2 hb1 hd1 hb2 hd2 hα hh24
  obtain ⟨_, _, h1l', hr1', hr2', hr3', hr4'⟩ :=
    splitTypeV_case4_I_1_1_ratios hc'1 hc'2 hb'1 hd'1 hb'2 hd'2 hα' (hH ▸ hh24)
  have heq39 : (l₂ : F) / (l₁ : F) = (l'₂ : F) / (l'₁ : F) := by
    have hdiv : splitTypeVKMat a b c d 3 2 / splitTypeVKMat a b c d 2 3 =
        splitTypeVKMat a' b' c' d' 3 2 / splitTypeVKMat a' b' c' d' 2 3 := by
      rw [← splitTypeVHMat_entry_div_eq a b c d 3 2 2 3 hh34,
        ← splitTypeVHMat_entry_div_eq a' b' c' d' 3 2 2 3 (hH ▸ hh34), hH]
    rw [hr1, hr1'] at hdiv; exact neg_inj.mp hdiv
  have heq43 : (l₂ : F) * (c.2 / c.1) = (l'₂ : F) * (c'.2 / c'.1) := by
    have hdiv : splitTypeVKMat a b c d 0 2 / splitTypeVKMat a b c d 3 2 =
        splitTypeVKMat a' b' c' d' 0 2 / splitTypeVKMat a' b' c' d' 3 2 := by
      rw [← splitTypeVHMat_entry_div_eq a b c d 0 2 3 2 hh43,
        ← splitTypeVHMat_entry_div_eq a' b' c' d' 0 2 3 2 (hH ▸ hh43), hH]
    rw [hr2, hr2'] at hdiv; exact neg_inj.mp hdiv
  have heq44 : (l₁ : F) * (c.1 / c.2) = (l'₁ : F) * (c'.1 / c'.2) := by
    have hdiv : splitTypeVKMat a b c d 1 3 / splitTypeVKMat a b c d 2 3 =
        splitTypeVKMat a' b' c' d' 1 3 / splitTypeVKMat a' b' c' d' 2 3 := by
      rw [← splitTypeVHMat_entry_div_eq a b c d 1 3 2 3 hh34,
        ← splitTypeVHMat_entry_div_eq a' b' c' d' 1 3 2 3 (hH ▸ hh34), hH]
    rw [hr3, hr3'] at hdiv; exact neg_inj.mp hdiv
  have heq42_sq : (c.2 / c.1) ^ 2 = (c'.2 / c'.1) ^ 2 := by
    have hdiv : splitTypeVKMat a b c d 0 2 / splitTypeVKMat a b c d 1 3 =
        splitTypeVKMat a' b' c' d' 0 2 / splitTypeVKMat a' b' c' d' 1 3 := by
      rw [← splitTypeVHMat_entry_div_eq a b c d 0 2 1 3 hh24,
        ← splitTypeVHMat_entry_div_eq a' b' c' d' 0 2 1 3 (hH ▸ hh24), hH]
    rw [hr4, hr4'] at hdiv
    have h2 := neg_inj.mp hdiv
    rw [heq39] at h2
    exact mul_left_cancel₀ (pow_ne_zero 2 (div_ne_zero l'₂.ne_zero l'₁.ne_zero)) h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq42_sq with heq45 | heq46
  · exact splitTypeV_case4_I_1_1_pos hc1 hc2 hc'1 hc'2 hb1 hd1 hb2 hd2 hb'1 hd'1 hb'2 hd'2
      heq40 heq41 heq43 heq44 heq45
  · by_cases htwo : (2 : F) = 0
    · have heq45 : c.2 / c.1 = c'.2 / c'.1 := by
        calc c.2 / c.1 = -(c'.2 / c'.1) + (2 : F) * (c'.2 / c'.1) := by rw [heq46, htwo]; ring
          _ = c'.2 / c'.1 := by ring
      exact splitTypeV_case4_I_1_1_pos hc1 hc2 hc'1 hc'2 hb1 hd1 hb2 hd2 hb'1 hd'1 hb'2 hd'2
        heq40 heq41 heq43 heq44 heq45
    · exfalso
      have hl2_neg : (l₂ : F) = -(l'₂ : F) := by
        rw [heq46, mul_neg] at heq43
        have : (l₂ : F) * (c'.2 / c'.1) = -(l'₂ : F) * (c'.2 / c'.1) := by linear_combination -heq43
        exact mul_right_cancel₀ (div_ne_zero hc'2 hc'1) this
      have hl1_neg : (l₁ : F) = -(l'₁ : F) := by
        have h46_inv : c.1 / c.2 = -(c'.1 / c'.2) := by
          simpa [inv_div, inv_neg] using congrArg Inv.inv heq46
        rw [h46_inv, mul_neg] at heq44
        have : (l₁ : F) * (c'.1 / c'.2) = -(l'₁ : F) * (c'.1 / c'.2) := by linear_combination -heq44
        exact mul_right_cancel₀ (div_ne_zero hc'1 hc'2) this
      rw [hl2_neg, hl1_neg, inv_neg] at heq37
      have hsub0 : (l'₂ : F)⁻¹ - (l'₁ : F) = 0 :=
        (mul_eq_zero.mp (by linear_combination -heq37 : (2 : F) * _ = 0)).resolve_left htwo
      apply h1l'
      have : (l'₂ : F) * ((l'₂ : F)⁻¹ - (l'₁ : F)) = 0 := by rw [hsub0, mul_zero]
      rw [mul_sub, mul_inv_cancel₀ l'₂.ne_zero] at this
      linear_combination this

private theorem splitTypeV_case4_I_1_2_h23
    {a b c d : F × F} (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0)
    {l₁ l₂ : Fˣ}
    (hb1 : b.1 = (l₁ : F) * a.1) (hd1 : d.1 = (l₁ : F) * c.1)
    (hb2 : b.2 = (l₂ : F) * a.2) (hd2 : d.2 = (l₂ : F) * c.2)
    (hα : a.1 * c.2 - a.2 * c.1 ≠ 0)
    (hh23 : splitTypeVHMat a b c d 1 2 ≠ 0)
    (hh24 : splitTypeVHMat a b c d 1 3 = 0) :
    (l₁ : F) * (l₂ : F) = 1 ∧
      splitTypeVHMat a b c d 1 2 = (l₁ : F) * (c.1 / c.2) * (a.1 / c.1 - a.2 / c.2) := by
  obtain ⟨hdet, _, _, _, hk23, _, hk24, _⟩ :=
    splitTypeVKMat_case4_I_formulas hb1 hd1 hb2 hd2
  have hdet_ne : (splitTypeVMat c d).det ≠ 0 := by intro h0; apply hh23; simp [h0]
  have h1l : (l₁ : F) * (l₂ : F) = 1 := by
    rw [splitTypeVHMat_apply, hk24] at hh24
    have h0 := (mul_eq_zero.mp hh24).resolve_left (inv_ne_zero hdet_ne)
    have hfac : (1 - (l₁ : F) * (l₂ : F)) *
        (-l₁ ^ 2 * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1)) = 0 := by linear_combination h0
    have h1 := (mul_eq_zero.mp hfac).resolve_right
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 l₁.ne_zero))
        (pow_ne_zero 2 hc1)) hα)
    linear_combination -h1
  refine ⟨h1l, ?_⟩
  have hdet_s : (splitTypeVMat c d).det = -c.1 ^ 2 * c.2 ^ 2 := by
    calc (splitTypeVMat c d).det
        = (1 - 3 * ((l₁ : F) * (l₂ : F)) + ((l₁ : F) * (l₂ : F)) ^ 2) * c.1 ^ 2 * c.2 ^ 2 := by
            rw [hdet]; ring
      _ = -c.1 ^ 2 * c.2 ^ 2 := by rw [h1l]; ring
  rw [splitTypeVHMat_apply, hdet_s, hk23]
  have hk23' : -l₁ ^ 2 * l₂ * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) =
      -(l₁ : F) * ((l₁ : F) * (l₂ : F)) * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) := by ring
  rw [hk23', h1l]; field_simp [hc1, hc2]

private theorem splitTypeV_case4_I_1_2
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hc'1 : c'.1 ≠ 0) (hc'2 : c'.2 ≠ 0)
    {l₁ l₂ l'₁ l'₂ : Fˣ}
    (hb1 : b.1 = (l₁ : F) * a.1) (hd1 : d.1 = (l₁ : F) * c.1)
    (hb2 : b.2 = (l₂ : F) * a.2) (hd2 : d.2 = (l₂ : F) * c.2)
    (hb'1 : b'.1 = (l'₁ : F) * a'.1) (hd'1 : d'.1 = (l'₁ : F) * c'.1)
    (hb'2 : b'.2 = (l'₂ : F) * a'.2) (hd'2 : d'.2 = (l'₂ : F) * c'.2)
    (hα : a.1 * c.2 - a.2 * c.1 ≠ 0) (hα' : a'.1 * c'.2 - a'.2 * c'.1 ≠ 0)
    (heq40 : a.1 / c.1 = a'.1 / c'.1) (heq41 : a.2 / c.2 = a'.2 / c'.2)
    (hh23 : splitTypeVHMat a b c d 1 2 ≠ 0)
    (hh24 : splitTypeVHMat a b c d 1 3 = 0) :
    SplitTypeVCond4 a b c d a' b' c' d' := by
  obtain ⟨h1l, hh23_expr⟩ :=
    splitTypeV_case4_I_1_2_h23 hc1 hc2 hb1 hd1 hb2 hd2 hα hh23 hh24
  obtain ⟨h1l', hh'23_expr⟩ :=
    splitTypeV_case4_I_1_2_h23 hc'1 hc'2 hb'1 hd'1 hb'2 hd'2 hα' (hH ▸ hh23) (hH ▸ hh24)
  have hdiff_ne : a.1 / c.1 - a.2 / c.2 ≠ 0 := by
    intro h0; apply hh23; rw [hh23_expr, h0, mul_zero]
  have hl_ratio : (l₁ : F) * (c.1 / c.2) = (l'₁ : F) * (c'.1 / c'.2) := by
    have h23_eq : (l₁ : F) * (c.1 / c.2) * (a.1 / c.1 - a.2 / c.2) =
        (l'₁ : F) * (c'.1 / c'.2) * (a'.1 / c'.1 - a'.2 / c'.2) := by
      rw [← hh23_expr, ← hh'23_expr, hH]
    rw [← heq40, ← heq41] at h23_eq
    exact mul_right_cancel₀ hdiff_ne h23_eq
  let t₁ : Fˣ := Units.mk0 (c'.1 / c.1) (div_ne_zero hc'1 hc1)
  let t₂ : Fˣ := Units.mk0 (c'.2 / c.2) (div_ne_zero hc'2 hc2)
  have ht1_c1 : c'.1 = (t₁ : F) * c.1 := (div_mul_cancel₀ _ hc1).symm
  have ht2_c2 : c'.2 = (t₂ : F) * c.2 := (div_mul_cancel₀ _ hc2).symm
  have ht1_a1 : a'.1 = (t₁ : F) * a.1 := eq_mul_of_ratio_eq hc1 hc'1 heq40 ht1_c1
  have ht2_a2 : a'.2 = (t₂ : F) * a.2 := eq_mul_of_ratio_eq hc2 hc'2 heq41 ht2_c2
  have hlt : (l₁ : F) * (t₂ : F) = (l'₁ : F) * (t₁ : F) := by
    have h1 := congrArg (· * (c.2 * c'.2)) hl_ratio
    have hl_lhs : (l₁ : F) * (c.1 / c.2) * (c.2 * c'.2) = (l₁ : F) * c'.2 * c.1 := by
      field_simp [hc2]
    have hl_rhs : (l'₁ : F) * (c'.1 / c'.2) * (c.2 * c'.2) = (l'₁ : F) * c'.1 * c.2 := by
      field_simp [hc'2]
    rw [hl_lhs, hl_rhs, ht2_c2, ht1_c1] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination h1 : ((l₁ : F) * (t₂ : F) - _) * (c.1 * c.2) = 0)).resolve_right
      (mul_ne_zero hc1 hc2))
  have ha2_l1 : a.2 = (l₁ : F) * b.2 := by rw [hb2, ← mul_assoc, h1l, one_mul]
  have hc2_l1 : c.2 = (l₁ : F) * d.2 := by rw [hd2, ← mul_assoc, h1l, one_mul]
  have ha'2_l'1 : a'.2 = (l'₁ : F) * b'.2 := by rw [hb'2, ← mul_assoc, h1l', one_mul]
  have hc'2_l'1 : c'.2 = (l'₁ : F) * d'.2 := by rw [hd'2, ← mul_assoc, h1l', one_mul]
  have ht1_d2 : d'.2 = (t₁ : F) * d.2 := by
    apply mul_left_cancel₀ l'₁.ne_zero
    calc (l'₁ : F) * d'.2 = c'.2 := hc'2_l'1.symm
      _ = ((l₁ : F) * (t₂ : F)) * d.2 := by rw [ht2_c2, hc2_l1]; ring
      _ = (l'₁ : F) * ((t₁ : F) * d.2) := by rw [hlt]; ring
  have ht1_b2 : b'.2 = (t₁ : F) * b.2 := by
    apply mul_left_cancel₀ l'₁.ne_zero
    calc (l'₁ : F) * b'.2 = a'.2 := ha'2_l'1.symm
      _ = ((l₁ : F) * (t₂ : F)) * b.2 := by rw [ht2_a2, ha2_l1]; ring
      _ = (l'₁ : F) * ((t₁ : F) * b.2) := by rw [hlt]; ring
  refine cond4_intro ⟨l₁, l'₁, t₁, t₂,
    ⟨ha2_l1, hb1, hc2_l1, hd1⟩, ⟨ha'2_l'1, hb'1, hc'2_l'1, hd'1⟩,
    ⟨ht1_a1, ht1_b2, ht1_c1, ht1_d2⟩,
    ⟨ht2_a2, by rw [hb'1, ht1_a1, ← mul_assoc, ← hlt, hb1]; ring,
      ht2_c2, by rw [hd'1, ht1_c1, ← mul_assoc, ← hlt, hd1]; ring⟩⟩

/-- Case `(4-I)` of Theorem 4.1 necessity (`fddaf2.tex:1210-1415`): when $h_{21} = h_{12} = 0$ and
$c_1 c_2 d_1 d_2 \ne 0$, one of conditions `(i)`, `(ii)`, or `(iv)` holds. -/
theorem splitTypeV_necessity_case4_I
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hc'_star : starCond c') (hd' : starCond d')
    (hh21 : splitTypeVHMat a b c d 1 0 = 0) (hh12 : splitTypeVHMat a b c d 0 1 = 0)
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hd1 : d.1 ≠ 0) (hd2 : d.2 ≠ 0) :
    SplitTypeVCond1 a b c d a' b' c' d' ∨
      SplitTypeVCond2 a b c d a' b' c' d' ∨
      SplitTypeVCond4 a b c d a' b' c' d' := by
  have hk21 : splitTypeVKMat a b c d 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 1 0).mp hh21
  have hk12 : splitTypeVKMat a b c d 0 1 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 0 1).mp hh12
  have ha1d1 : a.1 * d.1 - b.1 * c.1 = 0 := by
    by_contra hne; exact ((k21_ne_zero_iff a b c d).mpr ⟨hne, hd1⟩) hk21
  have ha2d2 : a.2 * d.2 - b.2 * c.2 = 0 := by
    by_contra hne; exact ((k12_ne_zero_iff a b c d).mpr ⟨hne, hd2⟩) hk12
  let l₁ : Fˣ := Units.mk0 (d.1 / c.1) (div_ne_zero hd1 hc1)
  let l₂ : Fˣ := Units.mk0 (d.2 / c.2) (div_ne_zero hd2 hc2)
  have hd1_eq : d.1 = (l₁ : F) * c.1 := (div_mul_cancel₀ _ hc1).symm
  have hd2_eq : d.2 = (l₂ : F) * c.2 := (div_mul_cancel₀ _ hc2).symm
  have hb1_eq : b.1 = (l₁ : F) * a.1 := eq_mul_of_det_zero hc1 ha1d1 hd1_eq
  have hb2_eq : b.2 = (l₂ : F) * a.2 := eq_mul_of_det_zero hc2 ha2d2 hd2_eq
  obtain ⟨hdet, hk00, hk11, _, hk12_f, _, hk13, _⟩ :=
    splitTypeVKMat_case4_I_formulas hb1_eq hd1_eq hb2_eq hd2_eq
  have hdet_ne : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hΔ_ne : 1 - 3 * (l₁ : F) * (l₂ : F) + (l₁ : F) ^ 2 * (l₂ : F) ^ 2 ≠ 0 := by
    intro h0; apply hdet_ne; simp [hdet, h0]
  by_cases hh23 : splitTypeVHMat a b c d 1 2 = 0
  · right; left
    have hk23_zero : splitTypeVKMat a b c d 1 2 = 0 :=
      (splitTypeVHMat_entry_eq_zero_iff hc a b 1 2).mp hh23
    rw [hk12_f] at hk23_zero
    have hα_zero : c.2 * a.1 - a.2 * c.1 = 0 := by
      have h0 := (mul_eq_zero.mp hk23_zero).resolve_left
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 l₁.ne_zero)) l₂.ne_zero)
          (pow_ne_zero 2 hc1))
      linear_combination h0
    let m : F := a.1 / c.1
    have ha1_m : a.1 = m * c.1 := (div_mul_cancel₀ _ hc1).symm
    have ha2_m : a.2 = m * c.2 := eq_mul_of_det_zero hc1 hα_zero ha1_m
    have hb1_m : b.1 = m * d.1 := by rw [hb1_eq, ha1_m, hd1_eq]; ring
    have hb2_m : b.2 = m * d.2 := by rw [hb2_eq, ha2_m, hd2_eq]; ring
    have hMab : splitTypeVMat a b = m • splitTypeVMat c d := by
      rw [← splitTypeVMat_smul]; congr 1 <;> ext <;> simp [ha1_m, ha2_m, hb1_m, hb2_m]
    have hH'_eq : splitTypeVHMat a' b' c' d' = m • 1 := by
      rw [← hH, splitTypeVHMat_def, hMab, mul_smul_comm, Matrix.nonsing_inv_mul _ hdet_ne.isUnit]
    have hdet'_ne : (splitTypeVMat c' d').det ≠ 0 :=
      (isUnit_splitTypeVMat_iff_det_ne_zero c' d').mp hc'
    have hMab' : splitTypeVMat a' b' = m • splitTypeVMat c' d' := by
      calc splitTypeVMat a' b'
          = splitTypeVMat c' d' * splitTypeVHMat a' b' c' d' := by
              rw [splitTypeVHMat_def, ← Matrix.mul_assoc,
                Matrix.mul_nonsing_inv _ hdet'_ne.isUnit, Matrix.one_mul]
        _ = m • splitTypeVMat c' d' := by rw [hH'_eq, Matrix.mul_smul, Matrix.mul_one]
    refine cond2_intro ⟨m, ?_, ?_, ?_, ?_⟩
    · ext <;> simp [ha1_m, ha2_m]
    · ext <;> simp [hb1_m, hb2_m]
    · ext
      · simpa using congrFun (congrFun hMab' 0) 0
      · simpa using congrFun (congrFun hMab' 1) 1
    · ext
      · simpa using congrFun (congrFun hMab' 1) 2
      · simpa using congrFun (congrFun hMab' 0) 3
  · have hk23_ne : splitTypeVKMat a b c d 1 2 ≠ 0 :=
      (splitTypeVHMat_entry_ne_zero_iff hc a b 1 2).mp hh23
    have hα_ne : a.1 * c.2 - a.2 * c.1 ≠ 0 := by
      intro h0; apply hk23_ne; simp [hk12_f, h0]
    obtain ⟨hc'1, hc'2, hd'1, hd'2⟩ : c'.1 ≠ 0 ∧ c'.2 ≠ 0 ∧ d'.1 ≠ 0 ∧ d'.2 ≠ 0 := by
      rcases starCond_cd_cases hc' hc'_star hd' with
        hI' | ⟨hc0, _, hd0, _⟩ | ⟨hc01, hc02, hd01, hd02⟩
      · exact hI'
      · exact absurd (h21_eq_zero_c'_zero_imp_h23_zero hH hc' hh21 hc0 hd0) hh23
      · exact absurd (h21_eq_zero_d'_zero_imp_h23_zero hH hc hc' hh21 hd1 hc01 hc02 hd01 hd02) hh23
    have hk'21 : splitTypeVKMat a' b' c' d' 1 0 = 0 :=
      (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 0).mp (hH ▸ hh21)
    have hk'12 : splitTypeVKMat a' b' c' d' 0 1 = 0 :=
      (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 0 1).mp (hH ▸ hh12)
    have ha'1d'1 : a'.1 * d'.1 - b'.1 * c'.1 = 0 := by
      by_contra hne; exact ((k21_ne_zero_iff a' b' c' d').mpr ⟨hne, hd'1⟩) hk'21
    have ha'2d'2 : a'.2 * d'.2 - b'.2 * c'.2 = 0 := by
      by_contra hne; exact ((k12_ne_zero_iff a' b' c' d').mpr ⟨hne, hd'2⟩) hk'12
    let l'₁ : Fˣ := Units.mk0 (d'.1 / c'.1) (div_ne_zero hd'1 hc'1)
    let l'₂ : Fˣ := Units.mk0 (d'.2 / c'.2) (div_ne_zero hd'2 hc'2)
    have hd'1_eq : d'.1 = (l'₁ : F) * c'.1 := (div_mul_cancel₀ _ hc'1).symm
    have hd'2_eq : d'.2 = (l'₂ : F) * c'.2 := (div_mul_cancel₀ _ hc'2).symm
    have hb'1_eq : b'.1 = (l'₁ : F) * a'.1 := eq_mul_of_det_zero hc'1 ha'1d'1 hd'1_eq
    have hb'2_eq : b'.2 = (l'₂ : F) * a'.2 := eq_mul_of_det_zero hc'2 ha'2d'2 hd'2_eq
    obtain ⟨hdet', hk'00, hk'11, _, hk'12_f, _, hk'13, _⟩ :=
      splitTypeVKMat_case4_I_formulas hb'1_eq hd'1_eq hb'2_eq hd'2_eq
    have hdet'_ne : (splitTypeVMat c' d').det ≠ 0 :=
      (isUnit_splitTypeVMat_iff_det_ne_zero c' d').mp hc'
    have hΔ'_ne : 1 - 3 * (l'₁ : F) * (l'₂ : F) + (l'₁ : F) ^ 2 * (l'₂ : F) ^ 2 ≠ 0 := by
      intro h0; apply hdet'_ne; simp [hdet', h0]
    have hk'23_ne : splitTypeVKMat a' b' c' d' 1 2 ≠ 0 :=
      (splitTypeVHMat_entry_ne_zero_iff hc' a' b' 1 2).mp (hH ▸ hh23)
    have hα'_ne : a'.1 * c'.2 - a'.2 * c'.1 ≠ 0 := by
      intro h0; apply hk'23_ne; simp [hk'12_f, h0]
    have heq40 : a.1 / c.1 = a'.1 / c'.1 := by
      have hh00 : splitTypeVHMat a b c d 0 0 = a.1 / c.1 := by
        rw [splitTypeVHMat_apply, hdet, hk00]; field_simp
      have hh'00 : splitTypeVHMat a' b' c' d' 0 0 = a'.1 / c'.1 := by
        rw [splitTypeVHMat_apply, hdet', hk'00]; field_simp
      rw [← hh00, ← hh'00, hH]
    have heq41 : a.2 / c.2 = a'.2 / c'.2 := by
      have hh11 : splitTypeVHMat a b c d 1 1 = a.2 / c.2 := by
        rw [splitTypeVHMat_apply, hdet, hk11]; field_simp
      have hh'11 : splitTypeVHMat a' b' c' d' 1 1 = a'.2 / c'.2 := by
        rw [splitTypeVHMat_apply, hdet', hk'11]; field_simp
      rw [← hh11, ← hh'11, hH]
    have heq37 : (l₂ : F)⁻¹ - (l₁ : F) = (l'₂ : F)⁻¹ - (l'₁ : F) := by
      have hdiv : splitTypeVKMat a b c d 1 3 / splitTypeVKMat a b c d 1 2 =
          splitTypeVKMat a' b' c' d' 1 3 / splitTypeVKMat a' b' c' d' 1 2 := by
        rw [← splitTypeVHMat_entry_div_eq a b c d 1 3 1 2 hh23,
          ← splitTypeVHMat_entry_div_eq a' b' c' d' 1 3 1 2 (hH ▸ hh23), hH]
      rw [hk13, hk12_f, hk'13, hk'12_f] at hdiv
      have hl_lhs : -l₁ ^ 2 * (1 - l₁ * l₂) * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) /
          (-l₁ ^ 2 * l₂ * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1)) = (l₂ : F)⁻¹ - (l₁ : F) := by
        have hC : -((l₁ : F) ^ 2) * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 l₁.ne_zero))
            (pow_ne_zero 2 hc1)) hα_ne
        calc _ = ((1 - (l₁ : F) * (l₂ : F)) *
                (-((l₁ : F) ^ 2) * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1))) /
              ((l₂ : F) * (-((l₁ : F) ^ 2) * c.1 ^ 2 * (a.1 * c.2 - a.2 * c.1))) := by ring
          _ = (1 - (l₁ : F) * (l₂ : F)) / (l₂ : F) := mul_div_mul_right _ _ hC
          _ = (l₂ : F)⁻¹ - (l₁ : F) := by field_simp
      have hl_rhs : -l'₁ ^ 2 * (1 - l'₁ * l'₂) * c'.1 ^ 2 * (a'.1 * c'.2 - a'.2 * c'.1) /
          (-l'₁ ^ 2 * l'₂ * c'.1 ^ 2 * (a'.1 * c'.2 - a'.2 * c'.1)) =
          (l'₂ : F)⁻¹ - (l'₁ : F) := by
        have hC : -((l'₁ : F) ^ 2) * c'.1 ^ 2 * (a'.1 * c'.2 - a'.2 * c'.1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 l'₁.ne_zero))
            (pow_ne_zero 2 hc'1)) hα'_ne
        calc _ = ((1 - (l'₁ : F) * (l'₂ : F)) *
                (-((l'₁ : F) ^ 2) * c'.1 ^ 2 * (a'.1 * c'.2 - a'.2 * c'.1))) /
              ((l'₂ : F) * (-((l'₁ : F) ^ 2) * c'.1 ^ 2 * (a'.1 * c'.2 - a'.2 * c'.1))) := by ring
          _ = (1 - (l'₁ : F) * (l'₂ : F)) / (l'₂ : F) := mul_div_mul_right _ _ hC
          _ = (l'₂ : F)⁻¹ - (l'₁ : F) := by field_simp
      rwa [hl_lhs, hl_rhs] at hdiv
    by_cases hh24 : splitTypeVHMat a b c d 1 3 = 0
    · right; right
      exact splitTypeV_case4_I_1_2 hH hc1 hc2 hc'1 hc'2 hb1_eq hd1_eq hb2_eq hd2_eq
        hb'1_eq hd'1_eq hb'2_eq hd'2_eq hα_ne hα'_ne heq40 heq41 hh23 hh24
    · left
      exact splitTypeV_case4_I_1_1 hH hc1 hc2 hc'1 hc'2 hb1_eq hd1_eq hb2_eq hd2_eq
        hb'1_eq hd'1_eq hb'2_eq hd'2_eq hα_ne hα'_ne heq37 heq40 heq41 hh24

private theorem splitTypeVHMat_formula_47
    {a b c d : F × F}
    (hc : IsUnit (splitTypeVMat c d))
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hd1 : d.1 = 0) (hd2 : d.2 = 0) (i j : Fin 4) :
    splitTypeVHMat a b c d i j =
      match i, j with
      | 0, 0 => a.1 / c.1
      | 0, 3 => b.2 / c.1
      | 1, 1 => a.2 / c.2
      | 1, 2 => b.1 / c.2
      | 2, 1 => b.2 / c.1
      | 2, 2 => a.1 / c.1
      | 2, 3 => b.1 / c.1
      | 3, 0 => b.1 / c.2
      | 3, 2 => b.2 / c.2
      | 3, 3 => a.2 / c.2
      | _, _ => 0 := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  let H₀ : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of fun r s ↦
      match r, s with
      | 0, 0 => a.1 / c.1
      | 0, 3 => b.2 / c.1
      | 1, 1 => a.2 / c.2
      | 1, 2 => b.1 / c.2
      | 2, 1 => b.2 / c.1
      | 2, 2 => a.1 / c.1
      | 2, 3 => b.1 / c.1
      | 3, 0 => b.1 / c.2
      | 3, 2 => b.2 / c.2
      | 3, 3 => a.2 / c.2
      | _, _ => 0
  have hmul : splitTypeVMat c d * H₀ = splitTypeVMat a b := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [H₀, Matrix.mul_apply, Fin.sum_univ_four, hd1, hd2] <;>
      field_simp [hc1, hc2]
  have hH₀ : splitTypeVHMat a b c d = H₀ := by
    rw [splitTypeVHMat_def, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mul]
  rw [hH₀]
  rfl

private theorem splitTypeVHMat_formula_48
    {a b c d : F × F}
    (hc : IsUnit (splitTypeVMat c d))
    (ha1 : a.1 = 0) (ha2 : a.2 = 0)
    (hc1 : c.1 = 0) (hc2 : c.2 = 0) (hd1 : d.1 ≠ 0) (hd2 : d.2 ≠ 0) (i j : Fin 4) :
    splitTypeVHMat a b c d i j =
      match i, j with
      | 0, 0 => b.1 / d.1
      | 0, 2 => -(b.1 * d.2 - b.2 * d.1) / d.1 ^ 2
      | 1, 1 => b.2 / d.2
      | 1, 3 => (b.1 * d.2 - b.2 * d.1) / d.2 ^ 2
      | 2, 2 => b.1 / d.1
      | 3, 3 => b.2 / d.2
      | _, _ => 0 := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  let H₀ : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of fun r s ↦
      match r, s with
      | 0, 0 => b.1 / d.1
      | 0, 2 => -(b.1 * d.2 - b.2 * d.1) / d.1 ^ 2
      | 1, 1 => b.2 / d.2
      | 1, 3 => (b.1 * d.2 - b.2 * d.1) / d.2 ^ 2
      | 2, 2 => b.1 / d.1
      | 3, 3 => b.2 / d.2
      | _, _ => 0
  have hmul : splitTypeVMat c d * H₀ = splitTypeVMat a b := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [H₀, Matrix.mul_apply, Fin.sum_univ_four, ha1, ha2, hc1, hc2] <;>
      field_simp <;> ring
  have hH₀ : splitTypeVHMat a b c d = H₀ := by
    rw [splitTypeVHMat_def, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mul]
  rw [hH₀]
  rfl

private theorem a_eq_zero_of_c_eq_zero
    {a b c d : F × F} (hc : IsUnit (splitTypeVMat c d))
    (hh21 : splitTypeVHMat a b c d 1 0 = 0) (hh12 : splitTypeVHMat a b c d 0 1 = 0)
    (hc1 : c.1 = 0) (hc2 : c.2 = 0) (hd1 : d.1 ≠ 0) (hd2 : d.2 ≠ 0) :
    a.1 = 0 ∧ a.2 = 0 := by
  have hk21 : splitTypeVKMat a b c d 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 1 0).mp hh21
  have hk12 : splitTypeVKMat a b c d 0 1 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 0 1).mp hh12
  rw [splitTypeVKMat_1_0, hc1] at hk21
  rw [splitTypeVKMat_0_1, hc2] at hk12
  exact ⟨(mul_eq_zero.mp (by linear_combination -hk21 : a.1 * d.1 ^ 3 = 0)).resolve_right
      (pow_ne_zero 3 hd1),
    (mul_eq_zero.mp (by linear_combination -hk12 : a.2 * d.2 ^ 3 = 0)).resolve_right
      (pow_ne_zero 3 hd2)⟩

private theorem splitTypeV_necessity_case4_II_II'
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hh21 : splitTypeVHMat a b c d 1 0 = 0) (hh12 : splitTypeVHMat a b c d 0 1 = 0)
    (hc1 : c.1 = 0) (hc2 : c.2 = 0) (hd1 : d.1 ≠ 0) (hd2 : d.2 ≠ 0)
    (hc'1 : c'.1 = 0) (hc'2 : c'.2 = 0) (hd'1 : d'.1 ≠ 0) (hd'2 : d'.2 ≠ 0) :
    SplitTypeVCond1 a b c d a' b' c' d' ∨ SplitTypeVCond2 a b c d a' b' c' d' := by
  obtain ⟨ha1, ha2⟩ := a_eq_zero_of_c_eq_zero hc hh21 hh12 hc1 hc2 hd1 hd2
  obtain ⟨ha'1, ha'2⟩ := a_eq_zero_of_c_eq_zero hc' (hH ▸ hh21) (hH ▸ hh12) hc'1 hc'2 hd'1 hd'2
  have h48 := splitTypeVHMat_formula_48 (a := a) (b := b) hc ha1 ha2 hc1 hc2 hd1 hd2
  have h48' := splitTypeVHMat_formula_48 (a := a') (b := b') hc' ha'1 ha'2 hc'1 hc'2 hd'1 hd'2
  have hb1d1 : b.1 / d.1 = b'.1 / d'.1 := by
    have h := congrFun (congrFun hH 0) 0; rwa [h48, h48'] at h
  have hb2d2 : b.2 / d.2 = b'.2 / d'.2 := by
    have h := congrFun (congrFun hH 1) 1; rwa [h48, h48'] at h
  have hh13_eq : (b.2 / d.2 - b.1 / d.1) * (d.2 / d.1) =
      (b'.2 / d'.2 - b'.1 / d'.1) * (d'.2 / d'.1) := by
    have h : -(b.1 * d.2 - b.2 * d.1) / d.1 ^ 2 = -(b'.1 * d'.2 - b'.2 * d'.1) / d'.1 ^ 2 := by
      have h0 := congrFun (congrFun hH 0) 2
      rwa [h48, h48'] at h0
    have h1 : (b.2 / d.2 - b.1 / d.1) * (d.2 / d.1) = -(b.1 * d.2 - b.2 * d.1) / d.1 ^ 2 := by
      field_simp [hd1, hd2]; ring
    have h2 : (b'.2 / d'.2 - b'.1 / d'.1) * (d'.2 / d'.1) =
        -(b'.1 * d'.2 - b'.2 * d'.1) / d'.1 ^ 2 := by
      field_simp [hd'1, hd'2]; ring
    rw [h1, h2, h]
  by_cases hdiff : b.2 / d.2 - b.1 / d.1 = 0
  · right
    have hb1_m : b.1 = (b.1 / d.1) * d.1 := (div_mul_cancel₀ _ hd1).symm
    have hb2_m : b.2 = (b.1 / d.1) * d.2 := by
      have : b.2 / d.2 = b.1 / d.1 := sub_eq_zero.mp hdiff
      rw [← this]; exact (div_mul_cancel₀ _ hd2).symm
    have hb'1_m : b'.1 = (b.1 / d.1) * d'.1 := by rw [hb1d1]; exact (div_mul_cancel₀ _ hd'1).symm
    have hb'2_m : b'.2 = (b.1 / d.1) * d'.2 := by
      have : b'.2 / d'.2 = b.1 / d.1 := by rw [← hb2d2]; exact sub_eq_zero.mp hdiff
      rw [← this]; exact (div_mul_cancel₀ _ hd'2).symm
    refine cond2_intro ⟨b.1 / d.1, ?_, Prod.ext hb1_m hb2_m, ?_, Prod.ext hb'1_m hb'2_m⟩
    · ext <;> simp [ha1, ha2, hc1, hc2]
    · ext <;> simp [ha'1, ha'2, hc'1, hc'2]
  · left
    have hd_ratio : d.2 / d.1 = d'.2 / d'.1 := by
      rw [← hb1d1, ← hb2d2] at hh13_eq
      exact mul_left_cancel₀ hdiff hh13_eq
    let t : Fˣ := Units.mk0 (d'.1 / d.1) (div_ne_zero hd'1 hd1)
    have ht_d1 : d'.1 = (t : F) * d.1 := (div_mul_cancel₀ _ hd1).symm
    have ht_d2 : d'.2 = (t : F) * d.2 := eq_mul_of_ratio_eq hd1 hd'1 hd_ratio ht_d1
    have ht_b1 : b'.1 = (t : F) * b.1 := eq_mul_of_ratio_eq hd1 hd'1 hb1d1 ht_d1
    have ht_b2 : b'.2 = (t : F) * b.2 := eq_mul_of_ratio_eq hd2 hd'2 hb2d2 ht_d2
    refine cond1_intro ⟨t, ?_, ?_, ?_, ?_⟩ <;>
      ext <;> simp [ha1, ha2, ha'1, ha'2, ht_b1, ht_b2, hc1, hc2, hc'1, hc'2, ht_d1, ht_d2]

private theorem splitTypeV_necessity_case4_III_III'
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hb : starCond b)
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hd1 : d.1 = 0) (hd2 : d.2 = 0)
    (hc'1 : c'.1 ≠ 0) (hc'2 : c'.2 ≠ 0) (hd'1 : d'.1 = 0) (hd'2 : d'.2 = 0) :
    SplitTypeVCond1 a b c d a' b' c' d' ∨ SplitTypeVCond3 a b c d a' b' c' d' := by
  have h47 := splitTypeVHMat_formula_47 (a := a) (b := b) hc hc1 hc2 hd1 hd2
  have h47' := splitTypeVHMat_formula_47 (a := a') (b := b') hc' hc'1 hc'2 hd'1 hd'2
  have ha1c1 : a.1 / c.1 = a'.1 / c'.1 := by
    have h := congrFun (congrFun hH 0) 0; rwa [h47, h47'] at h
  have ha2c2 : a.2 / c.2 = a'.2 / c'.2 := by
    have h := congrFun (congrFun hH 1) 1; rwa [h47, h47'] at h
  have hb2c1 : b.2 / c.1 = b'.2 / c'.1 := by
    have h := congrFun (congrFun hH 0) 3; rwa [h47, h47'] at h
  have hb1c2 : b.1 / c.2 = b'.1 / c'.2 := by
    have h := congrFun (congrFun hH 1) 2; rwa [h47, h47'] at h
  have hb1c1 : b.1 / c.1 = b'.1 / c'.1 := by
    have h := congrFun (congrFun hH 2) 3; rwa [h47, h47'] at h
  have hb2c2 : b.2 / c.2 = b'.2 / c'.2 := by
    have h := congrFun (congrFun hH 3) 2; rwa [h47, h47'] at h
  let t₁ : Fˣ := Units.mk0 (c'.1 / c.1) (div_ne_zero hc'1 hc1)
  let t₂ : Fˣ := Units.mk0 (c'.2 / c.2) (div_ne_zero hc'2 hc2)
  have ht1_c1 : c'.1 = (t₁ : F) * c.1 := (div_mul_cancel₀ _ hc1).symm
  have ht2_c2 : c'.2 = (t₂ : F) * c.2 := (div_mul_cancel₀ _ hc2).symm
  have ht1_a1 : a'.1 = (t₁ : F) * a.1 := eq_mul_of_ratio_eq hc1 hc'1 ha1c1 ht1_c1
  have ht2_a2 : a'.2 = (t₂ : F) * a.2 := eq_mul_of_ratio_eq hc2 hc'2 ha2c2 ht2_c2
  have ht1_b1 : b'.1 = (t₁ : F) * b.1 := eq_mul_of_ratio_eq hc1 hc'1 hb1c1 ht1_c1
  have ht2_b1 : b'.1 = (t₂ : F) * b.1 := eq_mul_of_ratio_eq hc2 hc'2 hb1c2 ht2_c2
  have ht1_b2 : b'.2 = (t₁ : F) * b.2 := eq_mul_of_ratio_eq hc1 hc'1 hb2c1 ht1_c1
  have ht2_b2 : b'.2 = (t₂ : F) * b.2 := eq_mul_of_ratio_eq hc2 hc'2 hb2c2 ht2_c2
  by_cases hb1 : b.1 = 0
  · right
    have hb2 : b.2 = 0 := by
      rcases hb with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd hb1 h1
      · exact h2
    refine cond3_intro ⟨?_, ?_, ?_, ?_, ⟨t₁, t₂, ht1_a1, ht1_c1, ht2_a2, ht2_c2⟩⟩ <;>
      ext <;> simp [hb1, hb2, ht1_b1, ht1_b2, hd1, hd2, hd'1, hd'2]
  · left
    have ht_eq : (t₁ : F) = (t₂ : F) := by
      apply mul_right_cancel₀ hb1; rw [← ht1_b1, ← ht2_b1]
    refine cond1_intro ⟨t₁, ?_, ?_, ?_, ?_⟩ <;>
      ext <;> simp [ht1_a1, ht2_a2, ht1_b1, ht2_b2, ht1_c1, ht2_c2, hd1, hd2, hd'1, hd'2, ht_eq]

private theorem splitTypeV_necessity_case4_II_III'
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hh21 : splitTypeVHMat a b c d 1 0 = 0) (hh12 : splitTypeVHMat a b c d 0 1 = 0)
    (hc1 : c.1 = 0) (hc2 : c.2 = 0) (hd1 : d.1 ≠ 0) (hd2 : d.2 ≠ 0)
    (hc'1 : c'.1 ≠ 0) (hc'2 : c'.2 ≠ 0) (hd'1 : d'.1 = 0) (hd'2 : d'.2 = 0) :
    SplitTypeVCond2 a b c d a' b' c' d' := by
  obtain ⟨ha1, ha2⟩ := a_eq_zero_of_c_eq_zero hc hh21 hh12 hc1 hc2 hd1 hd2
  have h48 := splitTypeVHMat_formula_48 (a := a) (b := b) hc ha1 ha2 hc1 hc2 hd1 hd2
  have h47' := splitTypeVHMat_formula_47 (a := a') (b := b') hc' hc'1 hc'2 hd'1 hd'2
  have hb'1 : b'.1 = 0 := by
    have h := congrFun (congrFun hH 3) 0
    rw [h48, h47'] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hc'2
  have hb'2 : b'.2 = 0 := by
    have h := congrFun (congrFun hH 2) 1
    rw [h48, h47'] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right hc'1
  have hbd_eq : d.2 * b.1 - b.2 * d.1 = 0 := by
    have h := congrFun (congrFun hH 0) 2
    rw [h48, h47'] at h
    have h1 := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hd1)
    linear_combination -h1
  have hb1_a'1 : b.1 / d.1 = a'.1 / c'.1 := by
    have h := congrFun (congrFun hH 0) 0; rwa [h48, h47'] at h
  have hb2_a'2 : b.2 / d.2 = a'.2 / c'.2 := by
    have h := congrFun (congrFun hH 1) 1; rwa [h48, h47'] at h
  have hb1_m : b.1 = (b.1 / d.1) * d.1 := (div_mul_cancel₀ _ hd1).symm
  have hb2_m : b.2 = (b.1 / d.1) * d.2 := eq_mul_of_det_zero hd1 hbd_eq hb1_m
  have ha'1_m : a'.1 = (b.1 / d.1) * c'.1 := by rw [hb1_a'1]; exact (div_mul_cancel₀ _ hc'1).symm
  have ha'2_m : a'.2 = (b.1 / d.1) * c'.2 := by
    have : b.2 / d.2 = b.1 / d.1 := by rw [hb2_m]; exact mul_div_cancel_right₀ (b.1 / d.1) hd2
    rw [← this, hb2_a'2]; exact (div_mul_cancel₀ _ hc'2).symm
  refine cond2_intro ⟨b.1 / d.1, ?_, Prod.ext hb1_m hb2_m, ?_, ?_⟩
  · ext <;> simp [ha1, ha2, hc1, hc2]
  · ext <;> simp [ha'1_m, ha'2_m]
  · ext <;> simp [hb'1, hb'2, hd'1, hd'2]

/-- Necessity Case (4) of Theorem 4.1 (`fddaf2.tex:1192-1575`): if $M_{c,d}^{-1} M_{a,b} =
M_{c',d'}^{-1} M_{a',b'}$ with $h_{21} = 0$ and $h_{12} = 0$ under condition $(\star)$, then
one of conditions `(i)`–`(iv)` holds. -/
theorem splitTypeV_necessity_case4
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hb : starCond b) (hc_star : starCond c) (hd : starCond d)
    (hc'_star : starCond c') (hd' : starCond d')
    (hh21 : splitTypeVHMat a b c d 1 0 = 0) (hh12 : splitTypeVHMat a b c d 0 1 = 0) :
    SplitTypeVCond1 a b c d a' b' c' d' ∨
      SplitTypeVCond2 a b c d a' b' c' d' ∨
      SplitTypeVCond3 a b c d a' b' c' d' ∨
      SplitTypeVCond4 a b c d a' b' c' d' := by
  rcases starCond_cd_cases hc hc_star hd with ⟨hc1, hc2, hd1, hd2⟩ | hII | hIII
  · rcases splitTypeV_necessity_case4_I hH hc hc' hc'_star hd' hh21 hh12 hc1 hc2 hd1 hd2 with
      h1 | h2 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr h4))
  · rcases starCond_cd_cases hc' hc'_star hd' with ⟨hc'1, hc'2, hd'1, hd'2⟩ | hII' | hIII'
    · rcases splitTypeV_necessity_case4_I hH.symm hc' hc hc_star hd
        (hH ▸ hh21) (hH ▸ hh12) hc'1 hc'2 hd'1 hd'2 with h1 | h2 | h4
      · exact Or.inl (splitTypeVCond1_symm h1)
      · exact Or.inr (Or.inl (splitTypeVCond2_symm h2))
      · exact Or.inr (Or.inr (Or.inr (splitTypeVCond4_symm h4)))
    · obtain ⟨hc1, hc2, hd1, hd2⟩ := hII
      obtain ⟨hc'1, hc'2, hd'1, hd'2⟩ := hII'
      rcases splitTypeV_necessity_case4_II_II' hH hc hc' hh21 hh12
        hc1 hc2 hd1 hd2 hc'1 hc'2 hd'1 hd'2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · obtain ⟨hc1, hc2, hd1, hd2⟩ := hII
      obtain ⟨hc'1, hc'2, hd'1, hd'2⟩ := hIII'
      exact Or.inr (Or.inl (splitTypeV_necessity_case4_II_III' hH hc hc' hh21 hh12
        hc1 hc2 hd1 hd2 hc'1 hc'2 hd'1 hd'2))
  · rcases starCond_cd_cases hc' hc'_star hd' with ⟨hc'1, hc'2, hd'1, hd'2⟩ | hII' | hIII'
    · rcases splitTypeV_necessity_case4_I hH.symm hc' hc hc_star hd
        (hH ▸ hh21) (hH ▸ hh12) hc'1 hc'2 hd'1 hd'2 with h1 | h2 | h4
      · exact Or.inl (splitTypeVCond1_symm h1)
      · exact Or.inr (Or.inl (splitTypeVCond2_symm h2))
      · exact Or.inr (Or.inr (Or.inr (splitTypeVCond4_symm h4)))
    · obtain ⟨hc1, hc2, hd1, hd2⟩ := hIII
      obtain ⟨hc'1, hc'2, hd'1, hd'2⟩ := hII'
      exact Or.inr (Or.inl (splitTypeVCond2_symm
        (splitTypeV_necessity_case4_II_III' hH.symm hc' hc (hH ▸ hh21) (hH ▸ hh12)
          hc'1 hc'2 hd'1 hd'2 hc1 hc2 hd1 hd2)))
    · obtain ⟨hc1, hc2, hd1, hd2⟩ := hIII
      obtain ⟨hc'1, hc'2, hd'1, hd'2⟩ := hIII'
      rcases splitTypeV_necessity_case4_III_III' hH hc hc' hb
        hc1 hc2 hd1 hd2 hc'1 hc'2 hd'1 hd'2 with h1 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h3))

end CaseFour

section SymmetricalCondFour

variable {F : Type*} [Field F]

/-- Symmetrical form `(Y)` of Condition `(iv)` in Theorem 4.5 (`fddaf2.tex:1599-1605`,
`1626-1632`). -/
def SplitTypeVCond4Symm (a b c d a' b' c' d' : F × F) : Prop :=
  ∃ l m t₁ t₂ : Fˣ,
    (a.2 = (l : F) * b.1 ∧ b.2 = (l : F) * a.1 ∧
      a'.2 = (l : F) * b'.1 ∧ b'.2 = (l : F) * a'.1) ∧
    (c.2 = (m : F) * d.1 ∧ d.2 = (m : F) * c.1 ∧
      c'.2 = (m : F) * d'.1 ∧ d'.2 = (m : F) * c'.1) ∧
    (c.1 = (t₁ : F) * a.1 ∧ d.1 = (t₁ : F) * b.1 ∧
      c'.1 = (t₁ : F) * a'.1 ∧ d'.1 = (t₁ : F) * b'.1) ∧
    (c.2 = (t₂ : F) * a.2 ∧ d.2 = (t₂ : F) * b.2 ∧
      c'.2 = (t₂ : F) * a'.2 ∧ d'.2 = (t₂ : F) * b'.2)

theorem splitTypeVCond4Symm_def (a b c d a' b' c' d' : F × F) :
    SplitTypeVCond4Symm a b c d a' b' c' d' ↔
      ∃ l m t₁ t₂ : Fˣ,
        (a.2 = (l : F) * b.1 ∧ b.2 = (l : F) * a.1 ∧
          a'.2 = (l : F) * b'.1 ∧ b'.2 = (l : F) * a'.1) ∧
        (c.2 = (m : F) * d.1 ∧ d.2 = (m : F) * c.1 ∧
          c'.2 = (m : F) * d'.1 ∧ d'.2 = (m : F) * c'.1) ∧
        (c.1 = (t₁ : F) * a.1 ∧ d.1 = (t₁ : F) * b.1 ∧
          c'.1 = (t₁ : F) * a'.1 ∧ d'.1 = (t₁ : F) * b'.1) ∧
        (c.2 = (t₂ : F) * a.2 ∧ d.2 = (t₂ : F) * b.2 ∧
          c'.2 = (t₂ : F) * a'.2 ∧ d'.2 = (t₂ : F) * b'.2) := Iff.rfl

/-- In the symmetrical form `(Y)` of Condition `(iv)`, when $a_1 \ne 0$, $l t_2 = m t_1$
(`fddaf2.tex:1606`). -/
theorem splitTypeVCond4Symm_mul_eq {a b c d : F × F} (ha1 : a.1 ≠ 0)
    {l m t₁ t₂ : Fˣ}
    (hab : a.2 = (l : F) * b.1 ∧ b.2 = (l : F) * a.1)
    (hcd : c.2 = (m : F) * d.1 ∧ d.2 = (m : F) * c.1)
    (ht₁ : c.1 = (t₁ : F) * a.1 ∧ d.1 = (t₁ : F) * b.1)
    (ht₂ : c.2 = (t₂ : F) * a.2 ∧ d.2 = (t₂ : F) * b.2) :
    l * t₂ = m * t₁ := by
  ext
  have h1 : ((l : F) * (t₂ : F)) * a.1 = ((m : F) * (t₁ : F)) * a.1 := by
    calc ((l : F) * (t₂ : F)) * a.1
        = (t₂ : F) * ((l : F) * a.1) := by ring
      _ = (t₂ : F) * b.2 := by rw [hab.2]
      _ = (m : F) * c.1 := by rw [← ht₂.2, hcd.2]
      _ = ((m : F) * (t₁ : F)) * a.1 := by rw [ht₁.1]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination h1 : ((l : F) * (t₂ : F) - (m : F) * (t₁ : F)) * a.1 = 0)).resolve_right
    ha1)

private theorem pair_ne_zero_of_cond4
    {a b : F × F} (hab : IsUnit (splitTypeVMat a b))
    (ha : starCond a) (hb : starCond b)
    {l : Fˣ} (h : a.2 = (l : F) * b.2 ∧ b.1 = (l : F) * a.1) :
    a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ b.1 ≠ 0 ∧ b.2 ≠ 0 := by
  have ha1 : a.1 ≠ 0 := by
    intro ha1_0
    have hb1_0 : b.1 = 0 := by rw [h.2, ha1_0, mul_zero]
    have ha2_0 : a.2 = 0 := by
      rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd ha1_0 h1
      · exact h2
    have hb2_0 : b.2 = 0 := by
      rcases hb with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd hb1_0 h1
      · exact h2
    apply (isUnit_splitTypeVMat_iff_det_ne_zero a b).mp hab
    simp [det_splitTypeVMat, ha1_0, ha2_0, hb1_0, hb2_0]
  have ha2 : a.2 ≠ 0 := by
    rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 ha1
  exact ⟨ha1, ha2, by rw [h.2]; exact mul_ne_zero l.ne_zero ha1,
    fun hb2_0 ↦ ha2 (by rw [h.1, hb2_0, mul_zero])⟩

private theorem pair_ne_zero_of_cond4Symm
    {a b : F × F} (hab : IsUnit (splitTypeVMat a b))
    (ha : starCond a) (hb : starCond b)
    {l : Fˣ} (h : a.2 = (l : F) * b.1 ∧ b.2 = (l : F) * a.1) :
    a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ b.1 ≠ 0 ∧ b.2 ≠ 0 := by
  have ha1 : a.1 ≠ 0 := by
    intro ha1_0
    have hb2_0 : b.2 = 0 := by rw [h.2, ha1_0, mul_zero]
    have ha2_0 : a.2 = 0 := by
      rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd ha1_0 h1
      · exact h2
    have hb1_0 : b.1 = 0 := by
      rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd hb2_0 h2
      · exact h1
    apply (isUnit_splitTypeVMat_iff_det_ne_zero a b).mp hab
    simp [det_splitTypeVMat, ha1_0, ha2_0, hb1_0, hb2_0]
  have ha2 : a.2 ≠ 0 := by
    rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 ha1
  exact ⟨ha1, ha2, fun hb1_0 ↦ ha2 (by rw [h.1, hb1_0, mul_zero]),
    by rw [h.2]; exact mul_ne_zero l.ne_zero ha1⟩

/-- Proposition 4.6, first half (`fddaf2.tex:1634-1646`): if $M_{a,b}, M_{c,d}, M_{a',b'}$,
and $M_{c',d'}$ are invertible and $a, b, c, d, a', b', c', d'$ satisfy $(\star)$, then
`SplitTypeVCond4` implies all 16 coordinates are nonzero. -/
theorem splitTypeVCond4_all_ne_zero
    {a b c d a' b' c' d' : F × F}
    (hab : IsUnit (splitTypeVMat a b)) (hcd : IsUnit (splitTypeVMat c d))
    (hab' : IsUnit (splitTypeVMat a' b')) (hcd' : IsUnit (splitTypeVMat c' d'))
    (ha : starCond a) (hb : starCond b) (hc : starCond c) (hd : starCond d)
    (ha' : starCond a') (hb' : starCond b') (hc' : starCond c') (hd' : starCond d')
    (h4 : SplitTypeVCond4 a b c d a' b' c' d') :
    a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ b.1 ≠ 0 ∧ b.2 ≠ 0 ∧
      c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ d.1 ≠ 0 ∧ d.2 ≠ 0 ∧
      a'.1 ≠ 0 ∧ a'.2 ≠ 0 ∧ b'.1 ≠ 0 ∧ b'.2 ≠ 0 ∧
      c'.1 ≠ 0 ∧ c'.2 ≠ 0 ∧ d'.1 ≠ 0 ∧ d'.2 ≠ 0 := by
  obtain ⟨l, l', t₁, t₂, h1, h2, h3, h4'⟩ := cond4_elim h4
  obtain ⟨ha1, ha2, hb1, hb2⟩ := pair_ne_zero_of_cond4 hab ha hb ⟨h1.1, h1.2.1⟩
  obtain ⟨hc1, hc2, hd1, hd2⟩ := pair_ne_zero_of_cond4 hcd hc hd ⟨h1.2.2.1, h1.2.2.2⟩
  obtain ⟨ha'1, ha'2, hb'1, hb'2⟩ := pair_ne_zero_of_cond4 hab' ha' hb' ⟨h2.1, h2.2.1⟩
  obtain ⟨hc'1, hc'2, hd'1, hd'2⟩ := pair_ne_zero_of_cond4 hcd' hc' hd' ⟨h2.2.2.1, h2.2.2.2⟩
  exact ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, ha'1, ha'2, hb'1, hb'2, hc'1, hc'2, hd'1, hd'2⟩

/-- Proposition 4.6, second half (`fddaf2.tex:1634-1646`): if $M_{a,b}, M_{c,d}, M_{a',b'}$,
and $M_{c',d'}$ are invertible and $a, b, c, d, a', b', c', d'$ satisfy $(\star)$, then
`SplitTypeVCond4Symm` implies all 16 coordinates are nonzero. -/
theorem splitTypeVCond4Symm_all_ne_zero
    {a b c d a' b' c' d' : F × F}
    (hab : IsUnit (splitTypeVMat a b)) (hcd : IsUnit (splitTypeVMat c d))
    (hab' : IsUnit (splitTypeVMat a' b')) (hcd' : IsUnit (splitTypeVMat c' d'))
    (ha : starCond a) (hb : starCond b) (hc : starCond c) (hd : starCond d)
    (ha' : starCond a') (hb' : starCond b') (hc' : starCond c') (hd' : starCond d')
    (h4 : SplitTypeVCond4Symm a b c d a' b' c' d') :
    a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ b.1 ≠ 0 ∧ b.2 ≠ 0 ∧
      c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ d.1 ≠ 0 ∧ d.2 ≠ 0 ∧
      a'.1 ≠ 0 ∧ a'.2 ≠ 0 ∧ b'.1 ≠ 0 ∧ b'.2 ≠ 0 ∧
      c'.1 ≠ 0 ∧ c'.2 ≠ 0 ∧ d'.1 ≠ 0 ∧ d'.2 ≠ 0 := by
  obtain ⟨l, m, t₁, t₂, h1, h2, h3, h4'⟩ := h4
  obtain ⟨ha1, ha2, hb1, hb2⟩ := pair_ne_zero_of_cond4Symm hab ha hb ⟨h1.1, h1.2.1⟩
  obtain ⟨hc1, hc2, hd1, hd2⟩ := pair_ne_zero_of_cond4Symm hcd hc hd ⟨h2.1, h2.2.1⟩
  obtain ⟨ha'1, ha'2, hb'1, hb'2⟩ := pair_ne_zero_of_cond4Symm hab' ha' hb' ⟨h1.2.2.1, h1.2.2.2⟩
  obtain ⟨hc'1, hc'2, hd'1, hd'2⟩ := pair_ne_zero_of_cond4Symm hcd' hc' hd' ⟨h2.2.2.1, h2.2.2.2⟩
  exact ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, ha'1, ha'2, hb'1, hb'2, hc'1, hc'2, hd'1, hd'2⟩

private theorem splitTypeVCond4_imp_symm
    {a b c d a' b' c' d' : F × F}
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0)
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hd1 : d.1 ≠ 0)
    (h4 : SplitTypeVCond4 a b c d a' b' c' d') :
    SplitTypeVCond4Symm a b c d a' b' c' d' := by
  obtain ⟨l, l', t₁, t₂, h1, h2, h3, h4'⟩ := cond4_elim h4
  let lam : Fˣ := Units.mk0 (a.2 / b.1) (div_ne_zero ha2 hb1)
  let mu : Fˣ := Units.mk0 (c.2 / d.1) (div_ne_zero hc2 hd1)
  let tau₁ : Fˣ := Units.mk0 (c.1 / a.1) (div_ne_zero hc1 ha1)
  let tau₂ : Fˣ := Units.mk0 (c.2 / a.2) (div_ne_zero hc2 ha2)
  have ha2_lam : a.2 = (lam : F) * b.1 := (div_mul_cancel₀ _ hb1).symm
  have hb2_lam : b.2 = (lam : F) * a.1 :=
    eq_mul_of_det_zero hb1 (by rw [h1.1, h1.2.1]; ring) ha2_lam
  have hc2_mu : c.2 = (mu : F) * d.1 := (div_mul_cancel₀ _ hd1).symm
  have hd2_mu : d.2 = (mu : F) * c.1 :=
    eq_mul_of_det_zero hd1 (by rw [h1.2.2.1, h1.2.2.2]; ring) hc2_mu
  have hc1_tau1 : c.1 = (tau₁ : F) * a.1 := (div_mul_cancel₀ _ ha1).symm
  have hd1_tau1 : d.1 = (tau₁ : F) * b.1 :=
    eq_mul_of_det_zero ha1 (by rw [h1.2.2.2, h1.2.1]; ring) hc1_tau1
  have hc2_tau2 : c.2 = (tau₂ : F) * a.2 := (div_mul_cancel₀ _ ha2).symm
  have hd2_tau2 : d.2 = (tau₂ : F) * b.2 :=
    eq_mul_of_det_zero ha2 (by rw [h1.2.2.1, h1.1]; ring) hc2_tau2
  refine ⟨lam, mu, tau₁, tau₂,
    ⟨ha2_lam, hb2_lam, by rw [h4'.1, h4'.2.1, ha2_lam]; ring,
      by rw [h3.2.1, h3.1, hb2_lam]; ring⟩,
    ⟨hc2_mu, hd2_mu, by rw [h4'.2.2.1, h4'.2.2.2, hc2_mu]; ring,
      by rw [h3.2.2.2, h3.2.2.1, hd2_mu]; ring⟩,
    ⟨hc1_tau1, hd1_tau1, by rw [h3.2.2.1, h3.1, hc1_tau1]; ring,
      by rw [h4'.2.2.2, h4'.2.1, hd1_tau1]; ring⟩,
    ⟨hc2_tau2, hd2_tau2, by rw [h4'.2.2.1, h4'.1, hc2_tau2]; ring,
      by rw [h3.2.2.2, h3.2.1, hd2_tau2]; ring⟩⟩

/-- Proposition 4.7 (`fddaf2.tex:1648-1757`): when $a_1, a_2, b_1, b_2, c_1, c_2, d_1, a'_1, a'_2,
b'_2$ are nonzero (in particular whenever all 16 coordinates are nonzero by Proposition 4.6),
`SplitTypeVCond4` is equivalent to `SplitTypeVCond4Symm`. -/
theorem splitTypeVCond4_iff_symm
    {a b c d a' b' c' d' : F × F}
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0)
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (hd1 : d.1 ≠ 0)
    (ha'1 : a'.1 ≠ 0) (ha'2 : a'.2 ≠ 0) (hb'2 : b'.2 ≠ 0) :
    SplitTypeVCond4 a b c d a' b' c' d' ↔ SplitTypeVCond4Symm a b c d a' b' c' d' := by
  constructor
  · exact splitTypeVCond4_imp_symm ha1 ha2 hb1 hc1 hc2 hd1
  · intro hY
    obtain ⟨l, m, t₁, t₂, h1, h2, h3, h4⟩ := hY
    have hX_swap : SplitTypeVCond4 (a.1, a.2) (b.2, b.1) (a'.1, a'.2) (b'.2, b'.1)
        (c.1, c.2) (d.2, d.1) (c'.1, c'.2) (d'.2, d'.1) := by
      refine cond4_intro ⟨l, m, t₁, t₂,
        ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩,
        ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩,
        ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩,
        ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩⟩
    obtain ⟨lam, mu, tau₁, tau₂, g1, g2, g3, g4⟩ :=
      splitTypeVCond4_imp_symm ha1 ha2 hb2 ha'1 ha'2 hb'2 hX_swap
    refine ⟨lam, mu, tau₁, tau₂, g1, g2, g3, g4⟩

end SymmetricalCondFour

end Papers.arxiv_2607_20932
