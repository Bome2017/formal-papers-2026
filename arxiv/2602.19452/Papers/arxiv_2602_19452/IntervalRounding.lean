module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Frimpong Baidoo, "Dekker's
   floating point number system and compensated summation algorithms", arXiv:2602.19452 (v1),
   https://arxiv.org/abs/2602.19452v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2602_19452.Rounding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Binade Interval Rounding for Six-Operation Error-Free Transformation

Normal-binade grid characterizations and interval rounding lemmas in binary Dekker floating-point
formats ($\beta = 2$) from Longfei Gao and Frimpong Baidoo, *"Dekker's floating point number system
and compensated summation algorithms"* (`arXiv:2602.19452v1`), under standard Lean axioms. Rounding
any $\tilde{w}$ within $\frac{1}{2} \cdot 2^{e(y)}$ ($t \ge 1$) or $2^{e(y)}$ ($t > 1$) of a normal
$y$ ($e(y) > E_{\min}$) produces a normal representation in bins $e(y) - 1$, $e(y)$, or $e(y) + 1$
with $y - \mathrm{fl}(\tilde{w}) \in \{0, \pm 2^{e(y) - 1}, \pm 2^{e(y)}\}$, and when $t = 1$ with
$e(z) = e(y) + 1$, $z_1 = y - w$ is exact at exponent at least $e(y) - 1$.

## Source correspondence (`arXiv:2602.19452v1`, Section 3)

- `\label{rmk:6opEFT_Case4_t=1}` (Remark 6): `sub_round_mem_set_case4_prec_one`,
  `exists_repr_sub_round_case4_prec_one`.
- `\label{lemma:numbersWithinInterval[-1/2,1/2]:e(y)>e(x)ANDyBeingNormal}` (Lemma 3.3),
  `\label{eqn:numbersOmegaCanRoundto:[-1/2,1/2]:t=1}`:
  `DekkerFormat.exists_normal_repr_exp_eq_of_mem_binade`,
  `DekkerFormat.exists_normal_repr_of_mem_binade_Icc`, `DekkerFormat.Icc_inter_dekkerSet_prec_one`,
  `round_mem_normal_exp_of_abs_sub_le_half`, `sub_round_mem_set_of_abs_sub_le_half`,
  `exists_repr_sub_round_of_abs_sub_le_half`.
- `\label{lemma:numbersWithinInterval[-1,1]:e(y)>e(x)ANDyBeingNormal}` (Lemma 3.4):
  `DekkerFormat.exists_normal_repr_across_binade`, `round_mem_normal_exp_of_abs_sub_le_one`,
  `sub_round_mem_set_of_abs_sub_le_one`, `exists_repr_sub_round_of_abs_sub_le_one`,
  `exists_prec_one_not_normal_in_unit_interval`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19452

/-! ### Normal binade grid characterizations -/

private lemma isOptimalRound_neg_conj {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) : IsOptimalRound F.dekkerSet (fun u ↦ -fl (-u)) := by
  rw [isOptimalRound_iff]; intro x; refine ⟨F.neg_mem_dekkerSet (hfl.mem (-x)), fun a ha ↦ ?_⟩
  have hdist := hfl.abs_sub_le (-x) (F.neg_mem_dekkerSet ha)
  rwa [show |-fl (-x) - x| = |fl (-x) - -x| by rw [show -fl (-x) - x = -(fl (-x) - -x) by ring,
    abs_neg], show |a - x| = |-a - -x| by rw [show a - x = -(-a - -x) by ring, abs_neg]]

private lemma isNormal_neg_of_isNormal {F : DekkerFormat} {r : DekkerRepr F} (hr : r.IsNormal) :
    r.neg.IsNormal := by
  rw [DekkerRepr.isNormal_iff, DekkerRepr.neg_mant, abs_neg]; exact r.isNormal_iff.mp hr

private lemma normalLower_mul_zpow_eq_mantBound_pred_aux (F : DekkerFormat) (e : ℤ) :
    (F.normalLower : ℝ) * (F.base : ℝ) ^ e = (F.mantBound : ℝ) * (F.base : ℝ) ^ (e - 1) := by
  rw [← F.normalLower_mul_base, Int.cast_mul, Int.cast_natCast, mul_assoc,
    ← zpow_one_add₀ F.base_pos.ne', show 1 + (e - 1) = e by ring]

private lemma binary_zpow_add_one {F : DekkerFormat} (hb : F.base = 2) (e : ℤ) :
    (F.base : ℝ) ^ (e + 1) = 2 * (F.base : ℝ) ^ e := by
  rw [zpow_add_one₀ F.base_pos.ne', hb, Nat.cast_ofNat, mul_comm]

private lemma half_mul_binary_zpow {F : DekkerFormat} (hb : F.base = 2) (e : ℤ) :
    (1 / 2 : ℝ) * (F.base : ℝ) ^ e = (F.base : ℝ) ^ (e - 1) := by
  have h := binary_zpow_add_one hb (e - 1); rw [sub_add_cancel] at h; linarith

private lemma two_le_normalLower_of_one_lt_prec {F : DekkerFormat} (ht : 1 < F.prec) :
    2 ≤ F.normalLower := by
  have hb : (2 : ℤ) ≤ (F.base : ℤ) := by exact_mod_cast F.two_le_base
  have hp := pow_le_pow_right₀ F.one_lt_base_int.le (show 1 ≤ F.prec - 1 by omega)
  rw [pow_one] at hp; rw [F.normalLower_def]; exact le_trans hb hp

private lemma normalLower_add_one_lt_mantBound {F : DekkerFormat} (ht : 1 < F.prec) :
    F.normalLower + 1 < F.mantBound := by
  have hnl := two_le_normalLower_of_one_lt_prec ht
  have hb : (2 : ℤ) ≤ (F.base : ℤ) := by exact_mod_cast F.two_le_base
  have := F.normalLower_mul_base ▸ mul_le_mul_of_nonneg_left hb (by omega : 0 ≤ F.normalLower)
  omega

private lemma normalLower_le_mantBound_sub_two {F : DekkerFormat} (hb : F.base = 2)
    (ht : 1 < F.prec) : F.normalLower ≤ F.mantBound - 2 := by
  have := two_le_normalLower_of_one_lt_prec ht; have hm := F.normalLower_mul_base; rw [hb] at hm
  omega

private lemma mant_cases_of_prec_one {F : DekkerFormat} (hb : F.base = 2) (ht : F.prec = 1)
    (r : DekkerRepr F) : r.mant = -1 ∨ r.mant = 0 ∨ r.mant = 1 := by
  have hmb : F.mantBound = 2 := by rw [F.mantBound_def, hb, ht]; norm_num
  obtain ⟨_, _⟩ := abs_lt.mp (hmb ▸ r.abs_mant_lt); omega

private lemma pos_int_mul_zpow_mem_dekkerSet {F : DekkerFormat} {m e : ℤ} (hm0 : 0 ≤ m)
    (hmlt : m < F.mantBound) (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) :
    (m : ℝ) * (F.base : ℝ) ^ e ∈ F.dekkerSet :=
  (F.mem_dekkerSet_iff_exists_mant_exp _).mpr ⟨m, e, by rwa [abs_of_nonneg hm0], hlo, hhi, rfl⟩

private lemma pos_grid_le_round {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (m e : ℤ) (x : ℝ) (hm0 : 0 ≤ m) (hmlt : m < F.mantBound)
    (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) (hx : (m : ℝ) * (F.base : ℝ) ^ e ≤ x) :
    (m : ℝ) * (F.base : ℝ) ^ e ≤ fl x :=
  hfl.isFaithfulRound.ge_of_mem (pos_int_mul_zpow_mem_dekkerSet hm0 hmlt hlo hhi) hx

private lemma round_le_pos_grid {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (m e : ℤ) (x : ℝ) (hm0 : 0 ≤ m) (hmlt : m < F.mantBound)
    (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) (hx : x ≤ (m : ℝ) * (F.base : ℝ) ^ e) :
    fl x ≤ (m : ℝ) * (F.base : ℝ) ^ e :=
  hfl.isFaithfulRound.le_of_mem (pos_int_mul_zpow_mem_dekkerSet hm0 hmlt hlo hhi) hx

private lemma zpow_mem_dekkerSet {F : DekkerFormat} {e : ℤ} (hlo : F.emin ≤ e)
    (hhi : e ≤ F.emax) : (F.base : ℝ) ^ e ∈ F.dekkerSet := by
  simpa using pos_int_mul_zpow_mem_dekkerSet zero_le_one F.one_lt_mantBound hlo hhi

private lemma exists_pos_normal_repr (F : DekkerFormat) (m e : ℤ) (hnorm : F.normalLower ≤ m)
    (hlt : m < F.mantBound) (hlo : F.emin ≤ e) (hhi : e ≤ F.emax) :
    ∃ rw : DekkerRepr F, rw.IsNormal ∧ rw.exp = e ∧ rw.toReal = (m : ℝ) * (F.base : ℝ) ^ e := by
  have hm0 : 0 ≤ m := le_trans F.normalLower_pos.le hnorm
  refine ⟨⟨m, e, by rwa [abs_of_nonneg hm0], hlo, hhi⟩, ?_, rfl, DekkerRepr.toReal_mk ..⟩
  rw [DekkerRepr.isNormal_iff]; dsimp only; rwa [abs_of_nonneg hm0]

namespace DekkerFormat

/-- Every representable real number `a ∈ F.dekkerSet` in `[β ^ (t - 1) * β ^ e, β ^ t * β ^ e)`
with `E_min ≤ e` admits a positive normal representation with exact exponent `e`. -/
theorem exists_normal_repr_exp_eq_of_mem_binade {F : DekkerFormat} {a : ℝ} (ha : a ∈ F.dekkerSet)
    {e : ℤ} (he : F.emin ≤ e) (hlo : (F.normalLower : ℝ) * (F.base : ℝ) ^ e ≤ a)
    (hhi : a < (F.mantBound : ℝ) * (F.base : ℝ) ^ e) :
    ∃ ra : DekkerRepr F, ra.IsNormal ∧ ra.exp = e ∧ 0 < ra.mant ∧ ra.toReal = a := by
  have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ e := zpow_pos F.base_pos e
  have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos (Int.cast_pos.mpr F.normalLower_pos) hbe_pos) hlo
  obtain ⟨ra, hra_exp, hra_val⟩ := F.exists_repr_exp_le_of_abs_lt ha he (by rwa [abs_of_pos ha_pos])
  have hexp_eq : ra.exp = e := by
    rcases hra_exp.lt_or_eq with hlt | heq
    · exfalso
      have hm_lt : |(ra.mant : ℝ)| < (F.mantBound : ℝ) := by exact_mod_cast ra.abs_mant_lt
      have hm_nn : (0 : ℝ) ≤ (F.mantBound : ℝ) := by exact_mod_cast F.mantBound_pos.le
      have hra_lt : a < (F.normalLower : ℝ) * (F.base : ℝ) ^ e :=
        calc a ≤ |ra.toReal| := hra_val ▸ le_abs_self _
          _ = |(ra.mant : ℝ)| * (F.base : ℝ) ^ ra.exp := ra.abs_toReal
          _ < (F.mantBound : ℝ) * (F.base : ℝ) ^ ra.exp :=
              mul_lt_mul_of_pos_right hm_lt (zpow_pos F.base_pos _)
          _ ≤ (F.mantBound : ℝ) * (F.base : ℝ) ^ (e - 1) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega)) hm_nn
          _ = (F.normalLower : ℝ) * (F.base : ℝ) ^ e :=
              (normalLower_mul_zpow_eq_mantBound_pred_aux F e).symm
      linarith
    · exact heq
  have hm_ge : F.normalLower ≤ ra.mant := by
    have hmul := hlo; rw [← hra_val, ra.toReal_def, hexp_eq] at hmul
    exact Int.cast_le.mp (le_of_mul_le_mul_right hmul hbe_pos)
  have hm_pos : 0 < ra.mant := lt_of_lt_of_le F.normalLower_pos hm_ge
  exact ⟨ra, by rw [ra.isNormal_iff, abs_of_pos hm_pos]; exact hm_ge, hexp_eq, hm_pos, hra_val⟩

private lemma exists_normal_repr_of_mem_binade_Ico {F : DekkerFormat} {a : ℝ}
    (ha : a ∈ F.dekkerSet) (e m_lo : ℤ) (he : F.emin ≤ e) (hmlo : F.normalLower ≤ m_lo)
    (hlo : (m_lo : ℝ) * (F.base : ℝ) ^ e ≤ a) (hhi : a < (F.mantBound : ℝ) * (F.base : ℝ) ^ e) :
    ∃ ra : DekkerRepr F, ra.IsNormal ∧ ra.exp = e ∧ m_lo ≤ ra.mant ∧
      ra.mant ≤ F.mantBound - 1 ∧ ra.toReal = a := by
  have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ e := zpow_pos F.base_pos e
  have hlo' := le_trans (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hmlo) hbe_pos.le) hlo
  obtain ⟨ra, hn, hexp, _, hv⟩ := F.exists_normal_repr_exp_eq_of_mem_binade ha he hlo' hhi
  have hra_eq : (ra.mant : ℝ) * (F.base : ℝ) ^ e = a := by rw [← hexp, ← ra.toReal_def, hv]
  exact ⟨ra, hn, hexp, Int.cast_le.mp (le_of_mul_le_mul_right (hra_eq ▸ hlo) hbe_pos),
    le_trans (le_abs_self _) ra.abs_mant_le_pred, hv⟩

/-- Every `a ∈ F.dekkerSet` in `[m_lo * β ^ e, m_hi * β ^ e]` inside the positive normal binade `e`
admits a normal representation at exponent `e` with mantissa in `[m_lo, m_hi]`. -/
theorem exists_normal_repr_of_mem_binade_Icc {F : DekkerFormat} {a : ℝ} (ha : a ∈ F.dekkerSet)
    {e m_lo m_hi : ℤ} (he : F.emin ≤ e) (hmlo : F.normalLower ≤ m_lo) (hmhi : m_hi < F.mantBound)
    (hlo : (m_lo : ℝ) * (F.base : ℝ) ^ e ≤ a) (hhi : a ≤ (m_hi : ℝ) * (F.base : ℝ) ^ e) :
    ∃ ra : DekkerRepr F, ra.IsNormal ∧ ra.exp = e ∧ m_lo ≤ ra.mant ∧ ra.mant ≤ m_hi ∧
      ra.toReal = a := by
  have hbe_pos : (0 : ℝ) < (F.base : ℝ) ^ e := zpow_pos F.base_pos e
  have hhi' := lt_of_le_of_lt hhi (mul_lt_mul_of_pos_right (Int.cast_lt.mpr hmhi) hbe_pos)
  obtain ⟨ra, hn, hexp, hge, _, hv⟩ := exists_normal_repr_of_mem_binade_Ico ha e m_lo he hmlo hlo
    hhi'
  have hra_eq : (ra.mant : ℝ) * (F.base : ℝ) ^ e = a := by rw [← hexp, ← ra.toReal_def, hv]
  exact ⟨ra, hn, hexp, hge, Int.cast_le.mp (le_of_mul_le_mul_right (hra_eq.symm ▸ hhi) hbe_pos), hv⟩

/-- Across the binade boundary `β ^ (t - 1) * β ^ e = β ^ t * β ^ (e - 1)` (`E_min < e`), any
`a ∈ F.dekkerSet` in `[m_lo * β ^ (e - 1), m_hi * β ^ e]` (`β ^ (t - 1) ≤ m_lo`, `m_hi < β ^ t`)
admits a normal representation in bin `e - 1` (`[m_lo, β ^ t - 1]`) or bin `e`
(`[β ^ (t - 1), m_hi]`). -/
theorem exists_normal_repr_across_binade {F : DekkerFormat} {a : ℝ} (ha : a ∈ F.dekkerSet)
    {e m_lo m_hi : ℤ} (he : F.emin < e) (hmlo : F.normalLower ≤ m_lo) (hmhi : m_hi < F.mantBound)
    (hlo : (m_lo : ℝ) * (F.base : ℝ) ^ (e - 1) ≤ a) (hhi : a ≤ (m_hi : ℝ) * (F.base : ℝ) ^ e) :
    ∃ ra : DekkerRepr F, ra.IsNormal ∧ ra.toReal = a ∧
      ((ra.exp = e - 1 ∧ m_lo ≤ ra.mant ∧ ra.mant ≤ F.mantBound - 1) ∨
        (ra.exp = e ∧ F.normalLower ≤ ra.mant ∧ ra.mant ≤ m_hi)) := by
  rcases lt_or_ge a ((F.normalLower : ℝ) * (F.base : ℝ) ^ e) with hlt | hge
  · rw [normalLower_mul_zpow_eq_mantBound_pred_aux] at hlt
    obtain ⟨ra, hn, hexp, h1, h2, hv⟩ := exists_normal_repr_of_mem_binade_Ico ha (e - 1) m_lo
      (by omega) hmlo hlo hlt
    exact ⟨ra, hn, hv, Or.inl ⟨hexp, h1, h2⟩⟩
  · obtain ⟨ra, hn, hexp, h1, h2, hv⟩ := F.exists_normal_repr_of_mem_binade_Icc ha (by omega)
      le_rfl hmhi hge hhi
    exact ⟨ra, hn, hv, Or.inr ⟨hexp, h1, h2⟩⟩

/-- In a single-bit binary Dekker format (`β = 2`, `t = 1`) with `E_min < e < E_max`, the closed
interval `[β ^ (e - 1), β ^ (e + 1)]` meets `F.dekkerSet` in `{β ^ (e - 1), β ^ e, β ^ (e + 1)}`. -/
theorem Icc_inter_dekkerSet_prec_one {F : DekkerFormat} (hb : F.base = 2) (ht : F.prec = 1)
    {e : ℤ} (he_lo : F.emin < e) (he_hi : e < F.emax) :
    Set.Icc ((F.base : ℝ) ^ (e - 1)) ((F.base : ℝ) ^ (e + 1)) ∩ F.dekkerSet =
      {(F.base : ℝ) ^ (e - 1), (F.base : ℝ) ^ e, (F.base : ℝ) ^ (e + 1)} := by
  have hnl : F.normalLower = 1 := by rw [F.normalLower_def, hb, ht]; norm_num
  have hmb : F.mantBound = 2 := by rw [F.mantBound_def, hb, ht]; norm_num
  have hbe_pos := zpow_pos F.base_pos e; have hprev := (half_mul_binary_zpow hb e).symm
  have hnext := binary_zpow_add_one hb e
  ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hx_lo, hx_hi⟩, hx_mem⟩ ↦ ?_, ?_⟩
  · rcases lt_or_ge x ((F.base : ℝ) ^ e) with hlt1 | hge1
    · obtain ⟨ra, _, hexp, _, _, hval⟩ := exists_normal_repr_of_mem_binade_Ico hx_mem (e - 1) 1
        (by omega) (by omega) (by simpa using hx_lo) (by rw [hmb, hprev]; linarith)
      left; rw [← hval, ra.toReal_def, show ra.mant = 1 by omega, hexp]; ring
    · rcases lt_or_ge x ((F.base : ℝ) ^ (e + 1)) with hlt2 | hge2
      · obtain ⟨ra, _, hexp, _, _, hval⟩ := exists_normal_repr_of_mem_binade_Ico hx_mem e 1
          (by omega) (by omega) (by simpa using hge1) (by rw [hmb]; push_cast; linarith)
        right; left; rw [← hval, ra.toReal_def, show ra.mant = 1 by omega, hexp]; ring
      · right; right; linarith
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨⟨by linarith, by linarith⟩, zpow_mem_dekkerSet (by omega) (by omega)⟩

end DekkerFormat

/-! ### Unit-binade and half-binade interval rounding in binary formats -/

private noncomputable def diffCandidates (F : DekkerFormat) (e : ℤ) : Set ℝ :=
  {(F.base : ℝ) ^ (e - 1), -(F.base : ℝ) ^ (e - 1), 0, (F.base : ℝ) ^ e, -(F.base : ℝ) ^ e}

private abbrev normalExpAndDiff (F : DekkerFormat) (fl : ℝ → ℝ) (ry : DekkerRepr F)
    (w_tilde : ℝ) : Prop :=
  (∃ rw : DekkerRepr F, rw.IsNormal ∧
    (rw.exp = ry.exp - 1 ∨ rw.exp = ry.exp ∨ rw.exp = ry.exp + 1) ∧ rw.toReal = fl w_tilde) ∧
  ry.toReal - fl w_tilde ∈ diffCandidates F ry.exp

private lemma exists_repr_of_mem_diffCandidates {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) {e : ℤ} (he_lo : F.emin < e) (he_hi : e ≤ F.emax)
    {d : ℝ} (hd : d ∈ diffCandidates F e) :
    ∃ rz1 : DekkerRepr F, e - 1 ≤ rz1.exp ∧ rz1.toReal = d ∧ fl d = d := by
  have hm1 : |(1 : ℤ)| < F.mantBound := by simpa using F.one_lt_mantBound
  have hmn1 : |(-1 : ℤ)| < F.mantBound := by simpa using F.one_lt_mantBound
  have hrepr : ∃ rz1 : DekkerRepr F, e - 1 ≤ rz1.exp ∧ rz1.toReal = d := by
    simp only [diffCandidates, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, e - 1, hm1, by omega, by omega⟩, le_rfl, by rw [DekkerRepr.toReal_mk]; ring⟩
    · exact ⟨⟨-1, e - 1, hmn1, by omega, by omega⟩, le_rfl,
        by rw [DekkerRepr.toReal_mk]; push_cast; ring⟩
    · exact ⟨DekkerRepr.zeroAt F (e - 1) (by omega) (by omega),
        (DekkerRepr.zeroAt_exp F (e - 1) _ _).ge, DekkerRepr.toReal_zeroAt F (e - 1) _ _⟩
    · exact ⟨⟨1, e, hm1, by omega, he_hi⟩, by dsimp; omega, by rw [DekkerRepr.toReal_mk]; ring⟩
    · exact ⟨⟨-1, e, hmn1, by omega, he_hi⟩, by dsimp; omega,
        by rw [DekkerRepr.toReal_mk]; push_cast; ring⟩
  obtain ⟨rz1, hexp, hval⟩ := hrepr
  exact ⟨rz1, hexp, hval, hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨rz1, hval⟩)⟩

private lemma reduce_to_pos_mant {F : DekkerFormat} {fl : ℝ → ℝ}
    (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F) (hynorm : ry.IsNormal)
    (hemin : F.emin < ry.exp) {δ w_tilde : ℝ} (hlo : ry.toReal - δ ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + δ)
    (hpos_case : ∀ {fl' : ℝ → ℝ}, IsOptimalRound F.dekkerSet fl' → ∀ (r : DekkerRepr F),
      r.IsNormal → 0 < r.mant → F.emin < r.exp → r.exp = ry.exp →
      ∀ {u : ℝ}, r.toReal - δ ≤ u → u ≤ r.toReal + δ → normalExpAndDiff F fl' r u) :
    normalExpAndDiff F fl ry w_tilde := by
  rcases lt_or_ge 0 ry.mant with hypos | hyneg
  · exact hpos_case hfl ry hynorm hypos hemin rfl hlo hhi
  · have hm_ne : ry.mant ≠ 0 := by
      intro h0; have h := ry.isNormal_iff.mp hynorm; rw [h0, abs_zero] at h
      linarith [F.normalLower_pos]
    obtain ⟨⟨rw', hrw'_n, hrw'_e, hrw'_v⟩, hdiff'⟩ := hpos_case (isOptimalRound_neg_conj hfl)
      ry.neg (isNormal_neg_of_isNormal hynorm) (by rw [DekkerRepr.neg_mant]; omega)
      (by simpa using hemin) (DekkerRepr.neg_exp ry) (u := -w_tilde)
      (by rw [ry.toReal_neg]; linarith) (by rw [ry.toReal_neg]; linarith)
    dsimp only [normalExpAndDiff] at hrw'_v hdiff'
    rw [DekkerRepr.neg_exp] at hrw'_e hdiff'; rw [neg_neg] at hrw'_v
    rw [ry.toReal_neg, neg_neg] at hdiff'
    refine ⟨⟨rw'.neg, isNormal_neg_of_isNormal hrw'_n, by simpa using hrw'_e,
      by rw [rw'.toReal_neg, hrw'_v, neg_neg]⟩, ?_⟩
    simp only [diffCandidates, Set.mem_insert_iff, Set.mem_singleton_iff] at hdiff' ⊢
    rcases hdiff' with h | h | h | h | h <;>
      first | left; linarith | right; left; linarith | right; right; left; linarith
            | right; right; right; left; linarith | right; right; right; right; linarith

private lemma same_exp_diff_mem {F : DekkerFormat} {ry rw : DekkerRepr F}
    (hexp : rw.exp = ry.exp) (hlo : ry.mant - 1 ≤ rw.mant) (hhi : rw.mant ≤ ry.mant + 1) :
    ry.toReal - rw.toReal ∈ diffCandidates F ry.exp := by
  simp only [diffCandidates, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases (show rw.mant = ry.mant - 1 ∨ rw.mant = ry.mant ∨ rw.mant = ry.mant + 1 by omega) with
    hm | hm | hm
  · right; right; right; left; rw [ry.toReal_def, rw.toReal_def, hexp, hm]; push_cast; ring
  · right; right; left; rw [ry.toReal_def, rw.toReal_def, hexp, hm]; ring
  · right; right; right; right; rw [ry.toReal_def, rw.toReal_def, hexp, hm]; push_cast; ring

private lemma round_and_sub_pos_le_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : 1 < F.prec) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hypos : 0 < ry.mant) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (F.base : ℝ) ^ ry.exp) : normalExpAndDiff F fl ry w_tilde := by
  have hnl_pos := F.normalLower_pos; have hnl_lt := normalLower_add_one_lt_mantBound ht
  have hnl_le := normalLower_le_mantBound_sub_two hb ht
  have hm_lo : F.normalLower ≤ ry.mant := by
    have h := ry.isNormal_iff.mp hynorm; rwa [abs_of_pos hypos] at h
  have hm_hi : ry.mant ≤ F.mantBound - 1 := le_trans (le_abs_self _) ry.abs_mant_le_pred
  have hstep_prev := normalLower_mul_zpow_eq_mantBound_pred_aux F ry.exp
  have hprev_two := binary_zpow_add_one hb (ry.exp - 1); rw [sub_add_cancel] at hprev_two
  rcases hm_lo.eq_or_lt with hm_min | hm_gt
  · have hy_val : ry.toReal = (F.normalLower : ℝ) * (F.base : ℝ) ^ ry.exp := by
      rw [ry.toReal_def, ← hm_min]
    have hfl_lo := pos_grid_le_round hfl (F.mantBound - 2) (ry.exp - 1) w_tilde (by omega)
      (by omega) (by omega) (by have := ry.exp_le_emax; omega)
      (by rw [hy_val, hstep_prev, hprev_two] at hlo; push_cast at hlo ⊢; linarith)
    have hfl_hi := round_le_pos_grid hfl (F.normalLower + 1) ry.exp w_tilde (by omega) hnl_lt
      ry.emin_le_exp ry.exp_le_emax (by rw [hy_val] at hhi; push_cast at hhi ⊢; linarith)
    obtain ⟨rw, hrw_n, hrw_v, ⟨hrw_e, hmlo, hmhi⟩ | ⟨hrw_e, hmlo, hmhi⟩⟩ :=
      F.exists_normal_repr_across_binade (hfl.mem w_tilde) hemin hnl_le hnl_lt hfl_lo hfl_hi
    · refine ⟨⟨rw, hrw_n, Or.inl hrw_e, hrw_v⟩, ?_⟩
      simp only [diffCandidates, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases (show rw.mant = F.mantBound - 2 ∨ rw.mant = F.mantBound - 1 by omega) with hm | hm
      · right; right; right; left
        rw [← hrw_v, rw.toReal_def, hrw_e, hm, hy_val, hstep_prev, hprev_two]; push_cast; ring
      · left; rw [← hrw_v, rw.toReal_def, hrw_e, hm, hy_val, hstep_prev]; push_cast; ring
    · exact ⟨⟨rw, hrw_n, Or.inr (Or.inl hrw_e), hrw_v⟩,
        hrw_v ▸ same_exp_diff_mem hrw_e (by omega) (by omega)⟩
  · rcases hm_hi.lt_or_eq with hm_int | hm_max
    · have hfl_lo := pos_grid_le_round hfl (ry.mant - 1) ry.exp w_tilde (by omega) (by omega)
        ry.emin_le_exp ry.exp_le_emax (by rw [ry.toReal_def] at hlo; push_cast at hlo ⊢; linarith)
      have hfl_hi := round_le_pos_grid hfl (ry.mant + 1) ry.exp w_tilde (by omega) (by omega)
        ry.emin_le_exp ry.exp_le_emax (by rw [ry.toReal_def] at hhi; push_cast at hhi ⊢; linarith)
      obtain ⟨rw, hrw_n, hrw_e, hmlo, hmhi, hrw_v⟩ := F.exists_normal_repr_of_mem_binade_Icc
        (hfl.mem w_tilde) ry.emin_le_exp (by omega) (by omega) hfl_lo hfl_hi
      exact ⟨⟨rw, hrw_n, Or.inr (Or.inl hrw_e), hrw_v⟩, hrw_v ▸ same_exp_diff_mem hrw_e hmlo hmhi⟩
    · have hy_val : ry.toReal = ((F.mantBound - 1 : ℤ) : ℝ) * (F.base : ℝ) ^ ry.exp := by
        rw [ry.toReal_def, hm_max]
      have hfl_lo := pos_grid_le_round hfl (F.mantBound - 2) ry.exp w_tilde (by omega) (by omega)
        ry.emin_le_exp ry.exp_le_emax (by rw [hy_val] at hlo; push_cast at hlo ⊢; linarith)
      rcases lt_or_ge (fl w_tilde) ((F.mantBound : ℝ) * (F.base : ℝ) ^ ry.exp) with hlt | hge
      · obtain ⟨rw, hrw_n, hrw_e, _, _, hrw_v⟩ := DekkerFormat.exists_normal_repr_of_mem_binade_Ico
          (hfl.mem w_tilde) ry.exp (F.mantBound - 2) ry.emin_le_exp hnl_le hfl_lo hlt
        exact ⟨⟨rw, hrw_n, Or.inr (Or.inl hrw_e), hrw_v⟩,
          hrw_v ▸ same_exp_diff_mem hrw_e (by omega) (by omega)⟩
      · have he_lt : ry.exp < F.emax := by
          rcases ry.exp_le_emax.lt_or_eq with h | he_eq
          · exact h
          · have hle := (abs_le.mp (F.abs_le_maxVal_of_mem_dekkerSet (hfl.mem w_tilde))).2
            have hlt_m := F.maxVal_lt_mantBound_mul_zpow_emax; rw [he_eq] at hge; linarith
        have hstep_next : (F.normalLower : ℝ) * (F.base : ℝ) ^ (ry.exp + 1) =
            (F.mantBound : ℝ) * (F.base : ℝ) ^ ry.exp := by
          simpa using normalLower_mul_zpow_eq_mantBound_pred_aux F (ry.exp + 1)
        have hfl_hi := round_le_pos_grid hfl F.normalLower (ry.exp + 1) w_tilde hnl_pos.le
          F.normalLower_lt_mantBound (by omega) (by omega)
          (by rw [hstep_next]; rw [hy_val] at hhi; push_cast at hhi; linarith)
        have hw_eq : fl w_tilde = (F.normalLower : ℝ) * (F.base : ℝ) ^ (ry.exp + 1) := by linarith
        obtain ⟨rw, hrw_n, hrw_e, hrw_v⟩ := exists_pos_normal_repr F F.normalLower (ry.exp + 1)
          le_rfl F.normalLower_lt_mantBound (by omega) (by omega)
        refine ⟨⟨rw, hrw_n, Or.inr (Or.inr hrw_e), hrw_v.trans hw_eq.symm⟩, Or.inr (Or.inr
          (Or.inr (Or.inr (Set.mem_singleton_iff.mpr
            (by rw [hy_val, hw_eq, hstep_next]; push_cast; ring)))))⟩

private lemma round_and_sub_le_one_combined {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : 1 < F.prec) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (F.base : ℝ) ^ ry.exp) :
    normalExpAndDiff F fl ry w_tilde :=
  reduce_to_pos_mant hfl ry hynorm hemin hlo hhi (fun hfl' r hr_n hr_p hr_e hexp _ hu_lo hu_hi ↦
    round_and_sub_pos_le_one hb ht hfl' r hr_n hr_p hr_e (hexp ▸ hu_lo) (hexp ▸ hu_hi))

/-- In a binary Dekker format (`t > 1`) under optimal rounding, rounding any real `w_tilde` in
`[ry.toReal - 2 ^ ry.exp, ry.toReal + 2 ^ ry.exp]` around a normal `ry` (`E_min < ry.exp`) yields
a normal representation at exponent `ry.exp - 1`, `ry.exp`, or `ry.exp + 1`. -/
theorem round_mem_normal_exp_of_abs_sub_le_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : 1 < F.prec) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (F.base : ℝ) ^ ry.exp) :
    ∃ rw : DekkerRepr F, rw.IsNormal ∧
      (rw.exp = ry.exp - 1 ∨ rw.exp = ry.exp ∨ rw.exp = ry.exp + 1) ∧ rw.toReal = fl w_tilde :=
  (round_and_sub_le_one_combined hb ht hfl ry hynorm hemin hlo hhi).1

/-- In a binary Dekker format (`t > 1`) under optimal rounding, for `w_tilde` in `[ry.toReal -
2 ^ ry.exp, ry.toReal + 2 ^ ry.exp]` around a normal `ry` (`E_min < ry.exp`), `ry.toReal -
fl w_tilde` lies in `{2 ^ (ry.exp - 1), -2 ^ (ry.exp - 1), 0, 2 ^ ry.exp, -2 ^ ry.exp}`. -/
theorem sub_round_mem_set_of_abs_sub_le_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : 1 < F.prec) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (F.base : ℝ) ^ ry.exp) :
    ry.toReal - fl w_tilde ∈ ({(F.base : ℝ) ^ (ry.exp - 1), -(F.base : ℝ) ^ (ry.exp - 1), 0,
      (F.base : ℝ) ^ ry.exp, -(F.base : ℝ) ^ ry.exp} : Set ℝ) :=
  (round_and_sub_le_one_combined hb ht hfl ry hynorm hemin hlo hhi).2

/-- Exact subtraction corollary on `[ry.toReal - 2 ^ ry.exp, ry.toReal + 2 ^ ry.exp]` (`t > 1`):
`ry.toReal - fl w_tilde` is representable at exponent `≥ ry.exp - 1` and rounds without error. -/
theorem exists_repr_sub_round_of_abs_sub_le_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : 1 < F.prec) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (F.base : ℝ) ^ ry.exp) :
    ∃ rz1 : DekkerRepr F, ry.exp - 1 ≤ rz1.exp ∧ rz1.toReal = ry.toReal - fl w_tilde ∧
      fl (ry.toReal - fl w_tilde) = ry.toReal - fl w_tilde :=
  exists_repr_of_mem_diffCandidates hfl hemin ry.exp_le_emax
    (sub_round_mem_set_of_abs_sub_le_one hb ht hfl ry hynorm hemin hlo hhi)

private lemma round_and_sub_pos_prec_one_half {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : F.prec = 1) (hfl : IsOptimalRound F.dekkerSet fl)
    (ry : DekkerRepr F) (hypos : 0 < ry.mant) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp) :
    normalExpAndDiff F fl ry w_tilde := by
  have hnl : F.normalLower = 1 := by rw [F.normalLower_def, hb, ht]; norm_num
  have hmb : F.mantBound = 2 := by rw [F.mantBound_def, hb, ht]; norm_num
  have hm1 : ry.mant = 1 := by rcases mant_cases_of_prec_one hb ht ry with h | h | h <;> omega
  have hy_val : ry.toReal = (F.base : ℝ) ^ ry.exp := by rw [ry.toReal_def, hm1]; ring
  have hbe_pos := zpow_pos F.base_pos ry.exp; have hhalf := half_mul_binary_zpow hb ry.exp
  have hnext := binary_zpow_add_one hb ry.exp
  have hfl_lo : (F.base : ℝ) ^ (ry.exp - 1) ≤ fl w_tilde := hfl.isFaithfulRound.ge_of_mem
    (zpow_mem_dekkerSet (by omega) (by have := ry.exp_le_emax; omega)) (by linarith)
  have hcases : fl w_tilde = (F.base : ℝ) ^ (ry.exp - 1) ∨ fl w_tilde = (F.base : ℝ) ^ ry.exp ∨
      (ry.exp < F.emax ∧ fl w_tilde = (F.base : ℝ) ^ (ry.exp + 1)) := by
    rcases ry.exp_le_emax.lt_or_eq with he_lt | he_eq
    · have hfl_hi : fl w_tilde ≤ (F.base : ℝ) ^ (ry.exp + 1) := hfl.isFaithfulRound.le_of_mem
        (zpow_mem_dekkerSet (by omega) (by omega)) (by linarith)
      have hm : fl w_tilde ∈ Set.Icc ((F.base : ℝ) ^ (ry.exp - 1)) ((F.base : ℝ) ^ (ry.exp + 1)) ∩
          F.dekkerSet := ⟨⟨hfl_lo, hfl_hi⟩, hfl.mem _⟩
      rw [F.Icc_inter_dekkerSet_prec_one hb ht hemin he_lt] at hm
      rcases hm with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨he_lt, h⟩)
    · have hmax : F.maxVal = (F.base : ℝ) ^ ry.exp := by rw [F.maxVal_def, hmb, he_eq]; ring
      have hle := hmax ▸ (abs_le.mp (F.abs_le_maxVal_of_mem_dekkerSet (hfl.mem w_tilde))).2
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨rw, _, hrw_e, _, _, hrw_v⟩ := DekkerFormat.exists_normal_repr_of_mem_binade_Ico
          (hfl.mem w_tilde) (ry.exp - 1) 1 (by omega) (by omega) (by simpa using hfl_lo)
          (by rw [hmb, ← hhalf]; linarith)
        left; rw [← hrw_v, rw.toReal_def, show rw.mant = 1 by omega, hrw_e]; ring
      · exact Or.inr (Or.inl heq)
  simp only [normalExpAndDiff, diffCandidates, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hcases with hw | hw | ⟨he_lt, hw⟩
  · obtain ⟨rw, hn, he, hv⟩ := exists_pos_normal_repr F 1 (ry.exp - 1) (by omega) (by omega)
      (by omega) (by have := ry.exp_le_emax; omega)
    exact ⟨⟨rw, hn, Or.inl he, by simpa [hw] using hv⟩, Or.inl (by rw [hy_val, hw]; linarith)⟩
  · obtain ⟨rw, hn, he, hv⟩ := exists_pos_normal_repr F 1 ry.exp (by omega) (by omega)
      ry.emin_le_exp ry.exp_le_emax
    exact ⟨⟨rw, hn, Or.inr (Or.inl he), by simpa [hw] using hv⟩,
      Or.inr (Or.inr (Or.inl (by rw [hy_val, hw, sub_self])))⟩
  · obtain ⟨rw, hn, he, hv⟩ := exists_pos_normal_repr F 1 (ry.exp + 1) (by omega) (by omega)
      (by omega) (by omega)
    exact ⟨⟨rw, hn, Or.inr (Or.inr he), by simpa [hw] using hv⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (by rw [hy_val, hw, hnext]; ring))))⟩

private lemma round_and_sub_le_half_combined {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp) :
    normalExpAndDiff F fl ry w_tilde := by
  rcases F.one_le_prec.eq_or_lt with ht1 | ht_gt
  · exact reduce_to_pos_mant hfl ry hynorm hemin hlo hhi (fun hfl' r _ hr_p hr_e hexp _ hu_lo
      hu_hi ↦ round_and_sub_pos_prec_one_half hb ht1.symm hfl' r hr_p hr_e
        (hexp ▸ hu_lo) (hexp ▸ hu_hi))
  · have := zpow_pos F.base_pos ry.exp
    exact round_and_sub_le_one_combined hb ht_gt hfl ry hynorm hemin (by linarith) (by linarith)

/-- In any binary Dekker format (`t ≥ 1`) under optimal rounding, rounding `w_tilde` in
`[ry.toReal - (1/2) * 2 ^ ry.exp, ry.toReal + (1/2) * 2 ^ ry.exp]` around a normal `ry`
(`E_min < ry.exp`) yields a normal representation in bin `ry.exp - 1`, `ry.exp`, or `ry.exp + 1`. -/
theorem round_mem_normal_exp_of_abs_sub_le_half {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp) :
    ∃ rw : DekkerRepr F, rw.IsNormal ∧
      (rw.exp = ry.exp - 1 ∨ rw.exp = ry.exp ∨ rw.exp = ry.exp + 1) ∧ rw.toReal = fl w_tilde :=
  (round_and_sub_le_half_combined hb hfl ry hynorm hemin hlo hhi).1

/-- In any binary Dekker format (`t ≥ 1`) under optimal rounding, for `w_tilde` in `[ry.toReal -
(1/2) * 2 ^ ry.exp, ry.toReal + (1/2) * 2 ^ ry.exp]` around a normal `ry` (`E_min < ry.exp`),
`ry.toReal - fl w_tilde` lies in `{2 ^ (ry.exp - 1), -2 ^ (ry.exp - 1), 0, 2 ^ ry.exp,
-2 ^ ry.exp}`. -/
theorem sub_round_mem_set_of_abs_sub_le_half {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp) :
    ry.toReal - fl w_tilde ∈ ({(F.base : ℝ) ^ (ry.exp - 1), -(F.base : ℝ) ^ (ry.exp - 1), 0,
      (F.base : ℝ) ^ ry.exp, -(F.base : ℝ) ^ ry.exp} : Set ℝ) :=
  (round_and_sub_le_half_combined hb hfl ry hynorm hemin hlo hhi).2

/-- Exact subtraction corollary on `[ry.toReal - (1/2) * 2 ^ ry.exp, ry.toReal + (1/2) *
2 ^ ry.exp]`: `ry.toReal - fl w_tilde` is representable at exponent `≥ ry.exp - 1` and rounds
without error. -/
theorem exists_repr_sub_round_of_abs_sub_le_half {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (hfl : IsOptimalRound F.dekkerSet fl) (ry : DekkerRepr F)
    (hynorm : ry.IsNormal) (hemin : F.emin < ry.exp) {w_tilde : ℝ}
    (hlo : ry.toReal - (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp ≤ w_tilde)
    (hhi : w_tilde ≤ ry.toReal + (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp) :
    ∃ rz1 : DekkerRepr F, ry.exp - 1 ≤ rz1.exp ∧ rz1.toReal = ry.toReal - fl w_tilde ∧
      fl (ry.toReal - fl w_tilde) = ry.toReal - fl w_tilde :=
  exists_repr_of_mem_diffCandidates hfl hemin ry.exp_le_emax
    (sub_round_mem_set_of_abs_sub_le_half hb hfl ry hynorm hemin hlo hhi)

/-- Sharpness of `1 < F.prec` for unit-binade normal representations: when `F.prec = 1`, `0` lies
in `[ry.toReal - 2 ^ ry.exp, ry.toReal + 2 ^ ry.exp]` for `ry = 1 * 2 ^ 0`, yet `F.rn 0 = 0`
admits no normal representation. -/
theorem exists_prec_one_not_normal_in_unit_interval :
    let F := binaryFormat 1 le_rfl (-2) 2 (by decide)
    ∃ (ry : DekkerRepr F) (w_tilde : ℝ), ry.IsNormal ∧ F.emin < ry.exp ∧
      ry.toReal - (F.base : ℝ) ^ ry.exp ≤ w_tilde ∧ w_tilde ≤ ry.toReal + (F.base : ℝ) ^ ry.exp ∧
      ¬ ∃ rw : DekkerRepr F, rw.IsNormal ∧ rw.toReal = F.rn w_tilde := by
  intro F; have hnl : F.normalLower = 1 := by rw [DekkerFormat.normalLower_def]; simp [F]
  have hmb : F.mantBound = 2 := by rw [DekkerFormat.mantBound_def]; simp [F]
  let ry : DekkerRepr F := ⟨1, 0, by rw [hmb]; decide, by simp [F], by simp [F]⟩
  refine ⟨ry, 0, by rw [DekkerRepr.isNormal_iff, hnl]; dsimp only [ry]; decide, by simp [F, ry],
    by rw [DekkerRepr.toReal_mk]; norm_num [F], by rw [DekkerRepr.toReal_mk]; norm_num [F], ?_⟩
  rintro ⟨rw, hrw_n, hrw_v⟩; rw [F.rn_zero, rw.toReal_eq_zero_iff] at hrw_v
  have hge := rw.isNormal_iff.mp hrw_n; rw [hrw_v, hnl, abs_zero] at hge; omega

/-! ### Single-bit precision (`F.prec = 1`) exactness when `rz.exp = ry.exp + 1` -/

private lemma sub_round_case4_prec_one_pos {F : DekkerFormat} {fl : ℝ → ℝ} (hb : F.base = 2)
    (ht : F.prec = 1) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry rz : DekkerRepr F)
    (hd : rx.exp < ry.exp) (hemin : F.emin < ry.exp) (hy1 : ry.mant = 1) (hx_ne : rx.mant ≠ 0)
    (hz_ne : rz.mant ≠ 0) (hrz : rz.toReal = fl (rx.toReal + ry.toReal)) (hez : rz.exp = ry.exp + 1)
    : ry.toReal - fl (rz.toReal - rx.toReal) = 0 ∨
      ry.toReal - fl (rz.toReal - rx.toReal) = -(F.base : ℝ) ^ ry.exp := by
  have hby_pos := zpow_pos F.base_pos ry.exp; have hbz_pos := zpow_pos F.base_pos rz.exp
  have hbx_pos := zpow_pos F.base_pos rx.exp
  have hy_val : ry.toReal = (F.base : ℝ) ^ ry.exp := by rw [ry.toReal_def, hy1]; ring
  have hhalf := half_mul_binary_zpow hb ry.exp; have hnext := binary_zpow_add_one hb ry.exp
  have hz_c : rz.mant = -1 ∨ rz.mant = 1 := by
    rcases mant_cases_of_prec_one hb ht rz with h | h | h <;> omega
  have hx_c : rx.mant = -1 ∨ rx.mant = 1 := by
    rcases mant_cases_of_prec_one hb ht rx with h | h | h <;> omega
  have hx_abs_m : |rx.mant| = 1 := by rcases hx_c with h | h <;> simp [h]
  have hx_abs_le : |rx.toReal| ≤ (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp := by
    rw [rx.abs_toReal, ← Int.cast_abs, hx_abs_m, Int.cast_one, one_mul, hhalf]
    exact zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega)
  have hsum_pos : 0 < rx.toReal + ry.toReal := by have := (abs_le.mp hx_abs_le).1; linarith
  have hfl_nn := hrz ▸ hfl.isFaithfulRound.ge_of_mem F.zero_mem_dekkerSet hsum_pos.le
  have hz1 : rz.mant = 1 := hz_c.resolve_left fun hzn ↦ by
    rw [rz.toReal_def, hzn] at hfl_nn; push_cast at hfl_nn; linarith
  have hz_val : rz.toReal = 2 * (F.base : ℝ) ^ ry.exp := by
    rw [rz.toReal_def, hz1, hez, hnext]; ring
  have hx1 : rx.mant = 1 := hx_c.resolve_left fun hxn ↦ by
    have hx_neg : rx.toReal < 0 := by rw [rx.toReal_def, hxn]; push_cast; linarith
    have := hrz ▸ hfl.isFaithfulRound.le_of_mem (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩) (by linarith)
    linarith
  have hexp_x : rx.exp = ry.exp - 1 := by
    by_contra hne
    have hq : (F.base : ℝ) ^ (ry.exp - 2) = (1 / 4 : ℝ) * (F.base : ℝ) ^ ry.exp := by
      have h1 := binary_zpow_add_one hb (ry.exp - 2)
      rw [show ry.exp - 2 + 1 = ry.exp - 1 by ring] at h1; linarith
    have hx_le_q : rx.toReal ≤ (1 / 4 : ℝ) * (F.base : ℝ) ^ ry.exp := by
      rw [rx.toReal_def, hx1, Int.cast_one, one_mul, ← hq]
      exact zpow_le_zpow_right₀ F.one_lt_base_real.le (by omega)
    have hx_pos : 0 < rx.toReal := by rw [rx.toReal_def, hx1]; positivity
    have hdist := hfl.abs_sub_le (rx.toReal + ry.toReal) (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩)
    rw [← hrz, hz_val, hy_val, abs_of_nonneg (by linarith : 0 ≤ 2 * (F.base : ℝ) ^ ry.exp -
        (rx.toReal + (F.base : ℝ) ^ ry.exp)),
      show (F.base : ℝ) ^ ry.exp - (rx.toReal + (F.base : ℝ) ^ ry.exp) = -rx.toReal by ring,
      abs_neg, abs_of_pos hx_pos] at hdist; linarith
  have hx_val : rx.toReal = (1 / 2 : ℝ) * (F.base : ℝ) ^ ry.exp := by
    rw [rx.toReal_def, hx1, hexp_x, ← hhalf]; ring
  have hw_ge_y : (F.base : ℝ) ^ ry.exp ≤ fl (rz.toReal - rx.toReal) :=
    hy_val ▸ hfl.isFaithfulRound.ge_of_mem (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩) (by linarith)
  have hz_eq : rz.toReal = (F.base : ℝ) ^ (ry.exp + 1) := by rw [hz_val, ← hnext]
  have hw_le_z : fl (rz.toReal - rx.toReal) ≤ (F.base : ℝ) ^ (ry.exp + 1) :=
    hz_eq ▸ hfl.isFaithfulRound.le_of_mem (F.mem_dekkerSet_iff.mpr ⟨rz, rfl⟩) (by linarith)
  have hmem : fl (rz.toReal - rx.toReal) ∈
      Set.Icc ((F.base : ℝ) ^ (ry.exp - 1)) ((F.base : ℝ) ^ (ry.exp + 1)) ∩ F.dekkerSet :=
    ⟨⟨by linarith, hw_le_z⟩, hfl.mem _⟩
  rw [F.Icc_inter_dekkerSet_prec_one hb ht hemin (by have := rz.exp_le_emax; omega)] at hmem
  rcases hmem with hw | hw | hw
  · linarith
  · left; rw [hy_val, hw, sub_self]
  · right; rw [hy_val, hw, hnext]; ring

/-- In a single-bit binary Dekker format (`β = 2`, `t = 1`) under optimal rounding, if `rx.exp <
ry.exp`, `E_min < ry.exp`, `ry` is normal, and `rz` represents `fl (rx.toReal + ry.toReal)` at
exponent `ry.exp + 1`, then `ry.toReal - fl (rz.toReal - rx.toReal)` lies in
`{0, 2 ^ ry.exp, -2 ^ ry.exp}`. -/
theorem sub_round_mem_set_case4_prec_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : F.prec = 1) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry rz :
      DekkerRepr F) (hd : rx.exp < ry.exp) (hemin : F.emin < ry.exp) (hynorm : ry.IsNormal)
    (hrz : rz.toReal = fl (rx.toReal + ry.toReal)) (hez : rz.exp = ry.exp + 1) :
    ry.toReal - fl (rz.toReal - rx.toReal) ∈
      ({0, (F.base : ℝ) ^ ry.exp, -(F.base : ℝ) ^ ry.exp} : Set ℝ) := by
  by_cases hz0 : rz.mant = 0
  · have hrz0 := rz.toReal_eq_zero_iff.mpr hz0
    have hexact := flAdd_exact_of_exp_emin hfl.isFaithfulRound rx ry (DekkerRepr.zero F)
      ((DekkerRepr.toReal_zero F).trans (hrz0 ▸ hrz)) (DekkerRepr.zero_exp F)
    rw [show rz.toReal - rx.toReal = ry.toReal by linarith,
      hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩), sub_self]; simp
  · by_cases hx0 : rx.mant = 0
    · have hrx0 := rx.toReal_eq_zero_iff.mpr hx0
      rw [hrx0, sub_zero, hrz, hrx0, zero_add, hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩),
        hfl.eq_self (F.mem_dekkerSet_iff.mpr ⟨ry, rfl⟩), sub_self]; simp
    · have hnl : F.normalLower = 1 := by rw [F.normalLower_def, hb, ht]; norm_num
      have hy_ne : ry.mant ≠ 0 := by
        intro h0; have h := ry.isNormal_iff.mp hynorm; rw [h0, hnl, abs_zero] at h; omega
      rcases (show ry.mant = 1 ∨ ry.mant = -1 by
        rcases mant_cases_of_prec_one hb ht ry with h | h | h <;> omega) with hy1 | hyn1
      · rcases sub_round_case4_prec_one_pos hb ht hfl rx ry rz hd hemin hy1 hx0 hz0 hrz hez with
          h | h <;> simp [h]
      · have hrz_neg : rz.neg.toReal = (fun u ↦ -fl (-u)) (rx.neg.toReal + ry.neg.toReal) := by
          dsimp only; rw [rz.toReal_neg, rx.toReal_neg, ry.toReal_neg,
            show -rx.toReal + -ry.toReal = -(rx.toReal + ry.toReal) by ring, neg_neg, hrz]
        have hpos := sub_round_case4_prec_one_pos hb ht (isOptimalRound_neg_conj hfl) rx.neg ry.neg
          rz.neg (by simpa using hd) (by simpa using hemin)
          (by rw [DekkerRepr.neg_mant, hyn1]; rfl) (by simpa using hx0) (by simpa using hz0)
          hrz_neg (by simpa using hez)
        rw [ry.toReal_neg, rz.toReal_neg, rx.toReal_neg, DekkerRepr.neg_exp,
          show -rz.toReal - -rx.toReal = -(rz.toReal - rx.toReal) by ring, neg_neg] at hpos
        rcases hpos with h0 | hn
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))

/-- Exact subtraction corollary for single-bit binary Dekker formats (`β = 2`, `t = 1`) when
`rz.exp = ry.exp + 1`: `ry.toReal - fl (rz.toReal - rx.toReal)` is representable at exponent
`≥ ry.exp - 1` and rounds without error. -/
theorem exists_repr_sub_round_case4_prec_one {F : DekkerFormat} {fl : ℝ → ℝ}
    (hb : F.base = 2) (ht : F.prec = 1) (hfl : IsOptimalRound F.dekkerSet fl) (rx ry rz :
      DekkerRepr F) (hd : rx.exp < ry.exp) (hemin : F.emin < ry.exp) (hynorm : ry.IsNormal)
    (hrz : rz.toReal = fl (rx.toReal + ry.toReal)) (hez : rz.exp = ry.exp + 1) :
    ∃ rz1 : DekkerRepr F, ry.exp - 1 ≤ rz1.exp ∧
      rz1.toReal = ry.toReal - fl (rz.toReal - rx.toReal) ∧
      fl (ry.toReal - fl (rz.toReal - rx.toReal)) = ry.toReal - fl (rz.toReal - rx.toReal) := by
  have hmem := sub_round_mem_set_case4_prec_one hb ht hfl rx ry rz hd hemin hynorm hrz hez
  refine exists_repr_of_mem_diffCandidates hfl hemin ry.exp_le_emax ?_
  rcases hmem with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Papers.arxiv_2602_19452
