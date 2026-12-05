module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.FractonDimension

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Asymptotic Rate Scaling and Exact Distance `d_X = d_Z = L` of Fracton QBP Codes

Formalizes the asymptotic rate scaling `k = Θ(L^(p-2)) = Θ(n^(1 - 2/p))` and exact CSS code
distances `d_Z = d_X = d = L` of `(p, p - 1, 0)` fracton QBP codes built from `p` copies of
`rep1DCode L` (`arXiv:2601.22363v1`, `QBP20260129.tex:182, 265`) under standard Lean axioms:

1. Asymptotic bounds `p * L^(p-2) ≤ logicalDim ≤ p * (p - 1) * L^(p-2)` and `k^p = Θ(n^(p-2))`;
2. Explicit weight-`L` anticommuting logical operators `logicalZString`, `logicalXString`;
3. Pivot-missing-coordinate lower bounds giving `zDist = xDist = dist = L`;
4. Concrete non-vacuity witnesses at `(p, L) = (2, 3), (3, 3), (4, 3), (3, 1)`.

## Main declarations

* `Papers.arxiv_2601_22363.fractonQBPCode_logicalDim_ge`, `fractonQBPCode_logicalDim_le`,
  `fractonQBPCode_logicalDim_pow_bounds`.
* `Papers.arxiv_2601_22363.logicalZString`, `logicalXString`, `fractonQBPCode_zDist`,
  `fractonQBPCode_xDist`, `fractonQBPCode_dist`.
* `Papers.arxiv_2601_22363.fractonQBPCode_2_3_params`, `fractonQBPCode_3_3_params`,
  `fractonQBPCode_4_3_params`, `fractonQBPCode_3_1_params`.

## Source correspondence

* `QBP20260129.tex:182, 265`: `[[p L^p, Θ(L^(p-2)), L]]` code parameters and `Θ(n^(1 - 2/p))`
  scaling for `(p, p - 1, 0)` QBP codes built from `C^{1D}`.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### 1. Asymptotic Rate Bounds (`k = Θ(L^(p-2)) = Θ(n^(1 - 2/p))`) -/

section AsymptoticBounds

private lemma pow_sub_pred_pow_bounds (k L : ℕ) (hL : 1 ≤ L) :
    L ^ k ≤ L ^ (k + 1) - (L - 1) ^ (k + 1) ∧
      L ^ (k + 1) - (L - 1) ^ (k + 1) ≤ (k + 1) * L ^ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_zero, pow_one, one_mul]
    omega
  | succ k ih =>
    have hpow_le : (L - 1) ^ (k + 1) ≤ L ^ (k + 1) := Nat.pow_le_pow_left (Nat.sub_le L 1) _
    have hid : L ^ (k + 2) - (L - 1) ^ (k + 2) =
        (L ^ (k + 1) - (L - 1) ^ (k + 1)) * (L - 1) + L ^ (k + 1) := by
      have h1 : L ^ (k + 2) = L ^ (k + 1) * (L - 1) + L ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_add_one, Nat.sub_add_cancel hL]
      have h2 : (L - 1) ^ (k + 2) = (L - 1) ^ (k + 1) * (L - 1) := Nat.pow_succ _ _
      have h3 : (L - 1) ^ (k + 1) * (L - 1) ≤ L ^ (k + 1) * (L - 1) :=
        Nat.mul_le_mul_right _ hpow_le
      rw [h1, h2, Nat.mul_sub_right_distrib]
      omega
    rw [hid]
    refine ⟨Nat.le_add_left _ _, ?_⟩
    have hmul : (L ^ (k + 1) - (L - 1) ^ (k + 1)) * (L - 1) ≤ (k + 1) * L ^ (k + 1) := by
      calc (L ^ (k + 1) - (L - 1) ^ (k + 1)) * (L - 1)
          ≤ ((k + 1) * L ^ k) * L := Nat.mul_le_mul ih.2 (Nat.sub_le L 1)
        _ = (k + 1) * L ^ (k + 1) := by rw [Nat.pow_succ]; ring
    have hadd : (k + 1) * L ^ (k + 1) + L ^ (k + 1) = (k + 2) * L ^ (k + 1) := by ring
    calc (L ^ (k + 1) - (L - 1) ^ (k + 1)) * (L - 1) + L ^ (k + 1)
        ≤ (k + 1) * L ^ (k + 1) + L ^ (k + 1) := Nat.add_le_add_right hmul _
      _ = (k + 2) * L ^ (k + 1) := hadd

/-- Lower asymptotic rate bound (`2 ≤ p`, `NeZero L`):
`p * L ^ (p - 2) ≤ (fractonQBPCode p L).logicalDim`. -/
theorem fractonQBPCode_logicalDim_ge (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    p * L ^ (p - 2) ≤ (fractonQBPCode p L).logicalDim := by
  rw [fractonQBPCode_logicalDim p L hp]
  have hb := (pow_sub_pred_pow_bounds (p - 2) L NeZero.one_le).1
  rw [show p - 2 + 1 = p - 1 by omega] at hb
  exact Nat.mul_le_mul_left p hb

/-- Upper asymptotic rate bound (`2 ≤ p`, `NeZero L`):
`(fractonQBPCode p L).logicalDim ≤ p * (p - 1) * L ^ (p - 2)`. -/
theorem fractonQBPCode_logicalDim_le (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).logicalDim ≤ p * (p - 1) * L ^ (p - 2) := by
  rw [fractonQBPCode_logicalDim p L hp]
  have hb := (pow_sub_pred_pow_bounds (p - 2) L NeZero.one_le).2
  rw [show p - 2 + 1 = p - 1 by omega] at hb
  calc p * (L ^ (p - 1) - (L - 1) ^ (p - 1))
      ≤ p * ((p - 1) * L ^ (p - 2)) := Nat.mul_le_mul_left p hb
    _ = p * (p - 1) * L ^ (p - 2) := by ring

/-- `n ^ (1 - 2/p)` scaling form (`k ^ p = Θ(n ^ (p - 2))`) for `2 ≤ p`, `NeZero L`:
`p ^ 2 * n ^ (p - 2) ≤ k ^ p ≤ p ^ 2 * (p - 1) ^ p * n ^ (p - 2)` where `n = p * L ^ p`. -/
theorem fractonQBPCode_logicalDim_pow_bounds (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    p ^ 2 * (Fintype.card
      (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1))) ^ (p - 2) ≤
        (fractonQBPCode p L).logicalDim ^ p ∧
      (fractonQBPCode p L).logicalDim ^ p ≤
        p ^ 2 * (p - 1) ^ p * (Fintype.card
          (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1))) ^ (p - 2) := by
  rw [card_fractonQBPCode_qubits p L hp]
  have hlo := Nat.pow_le_pow_left (fractonQBPCode_logicalDim_ge p L hp) p
  have hhi := Nat.pow_le_pow_left (fractonQBPCode_logicalDim_le p L hp) p
  have hnp : p ^ 2 * (p * L ^ p) ^ (p - 2) = (p * L ^ (p - 2)) ^ p := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p (p - 2), ← mul_assoc, ← pow_add,
      show 2 + (p - 2) = p by omega]
  have hnp2 : p ^ 2 * (p - 1) ^ p * (p * L ^ p) ^ (p - 2) =
      (p * (p - 1) * L ^ (p - 2)) ^ p := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm p (p - 2)]
    calc p ^ 2 * (p - 1) ^ p * (p ^ (p - 2) * L ^ ((p - 2) * p))
        = (p ^ 2 * p ^ (p - 2)) * (p - 1) ^ p * L ^ ((p - 2) * p) := by ring
      _ = p ^ p * (p - 1) ^ p * L ^ ((p - 2) * p) := by
          rw [← pow_add, show 2 + (p - 2) = p by omega]
  rw [hnp, hnp2]
  exact ⟨hlo, hhi⟩

end AsymptoticBounds

/-! ### 2. Exact Code Distances `d_Z = d_X = d = L` -/

section CodeDistances

private lemma coe_tpChainGroupEquiv_symm {p k : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Fintype (Bit i)] [∀ i, Fintype (Check i)] (f : TPBasisIdx Bit Check k → ZMod 2) :
    ((tpChainGroupEquiv Bit Check k).symm f : GlobalSpace Bit Check) =
      ∑ q : TPBasisIdx Bit Check k, f q • globalBasis q.1 := by
  classical
  let eSymm := (tpChainGroupEquiv Bit Check k).symm.toLinearMap
  have h1 : eSymm f =
      ∑ q : TPBasisIdx Bit Check k,
        f q • eSymm (Pi.single q (1 : ZMod 2)) := by
    have hf : f = ∑ q : TPBasisIdx Bit Check k, f q • Pi.single q (1 : ZMod 2) := by
      funext q'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hf]
    simp_rw [map_sum, map_smul]
  change (eSymm f : GlobalSpace Bit Check) = _
  rw [h1, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Submodule.coe_smul_of_tower, LinearEquiv.coe_toLinearMap, coe_tpChainGroupEquiv_symm_single]

private lemma adaptedLocalBasis_repr_local_inl_eq_zero {L : ℕ} [NeZero L] (m₀ u : Fin L)
    (hu : u ≠ m₀) :
    (adaptedLocalBasis L m₀).repr (localSpaceBasis (Fin L) (Fin L) (.inl u)) (.inl m₀) = 0 := by
  rw [localSpaceBasis_inl, ← rep1DBitBasis_of_ne L hu, ← adaptedLocalBasis_inl, Basis.repr_self,
    Finsupp.single_apply]
  simp [hu]

private lemma adaptedLocalBasis_repr_local_inr_eq_zero {L : ℕ} [NeZero L] (m₀ c : Fin L) :
    (adaptedLocalBasis L m₀).repr (localSpaceBasis (Fin L) (Fin L) (.inr c)) (.inl m₀) = 0 := by
  rw [localSpaceBasis_inr]
  have hmem : ((0 : Fin L → ZMod 2), Pi.single c (1 : ZMod 2)) ∈
      Submodule.span (ZMod 2) ((adaptedLocalBasis L m₀) '' Set.range Sum.inr) := by
    have hsp : Pi.single c (1 : ZMod 2) ∈
        Submodule.span (ZMod 2) (Set.range (rep1DCheckBasis L m₀)) := by
      rw [(rep1DCheckBasis L m₀).span_eq]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    obtain ⟨a, ha⟩ := hsp
    have hpair : ((0 : Fin L → ZMod 2), Pi.single c (1 : ZMod 2)) =
        ∑ k : Fin L, a k • adaptedLocalBasis L m₀ (.inr k) := by
      rw [← ha]
      ext i
      · simp [Prod.fst_sum, Finset.sum_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, adaptedLocalBasis_inr]
    rw [hpair]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨.inr k, ⟨k, rfl⟩, rfl⟩)
  rw [Basis.mem_span_image] at hmem
  by_contra hnz
  have hbad := hmem (Finsupp.mem_support_iff.mpr hnz)
  rcases hbad with ⟨k, hk⟩
  cases hk

/-- Explicit weight-`L` logical `Z` string operator (`2 ≤ p`, `NeZero L`): constant `1` on axis
`0`, check `0` on axis `1`, and bit `0` on axes `≥ 2`. -/
def logicalZString (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) → ZMod 2 :=
  fun q ↦ if ∃ t : Fin L,
      q.1 = (fun i : Fin p ↦
        if i = ⟨0, by omega⟩ then .inl t
        else if i = ⟨1, by omega⟩ then .inr 0 else .inl 0)
    then 1 else 0

/-- Definitional unfolding of `logicalZString`. -/
theorem logicalZString_def (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    logicalZString p L hp =
      (fun q ↦ if ∃ t : Fin L,
        q.1 = (fun i : Fin p ↦
          if i = ⟨0, by omega⟩ then .inl t
          else if i = ⟨1, by omega⟩ then .inr 0 else .inl 0)
      then 1 else 0) :=
  (rfl)

/-- Explicit weight-`L` logical `X` string operator (`2 ≤ p`, `NeZero L`): bit `0` on axis `0`,
constant `1` check on axis `1`, and bit `0` on axes `≥ 2`. -/
def logicalXString (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) → ZMod 2 :=
  fun q ↦ if ∃ t : Fin L,
      q.1 = (fun i : Fin p ↦ if i = ⟨1, by omega⟩ then .inr t else .inl 0)
    then 1 else 0

/-- Definitional unfolding of `logicalXString`. -/
theorem logicalXString_def (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    logicalXString p L hp =
      (fun q ↦ if ∃ t : Fin L,
        q.1 = (fun i : Fin p ↦ if i = ⟨1, by omega⟩ then .inr t else .inl 0)
      then 1 else 0) :=
  (rfl)

private def zStringIdx {p L : ℕ} [NeZero L] (hp : 2 ≤ p) (t : Fin L) :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) :=
  ⟨fun i ↦
      if i = ⟨0, by omega⟩ then .inl t
      else if i = ⟨1, by omega⟩ then .inr 0 else .inl 0, by
    have hbs : bitSupport (fun i : Fin p ↦
        if i = ⟨0, by omega⟩ then (.inl t : Fin L ⊕ Fin L)
        else if i = ⟨1, by omega⟩ then .inr 0 else .inl 0) =
        Finset.univ.erase ⟨1, by omega⟩ := by
      ext i
      simp only [mem_bitSupport_iff, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
        simp [h01]
      · by_cases hi1 : i = ⟨1, by omega⟩ <;> simp [hi0, hi1]
    rw [hbs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]⟩

private def xStringIdx {p L : ℕ} [NeZero L] (hp : 2 ≤ p) (t : Fin L) :
    TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) :=
  ⟨fun i ↦ if i = ⟨1, by omega⟩ then .inr t else .inl 0, by
    have hbs : bitSupport (fun i : Fin p ↦
        if i = ⟨1, by omega⟩ then (.inr t : Fin L ⊕ Fin L) else .inl 0) =
        Finset.univ.erase ⟨1, by omega⟩ := by
      ext i
      simp only [mem_bitSupport_iff, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hi1 : i = ⟨1, by omega⟩ <;> simp [hi1]
    rw [hbs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]⟩

private lemma zStringIdx_injective {p L : ℕ} [NeZero L] (hp : 2 ≤ p) :
    Function.Injective (zStringIdx (L := L) hp) := by
  intro t₁ t₂ h
  have h0 := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  simpa [zStringIdx, h01] using h0

private lemma xStringIdx_injective {p L : ℕ} [NeZero L] (hp : 2 ≤ p) :
    Function.Injective (xStringIdx (L := L) hp) := by
  intro t₁ t₂ h
  have h1 := congrFun (congrArg Subtype.val h) ⟨1, by omega⟩
  simpa [xStringIdx] using h1

/-- Hamming weight of `logicalZString p L hp` is `L`. -/
theorem hammingNorm_logicalZString (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    hammingNorm (logicalZString p L hp) = L := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (logicalZString p L hp) = Finset.univ.image (zStringIdx hp) := by
    ext q
    simp only [CSSCode.mem_support_iff, logicalZString_def, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hq
      by_cases hex : ∃ t : Fin L, q.1 = (zStringIdx hp t).1
      · obtain ⟨t, ht⟩ := hex; exact ⟨t, Subtype.ext ht.symm⟩
      · change (if ∃ t : Fin L, q.1 = (zStringIdx hp t).1 then (1 : ZMod 2) else 0) ≠ 0 at hq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex] at hq
        exact absurd rfl hq
    · rintro ⟨t, rfl⟩
      have hex : ∃ t' : Fin L, (zStringIdx hp t).1 = (zStringIdx hp t').1 := ⟨t, rfl⟩
      change (if ∃ t' : Fin L, (zStringIdx hp t).1 = (zStringIdx hp t').1
        then (1 : ZMod 2) else 0) ≠ 0
      rw [ite_eq_left hex]
      exact one_ne_zero
  rw [hsupp, Finset.card_image_of_injective _ (zStringIdx_injective hp), Finset.card_univ,
    Fintype.card_fin]

/-- Hamming weight of `logicalXString p L hp` is `L`. -/
theorem hammingNorm_logicalXString (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    hammingNorm (logicalXString p L hp) = L := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (logicalXString p L hp) = Finset.univ.image (xStringIdx hp) := by
    ext q
    simp only [CSSCode.mem_support_iff, logicalXString_def, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hq
      by_cases hex : ∃ t : Fin L, q.1 = (xStringIdx hp t).1
      · obtain ⟨t, ht⟩ := hex; exact ⟨t, Subtype.ext ht.symm⟩
      · change (if ∃ t : Fin L, q.1 = (xStringIdx hp t).1 then (1 : ZMod 2) else 0) ≠ 0 at hq
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex] at hq
        exact absurd rfl hq
    · rintro ⟨t, rfl⟩
      have hex : ∃ t' : Fin L, (xStringIdx hp t).1 = (xStringIdx hp t').1 := ⟨t, rfl⟩
      change (if ∃ t' : Fin L, (xStringIdx hp t).1 = (xStringIdx hp t').1
        then (1 : ZMod 2) else 0) ≠ 0
      rw [ite_eq_left hex]
      exact one_ne_zero
  rw [hsupp, Finset.card_image_of_injective _ (xStringIdx_injective hp), Finset.card_univ,
    Fintype.card_fin]

/-- `logicalXString p L hp` and `logicalZString p L hp` anticommute: dot product is `1`. -/
theorem logicalXString_dotProduct_logicalZString (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    logicalXString p L hp ⬝ᵥ logicalZString p L hp = 1 := by
  classical
  have h01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  let q₀ : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) :=
    xStringIdx hp 0
  have hq₀_eq : q₀ = zStringIdx hp 0 := by
    apply Subtype.ext; ext i
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [q₀, xStringIdx, zStringIdx, h01]
    · by_cases hi1 : i = ⟨1, by omega⟩ <;> simp [q₀, xStringIdx, zStringIdx, hi0, hi1]
  rw [dotProduct, Finset.sum_eq_single q₀]
  · have hx : logicalXString p L hp q₀ = 1 := by
      rw [logicalXString_def]
      exact ite_eq_left ⟨0, rfl⟩
    have hz : logicalZString p L hp q₀ = 1 := by
      rw [hq₀_eq, logicalZString_def]
      exact ite_eq_left ⟨0, rfl⟩
    rw [hx, hz, mul_one]
  · intro q _ hqq₀
    by_cases hx : logicalXString p L hp q = 0
    · rw [hx, zero_mul]
    · have hz : logicalZString p L hp q = 0 := by
        rw [logicalXString_def] at hx
        have hex : ∃ t : Fin L, q.1 = (xStringIdx hp t).1 := by
          by_contra hno
          exact hx (ite_eq_right fun h ↦ absurd h hno)
        obtain ⟨t, ht⟩ := hex
        have ht0 : t ≠ 0 := fun heq ↦ hqq₀ (Subtype.ext (by rw [ht, heq]))
        rw [logicalZString_def, ite_eq_right_iff]
        rintro ⟨t', ht'⟩
        have h1 := congrFun ht' ⟨1, by omega⟩
        rw [ht] at h1
        change Sum.inr t = (if (⟨1, by omega⟩ : Fin p) = ⟨0, by omega⟩ then .inl t'
          else if (⟨1, by omega⟩ : Fin p) = ⟨1, by omega⟩ then .inr 0 else .inl 0) at h1
        rw [ite_eq_right h01.symm, ite_eq_left rfl] at h1
        exact absurd (Sum.inr.inj h1) ht0
      rw [hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ q₀) hm

/-- `logicalZString p L hp` belongs to `(fractonQBPCode p L).zNormalizerCode`. -/
theorem logicalZString_mem_zNormalizerCode (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    logicalZString p L hp ∈ (fractonQBPCode p L).zNormalizerCode := by
  classical
  let j₀ : Fin p := ⟨0, by omega⟩
  let j₁ : Fin p := ⟨1, by omega⟩
  have h01 : j₀ ≠ j₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let v : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) :=
    ⨂ₜ[ZMod 2] i : Fin p,
      if i = j₀ then (fun _ ↦ 1, 0)
      else if i = j₁ then (0, Pi.single 0 1) else (Pi.single 0 1, 0)
  have hv_sec : v ∈ sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)
      (Finset.univ.erase j₁) := by
    refine tprod_mem_sectorSubmodule _ _ ?_ ?_
    · intro i hi
      have hij : i ≠ j₁ := Finset.ne_of_mem_erase hi
      by_cases hi0 : i = j₀ <;> simp [hi0, hij]
    · intro j hj
      have hjj₁ : j = j₁ := by
        by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      subst hjj₁; simp [h01.symm]
  have hv_tp : v ∈ tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) := by
    rw [tpChainGroup_eq_iSup_sector]
    refine Submodule.mem_iSup_of_mem (Finset.univ.erase j₁)
      (Submodule.mem_iSup_of_mem (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]⟩) hv_sec)
  have hker : ⟨v, hv_tp⟩ ∈
      LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [coe_qbpBoundary1_apply, qbpBoundary1Poly_def, Nat.sub_zero, elemSym_def, map_sum,
      LinearMap.sum_apply, Submodule.coe_zero]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [polyRep_monomial]
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
    by_cases hSj : S = Finset.univ.erase j₁
    · subst hSj
      rw [monomialOp_tprod, PiTensorProduct.tprod_eq_tprodCoeff_one]
      refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j₀ ?_
      have h0mem : j₀ ∈ Finset.univ.erase j₁ :=
        Finset.mem_erase.mpr ⟨h01, Finset.mem_univ j₀⟩
      simp only [h0mem, ↓reduceIte, extDiff_apply]
      have hδ : (rep1DCode L).δ (fun _ ↦ 1) = 0 := by
        rw [← ClassicalCode.mem_codeSubspace_iff, ker_rep1DCode_eq_repetitionCode,
          TauCeti.mem_repetitionCode]
        exact ⟨1, rfl⟩
      simp [hδ]
    · have hjS : j₁ ∈ S := by
        by_contra hjnot
        have hsub : S ⊆ Finset.univ.erase j₁ := fun i hi ↦
          Finset.mem_erase.mpr ⟨fun hij ↦ hjnot (hij ▸ hi), Finset.mem_univ i⟩
        exact hSj (Finset.eq_of_subset_of_card_le hsub
          (by rw [hScard, Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_fin]))
      rw [monomialOp_tprod, PiTensorProduct.tprod_eq_tprodCoeff_one]
      refine PiTensorProduct.zero_tprodCoeff' (1 : ZMod 2) _ j₁ ?_
      rw [ite_eq_left hjS, ite_eq_right h01.symm, ite_eq_left rfl, extDiff_check]
  have heq : tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) ⟨v, hv_tp⟩ =
      logicalZString p L hp := by
    ext q
    rw [tpChainGroupEquiv_apply, globalBasis_repr_tprod]
    have h0fac : (localSpaceBasis (Fin L) (Fin L)).repr
        (if j₀ = j₀ then (fun _ ↦ 1, 0)
          else if j₀ = j₁ then (0, Pi.single 0 1) else (Pi.single 0 1, 0)) (q.1 j₀) =
        if (q.1 j₀).isLeft then 1 else 0 := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      cases hq0 : q.1 j₀ <;> simp [localSpaceBasis_repr_apply]
    by_cases hq : ∃ t : Fin L, q.1 = (zStringIdx hp t).1
    · obtain ⟨t, ht⟩ := hq
      have hhex : ∃ t : Fin L, q.1 = fun i : Fin p ↦
          if i = j₀ then .inl t else if i = j₁ then .inr 0 else .inl 0 := ⟨t, ht⟩
      simp only [logicalZString_def]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hhex h]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi0 : i = j₀
      · subst hi0; rw [h0fac, ht]; simp [zStringIdx, j₀]
      · by_cases hij : i = j₁
        · subst hij; rw [ht]; simp [zStringIdx, hi0, j₀, j₁, localSpaceBasis_repr_apply]
        · rw [ht]; simp [zStringIdx, hi0, hij, j₀, j₁, localSpaceBasis_repr_apply]
    · simp only [logicalZString_def]
      have hq' : ¬ ∃ t : Fin L, q.1 = fun i : Fin p ↦
          if i = j₀ then .inl t else if i = j₁ then .inr 0 else .inl 0 := hq
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq']
      have hbad : ∃ i : Fin p,
          (localSpaceBasis (Fin L) (Fin L)).repr
            (if i = j₀ then (fun _ ↦ 1, 0)
              else if i = j₁ then (0, Pi.single 0 1) else (Pi.single 0 1, 0)) (q.1 i) = 0 := by
        by_contra hall
        push Not at hall
        apply hq
        have hq0_l : (q.1 j₀).isLeft := by
          by_contra hnl
          have h0 := hall j₀
          rw [h0fac, ite_eq_right hnl] at h0
          exact h0 rfl
        cases hq0 : q.1 j₀ with
        | inr c => simp [hq0] at hq0_l
        | inl t =>
          refine ⟨t, funext fun i ↦ ?_⟩
          by_cases hi0 : i = j₀
          · subst hi0
            dsimp only [zStringIdx, j₀]
            rw [hq0, ite_eq_left rfl]
          · by_cases hij : i = j₁
            · subst hij
              have hi := hall j₁
              rw [ite_eq_right h01.symm, ite_eq_left rfl] at hi
              cases hqi : q.1 j₁ with
              | inl _ => rw [hqi, localSpaceBasis_repr_apply] at hi; exact absurd rfl hi
              | inr c =>
                rw [hqi, localSpaceBasis_repr_apply] at hi
                have hc0 : c = 0 := by
                  by_contra hne
                  rw [Sum.elim_inr, Pi.single_apply, ite_eq_right hne] at hi
                  exact hi rfl
                dsimp only [zStringIdx, j₀, j₁]
                rw [hc0, ite_eq_right h01.symm, ite_eq_left rfl]
            · have hi := hall i
              rw [ite_eq_right hi0, ite_eq_right hij] at hi
              cases hqi : q.1 i with
              | inr _ => rw [hqi, localSpaceBasis_repr_apply] at hi; exact absurd rfl hi
              | inl b =>
                rw [hqi, localSpaceBasis_repr_apply] at hi
                have hb0 : b = 0 := by
                  by_contra hne
                  rw [Sum.elim_inl, Pi.single_apply, ite_eq_right hne] at hi
                  exact hi rfl
                dsimp only [zStringIdx, j₀, j₁]
                rw [hb0, ite_eq_right hi0, ite_eq_right hij]
      obtain ⟨i, hi⟩ := hbad
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [← heq, zNormalizerCode_fractonQBPCode_eq_map]
  exact ⟨⟨v, hv_tp⟩, hker, rfl⟩

private noncomputable def elemDeltaVec {p L : ℕ} [NeZero L] (c : Fin p) (b : Fin p → Fin L) :
    GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) :=
  ⨂ₜ[ZMod 2] i : Fin p, if i = c then (0, (rep1DCode L).δ (Pi.single (b c) 1))
    else (Pi.single (b i) 1, 0)

private lemma elemDeltaVec_eq_monomialOp {p L : ℕ} [NeZero L] (c : Fin p) (b : Fin p → Fin L) :
    monomialOp (fun _ : Fin p ↦ rep1DCode L) {c}
        (⨂ₜ[ZMod 2] i : Fin p, (Pi.single (b i) 1, 0)) = elemDeltaVec c b := by
  rw [monomialOp_tprod]
  refine congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ ?_)
  by_cases hic : i = c
  · subst hic; simp [extDiff_apply]
  · simp [hic]

private lemma elemDeltaVec_mem_tpChainGroup {p L : ℕ} [NeZero L] (c : Fin p) (b : Fin p → Fin L) :
    elemDeltaVec c b ∈ tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) := by
  rw [tpChainGroup_eq_iSup_sector]
  refine Submodule.mem_iSup_of_mem (Finset.univ.erase c)
    (Submodule.mem_iSup_of_mem (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]⟩) ?_)
  refine tprod_mem_sectorSubmodule _ _ ?_ ?_
  · intro i hi; simp [Finset.ne_of_mem_erase hi]
  · intro j hj
    have hjc : j = c := by
      by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    subst hjc; simp

private noncomputable def elemDeltaChain {p L : ℕ} [NeZero L] (c : Fin p) (b : Fin p → Fin L) :
    tpChainGroup (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) :=
  ⟨elemDeltaVec c b, elemDeltaVec_mem_tpChainGroup c b⟩

private lemma elemDeltaChain_dot_logicalXString {p L : ℕ} [NeZero L] (hp : 2 ≤ p)
    (c : Fin p) (b : Fin p → Fin L) :
    tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)
        (elemDeltaChain c b) ⬝ᵥ logicalXString p L hp = 0 := by
  classical
  let j₁ : Fin p := ⟨1, by omega⟩
  have hcoord : ∀ t : Fin L,
      tpChainGroupEquiv _ _ (p - 1) (elemDeltaChain c b) (xStringIdx hp t) =
        if c = j₁ ∧ ∀ i ≠ j₁, b i = 0 then (rep1DCode L).δ (Pi.single (b j₁) 1) t else 0 := by
    intro t
    rw [tpChainGroupEquiv_apply]
    change (globalBasis (Bit := fun _ : Fin p ↦ Fin L)
      (Check := fun _ : Fin p ↦ Fin L)).repr (elemDeltaVec c b) (xStringIdx hp t).1 = _
    rw [elemDeltaVec, globalBasis_repr_tprod]
    by_cases hcond : c = j₁ ∧ ∀ i ≠ j₁, b i = 0
    · obtain ⟨hcj, hbi⟩ := hcond
      subst hcj
      rw [ite_eq_left ⟨rfl, hbi⟩, Finset.prod_eq_single j₁]
      · dsimp only [xStringIdx, j₁]
        simp [localSpaceBasis_repr_apply]
      · intro i _ hij
        dsimp only [xStringIdx, j₁] at hij ⊢
        rw [ite_eq_right hij, ite_eq_right hij, hbi i hij, localSpaceBasis_repr_apply]
        simp
      · intro hm; exact absurd (Finset.mem_univ j₁) hm
    · rw [ite_eq_right hcond]
      by_cases hcj : c = j₁
      · subst hcj
        have hex : ∃ i, i ≠ j₁ ∧ b i ≠ 0 := by
          by_contra hno; push Not at hno; exact hcond ⟨rfl, hno⟩
        obtain ⟨i, hij, hbi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only [xStringIdx]
        rw [ite_eq_right hij, ite_eq_right hij, localSpaceBasis_repr_apply, Sum.elim_inl,
          Pi.single_apply, ite_eq_right (Ne.symm hbi)]
      · refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
        dsimp only [xStringIdx]
        rw [ite_eq_left rfl, ite_eq_right hcj, localSpaceBasis_repr_apply, Sum.elim_inl,
          Pi.zero_apply]
  rw [dotProduct]
  have hdot_eq : ∑ q : TPBasisIdx _ _ (p - 1),
      tpChainGroupEquiv _ _ (p - 1) (elemDeltaChain c b) q * logicalXString p L hp q =
      ∑ t : Fin L, tpChainGroupEquiv _ _ (p - 1) (elemDeltaChain c b) (xStringIdx hp t) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (xStringIdx hp)))]
    · rw [Finset.sum_image (fun x _ y _ h ↦ xStringIdx_injective hp h)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hx : logicalXString p L hp (xStringIdx hp t) = 1 := by
        rw [logicalXString_def]
        exact ite_eq_left ⟨t, rfl⟩
      rw [hx, mul_one]
    · intro q _ hq
      have hx0 : logicalXString p L hp q = 0 := by
        rw [logicalXString_def]
        exact ite_eq_right fun ⟨t, ht⟩ ↦ hq (Finset.mem_image.mpr
          ⟨t, Finset.mem_univ t, Subtype.ext ht.symm⟩)
      rw [hx0, mul_zero]
  rw [hdot_eq]
  simp_rw [hcoord]
  by_cases hcond : c = j₁ ∧ ∀ i ≠ j₁, b i = 0
  · simp_rw [ite_eq_left hcond]
    have hs_mem : (rep1DCode L).δ (Pi.single (b j₁) 1) ∈
        TauCeti.singleParityCheckCode (ZMod 2) (Fin L) := by
      rw [← range_rep1DCode_eq_singleParityCheckCode L, ClassicalCode.syndromeImage_def,
        LinearMap.mem_range]
      exact ⟨Pi.single (b j₁) 1, rfl⟩
    exact (TauCeti.mem_singleParityCheckCode (ZMod 2) (Fin L)).mp hs_mem
  · simp_rw [ite_eq_right hcond, Finset.sum_const_zero]

private lemma branch_dot_logicalXString {p L : ℕ} [NeZero L] (hp : 2 ≤ p)
    (l : FractonBranchIdx p (p - 1))
    (u : (fractonBranches p (p - 1) l).domain (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) :
    (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)
        ((fractonBranches p (p - 1) l).branchMap (fun _ : Fin p ↦ rep1DCode L) u)) ⬝ᵥ
      logicalXString p L hp = 0 := by
  classical
  let C := fun _ : Fin p ↦ rep1DCode L
  have hsupp : (fractonBranches p (p - 1) l).support = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [fractonBranches_support, l.1.2, Fintype.card_fin]; omega)
  let a : Fin p := fractonPivot l.1.2
  let a' : Fin p := l.2.1
  have hspan_top : (u : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) ∈
      Submodule.span (ZMod 2)
        (Set.range fun b : Fin p → Fin L ↦ ⨂ₜ[ZMod 2] i : Fin p, (Pi.single (b i) 1, 0)) := by
    have hu2 : (u : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) ∈
        sectorSubmodule (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) Finset.univ := by
      rw [← hsupp]
      exact u.2
    rw [sectorSubmodule_def] at hu2
    refine Submodule.span_le.mpr ?_ hu2
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hxinl : ∀ i : Fin p, ∃ b : Fin L, x i = .inl b := fun i ↦
      (mem_bitSupport_iff x i).mp (hx ▸ Finset.mem_univ i)
    choose b hb using hxinl
    refine Submodule.subset_span ⟨b, ?_⟩
    dsimp only
    rw [globalBasis_apply]
    exact congrArg (PiTensorProduct.tprod (ZMod 2)) (funext fun i ↦ by simp [hb i])
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan_top
  obtain ⟨coeff, hcoeff⟩ := hspan_top
  have hw_eq : (fractonBranches p (p - 1) l).branchMap C u =
      ∑ b : Fin p → Fin L, coeff b • (elemDeltaChain a b + elemDeltaChain a' b) := by
    apply Subtype.ext
    rw [BootstrapBranch.coe_branchMap_apply, fractonBranches_poly, ← hcoeff, map_sum,
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_add, LinearMap.add_apply, polyRep_delta, polyRep_delta,
      Submodule.coe_smul_of_tower, Submodule.coe_add]
    change coeff b • ((monomialOp C {a}) _ + (monomialOp C {a'}) _) =
      coeff b • (elemDeltaVec a b + elemDeltaVec a' b)
    rw [elemDeltaVec_eq_monomialOp a b, elemDeltaVec_eq_monomialOp a' b]
  let eLin :=
    (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)).toLinearMap
  have heq_lin : eLin ((fractonBranches p (p - 1) l).branchMap C u) =
      ∑ b : Fin p → Fin L, coeff b • (eLin (elemDeltaChain a b) + eLin (elemDeltaChain a' b)) := by
    rw [hw_eq, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, map_add]
  change eLin ((fractonBranches p (p - 1) l).branchMap C u) ⬝ᵥ logicalXString p L hp = 0
  rw [heq_lin, sum_dotProduct]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have ha : eLin (elemDeltaChain a b) ⬝ᵥ logicalXString p L hp = 0 :=
    elemDeltaChain_dot_logicalXString hp a b
  have ha' : eLin (elemDeltaChain a' b) ⬝ᵥ logicalXString p L hp = 0 :=
    elemDeltaChain_dot_logicalXString hp a' b
  rw [smul_dotProduct, add_dotProduct, ha, ha', add_zero, smul_zero]

/-- `logicalXString p L hp` belongs to `(fractonQBPCode p L).xNormalizerCode`. -/
theorem logicalXString_mem_xNormalizerCode (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    logicalXString p L hp ∈ (fractonQBPCode p L).xNormalizerCode := by
  classical
  rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, Submodule.mem_euclideanDual]
  intro s hs
  rw [fractonQBPCode_def, zStabilizerCode_fractonQBPComplex_eq_map, ← tpChainGroupEquiv_def,
    Submodule.mem_map] at hs
  obtain ⟨v, hv, hs_eq⟩ := hs
  subst hs_eq
  let eLin :=
    (tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)).toLinearMap
  let dotLin :
      (TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) → ZMod 2) →ₗ[ZMod 2]
        ZMod 2 :=
    { toFun := fun f ↦ f ⬝ᵥ logicalXString p L hp
      map_add' := fun f g ↦ add_dotProduct f g _
      map_smul' := fun r f ↦ smul_dotProduct r f _ }
  have hle : (⨆ l : FractonBranchIdx p (p - 1),
        LinearMap.range ((fractonBranches p (p - 1) l).branchMap (fun _ : Fin p ↦ rep1DCode L))) ≤
      LinearMap.ker (dotLin.comp eLin) := by
    refine iSup_le fun l _ ⟨u, hu⟩ ↦ ?_
    subst hu
    exact branch_dot_logicalXString hp l u
  exact LinearMap.mem_ker.mp (hle hv)

/-- `logicalZString p L hp` is not in `(fractonQBPCode p L).zStabilizerCode`. -/
theorem logicalZString_notMem_zStabilizerCode (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    logicalZString p L hp ∉ (fractonQBPCode p L).zStabilizerCode := by
  intro hz
  have hx := logicalXString_mem_xNormalizerCode p L hp
  rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, Submodule.mem_euclideanDual] at hx
  have h0 := hx _ hz
  rw [dotProduct_comm, logicalXString_dotProduct_logicalZString] at h0
  exact one_ne_zero h0

/-- `logicalXString p L hp` is not in `(fractonQBPCode p L).xStabilizerCode`. -/
theorem logicalXString_notMem_xStabilizerCode (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    logicalXString p L hp ∉ (fractonQBPCode p L).xStabilizerCode := by
  intro hx
  have hz := logicalZString_mem_zNormalizerCode p L hp
  rw [CSSCode.zNormalizerCode_eq_euclideanDual_xStabilizerCode, Submodule.mem_euclideanDual] at hz
  have h0 := hz _ hx
  rw [logicalXString_dotProduct_logicalZString] at h0
  exact one_ne_zero h0

private lemma exists_missing_axis_coord {p L : ℕ}
    (v : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1) → ZMod 2)
    (hlt : hammingNorm v < L) (i : Fin p) :
    ∃ m₀ : Fin L, ∀ q : TPBasisIdx (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1),
      (q.1 i).elim id id = m₀ → v q = 0 := by
  classical
  let img := (CSSCode.support v).image fun q ↦ (q.1 i).elim id id
  have hcard : img.card < (Finset.univ : Finset (Fin L)).card := by
    calc img.card ≤ (CSSCode.support v).card := Finset.card_image_le
      _ = hammingNorm v := CSSCode.card_support_eq_hammingNorm v
      _ < L := hlt
      _ = (Finset.univ : Finset (Fin L)).card := (Finset.card_fin L).symm
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨m₀, fun q hq ↦ ?_⟩
  by_contra hnz
  exact hm₀ (Finset.mem_image.mpr ⟨q, CSSCode.mem_support_iff.mpr hnz, hq⟩)

/-- **Exact `Z`-distance** in `ℕ∞`: `(fractonQBPCode p L).zDistENat = L`. -/
theorem fractonQBPCode_zDistENat (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).zDistENat = L := by
  refine le_antisymm ?_ ?_
  · calc (fractonQBPCode p L).zDistENat
        ≤ (hammingNorm (logicalZString p L hp) : ℕ∞) :=
          CSSCode.zDistENat_le_hammingNorm (logicalZString_mem_zNormalizerCode p L hp)
            (logicalZString_notMem_zStabilizerCode p L hp)
      _ = L := by rw [hammingNorm_logicalZString]
  · rw [CSSCode.le_zDistENat_iff]
    intro z hz_norm hz_nStab
    rw [Nat.cast_le]
    by_contra hlt
    push Not at hlt
    have hex : ∀ i : Fin p, ∃ m₀ : Fin L, ∀ q, (q.1 i).elim id id = m₀ → z q = 0 :=
      fun i ↦ exists_missing_axis_coord z hlt i
    choose m hm using hex
    let e := tpChainGroupEquiv (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L) (p - 1)
    let zv := e.symm z
    have hzv_ker : zv ∈
        LinearMap.ker (qbpBoundary1 (fun _ : Fin p ↦ rep1DCode L) (p - 1) 0 (Nat.zero_le _)) := by
      have hz' := hz_norm
      rw [zNormalizerCode_fractonQBPCode_eq_map, Submodule.mem_map] at hz'
      obtain ⟨w, hw, hwz⟩ := hz'
      have hzv_eq : zv = w := by dsimp only [zv]; rw [← hwz]; exact e.symm_apply_apply w
      exact hzv_eq ▸ hw
    rw [ker_qbpBoundary1_eq_imD2_sup_hRepGlobal p L m hp, Submodule.mem_sup] at hzv_ker
    obtain ⟨s, hs, h, hh, hsh⟩ := hzv_ker
    have hcoeff_zv : ∀ j b, (∃ i₀ ≠ j, b i₀ = m i₀) →
        (adaptedEBasis L m hp).repr zv (j, b) = 0 := by
      rintro j b ⟨i₀, hi₀j, hi₀m⟩
      let x : Fin p → Fin L ⊕ Fin L := fun i ↦ if i = j then .inr (b j) else .inl (b i)
      have hrepr_eq : (adaptedEBasis L m hp).repr zv (j, b) =
          (adaptedGlobalBasis L m).repr (zv : GlobalSpace _ _) x := by
        have hzv_coe : (zv : GlobalSpace (fun _ : Fin p ↦ Fin L) (fun _ : Fin p ↦ Fin L)) =
            ∑ jb : Fin p × (Fin p → Fin L), (adaptedEBasis L m hp).repr zv jb •
              adaptedGlobalBasis L m
                (fun i ↦ if i = jb.1 then .inr (jb.2 jb.1) else .inl (jb.2 i)) := by
          have hsum := congrArg Subtype.val ((adaptedEBasis L m hp).sum_repr zv).symm
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_adaptedEBasis_apply]
            at hsum
          exact hsum
        conv_rhs => rw [hzv_coe, ← Module.Basis.coord_apply, map_sum]
        simp_rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Basis.repr_self,
          Finsupp.single_apply]
        rw [Finset.sum_eq_single (j, b)]
        · simp [x]
        · rintro ⟨j', b'⟩ _ hne
          have hne_x : (fun i ↦ if i = j' then (.inr (b' j') : Fin L ⊕ Fin L)
              else .inl (b' i)) ≠ x := fun heq ↦ by
            have hj_eq : j' = j := by
              by_contra hnj
              have h0 := congrFun heq j'
              simp [x, hnj] at h0
            subst hj_eq
            have hb_eq : b' = b := funext fun i ↦ by
              have hi := congrFun heq i
              by_cases hij : i = j'
              · subst hij; simpa [x] using hi
              · simpa [x, hij] using hi
            exact hne (congrArg (j', ·) hb_eq)
          simp [hne_x]
        · intro hm'; exact absurd (Finset.mem_univ (j, b)) hm'
      rw [hrepr_eq, coe_tpChainGroupEquiv_symm, ← Module.Basis.coord_apply, map_sum]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hzq : z q = 0
      · rw [hzq, zero_smul, map_zero]
      · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, globalBasis_apply,
          adaptedGlobalBasis_repr_tprod]
        have hxi₀ : x i₀ = .inl (m i₀) := by simp [x, hi₀j, hi₀m]
        have hfac : (adaptedLocalBasis L (m i₀)).repr
            (localSpaceBasis (Fin L) (Fin L) (q.1 i₀)) (x i₀) = 0 := by
          rw [hxi₀]
          cases hqi : q.1 i₀ with
          | inl u =>
            have hne : u ≠ m i₀ := fun heq ↦ hzq (hm i₀ q (by simp [hqi, heq]))
            exact adaptedLocalBasis_repr_local_inl_eq_zero (m i₀) u hne
          | inr c => exact adaptedLocalBasis_repr_local_inr_eq_zero (m i₀) c
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac, mul_zero]
    have hh0 : h = 0 := by
      apply (adaptedEBasis L m hp).repr.injective
      ext ⟨j, b⟩
      rw [map_zero, Finsupp.zero_apply]
      by_cases hcond : b j = m j ∧ ∃ i ≠ j, b i = m i
      · have hs_zero : (adaptedEBasis L m hp).repr s (j, b) = 0 :=
          ((mem_imD2_iff m hp s).mp hs).1 j b hcond.1
        have hzv_zero : (adaptedEBasis L m hp).repr zv (j, b) = 0 := hcoeff_zv j b hcond.2
        have hsum := congrArg (fun u ↦ (adaptedEBasis L m hp).repr u (j, b)) hsh
        rw [map_add, Finsupp.add_apply, hs_zero, zero_add] at hsum
        exact hsum.trans hzv_zero
      · exact (mem_hRepGlobal_iff m hp h).mp hh j b hcond
    rw [hh0, add_zero] at hsh
    have hz_stab : z ∈ (fractonQBPCode p L).zStabilizerCode := by
      rw [fractonQBPCode_def, zStabilizerCode_fractonQBPComplex_eq_map, Submodule.mem_map]
      refine ⟨s, hs, ?_⟩
      change (tpChainGroupBasis (p - 1)).equivFun s = z
      rw [← tpChainGroupEquiv_def, hsh]
      exact e.apply_symm_apply z
    exact hz_nStab hz_stab

/-- **Exact `X`-distance** in `ℕ∞`: `(fractonQBPCode p L).xDistENat = L`. -/
theorem fractonQBPCode_xDistENat (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).xDistENat = L := by
  refine le_antisymm ?_ ?_
  · calc (fractonQBPCode p L).xDistENat
        ≤ (hammingNorm (logicalXString p L hp) : ℕ∞) :=
          CSSCode.xDistENat_le_hammingNorm (logicalXString_mem_xNormalizerCode p L hp)
            (logicalXString_notMem_xStabilizerCode p L hp)
      _ = L := by rw [hammingNorm_logicalXString]
  · rw [CSSCode.le_xDistENat_iff]
    intro x hx_norm hx_nStab
    rw [Nat.cast_le]
    by_contra hlt
    push Not at hlt
    have hex : ∀ j : Fin p, ∃ m₀ : Fin L, ∀ q, (q.1 j).elim id id = m₀ → x q = 0 :=
      fun j ↦ exists_missing_axis_coord x hlt j
    choose m hm using hex
    have hdot_hRep : ∀ h ∈ hRepSubspace p L m hp, x ⬝ᵥ h = 0 := by
      intro h hh
      rw [hRepSubspace_def, Submodule.mem_map] at hh
      obtain ⟨h₀, hh₀, rfl⟩ := hh
      rw [hRepGlobal_def, Submodule.mem_span_range_iff_exists_fun] at hh₀
      obtain ⟨c, rfl⟩ := hh₀
      rw [map_sum, dotProduct_sum]
      refine Finset.sum_eq_zero fun jb _ ↦ ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      suffices hzero : x ⬝ᵥ tpChainGroupEquiv _ _ (p - 1) (adaptedEBasis L m hp jb.1) = 0 by
        exact mul_eq_zero_of_right (c jb) hzero
      rw [dotProduct]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hqj : q.1 jb.1.1 = .inr (m jb.1.1)
      · have hxq : x q = 0 := hm jb.1.1 q (by simp [hqj])
        rw [hxq, zero_mul]
      · have hfac : (localSpaceBasis (Fin L) (Fin L)).repr
            (adaptedLocalBasis L (m jb.1.1) (.inr (jb.1.2 jb.1.1))) (q.1 jb.1.1) = 0 := by
          rw [adaptedLocalBasis_inr, jb.2.1, rep1DCheckBasis_self, ← localSpaceBasis_inr,
            Basis.repr_self, Finsupp.single_apply]
          simp [Ne.symm hqj]
        have hmul : tpChainGroupEquiv _ _ (p - 1) (adaptedEBasis L m hp jb.1) q = 0 := by
          rw [tpChainGroupEquiv_apply, coe_adaptedEBasis_apply, adaptedGlobalBasis_apply,
            globalBasis_repr_tprod]
          exact Finset.prod_eq_zero (Finset.mem_univ jb.1.1) (by simpa using hfac)
        rw [hmul, mul_zero]
    have hdot_zNorm : ∀ z ∈ (fractonQBPCode p L).zNormalizerCode, x ⬝ᵥ z = 0 := by
      intro z hz
      rw [zNormalizerCode_eq_zStabilizerCode_sup_hRep p L m hp, Submodule.mem_sup] at hz
      obtain ⟨s, hs, h, hh, rfl⟩ := hz
      rw [dotProduct_add]
      have hs0 : x ⬝ᵥ s = 0 := by
        rw [CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode, Submodule.mem_euclideanDual]
          at hx_norm
        rw [dotProduct_comm]
        exact hx_norm s hs
      rw [hs0, hdot_hRep h hh, zero_add]
    have hx_dual : x ∈ Submodule.euclideanDual (fractonQBPCode p L).zNormalizerCode := by
      rw [Submodule.mem_euclideanDual']
      exact hdot_zNorm
    rw [CSSCode.zNormalizerCode_eq_euclideanDual_xStabilizerCode,
      Submodule.euclideanDual_euclideanDual] at hx_dual
    exact hx_nStab hx_dual

/-- **Exact `Z`-distance**: `(fractonQBPCode p L).zDist = L` (`2 ≤ p`, `NeZero L`). -/
theorem fractonQBPCode_zDist (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).zDist = L := by
  rw [CSSCode.zDist_def, fractonQBPCode_zDistENat p L hp, ENat.toNat_natCast]

/-- **Exact `X`-distance**: `(fractonQBPCode p L).xDist = L` (`2 ≤ p`, `NeZero L`). -/
theorem fractonQBPCode_xDist (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).xDist = L := by
  rw [CSSCode.xDist_def, fractonQBPCode_xDistENat p L hp, ENat.toNat_natCast]

/-- **Exact CSS distance**: `(fractonQBPCode p L).dist = L` (`2 ≤ p`, `NeZero L`). -/
theorem fractonQBPCode_dist (p L : ℕ) [NeZero L] (hp : 2 ≤ p) :
    (fractonQBPCode p L).dist = L := by
  rw [CSSCode.dist_def, fractonQBPCode_xDist p L hp, fractonQBPCode_zDist p L hp, min_self]

end CodeDistances

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- 2D toric code `(2, 1, 0)` at `L = 3`: parameters `[[18, 2, 3]]`. -/
theorem fractonQBPCode_2_3_params :
    (fractonQBPCode 2 3).Commutes ∧
      Fintype.card (TPBasisIdx (fun _ : Fin 2 ↦ Fin 3) (fun _ : Fin 2 ↦ Fin 3) 1) = 18 ∧
      (fractonQBPCode 2 3).logicalDim = 2 ∧
      (fractonQBPCode 2 3).dist = 3 :=
  ⟨fractonQBPCode_commutes 2 3, by simpa using card_fractonQBPCode_qubits 2 3 (by decide),
    by simpa using fractonQBPCode_logicalDim 2 3 (by decide), fractonQBPCode_dist 2 3 (by decide)⟩

/-- X-cube fracton code `(3, 2, 0)` at `L = 3`: parameters `[[81, 15, 3]]`. -/
theorem fractonQBPCode_3_3_params :
    (fractonQBPCode 3 3).Commutes ∧
      Fintype.card (TPBasisIdx (fun _ : Fin 3 ↦ Fin 3) (fun _ : Fin 3 ↦ Fin 3) 2) = 81 ∧
      (fractonQBPCode 3 3).logicalDim = 15 ∧
      (fractonQBPCode 3 3).dist = 3 :=
  ⟨fractonQBPCode_commutes 3 3, by simpa using card_fractonQBPCode_qubits 3 3 (by decide),
    by simpa using fractonQBPCode_logicalDim 3 3 (by decide), fractonQBPCode_dist 3 3 (by decide)⟩

/-- 4D fracton code `(4, 3, 0)` at `L = 3`: parameters `[[324, 76, 3]]`. -/
theorem fractonQBPCode_4_3_params :
    (fractonQBPCode 4 3).Commutes ∧
      Fintype.card (TPBasisIdx (fun _ : Fin 4 ↦ Fin 3) (fun _ : Fin 4 ↦ Fin 3) 3) = 324 ∧
      (fractonQBPCode 4 3).logicalDim = 76 ∧
      (fractonQBPCode 4 3).dist = 3 :=
  ⟨fractonQBPCode_commutes 4 3, by simpa using card_fractonQBPCode_qubits 4 3 (by decide),
    by simpa using fractonQBPCode_logicalDim 4 3 (by decide), fractonQBPCode_dist 4 3 (by decide)⟩

/-- Degenerate boundary witness `L = 1`, `p = 3`: parameters `[[3, 3, 1]]`. -/
theorem fractonQBPCode_3_1_params :
    (fractonQBPCode 3 1).Commutes ∧
      Fintype.card (TPBasisIdx (fun _ : Fin 3 ↦ Fin 1) (fun _ : Fin 3 ↦ Fin 1) 2) = 3 ∧
      (fractonQBPCode 3 1).logicalDim = 3 ∧
      (fractonQBPCode 3 1).dist = 1 :=
  ⟨fractonQBPCode_commutes 3 1, by simpa using card_fractonQBPCode_qubits 3 1 (by decide),
    by simpa using fractonQBPCode_logicalDim 3 1 (by decide), fractonQBPCode_dist 3 1 (by decide)⟩

end NonVacuity

end Papers.arxiv_2601_22363
