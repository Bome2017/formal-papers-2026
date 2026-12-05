module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Kovalyov, "A natural
   axiomatization of Büchi Arithmetic", arXiv:2605.28408, https://arxiv.org/abs/2605.28408v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28408.Language

import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

/-!
# Soundness on $\mathbb{N}$, Model Extractors, and Hilbert Completeness Bridge

This module verifies that the standard structure $(\mathbb{N}, 0, S, +, V_k, \le)$ models
`T_k_base k`, `T_k k`, and `T_k_ind k` for all `k ≥ 2`, provides algebraic and order extractors for
arbitrary models of `T_k_base k`, `T_k k`, and `T_k_ind k`, and bridges semantic entailment
`T ⊨ᵇ φ.alls` to syntactic provability `T.HilbertProves φ` via Gödel's Completeness Theorem.

## Main declarations

- `nat_models_T_k_base`, `nat_models_T_k`, `nat_models_T_k_ind`.
- `mLe_refl`, `mLe_trans`, `mLe_antisymm`, `mLe_total`, `mLt_irrefl`, `mLt_asymm`, `mLt_trans`,
  `mAdd_assoc`, `mAdd_comm`, `mAdd_zero`, `mZero_add`, `mAdd_right_cancel`, `mAdd_left_cancel`,
  `mAdd_le_add_right`, `mAdd_le_add_left`, `mAdd_le_add`, `mSucc_eq_add_one`, `mZero_lt_mOne`,
  `mLt_iff_mSucc_le`, `mZero_le`, `mLe_iff_exists_add`, `mModK_numeral_exists`, `mVp_zero`,
  `mVp_one`, `mPk_one`, `mVp_mul_k`, `mVp_mul_digit`, `mVp_add_of_lt`, `mAxiom_v3`, `mAxiom_v4`,
  `mVp_idem`, `mMulNat_add`, `mMulNat_one`, `mNumeral_eq_mul_one`, `mMulNat_lt_mulNat`,
  `mMulNat_le_mulNat`, `mMulNat_pos`, `mMulNat_right_cancel`, `mMulNat_le_cancel`, `mMulNat_assoc`,
  `mMulNat_add_distrib`, `mCompSchema`, `mIndSchema`.
- `hilbertProves_of_alls`, `hilbertProves_of_models_alls`, `hilbertProves_of_forall_models`.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Soundness on `(ℕ, 0, S, +, V_k, ≤)` -/

section NatSoundness

private lemma nat_digit_val_unique {k : ℕ} (hk : 2 ≤ k) (x j y z a : ℕ) (hy : y < k ^ j)
    (hz : z = 0 ∨ k ^ j < Nat.powVal k z) (hx : x = y + a * k ^ j + z) (ha : a < k) :
    (x / k ^ j) % k = a := by
  have hk0 : 0 < k := by omega
  have hkj : 0 < k ^ j := pow_pos hk0 j
  have hdvdz : k ^ (j + 1) ∣ z := by
    rcases hz with rfl | hlt
    · exact dvd_zero _
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact dvd_zero _
      · have hpos := Nat.pos_of_ne_zero hz0
        rw [Nat.pow_dvd_iff_le_powVal hk hpos (j + 1)]
        obtain ⟨m, hm⟩ := (Nat.powVal_eq_self_iff hk (Nat.powVal_pos k hpos)).mp
          (by rw [Nat.powVal_eq_pow_multiplicity hk hpos, Nat.powVal_pow hk])
        rw [hm] at hlt ⊢
        have hj_lt_m : j < m := by
          by_contra hle; push Not at hle
          have : k ^ m ≤ k ^ j := Nat.pow_le_pow_right hk0 hle
          omega
        exact Nat.pow_le_pow_right hk0 hj_lt_m
  obtain ⟨q, rfl⟩ := hdvdz
  have hq : x = y + k ^ j * (a + k * q) := by
    rw [hx, pow_succ']; ring
  rw [hq, Nat.add_mul_div_left _ _ hkj, Nat.div_eq_of_lt hy, zero_add]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma nat_digit_exists {k : ℕ} (hk : 2 ≤ k) (x j : ℕ) :
    @mDigitEq ℕ (natStructure k) x (k ^ j) ((x / k ^ j) % k) := by
  rw [mDigitEq_nat hk]
  have hk0 : 0 < k := by omega
  have hkj : 0 < k ^ j := pow_pos hk0 j
  refine ⟨⟨j, rfl⟩, x % k ^ j, Nat.mod_lt x hkj, k ^ (j + 1) * (x / k ^ (j + 1)), ?_, ?_, ?_⟩
  · have hm : x / k ^ (j + 1) * k ^ (j + 1) ≤ x := Nat.div_mul_le_self x (k ^ (j + 1))
    rwa [mul_comm] at hm
  · have h1 : k * ((x / k ^ j) / k) + (x / k ^ j) % k = x / k ^ j :=
      Nat.div_add_mod (x / k ^ j) k
    have h2 : k ^ j * (x / k ^ j) + x % k ^ j = x := Nat.div_add_mod x (k ^ j)
    have h3 : x / k ^ (j + 1) = (x / k ^ j) / k := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have h4 : k ^ (j + 1) * (x / k ^ (j + 1)) + x % k ^ (j + 1) = x :=
      Nat.div_add_mod x (k ^ (j + 1))
    have hpow : k ^ (j + 1) * (x / k ^ (j + 1)) + x % k ^ j + ((x / k ^ j) % k) * k ^ j = x := by
      rw [h3, pow_succ]
      calc k ^ j * k * ((x / k ^ j) / k) + x % k ^ j + (x / k ^ j) % k * k ^ j
          = k ^ j * (k * ((x / k ^ j) / k) + (x / k ^ j) % k) + x % k ^ j := by ring
        _ = k ^ j * (x / k ^ j) + x % k ^ j := by rw [h1]
        _ = x := h2
    omega
  · rcases eq_or_ne (x / k ^ (j + 1)) 0 with hq | hq
    · left; simp [hq]
    · right
      have hpos : 0 < k ^ (j + 1) * (x / k ^ (j + 1)) :=
        Nat.mul_pos (pow_pos hk0 _) (Nat.pos_of_ne_zero hq)
      have hdvd : k ^ (j + 1) ≤ Nat.powVal k (k ^ (j + 1) * (x / k ^ (j + 1))) :=
        (Nat.pow_dvd_iff_le_powVal hk hpos (j + 1)).mp (dvd_mul_right _ _)
      have hlt : k ^ j < k ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)
      exact lt_of_lt_of_le hlt hdvd

private lemma nat_digitEq_iff {k : ℕ} (hk : 2 ≤ k) (x j a : ℕ) (ha : a < k) :
    @mDigitEq ℕ (natStructure k) x (k ^ j) a ↔ (x / k ^ j) % k = a := by
  constructor
  · intro h
    rw [mDigitEq_nat hk] at h
    rcases h with ⟨_, y, hy, z, _, hx, hz⟩
    exact nat_digit_val_unique hk x j y z a hy hz hx ha
  · rintro rfl
    exact nat_digit_exists hk x j

/-- `ℕ` with `natStructure k` models `T_k_base k` whenever `2 ≤ k`. -/
theorem nat_models_T_k_base {k : ℕ} (hk : 2 ≤ k) :
    @Theory.Model L_BA ℕ (natStructure k) (T_k_base k) := by
  let _ : L_BA.Structure ℕ := natStructure k
  have _ : L_BA.OrderedStructure ℕ := orderedStructure_nat k
  rw [Theory.model_iff]
  intro σ hσ
  rw [mem_T_k_base_iff] at hσ
  rcases hσ with hlin | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @Theory.realize_sentence_of_mem L_BA ℕ _ L_BA.linearOrderTheory
      Language.model_linearOrder σ hlin
  · rw [realize_addAssocAx]; intro x y z; exact Nat.add_assoc x y z
  · rw [realize_addCommAx]; intro x y; exact Nat.add_comm x y
  · rw [realize_addZeroAx]; intro x; exact Nat.add_zero x
  · rw [realize_addRightCancelAx]; intro x y z h; exact Nat.add_right_cancel h
  · rw [realize_addLeAddRightAx]; intro x y z h; exact Nat.add_le_add_right h z
  · rw [realize_succEqAddOneAx]; intro x; rfl
  · rw [realize_zeroLtOneAx, mLt_nat, mZero_nat, mOne_nat]; exact Nat.zero_lt_one
  · rw [realize_discreteAx]
    intro x y; rw [mLt_nat, mLe_nat, mSucc_nat]; exact Nat.lt_iff_add_one_le
  · rw [realize_ord0Ax]; intro x; exact Nat.zero_le x
  · rw [realize_ord1Ax]
    intro x y
    exact ⟨fun h ↦ ⟨y - x, Nat.sub_le y x, Nat.sub_add_cancel h⟩,
      fun ⟨z, _, hz⟩ ↦ hz ▸ Nat.le_add_left x z⟩
  · rw [realize_modAx]
    intro x
    refine ⟨⟨x % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
    change mModK k ℕ x (mNumeral ℕ (x % k))
    rw [mModK_nat k, mNumeral_nat]
    exact (Nat.mod_eq_of_lt (Nat.mod_lt x (by omega))).symm
  · rw [realize_v0ZeroAx]; exact Nat.powVal_zero k
  · rw [realize_v0OneAx]; exact Nat.powVal_one k
  · rw [realize_v1MulAx]
    intro x
    change mVp ℕ (mMulNat ℕ k x) = mMulNat ℕ k (mVp ℕ x)
    simp only [mVp_nat, mMulNat_nat]
    exact Nat.powVal_mul_left hk x
  · rw [realize_v1PowAx]
    rintro d hd b
    rw [mPk_nat_iff_exists_pow hk] at hd
    obtain ⟨j, hj⟩ := hd
    rw [hj, mVp_nat k, mMulNat_nat k, mul_comm, Nat.powVal_eq_pow_iff hk]
    refine ⟨dvd_mul_right _ _, ?_⟩
    intro hdvd
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos (by omega) j)] at hdvd
    have hb1 : 0 < b.1 + 1 := Nat.succ_pos _
    have hbk : b.1 + 1 < k := by omega
    exact absurd (Nat.le_of_dvd hb1 hdvd) (by omega)
  · rw [realize_v2Ax]
    rintro x y ⟨hx, hy, hlt⟩
    rw [mLt_nat, mZero_nat] at hx hy
    rw [mLt_nat, mVp_nat, mVp_nat] at hlt
    rw [mVp_nat, mAdd_nat, mVp_nat]
    obtain ⟨j₁, hj₁⟩ := (Nat.powVal_eq_self_iff hk (Nat.powVal_pos k hx)).mp
      (by rw [Nat.powVal_eq_pow_multiplicity hk hx, Nat.powVal_pow hk])
    obtain ⟨j₂, hj₂⟩ := (Nat.powVal_eq_self_iff hk (Nat.powVal_pos k hy)).mp
      (by rw [Nat.powVal_eq_pow_multiplicity hk hy, Nat.powVal_pow hk])
    have hj12 : j₁ < j₂ := by
      rw [hj₁, hj₂] at hlt
      exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
    rw [Nat.powVal_eq_pow_iff hk] at hj₁ hj₂
    have hd1 : k ^ j₁ ∣ x + y :=
      dvd_add hj₁.1 (dvd_trans (Nat.pow_dvd_pow k hj12.le) hj₂.1)
    have hd2 : ¬ k ^ (j₁ + 1) ∣ x + y := by
      intro hd
      have hd_y : k ^ (j₁ + 1) ∣ y := dvd_trans (Nat.pow_dvd_pow k hj12) hj₂.1
      exact hj₁.2 ((Nat.dvd_add_left hd_y).mp hd)
    have hsum : Nat.powVal k (x + y) = k ^ j₁ := (Nat.powVal_eq_pow_iff hk _ j₁).mpr ⟨hd1, hd2⟩
    have hxpow : Nat.powVal k x = k ^ j₁ := (Nat.powVal_eq_pow_iff hk x j₁).mpr hj₁
    exact hsum.trans hxpow.symm
  · rw [realize_v3Ax]
    intro x hx
    rw [mLt_nat, mZero_nat] at hx
    have hpos : 0 < Nat.powVal k x := Nat.powVal_pos k hx
    have hdvd : Nat.powVal k x ∣ x := Nat.powVal_dvd k x
    have hmuldiv : Nat.powVal k x * (x / Nat.powVal k x) = x := Nat.mul_div_cancel' hdvd
    have hq0 : x / Nat.powVal k x ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hmuldiv
      omega
    have hndvd : ¬ k ∣ (x / Nat.powVal k x) := by
      intro ⟨m, hm⟩
      obtain ⟨j, hj⟩ := (Nat.powVal_eq_self_iff hk hpos).mp
        (by rw [Nat.powVal_eq_pow_multiplicity hk hx, Nat.powVal_pow hk])
      have h1 := (Nat.powVal_eq_pow_iff hk x j).mp hj
      apply h1.2
      have hpowj : k ^ (j + 1) = Nat.powVal k x * k := by rw [pow_succ, ← hj]
      rw [hpowj]
      exact ⟨m, by calc x = Nat.powVal k x * (x / Nat.powVal k x) := hmuldiv.symm
        _ = Nat.powVal k x * (k * m) := by rw [hm]
        _ = Nat.powVal k x * k * m := by ring⟩
    have hmod_pos : 0 < (x / Nat.powVal k x) % k := by
      rw [Nat.pos_iff_ne_zero]; intro hm; exact hndvd (Nat.dvd_of_mod_eq_zero hm)
    have hmod_lt : (x / Nat.powVal k x) % k < k := Nat.mod_lt _ (by omega)
    refine ⟨Nat.powVal k x * (k * ((x / Nat.powVal k x) / k)), ?_,
      ⟨⟨(x / Nat.powVal k x) % k - 1, by omega⟩, ?_, ?_⟩⟩
    · rw [mLe_nat]
      have hle : k * ((x / Nat.powVal k x) / k) ≤ x / Nat.powVal k x :=
        Nat.mul_div_le _ k
      calc Nat.powVal k x * (k * ((x / Nat.powVal k x) / k))
          ≤ Nat.powVal k x * (x / Nat.powVal k x) := Nat.mul_le_mul_left _ hle
        _ = x := hmuldiv
    · rw [mAdd_nat, mMulNat_nat k, mVp_nat k]
      have hsplit : k * ((x / Nat.powVal k x) / k) + (x / Nat.powVal k x) % k =
          x / Nat.powVal k x := Nat.div_add_mod _ k
      have hsub : (x / Nat.powVal k x) % k - 1 + 1 = (x / Nat.powVal k x) % k := by omega
      rw [hsub]
      calc x = Nat.powVal k x * (x / Nat.powVal k x) := hmuldiv.symm
        _ = Nat.powVal k x * (k * ((x / Nat.powVal k x) / k) + (x / Nat.powVal k x) % k) := by
          rw [hsplit]
        _ = Nat.powVal k x * (k * ((x / Nat.powVal k x) / k)) +
            (x / Nat.powVal k x) % k * Nat.powVal k x := by ring
    · rcases eq_or_ne ((x / Nat.powVal k x) / k) 0 with hqdiv | hqdiv
      · right; simp [hqdiv]
      · left
        rw [mLt_nat, mVp_nat k, mVp_nat k]
        obtain ⟨j, hj⟩ := (Nat.powVal_eq_self_iff hk hpos).mp
          (by rw [Nat.powVal_eq_pow_multiplicity hk hx, Nat.powVal_pow hk])
        have hypos : 0 < Nat.powVal k x * (k * ((x / Nat.powVal k x) / k)) :=
          Nat.mul_pos hpos (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hqdiv))
        have hpow : k ^ (j + 1) ≤
            Nat.powVal k (Nat.powVal k x * (k * ((x / Nat.powVal k x) / k))) := by
          rw [← Nat.pow_dvd_iff_le_powVal hk hypos (j + 1), pow_succ', ← hj]
          exact ⟨(x / Nat.powVal k x) / k, by ring⟩
        have hlt : k ^ j < k ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)
        rw [← hj] at hlt
        exact lt_of_lt_of_le hlt hpow
  · rw [realize_v4Ax]
    intro x hx
    rw [mLt_nat, mZero_nat] at hx
    let j := Nat.log k x
    have h1 : k ^ j ≤ x := Nat.pow_log_le_self k (by omega)
    have h2 : x < k ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) x
    rw [pow_succ'] at h2
    refine ⟨k ^ j, h1, ?_, h1, ?_⟩
    · rw [mPk_nat_iff_exists_pow hk]; exact ⟨j, rfl⟩
    · simpa [mLt_nat, mMulNat_nat k] using h2
  · rw [realize_v5Ax]
    intro x
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    · have hx := Nat.pos_of_ne_zero h0
      rw [mVp_nat k, mVp_nat k, Nat.powVal_eq_pow_multiplicity hk hx, Nat.powVal_pow hk]

/-- `ℕ` with `natStructure k` models `T_k k` whenever `2 ≤ k`. -/
theorem nat_models_T_k {k : ℕ} (hk : 2 ≤ k) :
    @Theory.Model L_BA ℕ (natStructure k) (T_k k) := by
  classical
  let _ : L_BA.Structure ℕ := natStructure k
  rw [T_k_def, Theory.model_union_iff]
  refine ⟨nat_models_T_k_base hk, ?_⟩
  rw [Theory.model_iff]
  rintro σ ⟨n, φ, _, rfl⟩
  rw [realize_compAx]
  intro ys d hd
  rw [mPk_nat_iff_exists_pow hk] at hd
  obtain ⟨j, hj⟩ := hd
  have hk0 : 0 < k := by omega
  let S : Finset ℕ := (Finset.range j).filter
    fun i ↦ φ.Realize Empty.elim (Fin.snoc ys (k ^ i))
  let x : ℕ := ∑ i ∈ S, k ^ i
  have hpow_le : ∀ m : ℕ, ∑ i ∈ Finset.range m, k ^ i < k ^ m := by
    intro m
    have hgeom : (k - 1) * (∑ i ∈ Finset.range m, k ^ i) + 1 = k ^ m := by
      clear * - hk
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, pow_succ]
        have hsub : (k - 1) * k ^ m = k ^ m * k - k ^ m := by
          rw [Nat.sub_mul, one_mul, mul_comm k (k ^ m)]
        have hle_pow : k ^ m ≤ k ^ m * k := Nat.le_mul_of_pos_right _ (by omega)
        omega
    have hk1 : 1 ≤ k - 1 := by omega
    have hmul : ∑ i ∈ Finset.range m, k ^ i ≤ (k - 1) * (∑ i ∈ Finset.range m, k ^ i) := by
      simpa [one_mul] using Nat.mul_le_mul_right (∑ i ∈ Finset.range m, k ^ i) hk1
    omega
  have hx_lt : x < k ^ j := by
    have hle : x ≤ ∑ i ∈ Finset.range j, k ^ i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ (Finset.range j))
    exact lt_of_le_of_lt hle (hpow_le j)
  have hdigit : ∀ i < j, (x / k ^ i) % k = if i ∈ S then 1 else 0 := by
    intro i hi
    have hsplit : x = (∑ r ∈ S.filter (· < i), k ^ r) +
        (if i ∈ S then k ^ i else 0) + (∑ r ∈ S.filter (i < ·), k ^ r) := by
      have hunion : S = S.filter (· < i) ∪ (S.filter (· = i) ∪ S.filter (i < ·)) := by
        ext r
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hr : r ∈ S <;> simp [hr]
        omega
      have hd1 : Disjoint (S.filter (· < i)) (S.filter (· = i) ∪ S.filter (i < ·)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_union, Finset.mem_filter] at hr1 hr2; omega
      have hd2 : Disjoint (S.filter (· = i)) (S.filter (i < ·)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_filter] at hr1 hr2; omega
      have hsum_eq : ∑ r ∈ S, k ^ r = (∑ r ∈ S.filter (· < i), k ^ r) +
          (∑ r ∈ S.filter (· = i), k ^ r) + ∑ r ∈ S.filter (i < ·), k ^ r := by
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
      have hmid : ∑ r ∈ S.filter (· = i), k ^ r = if i ∈ S then k ^ i else 0 := by
        by_cases his : i ∈ S
        · have hfilt : S.filter (· = i) = {i} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨hr ▸ his, hr⟩⟩
          rw [hfilt, Finset.sum_singleton]
          simp [his]
        · have hfilt : S.filter (· = i) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hr hri; exact his (hri ▸ hr)
          rw [hfilt, Finset.sum_empty]
          simp [his]
      exact hsum_eq.trans (by rw [hmid])
    have hlt_low : ∑ r ∈ S.filter (· < i), k ^ r < k ^ i := by
      have hsub : S.filter (· < i) ⊆ Finset.range i := fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; exact hr.2
      exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (hpow_le i)
    have hdvd_high : k ^ (i + 1) ∣ ∑ r ∈ S.filter (i < ·), k ^ r := by
      refine Finset.dvd_sum fun r hr ↦ ?_
      simp only [Finset.mem_filter] at hr
      exact Nat.pow_dvd_pow k hr.2
    obtain ⟨q, hq⟩ := hdvd_high
    have hki : 0 < k ^ i := pow_pos hk0 i
    rw [hsplit, hq]
    by_cases his : i ∈ S
    · simp only [his, ↓reduceIte]
      have hform : ∑ r ∈ S.filter (· < i), k ^ r + k ^ i + k ^ (i + 1) * q =
          ∑ r ∈ S.filter (· < i), k ^ r + k ^ i * (1 + k * q) := by
        rw [pow_succ']; ring
      rw [hform, Nat.add_mul_div_left _ _ hki, Nat.div_eq_of_lt hlt_low, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [his, ↓reduceIte, add_zero]
      have hform : ∑ r ∈ S.filter (· < i), k ^ r + k ^ (i + 1) * q =
          ∑ r ∈ S.filter (· < i), k ^ r + k ^ i * (k * q) := by
        rw [pow_succ']; ring
      rw [hform, Nat.add_mul_div_left _ _ hki, Nat.div_eq_of_lt hlt_low,
        zero_add, Nat.mul_mod_right]
  refine ⟨x, ?_, ?_⟩
  · rw [mLt_nat, hj]; exact hx_lt
  · intro d' hd'lt hd'pk
    rw [mPk_nat_iff_exists_pow hk] at hd'pk
    obtain ⟨i, rfl⟩ := hd'pk
    rw [mLt_nat, hj] at hd'lt
    have hij : i < j := (Nat.pow_lt_pow_iff_right (by omega)).mp hd'lt
    by_cases hφ : φ.Realize Empty.elim (Fin.snoc ys (k ^ i))
    · left
      have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij, hφ⟩
      have hdig : (x / k ^ i) % k = 1 := (hdigit i hij).trans (by simp [him])
      exact ⟨(nat_digitEq_iff hk x i 1 (by omega)).mpr hdig, hφ⟩
    · right
      have him : i ∉ S := fun h ↦ hφ (Finset.mem_filter.mp h).2
      have hdig : (x / k ^ i) % k = 0 := (hdigit i hij).trans (by simp [him])
      exact ⟨(nat_digitEq_iff hk x i 0 (by omega)).mpr hdig, hφ⟩

/-- `ℕ` with `natStructure k` models `T_k_ind k` whenever `2 ≤ k`. -/
theorem nat_models_T_k_ind {k : ℕ} (hk : 2 ≤ k) :
    @Theory.Model L_BA ℕ (natStructure k) (T_k_ind k) := by
  let _ : L_BA.Structure ℕ := natStructure k
  rw [T_k_ind_def, Theory.model_union_iff]
  refine ⟨nat_models_T_k_base hk, ?_⟩
  rw [Theory.model_iff]
  rintro σ ⟨n, φ, _, rfl⟩
  rw [realize_indAx]
  intro ys ⟨hbase, hstep⟩ d hd
  rw [mPk_nat_iff_exists_pow hk] at hd
  obtain ⟨j, hj⟩ := hd
  subst hj
  induction j with
  | zero => simpa [mOne_nat] using hbase
  | succ j ih =>
    have hs := hstep (k ^ j) ((mPk_nat_iff_exists_pow hk _).mpr ⟨j, rfl⟩) ih
    simpa [mMulNat_nat k, pow_succ'] using hs

end NatSoundness

/-! ### 2. Algebraic & Order Extractors for Arbitrary Models of `T_k_base` -/

section ModelExtractors

variable (k : ℕ) (M : Type*) [L_BA.Structure M]

theorem mLt_irrefl (x : M) : ¬ mLt M x x := fun h ↦ h.2 h.1

theorem mLt_asymm {x y : M} (h : mLt M x y) : ¬ mLt M y x := fun h' ↦ h.2 h'.1

section BaseModel

variable [M ⊨ T_k_base k]
include k

theorem mLe_refl (x : M) : mLe M x x := by
  have hm : M ⊨ (leSymb : L_BA.Relations 2).reflexive :=
    Theory.realize_sentence_of_mem (T_k_base k)
      (Set.mem_union_left _ linearOrder_reflexive_mem)
  exact (Relations.realize_reflexive.mp hm).refl x

theorem mLe_trans {x y z : M} (hxy : mLe M x y) (hyz : mLe M y z) : mLe M x z := by
  have hm : M ⊨ (leSymb : L_BA.Relations 2).transitive :=
    Theory.realize_sentence_of_mem (T_k_base k)
      (Set.mem_union_left _ linearOrder_transitive_mem)
  exact @IsTrans.trans M (fun a b ↦ mLe M a b) (Relations.realize_transitive.mp hm) x y z hxy hyz

theorem mLe_antisymm {x y : M} (hxy : mLe M x y) (hyx : mLe M y x) : x = y := by
  have hm : M ⊨ (leSymb : L_BA.Relations 2).antisymmetric :=
    Theory.realize_sentence_of_mem (T_k_base k)
      (Set.mem_union_left _ linearOrder_antisymmetric_mem)
  exact @Std.Antisymm.antisymm M (fun a b ↦ mLe M a b)
    (Relations.realize_antisymmetric.mp hm) x y hxy hyx

theorem mLe_total (x y : M) : mLe M x y ∨ mLe M y x := by
  have hm : M ⊨ (leSymb : L_BA.Relations 2).total :=
    Theory.realize_sentence_of_mem (T_k_base k)
      (Set.mem_union_left _ linearOrder_total_mem)
  exact (@Std.Total.total M (fun a b ↦ mLe M a b) (Relations.realize_total.mp hm)) x y

theorem mLt_trans {x y z : M} (hxy : mLt M x y) (hyz : mLt M y z) : mLt M x z :=
  ⟨mLe_trans k M hxy.1 hyz.1, fun hzx ↦ hxy.2 (mLe_trans k M hyz.1 hzx)⟩

theorem mLt_of_mLt_of_mLe {x y z : M} (hxy : mLt M x y) (hyz : mLe M y z) : mLt M x z :=
  ⟨mLe_trans k M hxy.1 hyz, fun hzx ↦ hxy.2 (mLe_trans k M hyz hzx)⟩

theorem mLt_of_mLe_of_mLt {x y z : M} (hxy : mLe M x y) (hyz : mLt M y z) : mLt M x z :=
  ⟨mLe_trans k M hxy hyz.1, fun hzx ↦ hyz.2 (mLe_trans k M hzx hxy)⟩

theorem mLt_or_eq_of_mLe {x y : M} (h : mLe M x y) : mLt M x y ∨ x = y := by
  by_cases hyx : mLe M y x
  · exact Or.inr (mLe_antisymm k M h hyx)
  · exact Or.inl ⟨h, hyx⟩

theorem mLt_or_mGe (x y : M) : mLt M x y ∨ mLe M y x := by
  rcases mLe_total k M x y with hxy | hyx
  · by_cases h : mLe M y x
    · exact Or.inr h
    · exact Or.inl ⟨hxy, h⟩
  · exact Or.inr hyx

theorem mLt_trichotomy (x y : M) : mLt M x y ∨ x = y ∨ mLt M y x := by
  rcases mLt_or_mGe k M x y with hlt | hge
  · exact Or.inl hlt
  · rcases mLt_or_eq_of_mLe k M hge with hgt | heq
    · exact Or.inr (Or.inr hgt)
    · exact Or.inr (Or.inl heq.symm)

theorem not_mLe_iff_mLt {x y : M} : ¬ mLe M x y ↔ mLt M y x := by
  refine ⟨fun h ↦ ?_, fun h hle ↦ h.2 hle⟩
  rcases mLe_total k M x y with hxy | hyx
  · exact absurd hxy h
  · exact ⟨hyx, h⟩

theorem not_mLt_iff_mLe {x y : M} : ¬ mLt M x y ↔ mLe M y x :=
  not_iff_not.mpr (not_mLe_iff_mLt k M).symm |>.trans not_not

theorem mAdd_assoc (x y z : M) : mAdd M (mAdd M x y) z = mAdd M x (mAdd M y z) :=
  realize_addAssocAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x y z

theorem mAdd_comm (x y : M) : mAdd M x y = mAdd M y x :=
  realize_addCommAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x y

theorem mAdd_zero (x : M) : mAdd M x (mZero M) = x :=
  realize_addZeroAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x

theorem mZero_add (x : M) : mAdd M (mZero M) x = x := by
  rw [mAdd_comm k M, mAdd_zero k M]

theorem mAdd_right_cancel {x y z : M} (h : mAdd M x z = mAdd M y z) : x = y :=
  realize_addRightCancelAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x y z h

theorem mAdd_left_cancel {x y z : M} (h : mAdd M x y = mAdd M x z) : y = z := by
  rw [mAdd_comm k M x y, mAdd_comm k M x z] at h
  exact mAdd_right_cancel k M h

theorem mAdd_le_add_right {x y : M} (h : mLe M x y) (z : M) :
    mLe M (mAdd M x z) (mAdd M y z) :=
  realize_addLeAddRightAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x y z h

theorem mAdd_le_add_left {x y : M} (h : mLe M x y) (z : M) :
    mLe M (mAdd M z x) (mAdd M z y) := by
  rw [mAdd_comm k M z x, mAdd_comm k M z y]
  exact mAdd_le_add_right k M h z

theorem mAdd_le_add {x₁ y₁ x₂ y₂ : M} (h₁ : mLe M x₁ y₁) (h₂ : mLe M x₂ y₂) :
    mLe M (mAdd M x₁ x₂) (mAdd M y₁ y₂) :=
  mLe_trans k M (mAdd_le_add_right k M h₁ x₂) (mAdd_le_add_left k M h₂ y₁)

theorem mSucc_eq_add_one (x : M) : mSucc M x = mAdd M x (mOne M) :=
  realize_succEqAddOneAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x

theorem mZero_lt_mOne : mLt M (mZero M) (mOne M) :=
  realize_zeroLtOneAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff]))

theorem mLt_iff_mSucc_le (x y : M) : mLt M x y ↔ mLe M (mSucc M x) y :=
  realize_discreteAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x y

theorem mZero_le (x : M) : mLe M (mZero M) x :=
  realize_ord0Ax.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x

theorem mLe_iff_exists_add (x y : M) : mLe M x y ↔ ∃ z : M, mLe M z y ∧ mAdd M z x = y :=
  realize_ord1Ax.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x y

theorem mModK_numeral_exists (x : M) : ∃ a : Fin k, mModK k M x (mNumeral M a.1) :=
  (realize_modAx k).mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x

theorem mVp_zero : mVp M (mZero M) = mZero M :=
  realize_v0ZeroAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff]))

theorem mVp_one : mVp M (mOne M) = mOne M :=
  realize_v0OneAx.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff]))

theorem mPk_one : mPk M (mOne M) := ⟨mZero_lt_mOne k M, mVp_one k M⟩

theorem mVp_mul_k (x : M) : mVp M (mMulNat M k x) = mMulNat M k (mVp M x) :=
  (realize_v1MulAx k).mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x

theorem mVp_mul_digit {d : M} (hd : mPk M d) {a : ℕ} (ha0 : 0 < a) (hak : a < k) :
    mVp M (mMulNat M a d) = d := by
  have hs := (realize_v1PowAx k).mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) d hd ⟨a - 1, by omega⟩
  have ha : a - 1 + 1 = a := by omega
  rwa [ha] at hs

theorem mVp_add_of_lt {x y : M} (hx : mLt M (mZero M) x) (hy : mLt M (mZero M) y)
    (hxy : mLt M (mVp M x) (mVp M y)) : mVp M (mAdd M x y) = mVp M x :=
  realize_v2Ax.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x y ⟨hx, hy, hxy⟩

theorem mAxiom_v3 {x : M} (hx : mLt M (mZero M) x) :
    ∃ y : M, mLe M y x ∧ ∃ a : Fin (k - 1),
      x = mAdd M y (mMulNat M (a.1 + 1) (mVp M x)) ∧ (mLt M (mVp M x) (mVp M y) ∨ y = mZero M) :=
  (realize_v3Ax k).mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x hx

theorem mAxiom_v4 {x : M} (hx : mLt M (mZero M) x) :
    ∃ d : M, mLe M d x ∧ mPk M d ∧ mLe M d x ∧ mLt M x (mMulNat M k d) :=
  (realize_v4Ax k).mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x hx

theorem mVp_idem (x : M) : mVp M (mVp M x) = mVp M x :=
  realize_v5Ax.mp (Theory.realize_sentence_of_mem (T_k_base k)
    (by simp [mem_T_k_base_iff])) x

theorem mAdd_lt_add_right {x y : M} (h : mLt M x y) (z : M) :
    mLt M (mAdd M x z) (mAdd M y z) :=
  ⟨mAdd_le_add_right k M h.1 z, fun hle ↦ h.2 (by
    rcases mLe_total k M x y with hxy | hyx
    · have := mLe_antisymm k M (mAdd_le_add_right k M hxy z) hle
      have heq := mAdd_right_cancel k M this
      exact heq ▸ mLe_refl k M y
    · exact hyx)⟩

theorem mAdd_lt_add_left {x y : M} (h : mLt M x y) (z : M) :
    mLt M (mAdd M z x) (mAdd M z y) := by
  rw [mAdd_comm k M z x, mAdd_comm k M z y]
  exact mAdd_lt_add_right k M h z

theorem mLe_add_right (x y : M) : mLe M x (mAdd M x y) := by
  simpa [mAdd_zero k M] using mAdd_le_add_left k M (mZero_le k M y) x

theorem mLe_add_left (x y : M) : mLe M y (mAdd M x y) := by
  rw [mAdd_comm k M x y]; exact mLe_add_right k M y x

theorem mZero_lt_iff_ne_zero (x : M) : mLt M (mZero M) x ↔ x ≠ mZero M := by
  refine ⟨fun h hx ↦ h.2 (hx ▸ mLe_refl k M (mZero M)),
    fun hx ↦ ⟨mZero_le k M x, fun hle ↦ ?_⟩⟩
  exact hx (mLe_antisymm k M hle (mZero_le k M x))

theorem mLt_add_of_pos_right {x y : M} (hy : mLt M (mZero M) y) : mLt M x (mAdd M x y) := by
  simpa [mAdd_zero k M] using mAdd_lt_add_left k M hy x

theorem mMulNat_add (a b : ℕ) (x : M) :
    mMulNat M (a + b) x = mAdd M (mMulNat M a x) (mMulNat M b x) := by
  induction a with
  | zero => simp [mZero_add k M]
  | succ a ih => simp only [Nat.succ_add, mMulNat_succ, ih, mAdd_assoc k M]

theorem mMulNat_one (x : M) : mMulNat M 1 x = x := by
  simp [mMulNat_succ, mMulNat_zero, mAdd_zero k M]

theorem mNumeral_eq_mul_one (a : ℕ) : mNumeral M a = mMulNat M a (mOne M) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [mNumeral_succ, mSucc_eq_add_one k M, ih, mMulNat_succ, mAdd_comm k M]

theorem mMulNat_lt_mulNat {a b : ℕ} (hab : a < b) {x : M} (hx : mLt M (mZero M) x) :
    mLt M (mMulNat M a x) (mMulNat M b x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [Nat.add_assoc, mMulNat_add k M, mMulNat_succ]
  have hpos : mLt M (mZero M) (mAdd M x (mMulNat M d x)) :=
    mLt_of_mLt_of_mLe k M hx (mLe_add_right k M x _)
  exact mLt_add_of_pos_right k M hpos

theorem mMulNat_le_mulNat {a b : ℕ} (hab : a ≤ b) (x : M) :
    mLe M (mMulNat M a x) (mMulNat M b x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [mMulNat_add k M]
  exact mLe_add_right k M _ _

theorem mMulNat_pos {a : ℕ} (ha : 0 < a) {x : M} (hx : mLt M (mZero M) x) :
    mLt M (mZero M) (mMulNat M a x) := by
  simpa using mMulNat_lt_mulNat k M ha hx

theorem mMulNat_right_cancel {a : ℕ} (ha : 0 < a) {x y : M}
    (h : mMulNat M a x = mMulNat M a y) : x = y := by
  rcases mLt_trichotomy k M x y with hlt | heq | hgt
  · have hm : mLt M (mMulNat M a x) (mMulNat M a y) := by
      clear h
      induction a with
      | zero => omega
      | succ a ih =>
        cases a with
        | zero => simp only [mMulNat_one k M]; exact hlt
        | succ a =>
          simp only [mMulNat_succ]
          exact mLt_trans k M (mAdd_lt_add_right k M hlt _)
            (mAdd_lt_add_left k M (ih (by omega)) y)
    exact absurd h (by intro he; exact mLt_irrefl M (mMulNat M a x) (he ▸ hm))
  · exact heq
  · have hm : mLt M (mMulNat M a y) (mMulNat M a x) := by
      clear h
      induction a with
      | zero => omega
      | succ a ih =>
        cases a with
        | zero => simp only [mMulNat_one k M]; exact hgt
        | succ a =>
          simp only [mMulNat_succ]
          exact mLt_trans k M (mAdd_lt_add_right k M hgt _)
            (mAdd_lt_add_left k M (ih (by omega)) x)
    exact absurd h.symm (by intro he; exact mLt_irrefl M (mMulNat M a y) (he ▸ hm))

theorem mMulNat_le_cancel {a : ℕ} (ha : 0 < a) {x y : M}
    (h : mLe M (mMulNat M a x) (mMulNat M a y)) : mLe M x y := by
  by_contra hlt
  rw [not_mLe_iff_mLt k M] at hlt
  have hmlt : mLt M (mMulNat M a y) (mMulNat M a x) := by
    clear h
    induction a with
    | zero => omega
    | succ a ih =>
      cases a with
      | zero => simp only [mMulNat_one k M]; exact hlt
      | succ a =>
        simp only [mMulNat_succ]
        exact mLt_trans k M (mAdd_lt_add_right k M hlt _)
          (mAdd_lt_add_left k M (ih (by omega)) x)
  exact hmlt.2 h

theorem mMulNat_assoc (a b : ℕ) (x : M) :
    mMulNat M a (mMulNat M b x) = mMulNat M (a * b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [mMulNat_succ, ih, Nat.succ_mul, Nat.add_comm, mMulNat_add k M, mAdd_comm k M]

theorem mMulNat_add_distrib (a : ℕ) (x y : M) :
    mMulNat M a (mAdd M x y) = mAdd M (mMulNat M a x) (mMulNat M a y) := by
  induction a with
  | zero => simp [mAdd_zero k M]
  | succ a ih =>
    rw [mMulNat_succ, mMulNat_succ, mMulNat_succ, ih]
    simp only [mAdd_assoc k M]
    congr 1
    rw [← mAdd_assoc k M y, mAdd_comm k M y (mMulNat M a x), mAdd_assoc k M]

end BaseModel

/-- Comprehension schema instance on `M ⊨ T_k k` for any $\Delta_0$-formula `φ`. -/
theorem mCompSchema [M ⊨ T_k k]
    {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ)
    (ys : Fin n → M) {d : M} (hd : mPk M d) :
    ∃ x : M, mLt M x d ∧ ∀ d' : M, mLt M d' d → mPk M d' →
      (mDigitEq M x d' 1 ∧ φ.Realize Empty.elim (Fin.snoc ys d')) ∨
      (mDigitEq M x d' 0 ∧ ¬ φ.Realize Empty.elim (Fin.snoc ys d')) :=
  (realize_compAx φ).mp (Theory.realize_sentence_of_mem (T_k k)
    (Or.inr ⟨n, φ, hφ, rfl⟩)) ys d hd

/-- Induction schema instance on `M ⊨ T_k_ind k` for any $\Delta_0$-formula `φ`. -/
theorem mIndSchema [M ⊨ T_k_ind k]
    {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ) (ys : Fin n → M)
    (hbase : φ.Realize Empty.elim (Fin.snoc ys (mOne M)))
    (hstep : ∀ d : M, mPk M d → φ.Realize Empty.elim (Fin.snoc ys d) →
      φ.Realize Empty.elim (Fin.snoc ys (mMulNat M k d))) :
    ∀ d : M, mPk M d → φ.Realize Empty.elim (Fin.snoc ys d) :=
  (realize_indAx k φ).mp (Theory.realize_sentence_of_mem (T_k_ind k)
    (Or.inr ⟨n, φ, hφ, rfl⟩)) ys ⟨hbase, hstep⟩

end ModelExtractors

/-! ### 3. Hilbert Provability Bridge via Gödel Completeness -/

section ProvabilityBridge

/-- Universal instantiation strips `alls` back to the open formula in `HilbertProves`. -/
theorem hilbertProves_of_alls {L : Language} {T : L.Theory} :
    ∀ {n : ℕ} {φ : L.BoundedFormula Empty n}, T.HilbertProves φ.alls → T.HilbertProves φ
  | 0, _, h => h
  | n + 1, φ, h => by
    have hall : T.HilbertProves (∀' φ) := hilbertProves_of_alls (n := n) (φ := ∀' φ) h
    have hweaken : T.HilbertProves ((∀' φ).weakenLast) := Theory.HilbertProves.weaken hall
    let σ : Fin (n + 1) → L.Term (Empty ⊕ Fin (n + 2)) :=
      Fin.snoc (fun i : Fin n ↦ &(Fin.castSucc i.castSucc)) (&(Fin.last (n + 1)))
    have hlhs : (∀' φ).weakenLast = ∀' (φ.substBound σ) := by
      rw [BoundedFormula.weakenLast_def]
      congr 2
    have hinst : T.HilbertProves ((φ.substBound σ).substLast (&(Fin.last n))) :=
      Theory.HilbertProves.all_inst (&(Fin.last n)) (hlhs ▸ hweaken)
    rw [BoundedFormula.substLast_def, BoundedFormula.substBound_substBound] at hinst
    have harg : (fun i : Fin (n + 1) ↦
        (σ i).subst (Sum.elim (Term.var ∘ Sum.inl)
          (Fin.snoc (fun i : Fin (n + 1) ↦ (&i : L.Term (Empty ⊕ Fin (n + 1))))
            (&(Fin.last n))))) =
        fun i : Fin (n + 1) ↦ Term.var (.inr i) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [σ, Term.subst]
      · simp [σ, Term.subst]
    change T.HilbertProves (φ.substBound _) at hinst
    rw [harg, BoundedFormula.substBound_id] at hinst
    exact hinst

/-- Semantic entailment of `φ.alls` gives Hilbert provability of `φ` via Gödel Completeness. -/
theorem hilbertProves_of_models_alls {L : Language} {T : L.Theory} {n : ℕ}
    {φ : L.BoundedFormula Empty n} (h : T ⊨ᵇ φ.alls) : T.HilbertProves φ :=
  hilbertProves_of_alls (Theory.hilbertProves_iff_models.mpr h)

/-- Converts a model-theoretic proof over nonempty `M ⊨ T` into `T.HilbertProves φ`. -/
theorem hilbertProves_of_forall_models {T : L_BA.Theory} {n : ℕ}
    {φ : L_BA.BoundedFormula Empty n}
    (h : ∀ (M : Type) [L_BA.Structure M] [Nonempty M] [M ⊨ T] (xs : Fin n → M),
      φ.Realize Empty.elim xs) : T.HilbertProves φ := by
  refine hilbertProves_of_models_alls ?_
  rw [Theory.models_sentence_iff]
  intro M
  rw [Sentence.realize_alls]
  exact h M.Carrier

end ProvabilityBridge

end Papers.arxiv_2605_28408
