module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Min Tang,
"Minimal asymptotic g-adic bases from arbitrary partitions", arXiv:2610.23152v1,
https://arxiv.org/abs/2610.23152v1. Original paper copyright (c) 2026 Min Tang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import PaperLib.NumberTheory.AsymptoticBasis.Radix

import PaperLib.NumberTheory.AsymptoticBasis.Gadic
import Papers.arxiv_2610_23152.Minimality

/-!
# Quantitative Essential Sumset Lower Bounds and Balanced Strongly Minimal g-Adic Bases

For integers `g > h ≥ 2` and a partition `ℕ = W_1 ⊔ ⋯ ⊔ W_h` into infinite sets, let
`A = ⋃ i, A_g(W i)` be the associated `g`-adic digit-support union. This module establishes
quantitative power-threshold lower bounds `E_a(g ^ m) ≥ c_a * g ^ (m - W_i(m))` on the counting
function of every essential sumset `E_a` (`a ∈ A_g(W i)`), deduces two-sided `x ^ (1 / h)` basis
growth, `x ^ (1 - 1 / h)` essential sumset growth, thinness, and strong minimality under balanced
part asymptotics `W_i(m) = m / h + O(1)`, and instantiates strong minimality on the periodic
residue-class partition modulo `h`.

## Main declarations

- `Papers.arxiv_2610_23152.exists_posNatCount_essentialSumset_pow_ge`,
  `Papers.arxiv_2610_23152.exists_posRealCount_essentialSumset_pow_ge`:
  quantitative power-threshold lower bounds on the discrete and real positive counting functions of
  `(⋃ j, Nat.gadicSet g (W j)).essentialSumset h a` at `g ^ m` for every `a ∈ Nat.gadicSet g (W i)`
  under `2 ≤ h < g` and an infinite `h`-partition `W` of `ℕ`.
- `Papers.arxiv_2610_23152.infinite_of_isBigO_posNatCount_sub`:
  any subset `S : Set ℕ` satisfying `S.posNatCount m = θ * m + O(1)` with `θ > 0` is infinite.
- `Papers.arxiv_2610_23152.exists_posRealCount_essentialSumset_ge_of_isBigO`:
  eventual lower bound `c * x ^ (1 - 1 / h) ≤ E_a(x)` for every `a ∈ ⋃ i, Nat.gadicSet g (W i)`
  under `2 ≤ h < g` and balanced part asymptotics `W_i(m) = m / h + O(1)`.
- `Papers.arxiv_2610_23152.isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO`,
  `Papers.arxiv_2610_23152.balanced_gadicSet_bounds_and_isThin_and_isStronglyMinimal`:
  strong minimality, thinness, and combined growth bounds for `⋃ i, Nat.gadicSet g (W i)` over any
  balanced `h`-partition `W` of `ℕ` with `2 ≤ h < g`.
- `Papers.arxiv_2610_23152.isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_mod`:
  concrete specialization proving that `⋃ i : Fin h, Nat.gadicSet g {n : ℕ | n % h = i.1}` is a
  strongly minimal asymptotic additive basis of order `h` whenever `2 ≤ h < g`.

## Source correspondence

- `Tang261016.tex` (`arXiv:2610.23152v1`):
  - Corollary 1.4 and Eq. (1.2):
    `Papers.arxiv_2610_23152.exists_posNatCount_essentialSumset_pow_ge`,
    `Papers.arxiv_2610_23152.exists_posRealCount_essentialSumset_pow_ge`.
  - Corollary 1.5:
    `Papers.arxiv_2610_23152.infinite_of_isBigO_posNatCount_sub`,
    `Papers.arxiv_2610_23152.exists_posRealCount_essentialSumset_ge_of_isBigO`,
    `Papers.arxiv_2610_23152.isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO`,
    `Papers.arxiv_2610_23152.balanced_gadicSet_bounds_and_isThin_and_isStronglyMinimal`,
    `Papers.arxiv_2610_23152.isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_mod`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23152

open scoped Asymptotics Topology

/-! ### 1. Quantitative Power-Threshold Essential Sumset Lower Bound -/

private lemma radixDigit_add_of_disjoint_support {g x y : ℕ} (hg : 2 ≤ g)
    (hdisj : ∀ r, Nat.radixDigit g r x = 0 ∨ Nat.radixDigit g r y = 0) (r : ℕ) :
    Nat.radixDigit g r (x + y) = Nat.radixDigit g r x + Nat.radixDigit g r y := by
  let v : Fin 2 → ℕ := fun p ↦ if p = 0 then x else y
  have hsum_lt : ∀ s, ∑ p : Fin 2, Nat.radixDigit g s (v p) < g := by
    intro s
    rw [Fin.sum_univ_two]
    dsimp [v]
    rcases hdisj s with hx | hy
    · rw [hx, zero_add]
      exact Nat.radixDigit_lt (by omega) s y
    · rw [hy, add_zero]
      exact Nat.radixDigit_lt (by omega) s x
  simpa [v, Fin.sum_univ_two] using Nat.radixDigit_fin_sum_of_sum_lt hg hsum_lt r

private lemma lt_pow_of_forall_radixDigit_eq_zero {g m z : ℕ} (hg : 2 ≤ g)
    (hz : ∀ r ≥ m, Nat.radixDigit g r z = 0) : z < g ^ m := by
  let R : ℕ := max m z
  have hzR : z < g ^ R := lt_of_le_of_lt (le_max_right m z) (Nat.lt_pow_self (by omega))
  have hsum : z = ∑ r ∈ Finset.range m, Nat.radixDigit g r z * g ^ r := by
    conv_lhs => rw [Nat.eq_sum_radixDigit_of_lt_pow (by omega) hzR]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_left m z)) fun r _ hnot ↦ ?_
    rw [hz r (Nat.le_of_not_lt (mt Finset.mem_range.mpr hnot)), zero_mul]
  rw [hsum]
  exact Nat.sum_radixDigit_mul_pow_lt hg fun r _ ↦ Nat.radixDigit_lt (by omega) r z

private lemma gadicMarkerSummand_add_high_props {g k t M : ℕ} (hg : 2 ≤ g) (hkt : k ≤ t)
    (htM : t < M) {S : Set ℕ} (htS : t ∈ S) {F : Finset ℕ} (hFM : ∀ r ∈ F, M ≤ r)
    (hFS : ∀ r ∈ F, r ∈ S) {β : ℕ → ℕ} (hβ : ∀ r ∈ F, β r < g) :
    let x := gadicMarkerSummand g k t S + ∑ r ∈ F, β r * g ^ r
    x ∈ Nat.gadicSet g S ∧
      Nat.radixDigit g t x = g - 1 ∧
      (∀ r ∈ S, r < k → Nat.radixDigit g r x = g - 1) ∧
      (∀ r ≥ M, Nat.radixDigit g r x = if r ∈ F then β r else 0) := by
  classical
  let u : ℕ := gadicMarkerSummand g k t S
  let v : ℕ := ∑ r ∈ F, β r * g ^ r
  have hu_mem : u ∈ Nat.gadicSet g S := gadicMarkerSummand_mem_gadicSet hg hkt htS
  have hv_dig : ∀ r, Nat.radixDigit g r v = if r ∈ F then β r else 0 :=
    fun r ↦ Nat.radixDigit_sum_finset hg F hβ r
  have hv_zero_low : ∀ r < M, Nat.radixDigit g r v = 0 := by
    intro r hrM
    rw [hv_dig r, ite_eq_right]
    exact fun hrF ↦ absurd (hFM r hrF) (not_le_of_gt hrM)
  have hu_zero_high : ∀ r ≥ M, Nat.radixDigit g r u = 0 := by
    intro r hrM
    dsimp [u]
    rw [radixDigit_gadicMarkerSummand hg hkt S r, ite_eq_right]
    rintro (rfl | ⟨hrk, _⟩) <;> omega
  have huv_dig : ∀ r, Nat.radixDigit g r (u + v) = Nat.radixDigit g r u + Nat.radixDigit g r v := by
    refine radixDigit_add_of_disjoint_support hg fun r ↦ ?_
    by_cases hrM : r < M
    · exact Or.inr (hv_zero_low r hrM)
    · exact Or.inl (hu_zero_high r (Nat.le_of_not_lt hrM))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mem_gadicSet_iff hg]
    refine ⟨Nat.add_pos_left (Nat.pos_of_mem_gadicSet hu_mem) v, fun r hr_ne ↦ ?_⟩
    rw [huv_dig r] at hr_ne
    by_cases hrM : r < M
    · rw [hv_zero_low r hrM, add_zero] at hr_ne
      exact ((Nat.mem_gadicSet_iff hg).mp hu_mem).2 r hr_ne
    · rw [hu_zero_high r (Nat.le_of_not_lt hrM), zero_add, hv_dig r] at hr_ne
      by_cases hrF : r ∈ F
      · exact hFS r hrF
      · rw [ite_eq_right hrF] at hr_ne
        exact absurd rfl hr_ne
  · rw [huv_dig t, hv_zero_low t htM, add_zero]
    dsimp [u]
    rw [radixDigit_gadicMarkerSummand hg hkt S t, ite_eq_left (Or.inl rfl)]
  · intro r hrS hrk
    rw [huv_dig r, hv_zero_low r (by omega), add_zero]
    dsimp [u]
    rw [radixDigit_gadicMarkerSummand hg hkt S r, ite_eq_left (Or.inr ⟨hrk, hrS⟩)]
  · intro r hrM
    rw [huv_dig r, hu_zero_high r hrM, zero_add, hv_dig r]

private lemma sub_posNatCount_add_le_card_filter_Ico (S : Set ℕ) {M m : ℕ} (hM : 1 ≤ M)
    (hm : M ≤ m) [DecidablePred (· ∈ S)] :
    (m - S.posNatCount m) + S.posNatCount (M - 1) ≤
      ((Finset.Ico M m).filter (· ∉ S)).card + M := by
  let Sm : Finset ℕ := (Finset.Ico M m).filter (· ∈ S)
  let Fm : Finset ℕ := (Finset.Ico M m).filter (· ∉ S)
  have hSm_card : Sm.card = S.posNatCount (m - 1) - S.posNatCount (M - 1) := by
    have hSm_coe : (↑Sm : Set ℕ) = S ∩ Set.Ico M m := by
      ext r
      simp only [Sm, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Set.mem_inter_iff,
        Set.mem_Ico]
      exact and_comm
    rw [← Set.ncard_coe_finset, hSm_coe, Set.posNatCount_sub_eq_ncard_Ico hM hm]
  have hSF_sum : Sm.card + Fm.card = m - M := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Ico M m) (· ∈ S)
    simpa [Sm, Fm, Nat.card_Ico] using h
  have hw_mono1 : S.posNatCount (M - 1) ≤ S.posNatCount (m - 1) :=
    Set.posNatCount_mono (by omega)
  have hw_mono2 : S.posNatCount (m - 1) ≤ S.posNatCount m :=
    Set.posNatCount_mono (by omega)
  have hw_le_m : S.posNatCount m ≤ m := S.posNatCount_le_self m
  change (m - S.posNatCount m) + S.posNatCount (M - 1) ≤ Fm.card + M
  omega

/-- For integers `2 ≤ h < g`, any partition `W : Fin h → Set ℕ` of `ℕ` into `h` infinite sets,
every `i : Fin h`, and every `a ∈ Nat.gadicSet g (W i)`, there exist `c > 0` and `m₀ : ℕ` such that
`c * g ^ (m - (W i).posNatCount m) ≤ E_a.posNatCount (g ^ m)` for all `m ≥ m₀`, where
`E_a = (⋃ j, Nat.gadicSet g (W j)).essentialSumset h a`. -/
theorem exists_posNatCount_essentialSumset_pow_ge {g h : ℕ} (hh : 2 ≤ h) (hgh : h < g)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ j, W j = Set.univ) (hinf : ∀ j, (W j).Infinite)
    (i : Fin h) {a : ℕ} (ha : a ∈ Nat.gadicSet g (W i)) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      c * (g : ℝ) ^ (m - (W i).posNatCount m) ≤
        (((⋃ j, Nat.gadicSet g (W j)).essentialSumset h a).posNatCount (g ^ m) : ℝ) := by
  classical
  have hg : 2 ≤ g := by omega
  let A : Set ℕ := ⋃ j, Nat.gadicSet g (W j)
  obtain ⟨k, ℓ, hkℓ, hk_pos, _, hk_low, hℓ_high⟩ :=
    Nat.exists_min_max_radixDigit_pos hg (Nat.pos_of_mem_gadicSet ha)
  have hinf_gt : ∀ j, (W j ∩ Set.Ioi ℓ).Infinite := by
    intro j
    have heq : W j \ Set.Iic ℓ = W j ∩ Set.Ioi ℓ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ioi]
      exact and_congr_right fun _ ↦ not_le
    rw [← heq]
    exact (hinf j).sdiff (Set.finite_Iic ℓ)
  have hex_t : ∀ j, ∃ t, t ∈ W j ∧ ℓ < t := fun j ↦ (hinf_gt j).nonempty
  choose t ht_mem ht_gt using hex_t
  let M : ℕ := Finset.univ.sup t + 1
  have hM_pos : 1 ≤ M := by omega
  have ht_lt_M : ∀ j, t j < M :=
    fun j ↦ Nat.lt_succ_of_le (Finset.le_sup (f := t) (Finset.mem_univ j))
  have hℓ_lt_M : ℓ < M := (ht_gt i).trans (ht_lt_M i)
  have ht_ge_k : ∀ j, k ≤ t j := fun j ↦ hkℓ.trans (ht_gt j).le
  let c : ℝ := (g : ℝ) ^ (W i).posNatCount (M - 1) / (g : ℝ) ^ M
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, M, fun m hm ↦ ?_⟩
  let F_m : Finset ℕ := (Finset.Ico M m).filter (· ∉ W i)
  let F_part : Fin h → Finset ℕ := fun j ↦ F_m.filter (· ∈ W j)
  let βNat : (↥F_m → Fin g) → ℕ → ℕ := fun β r ↦ if hr : r ∈ F_m then (β ⟨r, hr⟩).1 else 0
  have hβNat_lt : ∀ β r, βNat β r < g := by
    intro β r
    dsimp [βNat]
    split_ifs with hr
    · exact (β ⟨r, hr⟩).isLt
    · omega
  let b' : (↥F_m → Fin g) → Fin h → ℕ := fun β j ↦
    if j = i then a else gadicMarkerSummand g k (t j) (W j) + ∑ r ∈ F_part j, βNat β r * g ^ r
  let N : (↥F_m → Fin g) → ℕ := fun β ↦ ∑ j, b' β j
  have hFpart_M : ∀ j, ∀ r ∈ F_part j, M ≤ r := by
    intro j r hr
    exact (Finset.mem_Ico.mp (Finset.mem_of_mem_filter r (Finset.mem_of_mem_filter r hr))).1
  have hFpart_W : ∀ j, ∀ r ∈ F_part j, r ∈ W j :=
    fun _ r hr ↦ (Finset.mem_filter.mp hr).2
  have hb'_props : ∀ β j, j ≠ i →
      b' β j ∈ Nat.gadicSet g (W j) ∧
        Nat.radixDigit g (t j) (b' β j) = g - 1 ∧
        (∀ r ∈ W j, r < k → Nat.radixDigit g r (b' β j) = g - 1) ∧
        (∀ r ≥ M, Nat.radixDigit g r (b' β j) = if r ∈ F_part j then βNat β r else 0) := by
    intro β j hji
    dsimp [b']
    rw [ite_eq_right hji]
    exact gadicMarkerSummand_add_high_props hg (ht_ge_k j) (ht_lt_M j) (ht_mem j) (hFpart_M j)
      (hFpart_W j) fun r _ ↦ hβNat_lt β r
  have hb'_mem : ∀ β j, b' β j ∈ Nat.gadicSet g (W j) := by
    intro β j
    by_cases hji : j = i
    · subst hji
      simpa [b'] using ha
    · exact (hb'_props β j hji).1
  have hN_mem : ∀ β, N β ∈ A.essentialSumset h a ∩ Set.Icc 1 (g ^ m) := by
    intro β
    have hb'_i : b' β i = a := by simp [b']
    have hmem_ess : N β ∈ A.essentialSumset h a := by
      rw [← hb'_i]
      exact mem_essentialSumset_of_gadic_markers hh hgh hdisj hcov (hb'_mem β)
        (hb'_i.symm ▸ hk_pos) (fun r hr ↦ hb'_i.symm ▸ hk_low r hr)
        (fun j hji r hrW hrk ↦ (hb'_props β j hji).2.2.1 r hrW hrk)
        (fun j _ ↦ ht_mem j) (fun j hji ↦ (hb'_props β j hji).2.1)
    have hN_ge_one : 1 ≤ N β := by
      have ha_pos : 1 ≤ a := Nat.pos_of_mem_gadicSet ha
      have ha_le : b' β i ≤ N β :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hb'_i] at ha_le
      exact ha_pos.trans ha_le
    obtain ⟨_, hsum_dig, _⟩ := radixDigit_fin_sum_eq_of_mem_gadicSet hg hdisj (hb'_mem β)
    have hN_lt_pow : N β < g ^ m := by
      refine lt_pow_of_forall_radixDigit_eq_zero hg fun r hrm ↦ ?_
      rw [hsum_dig r]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        rw [hb'_i]
        exact hℓ_high r (by omega)
      · rw [(hb'_props β j hji).2.2.2 r (hm.trans hrm), ite_eq_right]
        intro hrF
        have hrm_lt : r < m :=
          (Finset.mem_Ico.mp (Finset.mem_of_mem_filter r (Finset.mem_of_mem_filter r hrF))).2
        omega
    exact ⟨hmem_ess, hN_ge_one, hN_lt_pow.le⟩
  have hN_dig : ∀ (β : ↥F_m → Fin g) (r : ↥F_m), Nat.radixDigit g r.1 (N β) = (β r).1 := by
    intro β ⟨r, hrF⟩
    have hrIco : M ≤ r ∧ r < m := Finset.mem_Ico.mp (Finset.mem_of_mem_filter r hrF)
    have hrnotWi : r ∉ W i := (Finset.mem_filter.mp hrF).2
    have hpart_r : r ∈ ⋃ j, W j := hcov.symm ▸ Set.mem_univ r
    obtain ⟨j, hrWj⟩ := Set.mem_iUnion.mp hpart_r
    have hji : j ≠ i := fun heq ↦ hrnotWi (heq ▸ hrWj)
    obtain ⟨_, _, hpart_dig⟩ := radixDigit_fin_sum_eq_of_mem_gadicSet hg hdisj (hb'_mem β)
    have hrFp : r ∈ F_part j := Finset.mem_filter.mpr ⟨hrF, hrWj⟩
    rw [hpart_dig j r hrWj, (hb'_props β j hji).2.2.2 r hrIco.1, ite_eq_left hrFp]
    simp [βNat, hrF]
  have hN_inj : Function.Injective N := by
    intro β₁ β₂ hEq
    funext r
    apply Fin.ext
    rw [← hN_dig β₁ r, hEq, hN_dig β₂ r]
  have hcount_ge_pow : g ^ F_m.card ≤ (A.essentialSumset h a).posNatCount (g ^ m) := by
    have hsub : Set.range N ⊆ A.essentialSumset h a ∩ Set.Icc 1 (g ^ m) := by
      rintro _ ⟨β, rfl⟩
      exact hN_mem β
    have hcard_range : (Set.range N).ncard = g ^ F_m.card := by
      rw [Set.ncard_range_of_injective hN_inj, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe]
    rw [Set.posNatCount_def, ← hcard_range]
    exact Set.ncard_le_ncard hsub ((Set.finite_Icc 1 (g ^ m)).subset Set.inter_subset_right)
  have hexp_le : (m - (W i).posNatCount m) + (W i).posNatCount (M - 1) ≤ F_m.card + M :=
    sub_posNatCount_add_le_card_filter_Ico (W i) hM_pos hm
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  have hpow_ineq :
      (g : ℝ) ^ (m - (W i).posNatCount m) * (g : ℝ) ^ (W i).posNatCount (M - 1) ≤
        (g : ℝ) ^ F_m.card * (g : ℝ) ^ M := by
    simpa only [pow_add] using pow_le_pow_right₀ hg1 hexp_le
  have hgM_pos : (0 : ℝ) < (g : ℝ) ^ M := pow_pos hg_pos M
  calc
    c * (g : ℝ) ^ (m - (W i).posNatCount m)
        = ((g : ℝ) ^ (m - (W i).posNatCount m) * (g : ℝ) ^ (W i).posNatCount (M - 1)) /
            (g : ℝ) ^ M := by
          dsimp [c]
          ring
    _ ≤ ((g : ℝ) ^ F_m.card * (g : ℝ) ^ M) / (g : ℝ) ^ M :=
          div_le_div_of_nonneg_right hpow_ineq hgM_pos.le
    _ = (g : ℝ) ^ F_m.card := mul_div_cancel_right₀ _ hgM_pos.ne'
    _ = ((g ^ F_m.card : ℕ) : ℝ) := by norm_cast
    _ ≤ (((A.essentialSumset h a).posNatCount (g ^ m) : ℕ) : ℝ) := by exact_mod_cast hcount_ge_pow

/-- Real-counting and `Real.rpow` form of `exists_posNatCount_essentialSumset_pow_ge`: for integers
`2 ≤ h < g`, any partition `W : Fin h → Set ℕ` of `ℕ` into `h` infinite sets, every `i : Fin h`,
and every `a ∈ Nat.gadicSet g (W i)`, there exist `c > 0` and `m₀ : ℕ` such that
`c * (g : ℝ) ^ ((m : ℝ) - (W i).posRealCount m) ≤ E_a(g ^ m)` for all `m ≥ m₀`. -/
theorem exists_posRealCount_essentialSumset_pow_ge {g h : ℕ} (hh : 2 ≤ h) (hgh : h < g)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ j, W j = Set.univ) (hinf : ∀ j, (W j).Infinite)
    (i : Fin h) {a : ℕ} (ha : a ∈ Nat.gadicSet g (W i)) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      c * (g : ℝ) ^ ((m : ℝ) - ((W i).posRealCount (m : ℝ) : ℝ)) ≤
        (((⋃ j, Nat.gadicSet g (W j)).essentialSumset h a).posRealCount ((g : ℝ) ^ m) : ℝ) := by
  obtain ⟨c, hc, m₀, hm₀⟩ :=
    exists_posNatCount_essentialSumset_pow_ge hh hgh hdisj hcov hinf i ha
  refine ⟨c, hc, m₀, fun m hm ↦ ?_⟩
  have hle : (W i).posNatCount m ≤ m := (W i).posNatCount_le_self m
  have hexp :
      (m : ℝ) - ((W i).posRealCount (m : ℝ) : ℝ) = ((m - (W i).posNatCount m : ℕ) : ℝ) := by
    rw [Set.posRealCount_natCast, Nat.cast_sub hle]
  have hgm : (g : ℝ) ^ m = ((g ^ m : ℕ) : ℝ) := by norm_cast
  rw [hexp, Real.rpow_natCast, hgm, Set.posRealCount_natCast]
  exact hm₀ m hm

/-! ### 2. Balanced Partitions: Growth, Essential Lower Bound, Thinness, and Strong Minimality -/

/-- Any subset `S : Set ℕ` whose discrete positive counting function satisfies
`S.posNatCount m = θ * m + O(1)` with `θ > 0` is infinite. -/
theorem infinite_of_isBigO_posNatCount_sub {S : Set ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hS : (fun m : ℕ ↦ (S.posNatCount m : ℝ) - θ * (m : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) :
    S.Infinite := by
  rw [Set.infinite_iff_tendsto_posNatCount_atTop, Filter.tendsto_atTop_atTop]
  rw [Asymptotics.isBigO_iff] at hS
  obtain ⟨c, hc⟩ := hS
  simp only [norm_one, mul_one, Real.norm_eq_abs, Filter.eventually_atTop] at hc
  obtain ⟨M, hM⟩ := hc
  let B : ℝ := max c 0
  intro K
  refine ⟨max M ⌈((K : ℝ) + B) / θ⌉₊, fun m hm ↦ ?_⟩
  have habs : |(S.posNatCount m : ℝ) - θ * (m : ℝ)| ≤ B :=
    (hM m ((le_max_left _ _).trans hm)).trans (le_max_left c 0)
  have hlo : θ * (m : ℝ) - B ≤ (S.posNatCount m : ℝ) := by linarith [(abs_le.mp habs).1]
  have hm_ceil : ⌈((K : ℝ) + B) / θ⌉₊ ≤ m := (le_max_right _ _).trans hm
  have hm_div : ((K : ℝ) + B) / θ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)
  have hmul : (K : ℝ) + B ≤ θ * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm_div hθ.le
    rwa [mul_div_cancel₀ _ hθ.ne'] at h
  have hKR : (K : ℝ) ≤ (S.posNatCount m : ℝ) := by linarith
  exact_mod_cast hKR

/-- For integers `2 ≤ h < g`, any balanced partition `W : Fin h → Set ℕ` of `ℕ` satisfying
`(W i).posNatCount m = m / h + O(1)`, and every `a ∈ ⋃ i, Nat.gadicSet g (W i)`, there exists
`c > 0` such that `c * x ^ (1 - 1 / h) ≤ E_a(x)` for all sufficiently large real `x`. -/
theorem exists_posRealCount_essentialSumset_ge_of_isBigO {g h : ℕ} (hh : 2 ≤ h) (hgh : h < g)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ)
    (hW : ∀ i, (fun m : ℕ ↦ ((W i).posNatCount m : ℝ) - (m : ℝ) / (h : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)))
    {a : ℕ} (ha : a ∈ ⋃ i, Nat.gadicSet g (W i)) :
    ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c * x ^ (1 - 1 / (h : ℝ)) ≤
        (((⋃ i, Nat.gadicSet g (W i)).essentialSumset h a).posRealCount x : ℝ) := by
  have hg : 2 ≤ g := by omega
  have hg1 : 1 < g := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hθ : 0 < 1 / (h : ℝ) := one_div_pos.mpr hh_pos
  have hinf : ∀ j, (W j).Infinite := by
    intro j
    refine infinite_of_isBigO_posNatCount_sub hθ ((hW j).congr' ?_ Filter.EventuallyEq.rfl)
    filter_upwards with m
    ring
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
  obtain ⟨d, hd_pos, m_a, hm_a⟩ :=
    exists_posNatCount_essentialSumset_pow_ge hh hgh hdisj hcov hinf i hai
  have hWi := hW i
  rw [Asymptotics.isBigO_iff] at hWi
  obtain ⟨C₀, hC₀⟩ := hWi
  simp only [norm_one, mul_one, Real.norm_eq_abs, Filter.eventually_atTop] at hC₀
  obtain ⟨m₀, hm₀⟩ := hC₀
  let C : ℝ := max C₀ 0
  let α : ℝ := 1 - 1 / (h : ℝ)
  have hα_nonneg : 0 ≤ α := by
    have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hinv_le : 1 / (h : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hh_pos.le
    dsimp [α]
    linarith
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg_one : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  let c : ℝ := d * (g : ℝ) ^ (-C - α)
  have hc_pos : 0 < c := mul_pos hd_pos (Real.rpow_pos_of_pos hg_pos _)
  let M₁ : ℕ := max m_a m₀
  refine ⟨c, hc_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨((g ^ M₁ : ℕ) : ℝ), fun x hx ↦ ?_⟩
  have hpow_M₁ : 1 ≤ g ^ M₁ := Nat.one_le_pow M₁ g (by omega)
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hfloor_ge : g ^ M₁ ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfloor_ne : ⌊x⌋₊ ≠ 0 := by omega
  let m : ℕ := Nat.log g ⌊x⌋₊
  have hm_ge : M₁ ≤ m := by
    rw [← Nat.log_pow hg1 M₁]
    exact Nat.log_mono_right hfloor_ge
  have hm_ge_ma : m_a ≤ m := (le_max_left _ _).trans hm_ge
  have hm_ge_m0 : m₀ ≤ m := (le_max_right _ _).trans hm_ge
  have hpow_le_floor : g ^ m ≤ ⌊x⌋₊ := Nat.pow_log_le_self g hfloor_ne
  have hfloor_lt_pow : ⌊x⌋₊ < g ^ (m + 1) := Nat.lt_pow_succ_log_self hg1 ⌊x⌋₊
  have hgm_le_x : ((g ^ m : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr hpow_le_floor).trans (Nat.floor_le hx0)
  have hx_lt_gm1 : x < (g : ℝ) ^ (m + 1) := by
    calc
      x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((g ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hfloor_lt_pow
      _ = (g : ℝ) ^ (m + 1) := by norm_cast
  have hWi_le : ((W i).posNatCount m : ℝ) ≤ (m : ℝ) / (h : ℝ) + C := by
    have habs : |((W i).posNatCount m : ℝ) - (m : ℝ) / (h : ℝ)| ≤ C :=
      (hm₀ m hm_ge_m0).trans (le_max_left C₀ 0)
    linarith [(abs_le.mp habs).2]
  have hexp_ge : (m : ℝ) * α - C ≤ ((m - (W i).posNatCount m : ℕ) : ℝ) := by
    rw [Nat.cast_sub ((W i).posNatCount_le_self m)]
    have hmul : (m : ℝ) * α = (m : ℝ) - (m : ℝ) / (h : ℝ) := by
      dsimp [α]
      ring
    linarith
  have hrpow_x : x ^ α ≤ (g : ℝ) ^ ((m : ℝ) * α + α) := by
    calc
      x ^ α ≤ ((g : ℝ) ^ (m + 1)) ^ α := Real.rpow_le_rpow hx0 hx_lt_gm1.le hα_nonneg
      _ = ((g : ℝ) ^ ((m + 1 : ℕ) : ℝ)) ^ α := by rw [Real.rpow_natCast]
      _ = (g : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) := (Real.rpow_mul hg_pos.le _ _).symm
      _ = (g : ℝ) ^ ((m : ℝ) * α + α) := by push_cast; ring_nf
  let E : Set ℕ := (⋃ i, Nat.gadicSet g (W i)).essentialSumset h a
  have hE_mono : (E.posNatCount (g ^ m) : ℝ) ≤ (E.posRealCount x : ℝ) := by
    rw [← E.posRealCount_natCast (g ^ m)]
    exact_mod_cast Set.posRealCount_mono hgm_le_x
  calc
    c * x ^ α
        ≤ d * (g : ℝ) ^ (-C - α) * (g : ℝ) ^ ((m : ℝ) * α + α) :=
          mul_le_mul_of_nonneg_left hrpow_x hc_pos.le
    _ = d * ((g : ℝ) ^ (-C - α) * (g : ℝ) ^ ((m : ℝ) * α + α)) := by ring
    _ = d * (g : ℝ) ^ ((m : ℝ) * α - C) := by
          rw [← Real.rpow_add hg_pos]
          ring_nf
    _ ≤ d * (g : ℝ) ^ (((m - (W i).posNatCount m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hg_one hexp_ge) hd_pos.le
    _ = d * (g : ℝ) ^ (m - (W i).posNatCount m) := by rw [Real.rpow_natCast]
    _ ≤ (E.posNatCount (g ^ m) : ℝ) := hm_a m hm_ge_ma
    _ ≤ (E.posRealCount x : ℝ) := hE_mono

/-- For integers `2 ≤ h < g` and any balanced partition `W : Fin h → Set ℕ` of `ℕ` satisfying
`(W i).posNatCount m = m / h + O(1)`, the union `⋃ i, Nat.gadicSet g (W i)` is a strongly minimal
asymptotic additive basis of order `h`. -/
theorem isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO {g h : ℕ}
    (hh : 2 ≤ h) (hgh : h < g) {W : Fin h → Set ℕ}
    (hdisj : Pairwise (Function.onFun Disjoint W)) (hcov : ⋃ i, W i = Set.univ)
    (hW : ∀ i, (fun m : ℕ ↦ ((W i).posNatCount m : ℝ) - (m : ℝ) / (h : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) :
    (⋃ i, Nat.gadicSet g (W i)).IsStronglyMinimalAsymptoticAddBasisOfOrder h := by
  have hg : 2 ≤ g := by omega
  have hh1 : 1 ≤ h := by omega
  let A : Set ℕ := ⋃ i, Nat.gadicSet g (W i)
  have hbasis : A.IsAsymptoticAddBasisOfOrder h :=
    Nat.isAsymptoticAddBasisOfOrder_iUnion_gadicSet hg hh1 hcov
  obtain ⟨_, _, c₂, hc₂, hevA⟩ :=
    Nat.exists_posRealCount_iUnion_gadicSet_bounds_of_isBigO hg hh1 hdisj hW
  refine Set.IsStronglyMinimalAsymptoticAddBasisOfOrder.of_eventually_le hh1 hbasis fun a ha ↦ ?_
  obtain ⟨c_a, hca_pos, hevE⟩ :=
    exists_posRealCount_essentialSumset_ge_of_isBigO hh hgh hdisj hcov hW ha
  have hc₂_pow : 0 < c₂ ^ (h - 1) := pow_pos hc₂ (h - 1)
  refine ⟨c_a / c₂ ^ (h - 1), div_pos hca_pos hc₂_pow, ?_⟩
  filter_upwards [hevA, hevE, Filter.eventually_ge_atTop (1 : ℝ)] with x hxA hxE hx1
  have hx0 : 0 ≤ x := by linarith
  have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hexp : 1 / (h : ℝ) * ((h - 1 : ℕ) : ℝ) = 1 - 1 / (h : ℝ) := by
    rw [Nat.cast_sub hh1, Nat.cast_one]
    field_simp
  have hApow :
      (A.posRealCount x : ℝ) ^ (h - 1) ≤ c₂ ^ (h - 1) * x ^ (1 - 1 / (h : ℝ)) := by
    calc
      (A.posRealCount x : ℝ) ^ (h - 1)
          ≤ (c₂ * x ^ (1 / (h : ℝ))) ^ (h - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hxA.2 (h - 1)
      _ = c₂ ^ (h - 1) * (x ^ (1 / (h : ℝ))) ^ (h - 1) := mul_pow _ _ _
      _ = c₂ ^ (h - 1) * (x ^ (1 / (h : ℝ))) ^ (((h - 1 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
      _ = c₂ ^ (h - 1) * x ^ (1 / (h : ℝ) * ((h - 1 : ℕ) : ℝ)) := by rw [← Real.rpow_mul hx0]
      _ = c₂ ^ (h - 1) * x ^ (1 - 1 / (h : ℝ)) := by rw [hexp]
  calc
    c_a / c₂ ^ (h - 1) * (A.posRealCount x : ℝ) ^ (h - 1)
        ≤ c_a / c₂ ^ (h - 1) * (c₂ ^ (h - 1) * x ^ (1 - 1 / (h : ℝ))) :=
          mul_le_mul_of_nonneg_left hApow (div_nonneg hca_pos.le hc₂_pow.le)
    _ = c_a * x ^ (1 - 1 / (h : ℝ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc₂_pow.ne']
    _ ≤ ((A.essentialSumset h a).posRealCount x : ℝ) := hxE

/-- Combined balanced-partition theorem: for integers `2 ≤ h < g` and any partition
`W : Fin h → Set ℕ` of `ℕ` satisfying `(W i).posNatCount m = m / h + O(1)`, the basis
`A = ⋃ i, Nat.gadicSet g (W i)` satisfies two-sided `x ^ (1 / h)` counting bounds, every essential
sumset `E_a` (`a ∈ A`) grows at least as `c_a * x ^ (1 - 1 / h)`, and `A` is both thin and strongly
minimal of order `h`. -/
theorem balanced_gadicSet_bounds_and_isThin_and_isStronglyMinimal {g h : ℕ} (hh : 2 ≤ h)
    (hgh : h < g) {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ)
    (hW : ∀ i, (fun m : ℕ ↦ ((W i).posNatCount m : ℝ) - (m : ℝ) / (h : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) :
    (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c₁ * x ^ (1 / (h : ℝ)) ≤ ((⋃ i, Nat.gadicSet g (W i)).posRealCount x : ℝ) ∧
        ((⋃ i, Nat.gadicSet g (W i)).posRealCount x : ℝ) ≤ c₂ * x ^ (1 / (h : ℝ))) ∧
      (∀ a ∈ ⋃ i, Nat.gadicSet g (W i), ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
        c * x ^ (1 - 1 / (h : ℝ)) ≤
          (((⋃ i, Nat.gadicSet g (W i)).essentialSumset h a).posRealCount x : ℝ)) ∧
      (⋃ i, Nat.gadicSet g (W i)).IsThinAsymptoticAddBasisOfOrder h ∧
      (⋃ i, Nat.gadicSet g (W i)).IsStronglyMinimalAsymptoticAddBasisOfOrder h :=
  ⟨Nat.exists_posRealCount_iUnion_gadicSet_bounds_of_isBigO (by omega) (by omega) hdisj hW,
    fun _ ha ↦ exists_posRealCount_essentialSumset_ge_of_isBigO hh hgh hdisj hcov hW ha,
    Nat.isThinAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO (by omega) (by omega) hdisj hcov
      hW,
    isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO hh hgh hdisj hcov hW⟩

/-! ### 3. Concrete Specialization: Periodic Residue-Class Partition Modulo `h` -/

/-- For integers `2 ≤ h < g`, the `g`-adic union over the periodic residue-class partition
`{n : ℕ | n % h = i.1}` (`i : Fin h`) is a strongly minimal asymptotic additive basis of
order `h`. -/
theorem isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_mod {g h : ℕ} (hh : 2 ≤ h)
    (hgh : h < g) :
    (⋃ i : Fin h,
      Nat.gadicSet g {n : ℕ | n % h = i.1}).IsStronglyMinimalAsymptoticAddBasisOfOrder h := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin h ↦ {n : ℕ | n % h = i.1}) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro n hni hnj
    exact hij (Fin.ext (hni.symm.trans hnj))
  have hcov : (⋃ i : Fin h, {n : ℕ | n % h = i.1}) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_ofPred]
    exact ⟨⟨n % h, Nat.mod_lt n (by omega)⟩, rfl⟩
  exact isStronglyMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet_of_isBigO hh hgh hdisj hcov
    Nat.isBigO_posNatCount_mod_sub

end Papers.arxiv_2610_23152

end
