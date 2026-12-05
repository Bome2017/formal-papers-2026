module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of
   Finite Rank-Capped Enots-Wolley Sequences", arXiv:2609.14265,
   https://arxiv.org/abs/2609.14265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14265.FixedAnchors
public import Papers.arxiv_2609_14265.RecordShadow

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform Record-Shadow Asymptotics and Proper-Record Surplus

Main-scale and constant definitions for the proper-record shadow, the uniform record-shadow
asymptotic across moving two-back blockers `B`, the full-population asymptotic at height
`(min T) * H`, the exact proper-record surplus tending uniformly to `+∞`, and the explicit
pair-ratio asymptotic for `arXiv:2609.14265`.

## Main declarations

- Shadow scale, shadow constant, and full-population bridge:
  `EnotsWolley.shadowScale`, `EnotsWolley.shadowScale_def`,
  `EnotsWolley.shadowConstant`, `EnotsWolley.shadowConstant_def`,
  `EnotsWolley.shadowConstant_empty`, `EnotsWolley.shadowConstant_insert`,
  `EnotsWolley.shadowScale_eq_landauScale`, `EnotsWolley.shadowScale_pos`,
  `EnotsWolley.tendsto_shadowScale_atTop`, `EnotsWolley.shadowConstant_pos`,
  `EnotsWolley.fullPopulation_eq_piLeWithAnchors`.
- Uniform shadow asymptotic:
  `EnotsWolley.recordShadowCount_uniform_asymptotic`.
- Full population asymptotic:
  `EnotsWolley.fullPopulation_min_mul_isEquivalent`.
- Exact proper-record surplus:
  `EnotsWolley.recordShadowCount_sub_fullPopulation_uniform_asymptotic`,
  `EnotsWolley.recordShadowCount_sub_fullPopulation_uniform_tendsto_atTop`.
- Pair ratio asymptotic:
  `EnotsWolley.recordShadowCount_div_fullPopulation_pair_isEquivalent`.

## Source correspondence

- `05-counting.tex` (`lines 310–403`): shadow main scale and
  constant `\eqref{eq:shadow-main-scale}`, uniform shadow asymptotic and proper-record surplus
  `\label{thm:record-surplus}` (`\eqref{eq:shadow-asymptotic}`, `\eqref{eq:full-asymptotic}`,
  `\eqref{eq:surplus-asymptotic}`), and explicit pair-ratio asymptotic `\eqref{eq:pair-ratio}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics

namespace EnotsWolley

/-! ### Shadow scale, shadow constant, and full-population bridge -/

/-- Main scale `f_K(H) := H (log log H)^(K - 2) / log H` of the proper-record shadow
(`\eqref{eq:shadow-main-scale}`). -/
noncomputable def shadowScale (K : ℕ) (H : ℝ) : ℝ :=
  H * (Real.log (Real.log H)) ^ (K - 2) / Real.log H

/-- Definitional expansion of `shadowScale`. -/
theorem shadowScale_def (K : ℕ) (H : ℝ) :
    shadowScale K H = H * (Real.log (Real.log H)) ^ (K - 2) / Real.log H :=
  rfl

/-- Leading constant `c_{K,T} := ((K - 2)!)⁻¹ * ∑ t ∈ T, (t - 1)⁻¹` of the proper-record shadow
(`\eqref{eq:shadow-main-scale}`). -/
noncomputable def shadowConstant (K : ℕ) (T : Finset ℕ) : ℝ :=
  (((K - 2).factorial : ℝ))⁻¹ * ∑ t ∈ T, ((t : ℝ) - 1)⁻¹

/-- Definitional expansion of `shadowConstant`. -/
theorem shadowConstant_def (K : ℕ) (T : Finset ℕ) :
    shadowConstant K T = (((K - 2).factorial : ℝ))⁻¹ * ∑ t ∈ T, ((t : ℝ) - 1)⁻¹ :=
  rfl

/-- `shadowConstant` over the empty set is `0`. -/
@[simp, grind =]
theorem shadowConstant_empty (K : ℕ) : shadowConstant K ∅ = 0 := by
  simp [shadowConstant_def]

/-- Insertion formula for `shadowConstant`. -/
@[simp, grind =]
theorem shadowConstant_insert (K : ℕ) {t : ℕ} {T : Finset ℕ} (ht : t ∉ T) :
    shadowConstant K (insert t T) =
      (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹ + shadowConstant K T := by
  rw [shadowConstant_def, Finset.sum_insert ht, mul_add, shadowConstant_def]

/-- For `3 ≤ K`, `shadowScale K H` equals `landauScale (K - 1) H`. -/
theorem shadowScale_eq_landauScale {K : ℕ} (hK : 3 ≤ K) (H : ℝ) :
    shadowScale K H = landauScale (K - 1) H := by
  have hexp : K - 2 = K - 1 - 1 := by
    rw [← Nat.sub_add_cancel (show 2 ≤ K by omega)]
    rfl
  rw [shadowScale_def, landauScale_def, hexp]
  ring

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

private lemma log_pos_of_exp_one_lt {H : ℝ} (hH : Real.exp 1 < H) : 0 < Real.log H :=
  Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hH)

private lemma log_log_pos_of_exp_one_lt {H : ℝ} (hH : Real.exp 1 < H) :
    0 < Real.log (Real.log H) :=
  Real.log_pos ((Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hH)).mpr hH)

/-- Positivity of `shadowScale K H` for `Real.exp 1 < H`. -/
theorem shadowScale_pos (K : ℕ) {H : ℝ} (hH : Real.exp 1 < H) : 0 < shadowScale K H := by
  have hH0 : 0 < H := (Real.exp_pos 1).trans hH
  have hlog : 0 < Real.log H := log_pos_of_exp_one_lt hH
  have hll : 0 < Real.log (Real.log H) := log_log_pos_of_exp_one_lt hH
  rw [shadowScale_def]
  positivity

private lemma tendsto_log_log_atTop :
    Tendsto (fun H : ℝ ↦ Real.log (Real.log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_sqrt_atTop' : Tendsto Real.sqrt atTop atTop := by
  rw [Tendsto, Filter.map_le_iff_le_comap]
  intro s hs
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
  rw [Filter.mem_atTop_sets] at ht ⊢
  obtain ⟨b, hb⟩ := ht
  refine ⟨(max b 0) ^ 2, fun y hy ↦ hts (hb (Real.sqrt y) ?_)⟩
  exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm ▸ Real.sqrt_le_sqrt hy)

private lemma tendsto_pow_log_div_sqrt_atTop (k : ℕ) :
    Tendsto (fun H : ℝ ↦ (Real.log H) ^ k / Real.sqrt H) atTop (nhds 0) := by
  have h1 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_sqrt_atTop').const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
  dsimp only [Function.comp_apply]
  have hH0 : 0 ≤ H := by linarith
  rw [Real.log_sqrt hH0, one_mul, add_zero, div_pow, ← mul_div_assoc,
    mul_comm ((2 : ℝ) ^ k), div_mul_cancel₀ _ (pow_ne_zero k two_ne_zero)]

private lemma tendsto_div_log_atTop :
    Tendsto (fun H : ℝ ↦ H / Real.log H) atTop atTop := by
  have hle : ∀ᶠ H : ℝ in atTop, Real.sqrt H ≤ H / Real.log H := by
    have hlim := tendsto_pow_log_div_sqrt_atTop 1
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with H hH hrat
    have hH_pos : 0 < H := (Real.exp_pos 1).trans hH
    have hlog_pos : 0 < Real.log H := log_pos_of_exp_one_lt hH
    have hs_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have hlog_le_sqrt : Real.log H ≤ Real.sqrt H := by
      rw [pow_one] at hrat
      exact (div_le_one hs_pos).mp hrat
    rw [le_div_iff₀ hlog_pos]
    calc Real.sqrt H * Real.log H ≤ Real.sqrt H * Real.sqrt H :=
          mul_le_mul_of_nonneg_left hlog_le_sqrt hs_pos.le
      _ = H := Real.mul_self_sqrt hH_pos.le
  exact tendsto_atTop_mono' atTop hle tendsto_sqrt_atTop'

/-- For `3 ≤ K`, `shadowScale K` tends to `atTop` as `H → ∞`. -/
theorem tendsto_shadowScale_atTop {K : ℕ} (hK : 3 ≤ K) :
    Tendsto (shadowScale K) Filter.atTop Filter.atTop := by
  have hpow : Tendsto (fun H : ℝ ↦ (Real.log (Real.log H)) ^ (K - 2)) atTop atTop :=
    (tendsto_pow_atTop (by omega : K - 2 ≠ 0)).comp tendsto_log_log_atTop
  have hmul : Tendsto (fun H : ℝ ↦ (H / Real.log H) * (Real.log (Real.log H)) ^ (K - 2))
      atTop atTop :=
    tendsto_div_log_atTop.atTop_mul_atTop₀ hpow
  refine hmul.congr (fun H ↦ ?_)
  rw [shadowScale_def, div_mul_eq_mul_div]

/-- Positivity of `shadowConstant K T` when `T` is a nonempty finite set of primes. -/
theorem shadowConstant_pos (K : ℕ) {T : Finset ℕ} (hTne : T.Nonempty) (hT : ∀ t ∈ T, t.Prime) :
    0 < shadowConstant K T := by
  rw [shadowConstant_def]
  have hfac : (0 : ℝ) < (((K - 2).factorial : ℝ))⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.factorial_pos (K - 2))
  have hsum : 0 < ∑ t ∈ T, ((t : ℝ) - 1)⁻¹ := by
    refine Finset.sum_pos (fun t ht ↦ ?_) hTne
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast (hT t ht).two_le
    exact inv_pos.mpr (by linarith)
  exact mul_pos hfac hsum

/-- Definitional bridge equating `fullPopulation K T X` and `piLeWithAnchors K T X`. -/
theorem fullPopulation_eq_piLeWithAnchors (K : ℕ) (T : Finset ℕ) (X : ℝ) :
    fullPopulation K T X = piLeWithAnchors K T X := by
  rw [fullPopulation_def, piLeWithAnchors_def]

/-! ### Uniform shadow asymptotic -/

private noncomputable def shadowComponent (K : ℕ) (T : Finset ℕ) (H : ℝ) (B : Finset ℕ)
    (t : ℕ) : Finset ℕ :=
  (Finset.Ico 1 ⌈H⌉₊).filter
    (fun m ↦ ArithmeticFunction.cardDistinctFactors m = K ∧ m.primeFactors ∩ T = {t} ∧
      Disjoint m.primeFactors B)

private lemma recordShadowCount_eq_sum_shadowComponent (K : ℕ) (T : Finset ℕ) (H : ℝ)
    (B : Finset ℕ) :
    recordShadowCount K T H B = ∑ t ∈ T, (shadowComponent K T H B t).card := by
  have hdisj : Set.PairwiseDisjoint (T : Set ℕ) (shadowComponent K T H B) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [shadowComponent, Finset.mem_filter] at hm₁ hm₂
    have heq : ({t₁} : Finset ℕ) = {t₂} := hm₁.2.2.1.symm.trans hm₂.2.2.1
    have hmem : t₁ ∈ ({t₂} : Finset ℕ) := heq ▸ Finset.mem_singleton_self t₁
    exact hne (Finset.mem_singleton.mp hmem)
  have hset : recordShadowSet K T H B = T.biUnion (shadowComponent K T H B) := by
    ext m
    simp only [mem_recordShadowSet_iff, Finset.mem_biUnion, shadowComponent, Finset.mem_filter,
      mem_Ico_one_ceil_iff]
    constructor
    · rintro ⟨hm1, hmH, hmK, hcard1, hdisjB⟩
      obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hcard1
      have htT : t ∈ T := (Finset.mem_inter.mp (ht_eq ▸ Finset.mem_singleton_self t)).2
      exact ⟨t, htT, ⟨hm1, hmH⟩, hmK, ht_eq, hdisjB⟩
    · rintro ⟨t, _, ⟨hm1, hmH⟩, hmK, ht_eq, hdisjB⟩
      refine ⟨hm1, hmH, hmK, ?_, hdisjB⟩
      rw [ht_eq, Finset.card_singleton]
  rw [recordShadowCount_def, hset, Finset.card_biUnion hdisj]

private lemma shadowComponent_card_le_piEqWithAnchors (K : ℕ) (T : Finset ℕ) (H : ℝ)
    (B : Finset ℕ) (t : ℕ) :
    (shadowComponent K T H B t).card ≤ piEqWithAnchors K {t} H := by
  rw [piEqWithAnchors_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  simp only [shadowComponent, Finset.mem_filter] at hm ⊢
  have ht_mem : t ∈ m.primeFactors :=
    (Finset.mem_inter.mp (hm.2.2.1 ▸ Finset.mem_singleton_self t)).1
  exact ⟨hm.1, Finset.singleton_subset_iff.mpr ht_mem, hm.2.1⟩

private lemma piEqWithAnchors_sub_shadowComponent_card_le {K : ℕ} {T : Finset ℕ} {t : ℕ}
    (htT : t ∈ T) (H : ℝ) (B : Finset ℕ) :
    piEqWithAnchors K {t} H - (shadowComponent K T H B t).card ≤
      ∑ r ∈ (T.erase t) ∪ B.filter Nat.Prime, pairMaskCount K t r H := by
  let A : Finset ℕ := (Finset.Ico 1 ⌈H⌉₊).filter
    (fun m ↦ {t} ⊆ m.primeFactors ∧ ArithmeticFunction.cardDistinctFactors m = K)
  let C : Finset ℕ := shadowComponent K T H B t
  have hCA : C ⊆ A := fun m hm ↦ by
    simp only [C, shadowComponent, A, Finset.mem_filter] at hm ⊢
    have ht_mem : t ∈ m.primeFactors :=
      (Finset.mem_inter.mp (hm.2.2.1 ▸ Finset.mem_singleton_self t)).1
    exact ⟨hm.1, Finset.singleton_subset_iff.mpr ht_mem, hm.2.1⟩
  have hsub : A \ C ⊆ ((T.erase t) ∪ B.filter Nat.Prime).biUnion (fun r ↦
      (Finset.Ico 1 ⌈H⌉₊).filter
        (fun m ↦ t ∣ m ∧ r ∣ m ∧ ArithmeticFunction.cardDistinctFactors m ≤ K)) := by
    intro m hm
    simp only [Finset.mem_sdiff, A, C, shadowComponent, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase] at hm ⊢
    obtain ⟨⟨hmIco, htm_sub, hmK⟩, hm_not⟩ := hm
    have ht_mem : t ∈ m.primeFactors := htm_sub (Finset.mem_singleton_self t)
    have htm_dvd : t ∣ m := Nat.dvd_of_mem_primeFactors ht_mem
    have hnot : ¬ (m.primeFactors ∩ T = {t} ∧ Disjoint m.primeFactors B) := fun h ↦
      hm_not ⟨hmIco, hmK, h⟩
    rcases not_and_or.mp hnot with hne | hndisj
    · have hsub_inter : {t} ⊆ m.primeFactors ∩ T :=
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨ht_mem, htT⟩)
      have hssub : {t} ⊂ m.primeFactors ∩ T :=
        ssubset_of_subset_of_ne hsub_inter (fun h ↦ hne h.symm)
      obtain ⟨r, hr_inter, hr_not⟩ := Finset.exists_of_ssubset hssub
      rw [Finset.mem_inter] at hr_inter
      have hrt : r ≠ t := fun h ↦ hr_not (Finset.mem_singleton.mpr h)
      exact ⟨r, Or.inl ⟨hrt, hr_inter.2⟩, hmIco, htm_dvd,
        Nat.dvd_of_mem_primeFactors hr_inter.1, hmK.le⟩
    · rw [Finset.not_disjoint_iff] at hndisj
      obtain ⟨r, hr_pf, hr_B⟩ := hndisj
      exact ⟨r, Or.inr ⟨hr_B, Nat.prime_of_mem_primeFactors hr_pf⟩, hmIco, htm_dvd,
        Nat.dvd_of_mem_primeFactors hr_pf, hmK.le⟩
  rw [piEqWithAnchors_def]
  change A.card - C.card ≤ _
  rw [← Finset.card_sdiff_of_subset hCA]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [pairMaskCount_def]

private lemma tendsto_pairMask_err_div_shadowScale {K : ℕ} (hK : 3 ≤ K) :
    Tendsto (fun H : ℝ ↦
        (H * (Real.log (Real.log H)) ^ (K - 3) / Real.log H + Real.sqrt H * (Real.log H) ^ 2) /
          shadowScale K H)
      atTop (nhds 0) := by
  have h1 : Tendsto (fun H : ℝ ↦
      (H * (Real.log (Real.log H)) ^ (K - 3) / Real.log H) / shadowScale K H)
      atTop (nhds 0) := by
    have hinv : Tendsto (fun H : ℝ ↦ (Real.log (Real.log H))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_log_log_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with H hH
    have hH_ne : H ≠ 0 := ((Real.exp_pos 1).trans hH).ne'
    have hlog_ne : Real.log H ≠ 0 := (log_pos_of_exp_one_lt hH).ne'
    have hll_ne : Real.log (Real.log H) ≠ 0 := (log_log_pos_of_exp_one_lt hH).ne'
    have hexp : (Real.log (Real.log H)) ^ (K - 2) =
        (Real.log (Real.log H)) ^ (K - 3) * Real.log (Real.log H) := by
      rw [← pow_succ, show K - 3 + 1 = K - 2 by omega]
    rw [shadowScale_def, hexp]
    have hpow_ne : (Real.log (Real.log H)) ^ (K - 3) ≠ 0 := pow_ne_zero _ hll_ne
    field_simp
  have h2 : Tendsto (fun H : ℝ ↦ (Real.sqrt H * (Real.log H) ^ 2) / shadowScale K H)
      atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_pow_log_div_sqrt_atTop 3)
    · filter_upwards [eventually_gt_atTop (Real.exp 1)] with H hH
      have hH0 : 0 < H := (Real.exp_pos 1).trans hH
      have hlog_pos : 0 < Real.log H :=
        Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hH)
      exact div_nonneg (by positivity) (shadowScale_pos K hH).le
    · filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with H hH
      have hH0 : 0 < H := (Real.exp_pos _).trans_le hH
      have hH_exp1 : Real.exp 1 < H :=
        (Real.exp_lt_exp.mpr (by linarith [two_lt_exp_one])).trans_le hH
      have hlog_pos : 0 < Real.log H :=
        Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hH_exp1)
      have hll_ge1 : 1 ≤ Real.log (Real.log H) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) ((Real.le_log_iff_exp_le hH0).mpr hH)
      have hscale_ge : H / Real.log H ≤ shadowScale K H := by
        rw [shadowScale_def, mul_div_right_comm]
        exact le_mul_of_one_le_right (div_nonneg hH0.le hlog_pos.le) (one_le_pow₀ hll_ge1)
      have hs_ne : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH0).ne'
      have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0.le
      have hlog_ne : Real.log H ≠ 0 := hlog_pos.ne'
      calc (Real.sqrt H * (Real.log H) ^ 2) / shadowScale K H
          ≤ (Real.sqrt H * (Real.log H) ^ 2) / (H / Real.log H) :=
            div_le_div_of_nonneg_left (by positivity) (div_pos hH0 hlog_pos) hscale_ge
        _ = (Real.log H) ^ 3 / Real.sqrt H := by
            field_simp
            nlinarith [hsq]
  simpa only [add_div, add_zero] using h1.add h2

private lemma tendsto_piEqWithAnchors_singleton_div_shadowScale {K t : ℕ} (hK : 3 ≤ K)
    (ht : t.Prime) :
    Tendsto (fun H : ℝ ↦ (piEqWithAnchors K {t} H : ℝ) / shadowScale K H)
      atTop (nhds ((((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹)) := by
  let c : ℝ := (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht.two_le
  have hc_pos : 0 < c := by
    have hfac : (0 : ℝ) < ((K - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (K - 2)
    have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  have hS : ∀ s ∈ ({t} : Finset ℕ), s.Prime := by simpa using ht
  have hSK : ({t} : Finset ℕ).card < K := by rw [Finset.card_singleton]; omega
  have heq : (fun H : ℝ ↦ (piEqWithAnchors K {t} H : ℝ)) ~[atTop]
      (fun H : ℝ ↦ c * shadowScale K H) := by
    refine (piEqWithAnchors_isEquivalent hS hSK).trans ?_
    refine Asymptotics.IsEquivalent.refl.congr_right (Eventually.of_forall fun H ↦ ?_)
    have heq_fac : K - ({t} : Finset ℕ).card - 1 = K - 2 := by
      rw [Finset.card_singleton]
      omega
    have heq_scale : landauScale (K - ({t} : Finset ℕ).card) H = shadowScale K H := by
      rw [Finset.card_singleton, shadowScale_eq_landauScale hK H]
    have ht_ins : ({t} : Finset ℕ) = insert t ∅ := rfl
    dsimp only
    rw [ht_ins, anchorWeight_insert (Finset.notMem_empty t), anchorWeight_empty, mul_one,
      ← ht_ins, heq_fac, heq_scale]
    dsimp only [c]
    ring
  have hden_ne : ∀ᶠ H : ℝ in atTop, c * shadowScale K H ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with H hH
    exact (mul_pos hc_pos (shadowScale_pos K hH)).ne'
  have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp heq).const_mul c
  rw [mul_one] at hlim
  refine hlim.congr' (Eventually.of_forall fun H ↦ ?_)
  dsimp only [Pi.div_apply]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  field_simp

private lemma shadowComponent_uniform_asymptotic {K : ℕ} {T : Finset ℕ} (hK : 3 ≤ K)
    (hT : ∀ t ∈ T, t.Prime) {t : ℕ} (htT : t ∈ T) :
    ∀ δ > 0, ∀ᶠ H : ℝ in Filter.atTop, ∀ B : Finset ℕ, Disjoint B T → B.card ≤ K →
      |((shadowComponent K T H B t).card : ℝ) / shadowScale K H -
          (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹| ≤ δ := by
  intro δ hδ
  have ht : t.Prime := hT t htT
  obtain ⟨C, hC_pos, X₀, hX₀, hmask⟩ := exists_pairMaskCount_le_uniform hK ht
  let err : ℝ → ℝ := fun H ↦
    H * (Real.log (Real.log H)) ^ (K - 3) / Real.log H + Real.sqrt H * (Real.log H) ^ 2
  let M : ℝ := ((T.card - 1 + K : ℕ) : ℝ) * C
  have hM_nn : 0 ≤ M := by positivity
  have herr_lim : Tendsto (fun H : ℝ ↦ M * (err H / shadowScale K H)) atTop (nhds 0) := by
    simpa [err] using (tendsto_pairMask_err_div_shadowScale hK).const_mul M
  have hmain_lim := tendsto_piEqWithAnchors_singleton_div_shadowScale hK ht
  let c_t : ℝ := (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹
  have hev_err : ∀ᶠ H : ℝ in atTop, M * (err H / shadowScale K H) ≤ δ / 2 :=
    herr_lim.eventually (Iic_mem_nhds (half_pos hδ))
  have hev_main : ∀ᶠ H : ℝ in atTop,
      |(piEqWithAnchors K {t} H : ℝ) / shadowScale K H - c_t| ≤ δ / 2 := by
    have hmem := hmain_lim.eventually (Metric.closedBall_mem_nhds c_t (half_pos hδ))
    refine hmem.mono fun H hH ↦ ?_
    simpa [Metric.mem_closedBall, Real.dist_eq] using hH
  filter_upwards [eventually_ge_atTop X₀, eventually_gt_atTop (Real.exp 1),
    hev_err, hev_main] with H hHX₀ hH_exp1 hHerr hHmain B hdisj hBcard
  have hscale_pos : 0 < shadowScale K H := shadowScale_pos K hH_exp1
  have hX_exp2 : Real.exp (Real.exp 2) ≤ H := hX₀.trans hHX₀
  have hX_pos : 0 < H := (Real.exp_pos _).trans_le hX_exp2
  have hlog_pos : 0 < Real.log H :=
    (Real.exp_pos 2).trans_le ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2)
  have hll_nn : 0 ≤ Real.log (Real.log H) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    exact h1.trans ((Real.le_log_iff_exp_le hX_pos).mpr hX_exp2))
  have herr_nn : 0 ≤ err H := by dsimp only [err]; positivity
  let Q : Finset ℕ := (T.erase t) ∪ B.filter Nat.Prime
  have hQ_card : Q.card ≤ T.card - 1 + K := by
    calc Q.card ≤ (T.erase t).card + (B.filter Nat.Prime).card := Finset.card_union_le _ _
      _ = T.card - 1 + (B.filter Nat.Prime).card := by rw [Finset.card_erase_of_mem htT]
      _ ≤ T.card - 1 + B.card := Nat.add_le_add_left (Finset.card_filter_le _ _) _
      _ ≤ T.card - 1 + K := Nat.add_le_add_left hBcard _
  have hsum_le : ∑ r ∈ Q, (pairMaskCount K t r H : ℝ) ≤ M * err H := by
    have hterm : ∀ r ∈ Q, (pairMaskCount K t r H : ℝ) ≤ C * err H := by
      intro r hr
      rcases Finset.mem_union.mp hr with hr_T | hr_B
      · obtain ⟨hrt, hrT⟩ := Finset.mem_erase.mp hr_T
        exact hmask r (hT r hrT) hrt H hHX₀
      · obtain ⟨hrB, hr_prime⟩ := Finset.mem_filter.mp hr_B
        have hrt : r ≠ t := fun h ↦ Finset.disjoint_left.mp hdisj hrB (h ▸ htT)
        exact hmask r hr_prime hrt H hHX₀
    calc ∑ r ∈ Q, (pairMaskCount K t r H : ℝ)
        ≤ ∑ _r ∈ Q, C * err H := Finset.sum_le_sum hterm
      _ = (Q.card : ℝ) * (C * err H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((T.card - 1 + K : ℕ) : ℝ) * (C * err H) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hQ_card)
            (mul_nonneg hC_pos.le herr_nn)
      _ = M * err H := by dsimp only [M]; ring
  have hle_nat := shadowComponent_card_le_piEqWithAnchors K T H B t
  have hsub_nat := piEqWithAnchors_sub_shadowComponent_card_le (K := K) htT H B
  have hdiff_nn : 0 ≤ (piEqWithAnchors K {t} H : ℝ) - ((shadowComponent K T H B t).card : ℝ) := by
    have hcard_le : ((shadowComponent K T H B t).card : ℝ) ≤ (piEqWithAnchors K {t} H : ℝ) := by
      exact_mod_cast hle_nat
    linarith
  have hdiff_le :
      (piEqWithAnchors K {t} H : ℝ) - ((shadowComponent K T H B t).card : ℝ) ≤ M * err H := by
    have hsub_real :
        (piEqWithAnchors K {t} H : ℝ) - ((shadowComponent K T H B t).card : ℝ) ≤
          ∑ r ∈ Q, (pairMaskCount K t r H : ℝ) := by
      rw [← Nat.cast_sub hle_nat]
      exact_mod_cast hsub_nat
    exact hsub_real.trans hsum_le
  have hrat_diff :
      |(shadowComponent K T H B t).card / shadowScale K H -
          (piEqWithAnchors K {t} H : ℝ) / shadowScale K H| ≤ M * (err H / shadowScale K H) := by
    rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos hscale_pos, abs_of_nonneg hdiff_nn,
      div_le_iff₀ hscale_pos]
    calc (piEqWithAnchors K {t} H : ℝ) - ((shadowComponent K T H B t).card : ℝ) ≤ M * err H :=
          hdiff_le
      _ = M * (err H / shadowScale K H) * shadowScale K H := by
          rw [mul_assoc M, div_mul_cancel₀ _ hscale_pos.ne']
  have htri := abs_sub_le
    (((shadowComponent K T H B t).card : ℝ) / shadowScale K H)
    ((piEqWithAnchors K {t} H : ℝ) / shadowScale K H)
    c_t
  linarith

/-- Uniform shadow asymptotic (`\label{thm:record-surplus}`, `\eqref{eq:shadow-asymptotic}`):
for `2 ≤ T.card < K` with `T` a set of primes, `recordShadowCount K T H B / shadowScale K H`
converges to `shadowConstant K T` uniformly over all `B` disjoint from `T` with `B.card ≤ K`. -/
theorem recordShadowCount_uniform_asymptotic {K : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, t.Prime) (hT2 : 2 ≤ T.card) (hTK : T.card < K) :
    ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop, ∀ B : Finset ℕ, Disjoint B T → B.card ≤ K →
      |(recordShadowCount K T H B : ℝ) / shadowScale K H - shadowConstant K T| ≤ ε := by
  intro ε hε
  have hK : 3 ≤ K := by omega
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (by omega : 0 < T.card)
  have hδ : 0 < ε / (T.card : ℝ) := div_pos hε hT_pos
  have hall : ∀ᶠ H : ℝ in atTop, ∀ t ∈ T, ∀ B : Finset ℕ, Disjoint B T → B.card ≤ K →
      |((shadowComponent K T H B t).card : ℝ) / shadowScale K H -
          (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹| ≤ ε / (T.card : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro t htT
    exact shadowComponent_uniform_asymptotic hK hT htT (ε / (T.card : ℝ)) hδ
  refine hall.mono fun H hH B hdisj hBcard ↦ ?_
  have hsum_shadow : (recordShadowCount K T H B : ℝ) / shadowScale K H =
      ∑ t ∈ T, ((shadowComponent K T H B t).card : ℝ) / shadowScale K H := by
    rw [recordShadowCount_eq_sum_shadowComponent]
    push_cast
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hsum_const : shadowConstant K T =
      ∑ t ∈ T, (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹ := by
    rw [shadowConstant_def, Finset.mul_sum]
  rw [hsum_shadow, hsum_const, ← Finset.sum_sub_distrib]
  calc |∑ t ∈ T, (((shadowComponent K T H B t).card : ℝ) / shadowScale K H -
          (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹)|
      ≤ ∑ t ∈ T, |((shadowComponent K T H B t).card : ℝ) / shadowScale K H -
          (((K - 2).factorial : ℝ))⁻¹ * ((t : ℝ) - 1)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ T, ε / (T.card : ℝ) := Finset.sum_le_sum fun t htT ↦ hH t htT B hdisj hBcard
    _ = (T.card : ℝ) * (ε / (T.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ε := mul_div_cancel₀ ε hT_pos.ne'

/-! ### Full population asymptotic -/

/-- Full population asymptotic (`\eqref{eq:full-asymptotic}`): for a finite prime set `T` with
`2 ≤ T.card < K` and `p = min T`, `fullPopulation K T (p * H)` is asymptotic to
`((p * anchorWeight T) / (K - T.card - 1)!) * (H * (log (log H)) ^ (K - T.card - 1) / log H)`. -/
theorem fullPopulation_min_mul_isEquivalent {K : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, t.Prime) (hT2 : 2 ≤ T.card) (hTK : T.card < K) :
    (fun H : ℝ ↦ (fullPopulation K T
        ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * H) : ℝ)) ~[Filter.atTop]
      (fun H : ℝ ↦ ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * anchorWeight T /
        ((K - T.card - 1).factorial : ℝ)) *
        (H * (Real.log (Real.log H)) ^ (K - T.card - 1) / Real.log H)) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ := T.min' hTne
  have hp_prime : p.Prime := hT p (Finset.min'_mem T hTne)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have h1 : (fun H : ℝ ↦ (fullPopulation K T ((p : ℝ) * H) : ℝ)) ~[atTop]
      (fun H : ℝ ↦ (anchorWeight T / ((K - T.card - 1).factorial : ℝ)) *
        landauScale (K - T.card) ((p : ℝ) * H)) := by
    have heq := (piLeWithAnchors_isEquivalent hT hTK).comp_tendsto
      (tendsto_id.const_mul_atTop hp_pos)
    refine heq.congr_left (Eventually.of_forall fun H ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [fullPopulation_eq_piLeWithAnchors]
  have h2 : (fun H : ℝ ↦ landauScale (K - T.card) ((p : ℝ) * H)) ~[atTop]
      (fun H : ℝ ↦ (p : ℝ) * landauScale (K - T.card) H) := by
    have hdiv := landauScale_div_isEquivalent (K - T.card) (inv_pos.mpr hp_pos)
    refine (hdiv.congr_left (Eventually.of_forall fun H ↦ ?_)).congr_right
      (Eventually.of_forall fun H ↦ ?_)
    · dsimp only; rw [div_inv_eq_mul, mul_comm]
    · dsimp only; rw [inv_inv]
  have h3 : (fun H : ℝ ↦ (anchorWeight T / ((K - T.card - 1).factorial : ℝ)) *
        landauScale (K - T.card) ((p : ℝ) * H)) ~[atTop]
      (fun H : ℝ ↦ ((p : ℝ) * anchorWeight T / ((K - T.card - 1).factorial : ℝ)) *
        (H * (Real.log (Real.log H)) ^ (K - T.card - 1) / Real.log H)) := by
    have hmul :=
      (Asymptotics.IsEquivalent.refl
        (u := fun _ : ℝ ↦ anchorWeight T / ((K - T.card - 1).factorial : ℝ))).mul h2
    refine hmul.congr_right (Eventually.of_forall fun H ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [landauScale_def]
    ring
  exact h1.trans h3

/-! ### Exact proper-record surplus -/

private lemma tendsto_fullPopulation_min_mul_div_shadowScale {K : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, t.Prime) (hT2 : 2 ≤ T.card) (hTK : T.card < K) :
    Tendsto (fun H : ℝ ↦ (fullPopulation K T
        ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * H) : ℝ) / shadowScale K H)
      atTop (nhds 0) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let p : ℕ := T.min' hTne
  let c : ℝ := (p : ℝ) * anchorWeight T / ((K - T.card - 1).factorial : ℝ)
  have hp_prime : p.Prime := hT p (Finset.min'_mem T hTne)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hc_pos : 0 < c :=
    div_pos (mul_pos hp_pos (anchorWeight_pos hT))
      (by exact_mod_cast Nat.factorial_pos (K - T.card - 1))
  let g : ℝ → ℝ := fun H ↦
    c * (H * (Real.log (Real.log H)) ^ (K - T.card - 1) / Real.log H)
  have hg_ne : ∀ᶠ H : ℝ in atTop, g H ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with H hH
    have hH0 : 0 < H := (Real.exp_pos 1).trans hH
    have hlog_pos : 0 < Real.log H :=
      Real.log_pos (lt_trans (by linarith [two_lt_exp_one]) hH)
    have hll_pos : 0 < Real.log (Real.log H) :=
      Real.log_pos ((Real.lt_log_iff_exp_lt hH0).mpr hH)
    dsimp only [g]
    positivity
  have hratio1 : Tendsto (fun H : ℝ ↦ (fullPopulation K T ((p : ℝ) * H) : ℝ) / g H)
      atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp
      (fullPopulation_min_mul_isEquivalent hT hT2 hTK)
  have hratio2 : Tendsto (fun H : ℝ ↦ g H / shadowScale K H) atTop (nhds 0) := by
    have hpow : Tendsto (fun H : ℝ ↦ (Real.log (Real.log H)) ^ (T.card - 1)) atTop atTop :=
      (tendsto_pow_atTop (by omega : T.card - 1 ≠ 0)).comp tendsto_log_log_atTop
    have hinv : Tendsto (fun H : ℝ ↦ c * ((Real.log (Real.log H)) ^ (T.card - 1))⁻¹)
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with H hH
    have hH_ne : H ≠ 0 := ((Real.exp_pos 1).trans hH).ne'
    have hlog_ne : Real.log H ≠ 0 := (log_pos_of_exp_one_lt hH).ne'
    have hll_ne : Real.log (Real.log H) ≠ 0 := (log_log_pos_of_exp_one_lt hH).ne'
    have hexp : (Real.log (Real.log H)) ^ (K - 2) =
        (Real.log (Real.log H)) ^ (K - T.card - 1) *
          (Real.log (Real.log H)) ^ (T.card - 1) := by
      rw [← pow_add, show K - T.card - 1 + (T.card - 1) = K - 2 by omega]
    dsimp only [g]
    rw [shadowScale_def, hexp]
    have hne1 : (Real.log (Real.log H)) ^ (K - T.card - 1) ≠ 0 := pow_ne_zero _ hll_ne
    have hne2 : (Real.log (Real.log H)) ^ (T.card - 1) ≠ 0 := pow_ne_zero _ hll_ne
    field_simp
  have hprod := hratio1.mul hratio2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hg_ne] with H hH
  rw [← mul_div_assoc, div_mul_cancel₀ _ hH]

/-- Uniform proper-record surplus asymptotic (`\label{thm:record-surplus}`,
`\eqref{eq:surplus-asymptotic}`): the normalized difference
`(recordShadowCount K T H B - fullPopulation K T (p * H)) / shadowScale K H` converges to
`shadowConstant K T` uniformly over all `B` disjoint from `T` with `B.card ≤ K`. -/
theorem recordShadowCount_sub_fullPopulation_uniform_asymptotic {K : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, t.Prime) (hT2 : 2 ≤ T.card) (hTK : T.card < K) :
    ∀ ε > 0, ∀ᶠ H : ℝ in Filter.atTop, ∀ B : Finset ℕ, Disjoint B T → B.card ≤ K →
      |((recordShadowCount K T H B : ℝ) -
          (fullPopulation K T ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * H) : ℝ)) /
          shadowScale K H - shadowConstant K T| ≤ ε := by
  intro ε hε
  have hev1 := recordShadowCount_uniform_asymptotic hT hT2 hTK (ε / 2) (half_pos hε)
  have hev2 : ∀ᶠ H : ℝ in atTop,
      |(fullPopulation K T ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * H) : ℝ) /
          shadowScale K H| ≤ ε / 2 := by
    have hmem := (tendsto_fullPopulation_min_mul_div_shadowScale hT hT2 hTK).eventually
      (Metric.closedBall_mem_nhds 0 (half_pos hε))
    refine hmem.mono fun H hH ↦ ?_
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hH
  filter_upwards [hev1, hev2] with H h1 h2 B hdisj hBcard
  have hdiff1 := h1 B hdisj hBcard
  have hsplit :
      ((recordShadowCount K T H B : ℝ) -
          (fullPopulation K T ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * H) : ℝ)) /
          shadowScale K H - shadowConstant K T =
        ((recordShadowCount K T H B : ℝ) / shadowScale K H - shadowConstant K T) -
          (fullPopulation K T ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * H) : ℝ) /
            shadowScale K H := by
    rw [sub_div]
    ring
  rw [hsplit]
  exact (abs_sub _ _).trans ((add_le_add hdiff1 h2).trans_eq (add_halves ε))

/-- Uniform divergence of the proper-record surplus (`\label{thm:record-surplus}`,
`\eqref{eq:surplus-asymptotic}`): `recordShadowCount K T H B - fullPopulation K T (p * H) → +∞`
uniformly over all `B` disjoint from `T` with `B.card ≤ K`. -/
theorem recordShadowCount_sub_fullPopulation_uniform_tendsto_atTop {K : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, t.Prime) (hT2 : 2 ≤ T.card) (hTK : T.card < K) :
    ∀ M : ℝ, ∀ᶠ H : ℝ in Filter.atTop, ∀ B : Finset ℕ, Disjoint B T → B.card ≤ K →
      M ≤ (recordShadowCount K T H B : ℝ) -
        (fullPopulation K T ((T.min' (Finset.card_pos.mp (by omega)) : ℝ) * H) : ℝ) := by
  intro M
  have hK : 3 ≤ K := by omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let c : ℝ := shadowConstant K T
  have hc_pos : 0 < c := shadowConstant_pos K hTne hT
  have hev_asym := recordShadowCount_sub_fullPopulation_uniform_asymptotic hT hT2 hTK
    (c / 2) (half_pos hc_pos)
  have hev_scale : ∀ᶠ H : ℝ in atTop, M ≤ (c / 2) * shadowScale K H :=
    ((tendsto_shadowScale_atTop hK).const_mul_atTop (half_pos hc_pos)).eventually_ge_atTop M
  filter_upwards [hev_asym, hev_scale, eventually_gt_atTop (Real.exp 1)] with
    H hAsym hM hH_exp1 B hdisj hBcard
  have hscale_pos : 0 < shadowScale K H := shadowScale_pos K hH_exp1
  have habs := hAsym B hdisj hBcard
  have hdiv_ge : c / 2 ≤
      ((recordShadowCount K T H B : ℝ) -
        (fullPopulation K T ((T.min' hTne : ℝ) * H) : ℝ)) / shadowScale K H := by
    linarith [(abs_le.mp habs).1]
  have hmul_ge : (c / 2) * shadowScale K H ≤
      (recordShadowCount K T H B : ℝ) -
        (fullPopulation K T ((T.min' hTne : ℝ) * H) : ℝ) :=
    (le_div_iff₀ hscale_pos).mp hdiv_ge
  exact hM.trans hmul_ge

/-! ### Pair ratio asymptotic -/

/-- Pair ratio asymptotic (`\eqref{eq:pair-ratio}`): for `3 ≤ K`, primes `p < q`, and any
`B` disjoint from `{p, q}` with `B.card ≤ K`,
`recordShadowCount K {p, q} H B / fullPopulation K {p, q} (p * H)` is asymptotic to
`((p + q - 2) / (p * (K - 2))) * log (log H)`. -/
theorem recordShadowCount_div_fullPopulation_pair_isEquivalent {K p q : ℕ} (hK : 3 ≤ K)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {B : Finset ℕ}
    (hdisj : Disjoint B {p, q}) (hBcard : B.card ≤ K) :
    (fun H : ℝ ↦ (recordShadowCount K {p, q} H B : ℝ) /
      (fullPopulation K {p, q} ((p : ℝ) * H) : ℝ)) ~[Filter.atTop]
      (fun H : ℝ ↦ (((p : ℝ) + (q : ℝ) - 2) / ((p : ℝ) * ((K : ℝ) - 2))) *
        Real.log (Real.log H)) := by
  let T : Finset ℕ := {p, q}
  have hpq_ne : p ≠ q := hpq.ne
  have hT : ∀ t ∈ T, t.Prime := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hT_card : T.card = 2 := Finset.card_pair hpq_ne
  have hT2 : 2 ≤ T.card := by omega
  have hTK : T.card < K := by omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hmin : T.min' hTne = p := by
    apply le_antisymm
    · exact Finset.min'_le T p (by simp [T])
    · refine Finset.le_min' T hTne p fun t ht ↦ ?_
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact le_rfl
      · exact hpq.le
  have hnum : (fun H : ℝ ↦ (recordShadowCount K T H B : ℝ)) ~[atTop]
      (fun H : ℝ ↦ shadowConstant K T * shadowScale K H) := by
    let c : ℝ := shadowConstant K T
    have hc_pos : 0 < c := shadowConstant_pos K hTne hT
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hden_ne : ∀ᶠ H : ℝ in atTop, c * shadowScale K H ≠ 0 := by
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with H hH
      exact (mul_pos hc_pos (shadowScale_pos K hH)).ne'
    rw [Asymptotics.isEquivalent_iff_tendsto_one hden_ne]
    have hlim_div : Tendsto (fun H : ℝ ↦ (recordShadowCount K T H B : ℝ) / shadowScale K H)
        atTop (nhds c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (recordShadowCount_uniform_asymptotic hT hT2 hTK (ε / 2) (half_pos hε))
      refine ⟨N, fun H hH ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hN H hH B hdisj hBcard).trans_lt (half_lt_self hε)
    have hlim_one : Tendsto (fun H : ℝ ↦ (recordShadowCount K T H B : ℝ) / (c * shadowScale K H))
        atTop (nhds 1) := by
      have hdiv := hlim_div.div_const c
      rw [div_self hc_ne] at hdiv
      refine hdiv.congr (fun H ↦ ?_)
      rw [div_div, mul_comm (shadowScale K H) c]
    exact hlim_one
  have hden : (fun H : ℝ ↦ (fullPopulation K T ((p : ℝ) * H) : ℝ)) ~[atTop]
      (fun H : ℝ ↦ ((p : ℝ) * anchorWeight T / ((K - 3).factorial : ℝ)) *
        (H * (Real.log (Real.log H)) ^ (K - 3) / Real.log H)) := by
    have heq := fullPopulation_min_mul_isEquivalent hT hT2 hTK
    refine (heq.congr_left (Eventually.of_forall fun H ↦ ?_)).congr_right
      (Eventually.of_forall fun H ↦ ?_)
    · rw [hmin]
    · rw [hmin, hT_card, show K - 2 - 1 = K - 3 by rfl]
  have hquot := hnum.div hden
  refine hquot.congr_right ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with H hH
  have hH_ne : H ≠ 0 := ((Real.exp_pos 1).trans hH).ne'
  have hlog_ne : Real.log H ≠ 0 := (log_pos_of_exp_one_lt hH).ne'
  have hll_ne : Real.log (Real.log H) ≠ 0 := (log_log_pos_of_exp_one_lt hH).ne'
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hKm2_ne : (K : ℝ) - 2 ≠ 0 := by
    have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hp_not_q : p ∉ ({q} : Finset ℕ) := by simp [hpq_ne]
  have hpq_ins : ({p, q} : Finset ℕ) = insert p {q} := rfl
  have hq_ins : ({q} : Finset ℕ) = insert q ∅ := rfl
  have hsc : shadowConstant K T =
      (((K - 2).factorial : ℝ))⁻¹ * (((p : ℝ) - 1)⁻¹ + ((q : ℝ) - 1)⁻¹) := by
    dsimp only [T]
    rw [hpq_ins, shadowConstant_insert K hp_not_q, hq_ins,
      shadowConstant_insert K (Finset.notMem_empty q), shadowConstant_empty, add_zero, mul_add]
  have haw : anchorWeight T = ((p : ℝ) - 1)⁻¹ * ((q : ℝ) - 1)⁻¹ := by
    dsimp only [T]
    rw [hpq_ins, anchorWeight_insert hp_not_q, hq_ins,
      anchorWeight_insert (Finset.notMem_empty q), anchorWeight_empty, mul_one]
  have hfac : ((K - 2).factorial : ℝ) = ((K : ℝ) - 2) * ((K - 3).factorial : ℝ) := by
    have hK_eq : K - 2 = (K - 3) + 1 := by omega
    rw [hK_eq, Nat.factorial_succ, Nat.cast_mul]
    have hcast : (((K - 3) + 1 : ℕ) : ℝ) = (K : ℝ) - 2 := by
      rw [← hK_eq, Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_ofNat]
    rw [hcast]
  have hfac3_ne : ((K - 3).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (K - 3)).ne'
  have hpow : (Real.log (Real.log H)) ^ (K - 2) =
      (Real.log (Real.log H)) ^ (K - 3) * Real.log (Real.log H) := by
    rw [← pow_succ, show K - 3 + 1 = K - 2 by omega]
  have hpow3_ne : (Real.log (Real.log H)) ^ (K - 3) ≠ 0 := pow_ne_zero _ hll_ne
  dsimp only [Pi.div_apply]
  rw [hsc, haw, shadowScale_def, hfac, hpow]
  field_simp
  ring

end EnotsWolley
