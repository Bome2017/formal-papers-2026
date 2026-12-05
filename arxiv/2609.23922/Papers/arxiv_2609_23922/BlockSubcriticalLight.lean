module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.BlockDeficits

import Mathlib.Data.Finset.Sym

/-!
# Subcritical Lower Bounds: Bare Moment Branch

This module formalizes `\label{prop:lower1}` ($h\alpha \le 1$) and the clamped separated-block
moment identity from Jae Oh Woo's paper *"Rényi stability of $B_h$ sets: a two-order phase diagram
and sharp deletion principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.blockWeightPMF`,
  `Papers.arxiv_2609_23922.realRenyiMoment_multisetLaw_separatedBlockPMF`:
  clamped parameter family and exact finite-sum moment formula for `separatedBlockPMF`.
* `Papers.arxiv_2609_23922.tendsto_realRenyiMoment_blockWeightPMF_zero`,
  `Papers.arxiv_2609_23922.tendsto_toReal_renyiEntropy_blockWeightPMF_zero`,
  `Papers.arxiv_2609_23922.eventually_renyiEntropy_blockWeightPMF_le`:
  limiting Rényi moment and entropy vanishing along $Y^{(\varepsilon)}_{F,N}$ as
  $\varepsilon \to 0^+$.
* `Papers.arxiv_2609_23922.continuousOn_listSidonDeficit_blockWeightPMF`,
  `Papers.arxiv_2609_23922.tendsto_listSidonDeficit_blockWeightPMF_div_rpow`:
  continuity and small-$\varepsilon$ asymptotic for $\Delta^{[g]}_{\alpha,h}(Y^{(\varepsilon)})$.
* `Papers.arxiv_2609_23922.exists_pos_le_extremalListStabilityZ_of_mul_le_one`,
  `Papers.arxiv_2609_23922.exists_pos_le_extremalListStability_of_mul_le_one`:
  subcritical lower bound $\Omega(C^{1/(h\alpha)})$ for $h\alpha \le 1$.

## Source correspondence

* `\label{sec:subcrit}`, `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

section ClampedFamilyAndMoment

/-- Clamped separated-block distribution on `ℤ` agreeing with `separatedBlockPMF` on `[0, 1]`. -/
noncomputable def blockWeightPMF (F : Finset ℤ) (hF : F.Nonempty) (B : ℤ) {N : ℕ}
    (hN : 1 ≤ N) (q : ℝ) : PMF ℤ :=
  separatedBlockPMF F hF B hN (le_max_left 0 (min 1 q)) (max_le zero_le_one (min_le_left 1 q))

/-- Definitional unfolding of `blockWeightPMF`. -/
theorem blockWeightPMF_def (F : Finset ℤ) (hF : F.Nonempty) (B : ℤ) {N : ℕ}
    (hN : 1 ≤ N) (q : ℝ) :
    blockWeightPMF F hF B hN q =
      separatedBlockPMF F hF B hN (le_max_left 0 (min 1 q))
        (max_le zero_le_one (min_le_left 1 q)) := by rfl

private lemma separatedBlockPMF_congr_q (F : Finset ℤ) (hF : F.Nonempty) (B : ℤ) {N : ℕ}
    (hN : 1 ≤ N) {q₁ q₂ : ℝ} (hq : q₁ = q₂) (h10 : 0 ≤ q₁) (h11 : q₁ ≤ 1)
    (h20 : 0 ≤ q₂) (h21 : q₂ ≤ 1) :
    separatedBlockPMF F hF B hN h10 h11 = separatedBlockPMF F hF B hN h20 h21 := by
  subst hq; rfl

theorem blockWeightPMF_eq_of_mem_Icc (F : Finset ℤ) (hF : F.Nonempty) (B : ℤ) {N : ℕ}
    (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    blockWeightPMF F hF B hN q = separatedBlockPMF F hF B hN hq0 hq1 := by
  rw [blockWeightPMF_def]
  exact separatedBlockPMF_congr_q F hF B hN
    (by rw [min_eq_right hq1, max_eq_right hq0]) _ _ hq0 hq1

private lemma multiset_prod_separatedBlockBasePMF_toReal (F : Finset ℤ) (hF : F.Nonempty)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (m : Multiset (Option (↥F × Fin N))) :
    ((m.map (separatedBlockBasePMF F hF hN hq0 hq1)).prod).toReal =
      (1 - q) ^ (Multiset.count none m) *
        (q / (F.card * N)) ^ (m.card - Multiset.count none m) := by
  let p₀ := separatedBlockBasePMF F hF hN hq0 hq1
  have hFN_nn : (0 : ℝ) ≤ (F.card : ℝ) * N := by positivity
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ENNReal.toReal_mul, ih, Multiset.card_cons]
    rcases a with _ | ak
    · have hc : Multiset.count none m ≤ m.card := Multiset.count_le_card none m
      rw [Multiset.count_cons_self, show m.card + 1 - (Multiset.count none m + 1) =
        m.card - Multiset.count none m by omega, show (p₀ none).toReal = 1 - q by
        simp [p₀, separatedBlockBasePMF_apply_none, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]]
      rw [pow_succ']; ring
    · have hne : (none : Option (↥F × Fin N)) ≠ some ak := by simp
      have hc : Multiset.count none m ≤ m.card := Multiset.count_le_card none m
      rw [Multiset.count_cons_of_ne hne,
        show m.card + 1 - Multiset.count none m = (m.card - Multiset.count none m) + 1 by omega,
        show (p₀ (some ak)).toReal = q / (F.card * N) by
          simp [p₀, separatedBlockBasePMF_apply_some,
            ENNReal.toReal_ofReal (div_nonneg hq0 hFN_nn)]]
      rw [pow_succ']; ring

/-- Exact finite-sum formula for `realRenyiMoment α (multisetLaw (separatedBlockPMF ...) h)`. -/
theorem realRenyiMoment_multisetLaw_separatedBlockPMF {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα : 0 < α) :
    realRenyiMoment α (multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h) =
      ∑ u : Sym (Option (↥F × Fin N)) h,
        ((tupleMultiplicity u : ℝ) *
          (1 - q) ^ (Multiset.count none (u : Multiset (Option (↥F × Fin N)))) *
          (q / (F.card * N)) ^
            (h - Multiset.count none (u : Multiset (Option (↥F × Fin N))))) ^ α := by
  let p₀ := separatedBlockBasePMF F hF hN hq0 hq1
  have hsym_inj : Set.InjOn (Sym.map (separatedBlockEmbed F B N)) (multisetLaw p₀ h).support :=
    fun _ _ _ _ ↦ sym_map_injOn (s := Set.univ) (separatedBlockEmbed_injective hh hFM hB N).injOn
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
  rw [realRenyiMoment_def, separatedBlockPMF_def, multisetLaw_map,
    renyiMoment_map_of_injOn (multisetLaw p₀ h) hsym_inj hα, renyiMoment_def, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦
      ENNReal.rpow_ne_top_of_nonneg hα.le ((multisetLaw p₀ h).apply_ne_top u)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← ENNReal.toReal_rpow]; congr 1
  have hcard : (u : Multiset (Option (↥F × Fin N))).card = h := u.2
  rw [multisetLaw_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hprod : ((u : Multiset (Option (↥F × Fin N))).map p₀).prod.toReal =
      (1 - q) ^ (Multiset.count none (u : Multiset (Option (↥F × Fin N)))) *
        (q / (F.card * N)) ^
          (h - Multiset.count none (u : Multiset (Option (↥F × Fin N)))) := by
    dsimp only [p₀]
    rw [multiset_prod_separatedBlockBasePMF_toReal F hF hN hq0 hq1 (u : Multiset _), hcard]
  rw [hprod, mul_assoc]

private lemma tupleMultiplicity_replicate {G : Type*} (h : ℕ) (x : G) :
    tupleMultiplicity (Sym.replicate h x) = 1 := by
  have hsub : Subsingleton { a : Fin h → G // tupleToSym h a = Sym.replicate h x } :=
    ⟨fun a b ↦ Subtype.ext (funext fun i ↦ by
      have ha : a.1 i ∈ Sym.replicate h x := by
        have hmem := (mem_tupleToSym_iff a.1 (a.1 i)).mpr ⟨i, rfl⟩
        rw [a.2] at hmem; exact hmem
      have hb : b.1 i ∈ Sym.replicate h x := by
        have hmem := (mem_tupleToSym_iff b.1 (b.1 i)).mpr ⟨i, rfl⟩
        rw [b.2] at hmem; exact hmem
      rcases eq_or_ne h 0 with rfl | _
      · exact Fin.elim0 i
      · exact (Sym.mem_replicate.mp ha).2.trans (Sym.mem_replicate.mp hb).2.symm)⟩
  have hrep : tupleToSym h (fun _ : Fin h ↦ x) = Sym.replicate h x := by
    apply Sym.ext
    change (↑(List.ofFn fun _ : Fin h ↦ x) : Multiset G) = ↑(Sym.replicate h x)
    rw [List.ofFn_const, Multiset.coe_replicate, Sym.coe_replicate]
  have hne : Nonempty { a : Fin h → G // tupleToSym h a = Sym.replicate h x } :=
    ⟨⟨fun _ ↦ x, hrep⟩⟩
  exact Nat.card_unique

private lemma count_lt_of_ne_replicate {G : Type*} [DecidableEq G] {h : ℕ} (x : G)
    {u : Sym G h} (hu : u ≠ Sym.replicate h x) : Multiset.count x (u : Multiset G) < h := by
  have huc : (u : Multiset G).card = h := u.2
  have hle : Multiset.count x (u : Multiset G) ≤ h :=
    (Multiset.count_le_card x (u : Multiset G)).trans_eq u.2
  refine lt_of_le_of_ne hle fun heq ↦ hu (Sym.ext ?_)
  have hsub : Multiset.replicate h x ≤ (u : Multiset G) :=
    Multiset.le_iff_count.mpr fun y ↦ by
      rw [Multiset.count_replicate]
      split_ifs with hy
      · subst hy; exact heq.symm.le
      · exact Nat.zero_le _
  exact (Multiset.eq_of_le_of_card_le hsub (by rw [Multiset.card_replicate, huc])).symm

private lemma continuous_realRenyiMoment_blockWeightPMF {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    Continuous (fun q ↦ realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN q) h)) := by
  have hcongr : (fun q ↦ realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN q) h)) =
      fun q ↦ ∑ u : Sym (Option (↥F × Fin N)) h,
        ((tupleMultiplicity u : ℝ) *
          (1 - max 0 (min 1 q)) ^ (Multiset.count none (u : Multiset (Option (↥F × Fin N)))) *
          (max 0 (min 1 q) / (F.card * N)) ^
            (h - Multiset.count none (u : Multiset (Option (↥F × Fin N))))) ^ α := by
    ext q
    rw [blockWeightPMF_def, realRenyiMoment_multisetLaw_separatedBlockPMF hh hF hFM hB hN _ _ hα]
  rw [hcongr]
  refine continuous_finsetSum Finset.univ fun u _ ↦ ?_
  have hcl : Continuous (fun q : ℝ ↦ max 0 (min 1 q)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hbase : Continuous (fun q : ℝ ↦ (tupleMultiplicity u : ℝ) *
      (1 - max 0 (min 1 q)) ^ (Multiset.count none (u : Multiset (Option (↥F × Fin N)))) *
      (max 0 (min 1 q) / (F.card * N)) ^
        (h - Multiset.count none (u : Multiset (Option (↥F × Fin N))))) :=
    (continuous_const.mul ((continuous_const.sub hcl).pow _)).mul ((hcl.div_const _).pow _)
  exact (Real.continuous_rpow_const hα.le).comp hbase

/-- For every $\alpha > 0$ and fixed block parameters, $M_\alpha(U_h(Y^{(q)}_{F,N})) \to 1$
as $q \to 0^+$. -/
theorem tendsto_realRenyiMoment_blockWeightPMF_zero {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun q ↦ realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN q) h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont :=
    (continuous_realRenyiMoment_blockWeightPMF hh hF hFM hB hN hα).continuousAt (x := 0) |>.tendsto
  have h0 : realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN 0) h) = 1 := by
    rw [blockWeightPMF_eq_of_mem_Icc F hF B hN le_rfl zero_le_one,
      realRenyiMoment_multisetLaw_separatedBlockPMF hh hF hFM hB hN le_rfl zero_le_one hα]
    refine (Finset.sum_eq_single (Sym.replicate h (none : Option (↥F × Fin N))) ?_ ?_).trans ?_
    · intro u _ hne
      have hlt := count_lt_of_ne_replicate (none : Option (↥F × Fin N)) hne
      rw [zero_div, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero, Real.zero_rpow hα.ne']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · simp [tupleMultiplicity_replicate, Sym.coe_replicate]
  rw [h0] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

end ClampedFamilyAndMoment

section BareMomentLowerBound

private lemma continuous_binEntropy' : Continuous Real.binEntropy := by
  rw [funext Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private lemma tendsto_log_one_add_div :
    Filter.Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  simpa [Real.log_one, sub_zero, smul_eq_mul, div_eq_inv_mul] using
    (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero

/-- For any `0 < β`, `H_β(Y^{(ε)}_{F,N}) → 0` as `ε → 0⁺`. -/
theorem tendsto_toReal_renyiEntropy_blockWeightPMF_zero {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (fun q ↦ (renyiEntropy β (blockWeightPMF F hF B hN q)).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT zero_lt_one
  by_cases hβ1 : β = 1
  · subst hβ1
    have hlim : Filter.Tendsto (fun q : ℝ ↦ Real.binEntropy q + q * Real.log (F.card * N))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hb0 : Real.binEntropy 0 + 0 * Real.log ((F.card : ℝ) * N) = 0 := by
        simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have hc : Continuous (fun q : ℝ ↦ Real.binEntropy q + q * Real.log ((F.card : ℝ) * N)) :=
        continuous_binEntropy'.add (continuous_id.mul continuous_const)
      have hct := hc.continuousAt (x := 0) |>.tendsto
      rw [hb0] at hct
      exact hct.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hIoo] with q hq
    rcases Set.mem_Ioo.mp hq with ⟨hq0, hq1⟩
    rw [blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le, renyiEntropy_one,
      toReal_pmfShannonEntropy_separatedBlockPMF hh hF hFM hB hN hq0.le hq1.le]
  · have hlimP : Filter.Tendsto (fun q : ℝ ↦ (1 - q) ^ β + (F.card * N : ℝ) ^ (1 - β) * q ^ β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : (1 - (0 : ℝ)) ^ β + (F.card * N : ℝ) ^ (1 - β) * (0 : ℝ) ^ β = 1 := by
        rw [sub_zero, Real.one_rpow, Real.zero_rpow hβ.ne', mul_zero, add_zero]
      have hc : Continuous (fun q : ℝ ↦ (1 - q) ^ β + (F.card * N : ℝ) ^ (1 - β) * q ^ β) :=
        ((Real.continuous_rpow_const hβ.le).comp (continuous_const.sub continuous_id)).add
          (continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp continuous_id))
      have hct := hc.continuousAt (x := 0) |>.tendsto
      rw [h0] at hct
      exact hct.mono_left nhdsWithin_le_nhds
    have hlimLog : Filter.Tendsto
        (fun q : ℝ ↦ (1 - β)⁻¹ *
          Real.log ((1 - q) ^ β + (F.card * N : ℝ) ^ (1 - β) * q ^ β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hlog1 : Filter.Tendsto
          (fun q : ℝ ↦ Real.log ((1 - q) ^ β + (F.card * N : ℝ) ^ (1 - β) * q ^ β))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hlimP
      rw [Real.log_one] at hlog1
      simpa using hlog1.const_mul (1 - β)⁻¹
    refine hlimLog.congr' ?_
    filter_upwards [hIoo] with q hq
    rcases Set.mem_Ioo.mp hq with ⟨hq0, hq1⟩
    rw [blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le]
    have hfin : renyiMoment β (separatedBlockPMF F hF B hN hq0.le hq1.le) ≠ ⊤ := by
      rw [renyiMoment_def, ← powerSum_def]
      exact powerSum_separatedBlockPMF_ne_top hh hF hFM hB hN hq0.le hq1.le hβ
    obtain ⟨hE, hnn⟩ := renyiEntropy_eq_ofReal_of_ne_one _ hβ hβ1 hfin
    rw [hE, ENNReal.toReal_ofReal hnn, renyiMoment_def, ← powerSum_def, ← realPowerSum_def,
      realPowerSum_separatedBlockPMF hh hF hFM hB hN hq0.le hq1.le hβ]

/-- Eventually for small `ε > 0`,
`renyiEntropy β (blockWeightPMF F hF B hN ε) ≤ ENNReal.ofReal D`. -/
theorem eventually_renyiEntropy_blockWeightPMF_le {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) :
    ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      renyiEntropy β (blockWeightPMF F hF B hN q) ≤ ENNReal.ofReal D := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
  have hlt := (tendsto_toReal_renyiEntropy_blockWeightPMF_zero hh hF hFM hB hN hβ).eventually
    (gt_mem_nhds hD)
  filter_upwards [hIoo, hlt] with q hq hqD
  rcases Set.mem_Ioo.mp hq with ⟨hq0, hq1⟩
  rw [blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le] at hqD ⊢
  have htop : renyiEntropy β (separatedBlockPMF F hF B hN hq0.le hq1.le) ≠ ⊤ := by
    by_cases hβ1 : β = 1
    · subst hβ1; rw [renyiEntropy_one]
      exact pmfShannonEntropy_separatedBlockPMF_ne_top hh hF hFM hB hN hq0.le hq1.le
    · have hfin : renyiMoment β (separatedBlockPMF F hF B hN hq0.le hq1.le) ≠ ⊤ := by
        rw [renyiMoment_def, ← powerSum_def]
        exact powerSum_separatedBlockPMF_ne_top hh hF hFM hB hN hq0.le hq1.le hβ
      rw [(renyiEntropy_eq_ofReal_of_ne_one _ hβ hβ1 hfin).1]
      exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal hqD.le

/-- Continuity of `q ↦ listSidonDeficit g α h (blockWeightPMF F hF B hN q)` on `(0, 1)` when
`0 < α` and `α ≠ 1`. -/
theorem continuousOn_listSidonDeficit_blockWeightPMF {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    ContinuousOn (fun q ↦ listSidonDeficit g α h (blockWeightPMF F hF B hN q)) (Set.Ioo 0 1) := by
  let M_fn : ℝ → ℝ := fun q ↦ realRenyiMoment α (multisetLaw (blockWeightPMF F hF B hN q) h)
  let σ : ℝ := if α < 1 then 1 else -1
  let L_fn : ℝ → ℝ := fun q ↦ σ * (N : ℝ) * (q / (F.card * N)) ^ ((h : ℝ) * α) *
    splitMomentDeficit g α h F
  let target : ℝ → ℝ := fun q ↦ (1 - α)⁻¹ * Real.log (M_fn q / (M_fn q - L_fn q))
  have hM_cont : Continuous M_fn := continuous_realRenyiMoment_blockWeightPMF hh hF hFM hB hN hα0
  have hL_cont : Continuous L_fn := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.mul continuous_const
      ((Real.continuous_rpow_const (by positivity)).comp (continuous_id.div_const _))
  have htarget_cont : ContinuousOn target (Set.Ioo 0 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun q hq ↦ ?_)
    · refine hM_cont.continuousOn.div (hM_cont.continuousOn.sub hL_cont.continuousOn) fun q hq ↦ ?_
      rcases Set.mem_Ioo.mp hq with ⟨hq0, hq1⟩
      have hden := listSidonDeficit_separatedBlockPMF_denom_pos hh hg hF hFM hFh1 hB hN
        hq0.le hq1.le hα0 hα1
      rw [← blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le] at hden
      exact hden.ne'
    · rcases Set.mem_Ioo.mp hq with ⟨hq0, hq1⟩
      have hden := listSidonDeficit_separatedBlockPMF_denom_pos hh hg hF hFM hFh1 hB hN
        hq0.le hq1.le hα0 hα1
      rw [← blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le] at hden
      have hM_pos : 0 < M_fn q := by
        dsimp only [M_fn]; rw [blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le,
          realRenyiMoment_def]
        have hwd := renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB hN hq0.le hq1.le hα0
        rw [renyiDeficitWellDefined_def, ite_eq_right_iff.mpr fun hn ↦ False.elim (hα1 hn)] at hwd
        exact ENNReal.toReal_pos (renyiMoment_pos _).ne' hwd
      exact (div_pos hM_pos hden).ne'
  refine htarget_cont.congr fun q hq ↦ ?_
  rcases Set.mem_Ioo.mp hq with ⟨hq0, hq1⟩
  dsimp only [target, M_fn, L_fn, σ]
  rw [blockWeightPMF_eq_of_mem_Icc F hF B hN hq0.le hq1.le]
  exact listSidonDeficit_separatedBlockPMF hh hg hF hFM hFh1 hB hN hq0.le hq1.le hα0 hα1

/-- Asymptotic formula for the Rényi list deficit of `Y^{(ε)}_{F,1}` when `h * α ≤ 1`. -/
theorem tendsto_listSidonDeficit_blockWeightPMF_div_rpow {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    (hFnot : ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g) {B : ℤ} (hB : (h * M : ℤ) < B)
    {α : ℝ} (hα0 : 0 < α) (hhα : (h : ℝ) * α ≤ 1) :
    Filter.Tendsto
      (fun ε ↦ listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε) / ε ^ ((h : ℝ) * α))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (splitMomentDeficit g α h F / ((1 - α) * (F.card : ℝ) ^ ((h : ℝ) * α)))) := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hα1 : α < 1 := by nlinarith
  have hhα_pos : 0 < (h : ℝ) * α := mul_pos (Nat.cast_pos.mpr (by omega)) hα0
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hsplit_pos : 0 < splitMomentDeficit g α h F :=
    (splitMomentDeficit_pos_iff hg hα0 hα1.ne h F).mpr hFnot
  let K : ℝ := splitMomentDeficit g α h F / (F.card : ℝ) ^ ((h : ℝ) * α)
  have hK_pos : 0 < K := div_pos hsplit_pos (Real.rpow_pos_of_pos hF_pos _)
  let M_fn : ℝ → ℝ := fun ε ↦ realRenyiMoment α (multisetLaw (blockWeightPMF F hF B le_rfl ε) h)
  let u : ℝ → ℝ := fun ε ↦ K * ε ^ ((h : ℝ) * α) / (M_fn ε - K * ε ^ ((h : ℝ) * α))
  have hM_lim : Filter.Tendsto M_fn (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_realRenyiMoment_blockWeightPMF_zero hh hF hFM hB le_rfl hα0
  have hpow_lim : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ((h : ℝ) * α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℝ) ^ ((h : ℝ) * α) = 0 := Real.zero_rpow hhα_pos.ne'
    have hct := (Real.continuous_rpow_const hhα_pos.le).continuousAt (x := 0) |>.tendsto
    rw [h0] at hct
    exact hct.mono_left nhdsWithin_le_nhds
  have hden_lim : Filter.Tendsto (fun ε ↦ M_fn ε - K * ε ^ ((h : ℝ) * α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using hM_lim.sub (hpow_lim.const_mul K)
  have hu_lim : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hnum_lim : Filter.Tendsto (fun ε ↦ K * ε ^ ((h : ℝ) * α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hpow_lim.const_mul K
    have hdiv := hnum_lim.div hden_lim one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
  have hu_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ε ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by
    filter_upwards [hIoo] with ε hε
    rcases Set.mem_Ioo.mp hε with ⟨hε0, hε1⟩
    have hden := listSidonDeficit_separatedBlockPMF_denom_pos hh hg hF hFM hFh1 hB le_rfl
      hε0.le hε1.le hα0 hα1.ne
    rw [← blockWeightPMF_eq_of_mem_Icc F hF B le_rfl hε0.le hε1.le,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hα1), Nat.cast_one, one_mul, mul_one,
      Real.div_rpow hε0.le hF_pos.le, one_mul] at hden
    have hKL : (ε ^ ((h : ℝ) * α) / (F.card : ℝ) ^ ((h : ℝ) * α)) *
        splitMomentDeficit g α h F = K * ε ^ ((h : ℝ) * α) := by
      dsimp only [K]; ring
    rw [hKL] at hden
    exact (div_pos (mul_pos hK_pos (Real.rpow_pos_of_pos hε0 _)) hden).ne'
  have hlog_u : Filter.Tendsto (fun ε ↦ Real.log (1 + u ε) / u ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_log_one_add_div.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_pos⟩)
  have hpref_lim : Filter.Tendsto (fun ε ↦ (1 - α)⁻¹ * K / (M_fn ε - K * ε ^ ((h : ℝ) * α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - α)⁻¹ * K / 1)) :=
    tendsto_const_nhds.div hden_lim one_ne_zero
  have hprod_lim := hpref_lim.mul hlog_u
  have hlim_eq : (1 - α)⁻¹ * K / 1 * 1 =
      splitMomentDeficit g α h F / ((1 - α) * (F.card : ℝ) ^ ((h : ℝ) * α)) := by
    dsimp only [K]
    field_simp [(sub_pos.mpr hα1).ne', (Real.rpow_pos_of_pos hF_pos _).ne']
  rw [hlim_eq] at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [hIoo, hu_pos] with ε hε hu_ne
  rcases Set.mem_Ioo.mp hε with ⟨hε0, hε1⟩
  have hden_pos : 0 < M_fn ε - K * ε ^ ((h : ℝ) * α) := by
    have hden := listSidonDeficit_separatedBlockPMF_denom_pos hh hg hF hFM hFh1 hB le_rfl
      hε0.le hε1.le hα0 hα1.ne
    rw [← blockWeightPMF_eq_of_mem_Icc F hF B le_rfl hε0.le hε1.le,
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hα1), Nat.cast_one, one_mul, mul_one,
      Real.div_rpow hε0.le hF_pos.le, one_mul] at hden
    have hKL : (ε ^ ((h : ℝ) * α) / (F.card : ℝ) ^ ((h : ℝ) * α)) *
        splitMomentDeficit g α h F = K * ε ^ ((h : ℝ) * α) := by
      dsimp only [K]; ring
    rwa [hKL] at hden
  have hdef : listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε) =
      (1 - α)⁻¹ * Real.log (1 + u ε) := by
    rw [blockWeightPMF_eq_of_mem_Icc F hF B le_rfl hε0.le hε1.le,
      listSidonDeficit_separatedBlockPMF hh hg hF hFM hFh1 hB le_rfl hε0.le hε1.le hα0 hα1.ne,
      ← blockWeightPMF_eq_of_mem_Icc F hF B le_rfl hε0.le hε1.le]
    congr 2
    have hKL : (if α < 1 then (1 : ℝ) else -1) * ((1 : ℕ) : ℝ) *
        (ε / ((F.card : ℝ) * ((1 : ℕ) : ℝ))) ^ ((h : ℝ) * α) * splitMomentDeficit g α h F =
        K * ε ^ ((h : ℝ) * α) := by
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hα1), Nat.cast_one, mul_one, one_mul,
        mul_one, Real.div_rpow hε0.le hF_pos.le]
      dsimp only [K]; ring
    rw [hKL]; dsimp only [M_fn, u]
    have hden_ne : M_fn ε - K * ε ^ ((h : ℝ) * α) ≠ 0 := hden_pos.ne'
    have hadd : 1 + K * ε ^ ((h : ℝ) * α) / (M_fn ε - K * ε ^ ((h : ℝ) * α)) =
        M_fn ε / (M_fn ε - K * ε ^ ((h : ℝ) * α)) := by
      field_simp [hden_ne]; ring
    exact hadd.symm
  have hεp_ne : ε ^ ((h : ℝ) * α) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
  rw [hdef]
  set D_val : ℝ := M_fn ε - K * ε ^ ((h : ℝ) * α)
  set P_val : ℝ := ε ^ ((h : ℝ) * α)
  set L_val : ℝ := Real.log (1 + u ε)
  have hD_ne : D_val ≠ 0 := hden_pos.ne'
  have hP_ne : P_val ≠ 0 := hεp_ne
  have hu_def : u ε = K * P_val / D_val := rfl
  rw [hu_def]
  field_simp [hD_ne, hK_pos.ne', hP_ne]

/-- Subcritical lower bound over `ℤ` in the bare moment regime $h\alpha \le 1$:
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C) \ge c_1 C^{1/(h\alpha)}$ for all small $C > 0$. -/
theorem exists_pos_le_extremalListStabilityZ_of_mul_le_one {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα0 : 0 < α) (hhα : (h : ℝ) * α ≤ 1) (hβ0 : 0 < β) (hD : 0 < D) :
    ∃ c₁ > 0, ∃ C₀ > 0, ∀ C ∈ Set.Ioo 0 C₀,
      c₁ * C ^ (1 / ((h : ℝ) * α)) ≤ extremalListStabilityZ g α β D h C := by
  obtain ⟨F, M, hF, hFM, hFh1, hFnot⟩ := exists_finite_block_boseChowla hh hg
  let B : ℤ := (h * M : ℤ) + 1
  have hB : (h * M : ℤ) < B := by linarith
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hα1 : α < 1 := by nlinarith
  have hhα_pos : 0 < (h : ℝ) * α := mul_pos (Nat.cast_pos.mpr (by omega)) hα0
  have hsplit_pos : 0 < splitMomentDeficit g α h F :=
    (splitMomentDeficit_pos_iff hg hα0 hα1.ne h F).mpr hFnot
  let cF : ℝ := splitMomentDeficit g α h F / ((1 - α) * (F.card : ℝ) ^ ((h : ℝ) * α))
  have hcF_pos : 0 < cF := div_pos hsplit_pos (mul_pos (sub_pos.mpr hα1)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hF.card_pos) _))
  have hratio_lim := tendsto_listSidonDeficit_blockWeightPMF_div_rpow hh hg hF hFM hFh1 hFnot hB
    hα0 hhα
  have hratio_Ioo : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε) / ε ^ ((h : ℝ) * α) ∈
        Set.Ioo (cF / 2) (2 * cF) :=
    hratio_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hbud_ev := eventually_renyiEntropy_blockWeightPMF_le hh hF hFM hB le_rfl hβ0 hD
  have hcomb : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      renyiEntropy β (blockWeightPMF F hF B le_rfl ε) ≤ ENNReal.ofReal D ∧
      listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε) / ε ^ ((h : ℝ) * α) ∈
        Set.Ioo (cF / 2) (2 * cF) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hbud_ev, hratio_Ioo] with ε h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ_pos, hδ⟩ := hcomb
  let ε₀ : ℝ := min (1 / 2) (δ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hδ_pos)
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε₀_ltδ : ε₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hgood : ∀ ε ∈ Set.Ioc 0 ε₀,
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      renyiEntropy β (blockWeightPMF F hF B le_rfl ε) ≤ ENNReal.ofReal D ∧
      listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε) / ε ^ ((h : ℝ) * α) ∈
        Set.Ioo (cF / 2) (2 * cF) := fun ε hε ↦
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2.trans_lt hε₀_ltδ) hε.1
  let γ : ℝ := blockDeletionFrac h g F
  have hγ_pos : 0 < γ := (blockDeletionFrac_pos_iff_not_isAddSidonOfOrder hg hF).mpr hFnot
  let c₁ : ℝ := γ * (2 * cF) ^ (-(1 / ((h : ℝ) * α)))
  have hc₁_pos : 0 < c₁ := mul_pos hγ_pos (Real.rpow_pos_of_pos (by linarith) _)
  let f : ℝ → ℝ := fun ε ↦
    if ε ≤ 0 then 0 else listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε)
  let C₀ : ℝ := f ε₀
  have hC₀_pos : 0 < C₀ := by
    have hg0 := hgood ε₀ ⟨hε₀_pos, le_rfl⟩
    have hε0p : 0 < ε₀ ^ ((h : ℝ) * α) := Real.rpow_pos_of_pos hε₀_pos _
    dsimp only [C₀, f]; rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hle.not_gt hε₀_pos)]
    exact (mul_pos (half_pos hcF_pos) hε0p).trans ((lt_div_iff₀ hε0p).mp hg0.2.2.1)
  have hf_lim0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hpow0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ((h : ℝ) * α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : (0 : ℝ) ^ ((h : ℝ) * α) = 0 := Real.zero_rpow hhα_pos.ne'
      have hct := (Real.continuous_rpow_const hhα_pos.le).continuousAt (x := 0) |>.tendsto
      rw [h0] at hct
      exact hct.mono_left nhdsWithin_le_nhds
    have hmul0 : Filter.Tendsto
        (fun ε ↦ (listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε) / ε ^ ((h : ℝ) * α)) *
          ε ^ ((h : ℝ) * α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (cF * 0)) :=
      hratio_lim.mul hpow0
    rw [mul_zero] at hmul0
    refine hmul0.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only [f]
    rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hle.not_gt hε),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε _).ne']
  have hf_cont : ContinuousOn f (Set.Icc 0 ε₀) := by
    intro ε hε
    rcases Set.mem_Icc.mp hε with ⟨hε0, hεε₀⟩
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · have hf0 : f 0 = 0 := by simp [f]
      rw [ContinuousWithinAt, hf0]
      have hlim_ici : Filter.Tendsto f (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
        have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
          ext x; simp [le_iff_eq_or_lt, eq_comm]
        rw [hIci, nhdsWithin_insert]
        exact tendsto_sup.mpr ⟨tendsto_pure_left.mpr fun s hs ↦ mem_of_mem_nhds (by rwa [hf0]),
          hf_lim0⟩
      exact hlim_ici.mono_left (nhdsWithin_mono 0 fun x hx ↦ (Set.mem_Icc.mp hx).1)
    · have hIoo_sub : Set.Ioo (0 : ℝ) 1 ∈ nhds ε :=
        Ioo_mem_nhds hε_pos (hεε₀.trans_lt hε₀_lt1)
      have hdef_cont := (continuousOn_listSidonDeficit_blockWeightPMF hh hg hF hFM hFh1 hB le_rfl
        hα0 hα1.ne) ε ⟨hε_pos, hεε₀.trans_lt hε₀_lt1⟩
      have hcongr : f =ᶠ[nhdsWithin ε (Set.Ioo 0 1)]
          fun x ↦ listSidonDeficit g α h (blockWeightPMF F hF B le_rfl x) :=
        Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
          have hx0 := (Set.mem_Ioo.mp hx).1
          exact ite_eq_right_iff.mpr fun hle ↦ False.elim (hle.not_gt hx0)
      have hat : ContinuousAt f ε :=
        (hdef_cont.congr_of_eventuallyEq hcongr
          (ite_eq_right_iff.mpr fun hle ↦ False.elim (hle.not_gt hε_pos))).continuousAt hIoo_sub
      exact hat.continuousWithinAt
  refine ⟨c₁, hc₁_pos, C₀, hC₀_pos, fun C hC ↦ ?_⟩
  rcases Set.mem_Ioo.mp hC with ⟨hC_pos, hC_lt⟩
  have hC_img : C ∈ f '' Set.Ioo 0 ε₀ := by
    refine intermediate_value_Ioo hε₀_pos.le hf_cont ?_
    simpa [f, le_refl, C₀] using ⟨hC_pos, hC_lt⟩
  obtain ⟨ε, hε, hfε⟩ := hC_img
  rcases Set.mem_Ioo.mp hε with ⟨hε_pos, hε_lt⟩
  have hε_mem : ε ∈ Set.Ioc 0 ε₀ := ⟨hε_pos, hε_lt.le⟩
  obtain ⟨hε01, hε_bud, hε_ratio⟩ := hgood ε hε_mem
  have hC_eq : listSidonDeficit g α h (blockWeightPMF F hF B le_rfl ε) = C := by
    simpa [f, not_le.mpr hε_pos] using hfε
  have hC_le : C ≤ (2 * cF) * ε ^ ((h : ℝ) * α) := by
    rw [← hC_eq]
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hε_pos _)).mp hε_ratio.2).le
  have hpow_ge : C / (2 * cF) ≤ ε ^ ((h : ℝ) * α) :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hε_ge : c₁ * C ^ (1 / ((h : ℝ) * α)) ≤ γ * ε := by
    have hr := Real.rpow_le_rpow (div_nonneg hC_pos.le (by linarith)) hpow_ge
      (one_div_nonneg.mpr hhα_pos.le)
    rw [← Real.rpow_mul hε_pos.le, mul_one_div_cancel hhα_pos.ne', Real.rpow_one,
      Real.div_rpow hC_pos.le (by linarith), div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 2 * cF)] at hr
    have hr' := mul_le_mul_of_nonneg_left hr hγ_pos.le
    dsimp only [c₁]; linarith
  have hcost : γ * ε = sidonDeletionCost g h (blockWeightPMF F hF B le_rfl ε) := by
    rw [blockWeightPMF_eq_of_mem_Icc F hF B le_rfl hε01.1.le hε01.2.le,
      sidonDeletionCost_separatedBlockPMF_eq_mul_blockDeletionFrac hh hg hF hFM hFh1 hB le_rfl
        hε01.1.le hε01.2.le]
    dsimp only [γ]; ring
  have hwd : RenyiDeficitWellDefined α h (blockWeightPMF F hF B le_rfl ε) := by
    rw [blockWeightPMF_eq_of_mem_Icc F hF B le_rfl hε01.1.le hε01.2.le]
    exact renyiDeficitWellDefined_separatedBlockPMF hh hF hFM hB le_rfl hε01.1.le hε01.2.le hα0
  have hstab : sidonDeletionCost g h (blockWeightPMF F hF B le_rfl ε) ≤
      extremalListStabilityZ g α β D h C := by
    rw [extremalListStabilityZ_def]
    exact le_csSup ⟨1, fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
      ⟨_, hwd, hC_eq.le, hε_bud, rfl⟩
  exact hε_ge.trans (hcost ▸ hstab)

/-- Subcritical lower bound over general abelian groups in the bare moment regime $h\alpha \le 1$:
$\Phi^{[g]}_{\alpha,\beta,D,h}(C) \ge c_1 C^{1/(h\alpha)}$ for all small $C > 0$. -/
theorem exists_pos_le_extremalListStability_of_mul_le_one {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {α β D : ℝ} (hα0 : 0 < α) (hhα : (h : ℝ) * α ≤ 1) (hβ0 : 0 < β) (hD : 0 < D) :
    ∃ c₁ > 0, ∃ C₀ > 0, ∀ C ∈ Set.Ioo 0 C₀,
      c₁ * C ^ (1 / ((h : ℝ) * α)) ≤ extremalListStability g α β D h C := by
  obtain ⟨c₁, hc₁, C₀, hC₀, hZ⟩ :=
    exists_pos_le_extremalListStabilityZ_of_mul_le_one hh hg hα0 hhα hβ0 hD
  exact ⟨c₁, hc₁, C₀, hC₀, fun C hC ↦ (hZ C hC).trans
    (extremalListStabilityZ_le_extremalListStability g α β D h C)⟩

end BareMomentLowerBound

end Papers.arxiv_2609_23922
end
