module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16040.GeneralB

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact Asymptotic Prefactor, Additive Suppression Exponent, and Sharpened Gibbs Concentration

This module formalizes Theorem `\ref{thm:prefactor}`, Corollary `\ref{cor:additive}`,
Corollary `\ref{cor:gibbs-sharp}`, and part (iii) of Theorem `\ref{thm:generalB}` in El'mira Yu.
Kalimulina, *A gap theorem for non-trivial maximal intersecting families and an exact weighted
asymptotic* (`arXiv:2607.16040`).

## Main declarations

- **Non-top suppression and exact prefactors (`thm:prefactor`, `thm:generalB` (iii))**:
  `R_B_nonTop_le_lambda_mul_pow`, `tendsto_R_B_nonTop_div_mul_pow`, `tendsto_R_B_div_mul_pow`,
  `tendsto_R_div_mul_pow`, `isEquivalent_R`.
- **Additive logarithmic suppression (`cor:additive`, `thm:generalB` (iii))**:
  `tendsto_logb_Z_cap_B_div_R_B_sub`, `tendsto_logb_Z_cap_div_R_sub`.
- **Sharpened Gibbs concentration (`cor:gibbs-sharp`)**: `tendsto_gibbsProb_kernelFree_div`.

## Source correspondence

- Section 5.2:
  `tendsto_R_div_mul_pow`, `isEquivalent_R`, `tendsto_logb_Z_cap_div_R_sub`,
  `tendsto_gibbsProb_kernelFree_div`.
- Section 5.3 (`\label{thm:generalB}` (iii)): `R_B_nonTop_le_lambda_mul_pow`,
  `tendsto_R_B_nonTop_div_mul_pow`, `tendsto_R_B_div_mul_pow`, `tendsto_logb_Z_cap_B_div_R_B_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset Asymptotics Topology

section PrefactorAndSharpenedGibbs

private lemma sum_biUnion_le_sum' {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (P : ι → Finset β) (g : β → ℕ) :
    ∑ x ∈ s.biUnion P, g x ≤ ∑ i ∈ s, ∑ x ∈ P i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hsplit : ∑ x ∈ P a ∪ s.biUnion P, g x ≤
        ∑ x ∈ P a, g x + ∑ x ∈ s.biUnion P, g x := by
      have hdisj : P a ∪ s.biUnion P = P a ∪ (s.biUnion P \ P a) :=
        (Finset.union_sdiff_self_eq_union).symm
      rw [hdisj, Finset.sum_union disjoint_sdiff_self_right]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
    exact hsplit.trans (Nat.add_le_add_left ih _)

/-- Non-top remainder bound (`\label{thm:prefactor}`, `\label{thm:generalB}` (iii)): for $5 \le n$
and $2 \le B$,
$R_B^{\mathrm{nonTop}}(n) \le \lambda(n) B^{M_n^*(B) - (B^{n - 2} - B^2)}$. -/
theorem R_B_nonTop_le_lambda_mul_pow {n B : ℕ} (hn : 5 ≤ n) (hB : 2 ≤ B) :
    R_B_nonTop n B ≤ lambda n * B ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2)) := by
  classical
  let nonTopMLS : Finset (Finset (Finset (Fin n))) :=
    (kernelFreeMLSFinset n).filter fun M ↦ ∀ a : Fin n, M ≠ oneFlipStar n a
  have hsub : (kernelFreeIntFam n).filter (fun ℱ ↦ ¬ ∃ a : Fin n, ℱ ⊆ oneFlipStar n a) ⊆
      nonTopMLS.biUnion Finset.powerset := by
    intro ℱ hℱ
    obtain ⟨hℱ_kf, hnot_star⟩ := Finset.mem_filter.mp hℱ
    rw [mem_kernelFreeIntFam_iff] at hℱ_kf
    obtain ⟨M, hM, hMkf, hFM⟩ := exists_kernelFreeMLS_superset hℱ_kf.1 hℱ_kf.2
    refine Finset.mem_biUnion.mpr ⟨M, Finset.mem_filter.mpr
      ⟨mem_kernelFreeMLSFinset_iff.mpr ⟨hM, hMkf⟩, fun a hEq ↦ hnot_star ⟨a, hEq ▸ hFM⟩⟩,
      Finset.mem_powerset.mpr hFM⟩
  have hle1 : R_B_nonTop n B ≤
      ∑ ℱ ∈ nonTopMLS.biUnion Finset.powerset, ∏ S ∈ ℱ, w_B n B S := by
    rw [R_B_nonTop_def]
    exact Finset.sum_le_sum_of_subset hsub
  have hle2 := sum_biUnion_le_sum' nonTopMLS Finset.powerset (fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)
  have hle3 : ∑ M ∈ nonTopMLS, ∑ ℱ ∈ M.powerset, ∏ S ∈ ℱ, w_B n B S ≤
      ∑ _M ∈ nonTopMLS, B ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2)) := by
    refine Finset.sum_le_sum fun M hM ↦ ?_
    rw [sum_powerset_prod_w_B_eq_pow_Lambda_B (by omega)]
    obtain ⟨hM_kf, hne⟩ := Finset.mem_filter.mp hM
    rw [mem_kernelFreeMLSFinset_iff] at hM_kf
    exact Nat.pow_le_pow_right (by omega)
      (Lambda_B_le_secondLevel_of_ne_oneFlipStar hn hB hM_kf.1 hM_kf.2 hne)
  rw [Finset.sum_const, smul_eq_mul] at hle3
  have hcard_le : #nonTopMLS ≤ lambda n := by
    rw [lambda_def]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact hle1.trans (hle2.trans (hle3.trans (Nat.mul_le_mul_right _ hcard_le)))

private lemma two_pow_sub_four_le_pow_sub_sq {B k : ℕ} (hB : 2 ≤ B) (hk : 3 ≤ k) :
    2 ^ k - 4 ≤ B ^ k - B ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h4 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB 2)
    have hB1 : 1 ≤ B - 1 := by omega
    have hmul : 4 ≤ B ^ 2 * (B - 1) := by nlinarith
    have heq : B ^ 3 - B ^ 2 = B ^ 2 * (B - 1) := by
      zify [Nat.pow_le_pow_right (by omega : 1 ≤ B) (by decide : 2 ≤ 3),
        (by omega : 1 ≤ B)]
      ring
    rw [heq]; omega
  | succ k hk ih =>
    have hk2 : 4 ≤ 2 ^ k :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hk21 : 4 ≤ 2 ^ (k + 1) := hk2.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hBk2 : B ^ 2 ≤ B ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hBk21 : B ^ 2 ≤ B ^ (k + 1) := hBk2.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h4B2 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB 2)
    zify [hk2, hk21, hBk2, hBk21] at ih ⊢
    have hBz : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    have h4B2z : (4 : ℤ) ≤ (B : ℤ) ^ 2 := by exact_mod_cast h4B2
    have hdiff_nn : (0 : ℤ) ≤ (B : ℤ) ^ k - (B : ℤ) ^ 2 := by linarith
    have h2k_eq : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := pow_succ' 2 k
    have hBk_eq : (B : ℤ) ^ (k + 1) = (B : ℤ) * (B : ℤ) ^ k := pow_succ' (B : ℤ) k
    nlinarith

private lemma two_pow_sub_four_le_M_star_B {n B : ℕ} (hn : 4 ≤ n) (hB : 2 ≤ B) :
    B ^ (n - 2) - B ^ 2 ≤ M_star_B n B := by
  have h1 : B ^ (n - 2) ≤ (B + 1) ^ (n - 2) := Nat.pow_le_pow_left (Nat.le_succ B) _
  have h11 : B ^ (n - 1) ≤ (B + 1) ^ (n - 1) := Nat.pow_le_pow_left (Nat.le_succ B) _
  have h2 : B ^ 2 ≤ B ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [M_star_B_def]
  zify [h11, h2]
  have hp1 : ((B : ℤ) + 1) ^ (n - 1) = ((B : ℤ) + 1) * ((B : ℤ) + 1) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hp2 : (B : ℤ) ^ (n - 1) = (B : ℤ) * (B : ℤ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hBz : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hpowz : (B : ℤ) ^ (n - 2) ≤ ((B : ℤ) + 1) ^ (n - 2) := by exact_mod_cast h1
  have hB2z : (B : ℤ) ^ 2 ≤ (B : ℤ) ^ (n - 2) := by exact_mod_cast h2
  nlinarith

/-- Non-top remainder vanishes relative to $n B^{M_n^*(B)}$ (`\label{thm:prefactor}`,
`\label{thm:generalB}` (iii)): $R_B^{\mathrm{nonTop}}(n) / \bigl(n B^{M_n^*(B)}\bigr) \to 0$
for $2 \le B$. -/
theorem tendsto_R_B_nonTop_div_mul_pow {B : ℕ} (hB : 2 ≤ B) :
    Filter.Tendsto
      (fun n : ℕ ↦ (R_B_nonTop n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)))
      Filter.atTop (nhds 0) := by
  have h12 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
    (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
  have hlo := isLittleO_logb_lambda_two_pow_sub_two.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlo, Filter.eventually_ge_atTop (7 : ℕ)] with n hn_log hn
  have hn5 : 5 ≤ n := by omega
  have hlam_pos : (0 : ℝ) < (lambda n : ℝ) := Nat.cast_pos.mpr (one_le_lambda (by omega))
  have hlog_nn : 0 ≤ Real.logb 2 (lambda n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_lambda (by omega))
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hn_log
  have hpow_ge : 2 * (n + 4) ≤ 2 ^ (n - 2) := by
    have hrec : ∀ k : ℕ, 2 * ((k + 7) + 4) ≤ 2 ^ (k + 5) := fun k ↦ by
      induction k with
      | zero => decide
      | succ k ih => have : 1 ≤ 2 ^ (k + 5) := Nat.one_le_pow _ _ (by decide); rw [pow_succ']; omega
    simpa [show n - 7 + 7 = n by omega, show n - 7 + 5 = n - 2 by omega] using hrec (n - 7)
  have hexp_le : Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 2) - 4 : ℕ) : ℝ) ≤ -(n : ℝ) := by
    have h4le : 4 ≤ 2 ^ (n - 2) :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.cast_sub h4le]; push_cast
    have hpow_r : (2 : ℝ) * ((n : ℝ) + 4) ≤ (2 : ℝ) ^ (n - 2) := by exact_mod_cast hpow_ge
    linarith
  have hnonTop_nat : (R_B_nonTop n B : ℝ) ≤
      (lambda n : ℝ) * (B : ℝ) ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2)) := by
    exact_mod_cast R_B_nonTop_le_lambda_mul_pow hn5 hB
  have hgap_le := two_pow_sub_four_le_M_star_B (by omega : 4 ≤ n) hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hdiv_B : (B : ℝ) ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2)) / (B : ℝ) ^ (M_star_B n B) =
      (B : ℝ) ^ (-((B ^ (n - 2) - B ^ 2 : ℕ) : ℤ)) := by
    have hpos1 : (0 : ℝ) < (B : ℝ) ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2)) := by positivity
    conv_lhs =>
      arg 2
      rw [← Nat.sub_add_cancel hgap_le, pow_add]
    rw [zpow_neg, zpow_natCast]
    field_simp [hpos1.ne']
  have h1le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hden_pos : (0 : ℝ) < (n : ℝ) * (B : ℝ) ^ (M_star_B n B) := by positivity
  have hstep1 : (R_B_nonTop n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)) ≤
      (lambda n : ℝ) * (B : ℝ) ^ (-((B ^ (n - 2) - B ^ 2 : ℕ) : ℤ)) := by
    calc (R_B_nonTop n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ (M_star_B n B))
        ≤ ((lambda n : ℝ) * (B : ℝ) ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2))) /
            ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)) :=
          div_le_div_of_nonneg_right hnonTop_nat hden_pos.le
      _ ≤ ((lambda n : ℝ) * (B : ℝ) ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2))) /
            (1 * (B : ℝ) ^ (M_star_B n B)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right h1le_n (by positivity))
      _ = (lambda n : ℝ) *
            ((B : ℝ) ^ (M_star_B n B - (B ^ (n - 2) - B ^ 2)) / (B : ℝ) ^ (M_star_B n B)) := by
          ring
      _ = (lambda n : ℝ) * (B : ℝ) ^ (-((B ^ (n - 2) - B ^ 2 : ℕ) : ℤ)) := by rw [hdiv_B]
  have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hexp_nat_le : 2 ^ (n - 2) - 4 ≤ B ^ (n - 2) - B ^ 2 :=
    two_pow_sub_four_le_pow_sub_sq hB (by omega)
  have hpow_cmp : (B : ℝ) ^ (-((B ^ (n - 2) - B ^ 2 : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ (-((2 ^ (n - 2) - 4 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (by positivity) ?_
    exact (pow_le_pow_left₀ (by norm_num) hB_ge2 _).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (B : ℝ)) hexp_nat_le)
  have hlam_eq : (lambda n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hlam_pos).symm
  have h2eq : (lambda n : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 2) - 4 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 2) - 4 : ℕ) : ℝ)) := by
    conv_lhs => rw [hlam_eq]
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), Int.cast_neg,
      Int.cast_natCast, sub_eq_add_neg]
  calc (R_B_nonTop n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ (M_star_B n B))
      ≤ (lambda n : ℝ) * (B : ℝ) ^ (-((B ^ (n - 2) - B ^ 2 : ℕ) : ℤ)) := hstep1
    _ ≤ (lambda n : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 2) - 4 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
    _ = (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 2) - 4 : ℕ) : ℝ)) := h2eq
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (1 / 2 : ℝ) ^ n := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- Exact prefactor for general $B \ge 2$ (`\label{thm:generalB}` (iii)):
$R^{(B)}(n) / \bigl(n B^{M_n^*(B)}\bigr) \to 1 - B^{-B}$ as $n \to \infty$. -/
theorem tendsto_R_B_div_mul_pow {B : ℕ} (hB : 2 ≤ B) :
    Filter.Tendsto
      (fun n : ℕ ↦ (R_B n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)))
      Filter.atTop (nhds (1 - (B : ℝ) ^ (-(B : ℤ)))) := by
  have hsum := (tendsto_R_B_top_div_mul_pow hB).add (tendsto_R_B_nonTop_div_mul_pow hB)
  rw [add_zero] at hsum
  refine hsum.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [R_B_eq_top_add_nonTop, Nat.cast_add, add_div]

/-- Exact prefactor:
$R(n) / \bigl(n \cdot 2^{M_n^*}\bigr) \to 3 / 4$ as $n \to \infty$. -/
theorem tendsto_R_div_mul_pow :
    Filter.Tendsto
      (fun n : ℕ ↦ (R n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (M_star n)))
      Filter.atTop (nhds (3 / 4)) := by
  convert tendsto_R_B_div_mul_pow (B := 2) (by decide) using 1
  · ext n; simp [R_def, M_star_def]
  · congr 1; norm_num

/-- Asymptotic equivalence:
$R(n) \sim \frac{3}{4} n \cdot 2^{M_n^*}$ as $n \to \infty$. -/
theorem isEquivalent_R :
    (fun n : ℕ ↦ (R n : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ (3 / 4 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (M_star n) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h43 : Filter.Tendsto
      (fun n : ℕ ↦ ((R n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (M_star n))) / (3 / 4 : ℝ))
      Filter.atTop (nhds ((3 / 4 : ℝ) / (3 / 4 : ℝ))) :=
    tendsto_R_div_mul_pow.div_const (3 / 4 : ℝ)
  rw [div_self (by norm_num)] at h43
  refine h43.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  ring

private lemma pow_sub_M_star_B_eq {n B : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B) :
    (B + 1) ^ (n - 1) - M_star_B n B = B ^ (n - 1) - B ∧
      M_star_B n B ≤ (B + 1) ^ (n - 1) := by
  have h1 : B ≤ B ^ (n - 1) := (pow_one B).symm.trans_le (Nat.pow_le_pow_right hB (by omega))
  have h2 : B ^ (n - 1) ≤ (B + 1) ^ (n - 1) := Nat.pow_le_pow_left (Nat.le_succ B) _
  rw [M_star_B_def]
  exact ⟨by omega, by omega⟩

/-- Additive logarithmic suppression for general $B \ge 2$ (`\label{thm:generalB}` (iii)):
$\log_B \bigl(Z_\cap^{(B)}(n) / R^{(B)}(n)\bigr) -
\bigl(B^{n - 1} - B + \log_B \frac{B^B}{B^B - 1}\bigr) \to 0$ as $n \to \infty$. -/
theorem tendsto_logb_Z_cap_B_div_R_B_sub {B : ℕ} (hB : 2 ≤ B) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb (B : ℝ) ((Z_cap_B n B : ℝ) / (R_B n B : ℝ)) -
        (((B ^ (n - 1) - B : ℕ) : ℝ) +
          Real.logb (B : ℝ) ((B : ℝ) ^ B / ((B : ℝ) ^ B - 1))))
      Filter.atTop (nhds 0) := by
  let c : ℝ := 1 - (B : ℝ) ^ (-(B : ℤ))
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hBB_gt1 : (1 : ℝ) < (B : ℝ) ^ B := one_lt_pow₀ hB1 (by omega)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [zpow_neg, zpow_natCast, sub_pos]
    exact inv_lt_one_of_one_lt₀ hBB_gt1
  have hcinv_eq : c⁻¹ = (B : ℝ) ^ B / ((B : ℝ) ^ B - 1) := by
    dsimp [c]; rw [zpow_neg, zpow_natCast]; field_simp [(by linarith : (B : ℝ) ^ B ≠ 0)]
  let q : ℕ → ℝ := fun n ↦
    ((Z_cap_B n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ ((B + 1) ^ (n - 1)))) /
      ((R_B n B : ℝ) / ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)))
  have hq_tend : Filter.Tendsto q Filter.atTop (nhds ((B : ℝ) ^ B / ((B : ℝ) ^ B - 1))) := by
    have hd := (tendsto_Z_cap_B_div_mul_pow hB).div (tendsto_R_B_div_mul_pow hB) hc_pos.ne'
    rw [one_div, hcinv_eq] at hd
    exact hd
  have hlog_q : Filter.Tendsto (fun n : ℕ ↦ Real.logb (B : ℝ) (q n))
      Filter.atTop (nhds (Real.logb (B : ℝ) ((B : ℝ) ^ B / ((B : ℝ) ^ B - 1)))) := by
    have hcont : ContinuousAt (Real.logb (B : ℝ)) ((B : ℝ) ^ B / ((B : ℝ) ^ B - 1)) :=
      (Real.continuousAt_log (by positivity)).div_const (Real.log (B : ℝ))
    exact hcont.tendsto.comp hq_tend
  have hev_R : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (R_B n B : ℝ) := by
    filter_upwards
      [(tendsto_R_B_div_mul_pow hB).eventually (Ioi_mem_nhds (by linarith : c / 2 < c)),
        Filter.eventually_ge_atTop (1 : ℕ)] with n hn_div hn1
    have hden_pos : (0 : ℝ) < (n : ℝ) * (B : ℝ) ^ (M_star_B n B) := by positivity
    have hlow := (le_div_iff₀ hden_pos).mp hn_div.le
    have hpos_lhs : (0 : ℝ) < (c / 2) * ((n : ℝ) * (B : ℝ) ^ (M_star_B n B)) := by positivity
    linarith
  have hev_Z : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (Z_cap_B n B : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hpos : 0 < (n - 1) * B ^ ((B + 1) ^ (n - 1)) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact_mod_cast hpos.trans_le (Z_cap_B_ge_pred_mul hn hB)
  have hdiff_tend := hlog_q.sub_const (Real.logb (B : ℝ) ((B : ℝ) ^ B / ((B : ℝ) ^ B - 1)))
  rw [sub_self] at hdiff_tend
  refine hdiff_tend.congr' ?_
  filter_upwards [hev_R, hev_Z, Filter.eventually_ge_atTop (2 : ℕ)] with n hRpos hZpos hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpowB1_pos : (0 : ℝ) < (B : ℝ) ^ ((B + 1) ^ (n - 1)) := by positivity
  have hpowM_pos : (0 : ℝ) < (B : ℝ) ^ (M_star_B n B) := by positivity
  have hpow_rel : (B : ℝ) ^ ((B + 1) ^ (n - 1)) =
      (B : ℝ) ^ (M_star_B n B) * (B : ℝ) ^ (B ^ (n - 1) - B) := by
    rw [← pow_add, ← (pow_sub_M_star_B_eq hn (by omega)).1,
      Nat.add_sub_of_le (pow_sub_M_star_B_eq hn (by omega)).2]
  have hq_pos : 0 < q n := div_pos (div_pos hZpos (by positivity)) (div_pos hRpos (by positivity))
  have hZR_eq : (Z_cap_B n B : ℝ) / (R_B n B : ℝ) = q n * (B : ℝ) ^ (B ^ (n - 1) - B) := by
    dsimp only [q]
    rw [hpow_rel]
    field_simp [hn0, hpowM_pos.ne', hRpos.ne']
  rw [hZR_eq, Real.logb_mul hq_pos.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one hB1, mul_one]
  ring

/-- Additive logarithmic suppression:
$\log_2 \bigl(Z_\cap(n) / R(n)\bigr) - \bigl(2^{n - 1} - 2 + \log_2(4 / 3)\bigr) \to 0$ as
$n \to \infty$. -/
theorem tendsto_logb_Z_cap_div_R_sub :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 ((Z_cap n : ℝ) / (R n : ℝ)) -
        (((2 ^ (n - 1) - 2 : ℕ) : ℝ) + Real.logb 2 (4 / 3)))
      Filter.atTop (nhds 0) := by
  convert tendsto_logb_Z_cap_B_div_R_B_sub (B := 2) (by decide) using 1
  ext n; simp only [Z_cap_def, R_def]; norm_num

/-- Sharpened Gibbs concentration:
$\mathbb{P}_n(\mathcal{F}\text{ non-condensed}) / 2^{-2^{n - 1}} \to 3$ as $n \to \infty$. -/
theorem tendsto_gibbsProb_kernelFree_div :
    Filter.Tendsto
      (fun n : ℕ ↦ (∑ ℱ ∈ kernelFreeIntFam n, gibbsProb n ℱ) /
        (2 : ℝ) ^ (-((2 ^ (n - 1) : ℕ) : ℤ)))
      Filter.atTop (nhds 3) := by
  have hZ_pos_ev : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (Z_cap n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hpos : 0 < (n - 1) * 2 ^ (3 ^ (n - 1)) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    exact_mod_cast hpos.trans_le (Z_cap_ge_pred_mul hn)
  have hRZ : Filter.Tendsto (fun n : ℕ ↦ (R n : ℝ) / (Z_cap n : ℝ)) Filter.atTop (nhds 0) := by
    have h12 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
      (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    have hlo := isLittleO_logb_lambda_two_pow_sub_one.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hlo, Filter.eventually_ge_atTop (6 : ℕ)] with n hn_log hn
    have hn3 : 3 ≤ n := by omega
    have hlam_pos : (0 : ℝ) < (lambda n : ℝ) := Nat.cast_pos.mpr (one_le_lambda hn3)
    have hlog_nn : 0 ≤ Real.logb 2 (lambda n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_lambda hn3)
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hn_log
    have hpow_ge : 2 * (n + 2) ≤ 2 ^ (n - 1) := by
      have hrec : ∀ k : ℕ, 2 * ((k + 6) + 2) ≤ 2 ^ (k + 5) := fun k ↦ by
        induction k with
        | zero => decide
        | succ k ih =>
          have : 1 ≤ 2 ^ (k + 5) := Nat.one_le_pow _ _ (by decide); rw [pow_succ']; omega
      simpa [show n - 6 + 6 = n by omega, show n - 6 + 5 = n - 1 by omega] using hrec (n - 6)
    have hexp_le : Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 1) - 2 : ℕ) : ℝ) ≤ -(n : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ (n - 1))]; push_cast
      have hpow_r : (2 : ℝ) * ((n : ℝ) + 2) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hpow_ge
      linarith
    have hR_le : (R n : ℝ) / (Z_cap n : ℝ) ≤
        (lambda n : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) :=
      (R_div_Z_cap_le hn3).trans (mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ n - 1))) (by positivity))
    have hlam_eq : (lambda n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hlam_pos).symm
    have h2eq : (lambda n : ℝ) * (2 : ℝ) ^ (-((2 ^ (n - 1) - 2 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 1) - 2 : ℕ) : ℝ)) := by
      conv_lhs => rw [hlam_eq]
      rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), Int.cast_neg,
        Int.cast_natCast, sub_eq_add_neg]
    calc (R n : ℝ) / (Z_cap n : ℝ)
        ≤ (2 : ℝ) ^ (Real.logb 2 (lambda n : ℝ) - ((2 ^ (n - 1) - 2 : ℕ) : ℝ)) := h2eq ▸ hR_le
      _ ≤ (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (1 / 2 : ℝ) ^ n := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hZW : Filter.Tendsto (fun n : ℕ ↦ (Z_cap n : ℝ) / (W n : ℝ)) Filter.atTop (nhds 1) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ (1 + (R n : ℝ) / (Z_cap n : ℝ))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hRZ).inv₀ (by norm_num)
    refine ht.congr' ?_
    filter_upwards [hZ_pos_ev] with n hZpos
    rw [W_eq_Z_cap_add_R, Nat.cast_add]; field_simp [hZpos.ne']
  have hZ_norm : Filter.Tendsto
      (fun n : ℕ ↦ (Z_cap n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1))))
      Filter.atTop (nhds 1) := by
    convert tendsto_Z_cap_B_div_mul_pow (B := 2) (by decide) using 1
    ext n; simp [Z_cap_def]
  have hmain : Filter.Tendsto
      (fun n : ℕ ↦ (((R n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (M_star n))) /
        ((Z_cap n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1))))) *
        ((Z_cap n : ℝ) / (W n : ℝ)) * 4)
      Filter.atTop (nhds 3) := by
    have hlim := ((tendsto_R_div_mul_pow.div hZ_norm one_ne_zero).mul hZW).mul_const (4 : ℝ)
    norm_num at hlim
    exact hlim
  refine hmain.congr' ?_
  filter_upwards [hZ_pos_ev, Filter.eventually_ge_atTop (2 : ℕ)] with n hZpos hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hWpos : (0 : ℝ) < (W n : ℝ) := Nat.cast_pos.mpr (W_pos n)
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ (M_star n) := by positivity
  have h23_pos : (0 : ℝ) < (2 : ℝ) ^ (3 ^ (n - 1)) := by positivity
  have hexp_eq : M_star n + 2 ^ (n - 1) = 3 ^ (n - 1) + 2 := by
    have hle : 2 ^ (n - 1) ≤ 3 ^ (n - 1) := Nat.pow_le_pow_left (by decide) _
    rw [M_star_eq]; omega
  rw [sum_gibbsProb_kernelFree_eq_R_div_W]
  have h1 : ((R n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (M_star n))) /
      ((Z_cap n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (3 ^ (n - 1)))) *
      ((Z_cap n : ℝ) / (W n : ℝ)) * 4 =
      ((R n : ℝ) / (W n : ℝ)) * (((2 : ℝ) ^ (3 ^ (n - 1)) * 4) / (2 : ℝ) ^ (M_star n)) := by
    field_simp [hn0, hZpos.ne', hWpos.ne', h2M_pos.ne', h23_pos.ne']
  rw [h1]
  have h4 : (2 : ℝ) ^ (3 ^ (n - 1)) * 4 = (2 : ℝ) ^ (M_star n) * (2 : ℝ) ^ (2 ^ (n - 1)) := by
    rw [← pow_add, hexp_eq, pow_add]; norm_num
  rw [h4, mul_div_cancel_left₀ _ h2M_pos.ne', zpow_neg, zpow_natCast, div_inv_eq_mul]

end PrefactorAndSharpenedGibbs

end Papers.arxiv_2607_16040
