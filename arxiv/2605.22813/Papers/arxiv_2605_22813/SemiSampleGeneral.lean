module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Grassmannian
public import Papers.arxiv_2605_22813.SampleBased
public import Papers.arxiv_2605_22813.HyperplaneAgreementMain
public import Papers.arxiv_2605_22813.SemiSampleSmallDist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Semi-Sample-Based Testers and Appendix A (Section 5.3 & Appendix A)

This module proves the generic large-distance induction engine, **Lemma 5.12**, **Theorem 5.3**,
equation `eq: appendix`, **Lemma A.3**, and **Theorem A.1** (`main.tex:952-970, 1278-1363,
1555-1672`).
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Submodule

section LargeDistanceInduction

variable {F : Type*} [Field F] [Fintype F]

/-- Generic inductive large-distance engine shared by **Lemma 5.7** (RM), **Theorem 5.2** (lifted),
**Lemma 5.12** (general affine-invariant), and **Lemma A.3** (Appendix A)
(`main.tex:1152-1221, 1273-1276, 1306-1363, 1609-1672`). -/
theorem semiSample_large_distance_induction {n k k₀ r s : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hk : k ≤ k₀) (hk₀ : k₀ ≤ n) (hr : r + 2 ≤ k₀ + 1)
    {c : ℝ → ℝ}
    (hLT : ∀ m, k₀ < m → m ≤ n → IsLocallyTestableViaSubspaceTest (restrictedFamily C m) r c)
    {δ₀ η γ thr : ℝ}
    (hδ₀ : ∀ j, r ≤ j → j ≤ n → δ₀ ≤ codeMinDist (restrictedFamily C j))
    (hγ_pos : 0 < γ) (hthr_pos : 0 < thr) (hthr_lt : thr < δ₀ / 6)
    (hsum_le1 : η + γ / (Fintype.card F : ℝ) ^ k₀ ≤ 1)
    (hγ_eps : 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 / thr ≤ γ / 2)
    (hγ_c : 20 * (Fintype.card F : ℝ) ^ r / (γ / 2) ≤ c thr)
    (hbase : ∀ g : (Fin k₀ → F) → F,
      thr ≤ distToFamily g (restrictedFamily C k₀) →
        η + γ / (Fintype.card F : ℝ) ^ k₀ ≤ semiSampleRejectProb (restrictedFamily C k₀) k s g)
    (hsmall : ∀ m, k₀ < m → m ≤ n → ∀ g : (Fin m → F) → F,
      thr ≤ distToFamily g (restrictedFamily C m) →
      distToFamily g (restrictedFamily C m) ≤ 4 * thr →
        η + γ / (Fintype.card F : ℝ) ^ m ≤ semiSampleRejectProb (restrictedFamily C m) k s g) :
    ∀ m, k₀ ≤ m → m ≤ n → ∀ g : (Fin m → F) → F,
      thr ≤ distToFamily g (restrictedFamily C m) →
        η + γ / (Fintype.card F : ℝ) ^ m ≤ semiSampleRejectProb (restrictedFamily C m) k s g := by
  classical
  intro m
  induction m with
  | zero =>
    intro hle _ g hg
    have hk0 : k₀ = 0 := by omega
    subst hk0
    exact hbase g hg
  | succ m ih =>
    intro hle hmn g hg
    by_cases heq : m + 1 = k₀
    · subst heq; exact hbase g hg
    · have hk₀_le_m : k₀ ≤ m := by omega
      have hkm : k ≤ m := hk.trans hk₀_le_m
      have hm_le_n : m ≤ n := by omega
      have hCm_aff : IsAffineInvariant (restrictedFamily C (m + 1)) :=
        restrictedFamily_isAffineInvariant hC
      have hdecomp := semiSampleRejectProb_eq_avg_hyperplanes hCm_aff (by omega : k < m + 1)
        (Q := s) g
      rw [hdecomp]
      let _ : Fintype (LinearSubspaceK F (m + 1) ((m + 1) - 1)) :=
        fintypeLinearSubspaceK F (m + 1) ((m + 1) - 1)
      have hsub1 : (m + 1) - 1 = m := by omega
      have hrestr_eq : restrictedFamily (restrictedFamily C (m + 1)) ((m + 1) - 1) =
          restrictedFamily C ((m + 1) - 1) :=
        restrictedFamily_restrictedFamily hC (by omega) hmn
      let Hstar : Finset (LinearSubspaceK F (m + 1) ((m + 1) - 1)) :=
        Finset.univ.filter fun W ↦
          distToFamily (restrictLinear g W) (restrictedFamily C ((m + 1) - 1)) < thr
      set q : ℝ := (Fintype.card F : ℝ)
      have hq2 : (2 : ℝ) ≤ q := by
        change (2 : ℝ) ≤ (Fintype.card F : ℝ)
        exact_mod_cast card_field_ge_two F
      have hqpos : 0 < q := by linarith
      have hqm1_pos : 0 < q ^ (m + 1) := pow_pos hqpos (m + 1)
      have hN_eq : (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) =
          (q ^ (m + 1) - 1) / (q - 1) := card_hyperplanes F (by omega : 1 ≤ m + 1)
      have hN_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) := by
        rw [hN_eq]
        have h1 : (1 : ℝ) < q ^ (m + 1) := one_lt_pow₀ (by linarith) (by omega)
        exact div_pos (by linarith) (by linarith)
      by_cases hK : (Hstar.card : ℝ) ≤ γ * (q ^ (m + 1) - 1) / q ^ (m + 1)
      · -- Case 1: few close hyperplanes; apply IH to all `W ∉ Hstar`
        have hterm_ge : ∀ W : LinearSubspaceK F (m + 1) ((m + 1) - 1),
            W ∉ Hstar →
            η + γ / q ^ m ≤
              semiSampleRejectProb (restrictedFamily (restrictedFamily C (m + 1)) ((m + 1) - 1))
                k s (restrictLinear g W) := by
          intro W hW
          simp only [Hstar, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hW
          rw [hrestr_eq]
          have hih := ih hk₀_le_m hm_le_n
          exact hih (restrictLinear g W) hW
        let Hgood : Finset (LinearSubspaceK F (m + 1) ((m + 1) - 1)) :=
          Finset.univ.filter fun W ↦ W ∉ Hstar
        have hcompl : (Hgood.card : ℝ) + (Hstar.card : ℝ) =
            (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (LinearSubspaceK F (m + 1) ((m + 1) - 1))))
            (p := fun W ↦ W ∈ Hstar)
          have h1 : Finset.univ.filter (fun W ↦ W ∈ Hstar) = Hstar := by ext; simp
          rw [h1, Finset.card_univ] at h
          have hcast : (Hstar.card : ℝ) + (Hgood.card : ℝ) =
              (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) := by exact_mod_cast h
          linarith
        have hsum_ge : (Hgood.card : ℝ) * (η + γ / q ^ m) ≤
            ∑ W : LinearSubspaceK F (m + 1) ((m + 1) - 1),
              semiSampleRejectProb (restrictedFamily (restrictedFamily C (m + 1)) ((m + 1) - 1))
                k s (restrictLinear g W) := by
          calc
            (Hgood.card : ℝ) * (η + γ / q ^ m)
              = ∑ _W ∈ Hgood, (η + γ / q ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ W ∈ Hgood,
                  semiSampleRejectProb (restrictedFamily (restrictedFamily C (m + 1)) ((m + 1) - 1))
                    k s (restrictLinear g W) :=
                Finset.sum_le_sum fun W hW ↦ hterm_ge W (Finset.mem_filter.mp hW).2
            _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun W ↦
                semiSampleRejectProb_nonneg _ _ _ _
        have havg_ge : (1 - (Hstar.card : ℝ) /
              (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ)) *
              (η + γ / q ^ m) ≤
            (∑ W : LinearSubspaceK F (m + 1) ((m + 1) - 1),
              semiSampleRejectProb (restrictedFamily (restrictedFamily C (m + 1)) ((m + 1) - 1))
                k s (restrictLinear g W)) /
              (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) := by
          have h1 : 1 - (Hstar.card : ℝ) /
                (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) =
              (Hgood.card : ℝ) /
                (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) := by
            have hN_ne : (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) ≠ 0 :=
              ne_of_gt hN_pos
            field_simp
            linarith
          rw [h1, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hsum_ge hN_pos.le
        have hih_le1 : η + γ / q ^ m ≤ 1 := by
          have hpow : q ^ k₀ ≤ q ^ m := pow_le_pow_right₀ (by linarith) hk₀_le_m
          have hdiv : γ / q ^ m ≤ γ / q ^ k₀ :=
            div_le_div_of_nonneg_left hγ_pos.le (pow_pos hqpos k₀) hpow
          linarith
        have hKN_le : (Hstar.card : ℝ) /
              (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) ≤
            γ * (q - 1) / q ^ (m + 1) := by
          rw [hN_eq, div_le_iff₀ (by rw [← hN_eq]; exact hN_pos)]
          have hcalc : γ * (q - 1) / q ^ (m + 1) * ((q ^ (m + 1) - 1) / (q - 1)) =
              γ * (q ^ (m + 1) - 1) / q ^ (m + 1) := by
            have hq1 : q - 1 ≠ 0 := by linarith
            field_simp
          linarith
        have hstep_alg : η + γ / q ^ (m + 1) ≤
            (1 - (Hstar.card : ℝ) /
              (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ)) * (η + γ / q ^ m) := by
          have hKN_nn : 0 ≤ (Hstar.card : ℝ) /
              (Fintype.card (LinearSubspaceK F (m + 1) ((m + 1) - 1)) : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) hN_pos.le
          have hdiff : γ / q ^ m - γ * (q - 1) / q ^ (m + 1) = γ / q ^ (m + 1) := by
            rw [pow_succ]
            have hqm : q ^ m ≠ 0 := ne_of_gt (pow_pos hqpos m)
            have hqne : q ≠ 0 := ne_of_gt hqpos
            field_simp
            ring
          nlinarith
        exact hstep_alg.trans havg_ge
      · -- Case 2: many close hyperplanes; apply Hyperplane Agreement Lemma (Lemma 3.1)!
        push Not at hK
        have hK_half : γ / 2 ≤ (Hstar.card : ℝ) := by
          have hq1_ge2 : (2 : ℝ) ≤ q ^ (m + 1) := by
            calc (2 : ℝ) ≤ q := hq2
              _ = q ^ 1 := (pow_one q).symm
              _ ≤ q ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          have hfrac : (1 / 2 : ℝ) ≤ (q ^ (m + 1) - 1) / q ^ (m + 1) := by
            rw [le_div_iff₀ hqm1_pos]; linarith
          have h1 : γ / 2 ≤ γ * (q ^ (m + 1) - 1) / q ^ (m + 1) := by
            rw [mul_div_assoc]
            have : γ * (1 / 2) ≤ γ * ((q ^ (m + 1) - 1) / q ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left hfrac hγ_pos.le
            linarith
          linarith
        have hM_eps : 10 ^ 5 * q ^ 4 / thr ≤ (Hstar.card : ℝ) := hγ_eps.trans hK_half
        have hM_c : 20 * q ^ r / (Hstar.card : ℝ) ≤ c thr :=
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hK_half).trans hγ_c
        have hδ₀_m : ∀ j, r ≤ j → j ≤ m + 1 →
            δ₀ ≤ codeMinDist (restrictedFamily (restrictedFamily C (m + 1)) j) := fun j hrj hjm ↦ by
          rw [restrictedFamily_restrictedFamily hC hjm hmn]
          exact hδ₀ j hrj (hjm.trans hmn)
        have hclose_H : ∀ W ∈ Hstar,
            IsClose (restrictLinear g W)
              (restrictedFamily (restrictedFamily C (m + 1)) ((m + 1) - 1)) thr := fun W hW ↦ by
          rw [isClose_iff, hrestr_eq]
          exact le_of_lt (Finset.mem_filter.mp hW).2
        have hagree := hyperplane_agreement_lemma hCm_aff (by omega : r + 2 ≤ m + 1)
          (hLT (m + 1) (by omega) hmn) hδ₀_m hthr_pos hthr_lt Hstar hM_eps hM_c g hclose_H
        rw [← hdecomp]
        exact hsmall (m + 1) (by omega) hmn g hg ((isClose_iff _ _ _).mp hagree)

end LargeDistanceInduction

section GeneralAffineInvariant

variable {F : Type*} [Field F] [Fintype F]

/-- Query count $s_k = \lceil 100 \ln |\mathcal{C}_k| / \delta_0 \rceil + 1$ for a general
affine-invariant family (`main.tex:955`). -/
@[expose] noncomputable def generalQueryCount {n : ℕ} (C : Set ((Fin n → F) → F))
    (k : ℕ) (δ₀ : ℝ) : ℕ :=
  Nat.ceil (100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀) + 1

omit [Fintype F] in
theorem generalQueryCount_eq {n : ℕ} (C : Set ((Fin n → F) → F)) (k : ℕ) (δ₀ : ℝ) :
    generalQueryCount C k δ₀ =
      Nat.ceil (100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀) + 1 := rfl

omit [Fintype F] in
theorem generalQueryCount_ge {n : ℕ} (C : Set ((Fin n → F) → F)) (k : ℕ) (δ₀ : ℝ) :
    100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀ ≤ (generalQueryCount C k δ₀ : ℝ) := by
  unfold generalQueryCount
  have h1 : 100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀ ≤
      (Nat.ceil (100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀) : ℝ) := Nat.le_ceil _
  push_cast
  linarith

/-- **Lemma 5.12** (`lm: large distance non-lin`, `main.tex:1306-1363`):
For a general affine-invariant family `C` over `F^n` locally testable via the `r`-space test with
soundness `c`, under the explicit parameter conditions of Theorem 5.3 (`γ ≤ q^k / 1000` where
`γ = 2 * max(20 q^r / c(1/(8s_k)), 10^5 q^4 * (8 s_k))`), every function `g` on `F^m` (`k ≤ m ≤ n`)
at distance `≥ 1 / (8 s_k)` is rejected with probability at least `1 / 128 + γ / q^m`. -/
theorem semiSample_large_distance_general {n k r : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hr : r + 1 ≤ k)
    {c : ℝ → ℝ}
    (hLT : ∀ m, k < m → m ≤ n → IsLocallyTestableViaSubspaceTest (restrictedFamily C m) r c)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, r ≤ j → j ≤ n → δ₀ ≤ codeMinDist (restrictedFamily C j))
    (hγ_small :
      let s := generalQueryCount C k δ₀
      let γ := max (40 * (Fintype.card F : ℝ) ^ r / c (1 / (8 * (s : ℝ))))
        (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ))
      γ ≤ (Fintype.card F : ℝ) ^ k / 1000 ∧ 0 < c (1 / (8 * (s : ℝ))))
    (h18s_lt : 1 / (8 * (generalQueryCount C k δ₀ : ℝ)) < δ₀ / 6) :
    let s := generalQueryCount C k δ₀
    let γ := max (40 * (Fintype.card F : ℝ) ^ r / c (1 / (8 * (s : ℝ))))
      (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ))
    ∀ m, k ≤ m → m ≤ n → ∀ g : (Fin m → F) → F,
      1 / (8 * (s : ℝ)) ≤ distToFamily g (restrictedFamily C m) →
        (1 / 128 : ℝ) + γ / (Fintype.card F : ℝ) ^ m ≤
          semiSampleRejectProb (restrictedFamily C m) k s g := by
  intro s γ
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hqk_pos : 0 < q ^ k := pow_pos hqpos k
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s generalQueryCount; positivity
  have hc_pos : 0 < c (1 / (8 * (s : ℝ))) := hγ_small.2
  have hγ_le : γ ≤ q ^ k / 1000 := hγ_small.1
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hsq : q * (s : ℝ) / q ^ k ≤ 1 / 1000 := by
    have h1 : 16 * 10 ^ 5 * q ^ 4 * (s : ℝ) ≤ γ := le_max_right _ _
    have hq4 : q ≤ 16 * 10 ^ 5 * q ^ 4 := by
      have : 1 ≤ q ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [show q ^ 4 = q * q ^ 3 by ring]
    rw [div_le_iff₀ hqk_pos]
    nlinarith
  have hγ_div_le : γ / q ^ k ≤ 1 / 128 := by
    rw [div_le_iff₀ hqk_pos]; linarith
  have hδ₀_k : δ₀ ≤ codeMinDist (restrictedFamily C k) := hδ₀ k (by omega) hkn
  refine semiSample_large_distance_induction hC le_rfl hkn (by omega : r + 2 ≤ k + 1) hLT hδ₀
    (η := 1 / 128) (γ := γ) (thr := 1 / (8 * (s : ℝ)))
    hγ_pos (by positivity) h18s_lt (by linarith) ?_ ?_ ?_ ?_
  · have h1 : 16 * 10 ^ 5 * q ^ 4 * (s : ℝ) ≤ γ := le_max_right _ _
    have hrew : 10 ^ 5 * q ^ 4 / (1 / (8 * (s : ℝ))) = 8 * 10 ^ 5 * q ^ 4 * (s : ℝ) := by
      field_simp
    linarith
  · have h1 : 40 * q ^ r / c (1 / (8 * (s : ℝ))) ≤ γ := le_max_left _ _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < γ / 2)]
    have h2 := (div_le_iff₀ hc_pos).mp h1
    linarith
  · -- Base case `m = k` via Lemma 4.2 (`sampleBased_oblivious_soundness`)
    intro g hg
    rw [semiSampleRejectProb_self (restrictedFamily_isAffineInvariant hC)]
    have hCk_nt : (restrictedFamily C k).Nontrivial :=
      nontrivial_of_codeMinDist_pos (lt_of_lt_of_le hδ₀_pos hδ₀_k)
    have hs_10 : 10 * Real.log ((restrictedFamily C k).ncard : ℝ) /
        codeMinDist (restrictedFamily C k) ≤ (s : ℝ) := by
      have hlog_nn : 0 ≤ Real.log ((restrictedFamily C k).ncard : ℝ) := by
        have h1 : 1 ≤ (restrictedFamily C k).ncard := by
          obtain ⟨a, ha, -, -, -⟩ := hCk_nt
          exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos (Set.toFinite _) |>.mpr ⟨a, ha⟩).ne'
        exact Real.log_nonneg (by exact_mod_cast h1)
      have hcd_pos := codeMinDist_pos hCk_nt
      calc
        10 * Real.log ((restrictedFamily C k).ncard : ℝ) / codeMinDist (restrictedFamily C k)
          ≤ 100 * Real.log ((restrictedFamily C k).ncard : ℝ) / codeMinDist (restrictedFamily C k)
            :=
            div_le_div_of_nonneg_right (by linarith) hcd_pos.le
        _ ≤ 100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀ :=
            div_le_div_of_nonneg_left (by linarith) hδ₀_pos hδ₀_k
        _ ≤ (s : ℝ) := generalQueryCount_ge C k δ₀
    have hlem := sampleBased_oblivious_soundness hCk_nt.nonempty (ε := 1 / (8 * (s : ℝ)))
      (by positivity) ((isFar_iff _ _ _).mpr hg) (fun _ ↦ hs_10)
    have h164 : (1 / 64 : ℝ) ≤ min (1 / 4) ((s : ℝ) * (1 / (8 * (s : ℝ))) / 8) := by
      have hsimp : (s : ℝ) * (1 / (8 * (s : ℝ))) / 8 = 1 / 64 := by field_simp; norm_num
      rw [hsimp]; norm_num
    linarith
  · -- Small-distance branch in inductive step via `semiSample_small_distance`
    intro m hkm hmn g hge hle4
    have hCm_aff : IsAffineInvariant (restrictedFamily C m) := restrictedFamily_isAffineInvariant hC
    have hCm_k : restrictedFamily (restrictedFamily C m) k = restrictedFamily C k :=
      restrictedFamily_restrictedFamily hC (by omega) hmn
    have hdist_half : distToFamily g (restrictedFamily C m) ≤ 1 / (2 * (s : ℝ)) := by
      have h4 : 4 * (1 / (8 * (s : ℝ))) = 1 / (2 * (s : ℝ)) := by field_simp; ring
      linarith
    have hsm := semiSample_small_distance hCm_aff hk1 (by omega : k ≤ m) hδ₀_pos
      (by rw [hCm_k]; exact hδ₀_k)
        (by rw [hCm_k]; exact generalQueryCount_ge C k δ₀) hsq g hdist_half
    have h164 : (1 / 64 : ℝ) ≤ (s : ℝ) * distToFamily g (restrictedFamily C m) / 8 := by
      have h1 : (s : ℝ) * (1 / (8 * (s : ℝ))) / 8 = 1 / 64 := by field_simp; norm_num
      have h2 := mul_le_mul_of_nonneg_left hge hs_pos.le
      linarith
    have hpow : q ^ k ≤ q ^ m := pow_le_pow_right₀ (by linarith) (by omega)
    have hγm : γ / q ^ m ≤ γ / q ^ k :=
      div_le_div_of_nonneg_left hγ_pos.le hqk_pos hpow
    linarith

/-- **Theorem 5.3** (`thm:semi-sample-based soundness general`, `main.tex:952-970`):
Under the parameter assumptions of Section 5.3, the semi-sample-based tester
`T_k(s_k, C)` for an affine-invariant family `C` has perfect completeness and soundness
`min (1 / 128) (s_k * ε / 8)`. -/
theorem semiSample_soundness_general {n k r : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hr : r + 1 ≤ k)
    {c : ℝ → ℝ}
    (hLT : ∀ m, k < m → m ≤ n → IsLocallyTestableViaSubspaceTest (restrictedFamily C m) r c)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, r ≤ j → j ≤ n → δ₀ ≤ codeMinDist (restrictedFamily C j))
    (hγ_small :
      let s := generalQueryCount C k δ₀
      let γ := max (40 * (Fintype.card F : ℝ) ^ r / c (1 / (8 * (s : ℝ))))
        (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ))
      γ ≤ (Fintype.card F : ℝ) ^ k / 1000 ∧ 0 < c (1 / (8 * (s : ℝ))))
    (h18s_lt : 1 / (8 * (generalQueryCount C k δ₀ : ℝ)) < δ₀ / 6) :
    let s := generalQueryCount C k δ₀
    (∀ f ∈ C, semiSampleRejectProb C k s f = 0) ∧
    (∀ (f : (Fin n → F) → F) (ε : ℝ), IsFar f C ε →
      min (1 / 128 : ℝ) ((s : ℝ) * ε / 8) ≤ semiSampleRejectProb C k s f) := by
  intro s
  refine ⟨fun f hf ↦ semiSampleRejectProb_eq_zero_of_mem k s hf, fun f ε hfar ↦ ?_⟩
  rw [isFar_iff] at hfar
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s generalQueryCount; positivity
  by_cases hdist : distToFamily f C ≤ 1 / (2 * (s : ℝ))
  · set q : ℝ := (Fintype.card F : ℝ)
    have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
    have hqpos : 0 < q := by linarith
    have hqk_pos : 0 < q ^ k := pow_pos hqpos k
    have hsq : q * (s : ℝ) / q ^ k ≤ 1 / 1000 := by
      have h1 : 16 * 10 ^ 5 * q ^ 4 * (s : ℝ) ≤ q ^ k / 1000 :=
        (le_max_right _ _).trans hγ_small.1
      have hq4 : q ≤ 16 * 10 ^ 5 * q ^ 4 := by
        have : 1 ≤ q ^ 3 := one_le_pow₀ (by linarith)
        nlinarith [show q ^ 4 = q * q ^ 3 by ring]
      rw [div_le_iff₀ hqk_pos]; nlinarith
    have hsm := semiSample_small_distance hC hk1 hkn hδ₀_pos (hδ₀ k (by omega) hkn)
      (generalQueryCount_ge C k δ₀) hsq f hdist
    have hmono : (s : ℝ) * ε / 8 ≤ (s : ℝ) * distToFamily f C / 8 := by nlinarith
    exact (min_le_right _ _).trans (hmono.trans hsm)
  · push Not at hdist
    have h18 : 1 / (8 * (s : ℝ)) ≤ 1 / (2 * (s : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hlarge := semiSample_large_distance_general hC hk1 hkn hr hLT hδ₀_pos hδ₀ hγ_small
      h18s_lt n hkn le_rfl f (by rw [restrictedFamily_self hC]; linarith)
    rw [restrictedFamily_self hC] at hlarge
    have hγ_nn : 0 ≤ max (40 * (Fintype.card F : ℝ) ^ r / c (1 / (8 * (s : ℝ))))
        (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ)) / (Fintype.card F : ℝ) ^ n := by
      have h1 : (0 : ℝ) ≤ 16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ) := by positivity
      exact div_nonneg (h1.trans (le_max_right _ _)) (card_field_pow_pos F n).le
    exact (min_le_left _ _).trans (by linarith)

end GeneralAffineInvariant

section AppendixA

variable {F : Type*} [Field F] [Fintype F]

/-- **Equation `eq: appendix`** (`main.tex:1566`):
For any affine-invariant family `C` over `F^n` locally testable via the `r`-space test with
soundness `c`, `r ≤ k ≤ n`, `C_k` nontrivial, and `s ≥ 10 ln |C_k| / codeMinDist (C_k)`,
if `f` is `ε`-far from `C` then
`c(ε) * min (1/4) (s * q^{-k} / 8) ≤ semiSampleRejectProb C k s f`. -/
theorem semiSample_soundness_product_bound {n k r s : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hrk : r ≤ k) (hkn : k ≤ n)
    {c : ℝ → ℝ} (hLT : IsLocallyTestableViaSubspaceTest C r c)
    (hCk_nt : (restrictedFamily C k).Nontrivial)
    (hs_10 : 10 * Real.log ((restrictedFamily C k).ncard : ℝ) /
      codeMinDist (restrictedFamily C k) ≤ (s : ℝ))
    (f : (Fin n → F) → F) {ε : ℝ} (hfar : IsFar f C ε) :
    c ε * min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8) ≤
      semiSampleRejectProb C k s f := by
  classical
  let _ : Fintype (LinearSubspaceK F n k) := fintypeLinearSubspaceK F n k
  let _ : Fintype (LinearSubspaceK F n r) := fintypeLinearSubspaceK F n r
  -- Step 1: `subspaceRejectProb C r f ≤ Pr_{U ∈ G_k}[restrictLinear f U ∉ C_k]`
  -- Double count pairs `(L, U)` with `L ≤ U` and `f|_L ∉ C_r`.
  have hsub_ge : subspaceRejectProb C r f ≤
      ((Finset.univ.filter fun U : LinearSubspaceK F n k ↦
          restrictLinear f U ∉ restrictedFamily C k).card : ℝ) /
        (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
    rw [subspaceRejectProb_eq]
    let badL : Finset (LinearSubspaceK F n r) :=
      Finset.univ.filter fun L ↦ restrictLinear f L ∉ restrictedFamily C r
    let badU : Finset (LinearSubspaceK F n k) :=
      Finset.univ.filter fun U ↦ restrictLinear f U ∉ restrictedFamily C k
    have himp : ∀ L : LinearSubspaceK F n r, ∀ U : LinearSubspaceK F n k,
        L.1 ≤ U.1 → L ∈ badL → U ∈ badU := by
      intro L U hLU hL
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hUmem ↦ ?_⟩
      apply (Finset.mem_filter.mp hL).2
      obtain ⟨g, hg, hagree⟩ := (restrictLinear_mem_restrictedFamily_iff hC f U).mp hUmem
      exact (restrictLinear_mem_restrictedFamily_iff hC f L).mpr ⟨g, hg,
        fun x hx ↦ hagree x (hLU hx)⟩
    have hpair_eq : ∑ L ∈ badL,
          ((Finset.univ.filter fun U : LinearSubspaceK F n k ↦ L.1 ≤ U.1).card : ℝ) ≤
        ∑ U ∈ badU,
          ((Finset.univ.filter fun L : LinearSubspaceK F n r ↦ L.1 ≤ U.1).card : ℝ) := by
      have hL : ∀ L : LinearSubspaceK F n r,
          ((Finset.univ.filter fun U : LinearSubspaceK F n k ↦ L.1 ≤ U.1).card : ℝ) =
            ∑ U : LinearSubspaceK F n k, if L.1 ≤ U.1 then (1 : ℝ) else 0 := fun L ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hU : ∀ U : LinearSubspaceK F n k,
          ((Finset.univ.filter fun L : LinearSubspaceK F n r ↦ L.1 ≤ U.1).card : ℝ) =
            ∑ L : LinearSubspaceK F n r, if L.1 ≤ U.1 then (1 : ℝ) else 0 := fun U ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc
        ∑ L ∈ badL, ((Finset.univ.filter fun U : LinearSubspaceK F n k ↦ L.1 ≤ U.1).card : ℝ)
          = ∑ L ∈ badL, ∑ U : LinearSubspaceK F n k, if L.1 ≤ U.1 then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun L _ ↦ hL L
        _ = ∑ L ∈ badL, ∑ U ∈ badU, if L.1 ≤ U.1 then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun L hL' ↦ ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ badU) fun U _ hUnot ↦ ?_
              have : ¬ L.1 ≤ U.1 := fun hle ↦ hUnot (himp L U hle hL')
              simp [this]
        _ = ∑ U ∈ badU, ∑ L ∈ badL, if L.1 ≤ U.1 then (1 : ℝ) else 0 := Finset.sum_comm
        _ ≤ ∑ U ∈ badU, ∑ L : LinearSubspaceK F n r, if L.1 ≤ U.1 then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun U _ ↦ Finset.sum_le_univ_sum_of_nonneg fun L ↦ by
                split_ifs <;> norm_num
        _ = ∑ U ∈ badU, ((Finset.univ.filter fun L : LinearSubspaceK F n r ↦ L.1 ≤ U.1).card : ℝ) :=
              Finset.sum_congr rfl fun U _ ↦ (hU U).symm
    -- Each `L` lies in `qBinom q (n - r) (k - r)` `k`-subspaces; each `U` contains `qBinom q k r`
    -- `r`-subspaces
    have hLcnt : ∀ L : LinearSubspaceK F n r,
        ((Finset.univ.filter fun U : LinearSubspaceK F n k ↦ L.1 ≤ U.1).card : ℝ) =
          qBinom (Fintype.card F) (n - r) (k - r) := fun L ↦ by
      have h := card_linearSubspaceK_containing L hrk
      have h1 : (Finset.univ.filter fun U : LinearSubspaceK F n k ↦ L.1 ≤ U.1).card =
          @Fintype.card (LinearSubspaceK F (n - r) (k - r))
            (fintypeLinearSubspaceK F (n - r) (k - r)) := by convert h
      rw [h1, card_linearSubspaceK]
    have hUcnt : ∀ U : LinearSubspaceK F n k,
        ((Finset.univ.filter fun L : LinearSubspaceK F n r ↦ L.1 ≤ U.1).card : ℝ) =
          qBinom (Fintype.card F) k r := fun U ↦ by
      have h := card_linearSubspaceK_contained_in (k := r) U
      have h1 : (Finset.univ.filter fun L : LinearSubspaceK F n r ↦ L.1 ≤ U.1).card =
          @Fintype.card (LinearSubspaceK F k r) (fintypeLinearSubspaceK F k r) := by convert h
      rw [h1, card_linearSubspaceK]
    -- Also total pairs: `|G_r| * qBinom q (n - r) (k - r) = |G_k| * qBinom q k r`
    have htot_eq : (Fintype.card (LinearSubspaceK F n r) : ℝ) *
          qBinom (Fintype.card F) (n - r) (k - r) =
        (Fintype.card (LinearSubspaceK F n k) : ℝ) * qBinom (Fintype.card F) k r := by
      have hswap : ∑ L : LinearSubspaceK F n r,
            ((Finset.univ.filter fun U : LinearSubspaceK F n k ↦ L.1 ≤ U.1).card : ℝ) =
          ∑ U : LinearSubspaceK F n k,
            ((Finset.univ.filter fun L : LinearSubspaceK F n r ↦ L.1 ≤ U.1).card : ℝ) := by
        have hL : ∀ L : LinearSubspaceK F n r,
            ((Finset.univ.filter fun U : LinearSubspaceK F n k ↦ L.1 ≤ U.1).card : ℝ) =
              ∑ U : LinearSubspaceK F n k, if L.1 ≤ U.1 then (1 : ℝ) else 0 := fun L ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hU : ∀ U : LinearSubspaceK F n k,
            ((Finset.univ.filter fun L : LinearSubspaceK F n r ↦ L.1 ≤ U.1).card : ℝ) =
              ∑ L : LinearSubspaceK F n r, if L.1 ≤ U.1 then (1 : ℝ) else 0 := fun U ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp_rw [hL, hU]; exact Finset.sum_comm
      simp_rw [hLcnt, hUcnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hswap
      exact hswap
    simp_rw [hLcnt, hUcnt, Finset.sum_const, nsmul_eq_mul] at hpair_eq
    have hGr_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n r) : ℝ) :=
      Nat.cast_pos.mpr (card_linearSubspaceK_pos F (hrk.trans hkn))
    have hGk_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n k) : ℝ) :=
      Nat.cast_pos.mpr (card_linearSubspaceK_pos F hkn)
    have hqb_pos : 0 < qBinom (Fintype.card F) (n - r) (k - r) :=
      qBinom_pos (card_field_ge_two F) (by omega)
    have hqb2_pos : 0 < qBinom (Fintype.card F) k r :=
      qBinom_pos (card_field_ge_two F) hrk
    have hgoal : (badL.card : ℝ) / (Fintype.card (LinearSubspaceK F n r) : ℝ) ≤
        (badU.card : ℝ) / (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
      rw [div_le_div_iff₀ hGr_pos hGk_pos]
      have hmul : (badL.card : ℝ) * (Fintype.card (LinearSubspaceK F n k) : ℝ) *
            qBinom (Fintype.card F) k r ≤
          (badU.card : ℝ) * (Fintype.card (LinearSubspaceK F n r) : ℝ) *
            qBinom (Fintype.card F) k r := by
        have h1 : (badL.card : ℝ) * qBinom (Fintype.card F) (n - r) (k - r) *
              (Fintype.card (LinearSubspaceK F n r) : ℝ) ≤
            (badU.card : ℝ) * qBinom (Fintype.card F) k r *
              (Fintype.card (LinearSubspaceK F n r) : ℝ) :=
          mul_le_mul_of_nonneg_right hpair_eq hGr_pos.le
        have hrew : (badL.card : ℝ) * qBinom (Fintype.card F) (n - r) (k - r) *
              (Fintype.card (LinearSubspaceK F n r) : ℝ) =
            (badL.card : ℝ) * ((Fintype.card (LinearSubspaceK F n r) : ℝ) *
              qBinom (Fintype.card F) (n - r) (k - r)) := by ring
        rw [hrew, htot_eq] at h1
        linarith
      exact le_of_mul_le_mul_right hmul hqb2_pos
    refine le_trans (le_of_eq ?_) hgoal
    congr 3; ext; simp only [badL, Finset.mem_filter]
  -- Step 2: every `U` with `restrictLinear f U ∉ C_k` has `distToFamily ≥ q^{-k}`
  have hbad_dist : ∀ U : LinearSubspaceK F n k,
      restrictLinear f U ∉ restrictedFamily C k →
        ((Fintype.card F : ℝ) ^ k)⁻¹ ≤
          distToFamily (restrictLinear f U) (restrictedFamily C k) := by
    intro U hnot
    obtain ⟨g, hg, heq⟩ := exists_closest_in_family (restrictLinear f U) hCk_nt.nonempty
    rw [← heq, relHammingDist_eq_div]
    have hne : restrictLinear f U ≠ g := fun h ↦ hnot (h ▸ hg)
    have h1 : 1 ≤ hammingDist (restrictLinear f U) g :=
      Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr hne)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (card_field_pow_pos F k).le
  -- Step 3: average over `U ∈ G_k` using Lemma 4.2
  have hcε_le : c ε ≤ subspaceRejectProb C r f :=
    (((isLocallyTestableViaSubspaceTest_iff C r c).mp hLT).2.1 ((isFar_iff _ _ _).mp hfar)).trans
      (((isLocallyTestableViaSubspaceTest_iff C r c).mp hLT).2.2.2 f)
  let badU : Finset (LinearSubspaceK F n k) :=
    Finset.univ.filter fun U ↦ restrictLinear f U ∉ restrictedFamily C k
  have hsum_ge : (badU.card : ℝ) * min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8) ≤
      ∑ U : LinearSubspaceK F n k,
        sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f U) := by
    calc
      _ = ∑ _U ∈ badU, min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ U ∈ badU, sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f U) :=
            Finset.sum_le_sum fun U hU ↦
              sampleBased_oblivious_soundness hCk_nt.nonempty (by positivity)
                ((isFar_iff _ _ _).mpr (hbad_dist U (Finset.mem_filter.mp hU).2))
                (fun _ ↦ hs_10)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun U ↦ sampleBasedRejectProb_nonneg _ _ _
  have hGk_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n k) : ℝ) :=
    Nat.cast_pos.mpr (card_linearSubspaceK_pos F hkn)
  rw [semiSampleRejectProb_eq_div]
  have havg_ge : ((badU.card : ℝ) / (Fintype.card (LinearSubspaceK F n k) : ℝ)) *
        min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8) ≤
      (∑ U : LinearSubspaceK F n k,
        sampleBasedRejectProb (restrictedFamily C k) s (restrictLinear f U)) /
        (Fintype.card (LinearSubspaceK F n k) : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum_ge hGk_pos.le
  have hmin_nn : (0 : ℝ) ≤ min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8) :=
    le_min (by norm_num) (by positivity)
  exact (mul_le_mul_of_nonneg_right (hcε_le.trans hsub_ge) hmin_nn).trans havg_ge

/-- **Lemma A.3** (`lm: large distance non-lin app`, `main.tex:1609-1672`):
Dimension-independent large-distance soundness without any quantitative lower bound on `c`:
fixing `k` with `q * s_k / q^k ≤ 1 / 1000` and setting
`η₀ = min (1 / 128) (c(1/(8 s_k)) * min (1/4) (s_k q^{-k} / 8))`
and `kStar ≥ k` large enough that `γ / q^{kStar} ≤ η₀ / 2`, every `g` over `F^m` (`k ≤ m ≤ n`) at
distance `≥ 1 / (8 s_k)` is rejected with probability at least `η₀ / 2 + γ / q^{max m kStar}`. -/
theorem semiSample_large_distance_weak {n k kStar r : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hk1 : 1 ≤ k) (hrk : r + 1 ≤ k) (hkkStar : k ≤ kStar)
    (hkn : k ≤ n)
    {c : ℝ → ℝ}
    (hLT : ∀ m, k ≤ m → m ≤ n → IsLocallyTestableViaSubspaceTest (restrictedFamily C m) r c)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, r ≤ j → j ≤ n → δ₀ ≤ codeMinDist (restrictedFamily C j))
    (hsq : (Fintype.card F : ℝ) * (generalQueryCount C k δ₀ : ℝ) /
      (Fintype.card F : ℝ) ^ k ≤ 1 / 1000)
    (h18s_lt : 1 / (8 * (generalQueryCount C k δ₀ : ℝ)) < δ₀ / 6)
    (hc_pos : 0 < c (1 / (8 * (generalQueryCount C k δ₀ : ℝ))))
    (hkStar_big :
      let s := generalQueryCount C k δ₀
      let η₀ := min (1 / 128 : ℝ)
        (c (1 / (8 * (s : ℝ))) * min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8))
      let γ := max (40 * (Fintype.card F : ℝ) ^ r / c (1 / (8 * (s : ℝ))))
        (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ))
      γ / (Fintype.card F : ℝ) ^ kStar ≤ η₀ / 2) :
    let s := generalQueryCount C k δ₀
    let η₀ := min (1 / 128 : ℝ)
      (c (1 / (8 * (s : ℝ))) * min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8))
    let γ := max (40 * (Fintype.card F : ℝ) ^ r / c (1 / (8 * (s : ℝ))))
      (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ))
    ∀ m, k ≤ m → m ≤ n → ∀ g : (Fin m → F) → F,
      1 / (8 * (s : ℝ)) ≤ distToFamily g (restrictedFamily C m) →
        η₀ / 2 + γ / (Fintype.card F : ℝ) ^ max m kStar ≤
          semiSampleRejectProb (restrictedFamily C m) k s g := by
  intro s η₀ γ
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s generalQueryCount; positivity
  have hδ₀_k : δ₀ ≤ codeMinDist (restrictedFamily C k) := hδ₀ k (by omega) hkn
  have hCk_nt : (restrictedFamily C k).Nontrivial :=
    nontrivial_of_codeMinDist_pos (lt_of_lt_of_le hδ₀_pos hδ₀_k)
  have hs_10 : 10 * Real.log ((restrictedFamily C k).ncard : ℝ) /
      codeMinDist (restrictedFamily C k) ≤ (s : ℝ) := by
    have hlog_nn : 0 ≤ Real.log ((restrictedFamily C k).ncard : ℝ) := by
      have h1 : 1 ≤ (restrictedFamily C k).ncard := by
        obtain ⟨a, ha, -, -, -⟩ := hCk_nt
        exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_pos (Set.toFinite _) |>.mpr ⟨a, ha⟩).ne'
      exact Real.log_nonneg (by exact_mod_cast h1)
    have hcd_pos := codeMinDist_pos hCk_nt
    calc
      10 * Real.log ((restrictedFamily C k).ncard : ℝ) / codeMinDist (restrictedFamily C k)
        ≤ 100 * Real.log ((restrictedFamily C k).ncard : ℝ) / codeMinDist (restrictedFamily C k) :=
          div_le_div_of_nonneg_right (by linarith) hcd_pos.le
      _ ≤ 100 * Real.log ((restrictedFamily C k).ncard : ℝ) / δ₀ :=
          div_le_div_of_nonneg_left (by linarith) hδ₀_pos hδ₀_k
      _ ≤ (s : ℝ) := generalQueryCount_ge C k δ₀
  have hη₀_pos : 0 < η₀ :=
    lt_min (by norm_num) (mul_pos hc_pos (lt_min (by norm_num) (by positivity)))
  have hη₀_le : η₀ ≤ 1 / 128 := min_le_left _ _
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  -- Helper for `m ≤ kStar` via `eq: appendix`
  have hsmall_m : ∀ m, k ≤ m → m ≤ n → ∀ g : (Fin m → F) → F,
      1 / (8 * (s : ℝ)) ≤ distToFamily g (restrictedFamily C m) →
        η₀ ≤ semiSampleRejectProb (restrictedFamily C m) k s g := by
    intro m hkm hmn g hg
    have hCm_aff := restrictedFamily_isAffineInvariant (k := m) hC
    have hCm_k : restrictedFamily (restrictedFamily C m) k = restrictedFamily C k :=
      restrictedFamily_restrictedFamily hC hkm hmn
    have hprod := semiSample_soundness_product_bound hCm_aff (by omega : r ≤ k) hkm
      (hLT m hkm hmn) (by rw [hCm_k]; exact hCk_nt) (by rw [hCm_k]; exact hs_10) g
      ((isFar_iff _ _ _).mpr hg)
    exact (min_le_right _ _).trans hprod
  intro m hkm hmn g hg
  change γ / q ^ kStar ≤ η₀ / 2 at hkStar_big
  by_cases hm_le : m ≤ kStar
  · rw [Nat.max_eq_right hm_le]
    have h1 := hsmall_m m hkm hmn g hg
    linarith
  · push Not at hm_le
    have hkStar_le_n : kStar ≤ n := by omega
    rw [Nat.max_eq_left (by omega : kStar ≤ m)]
    refine semiSample_large_distance_induction hC hkkStar hkStar_le_n
      (by omega : r + 2 ≤ kStar + 1) (fun j hj hjn ↦ hLT j (by omega) hjn) hδ₀
      (η := η₀ / 2) (γ := γ) (thr := 1 / (8 * (s : ℝ)))
      hγ_pos (by positivity) h18s_lt (by linarith) ?_ ?_ ?_ ?_
      m (by omega) hmn g hg
    · have h1 : 16 * 10 ^ 5 * q ^ 4 * (s : ℝ) ≤ γ := le_max_right _ _
      have hrew : 10 ^ 5 * q ^ 4 / (1 / (8 * (s : ℝ))) = 8 * 10 ^ 5 * q ^ 4 * (s : ℝ) := by
        field_simp
      linarith
    · have h1 : 40 * q ^ r / c (1 / (8 * (s : ℝ))) ≤ γ := le_max_left _ _
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < γ / 2)]
      have h2 := (div_le_iff₀ hc_pos).mp h1
      linarith
    · intro g₀ hg₀
      have h1 := hsmall_m kStar hkkStar hkStar_le_n g₀ hg₀
      linarith
    · intro j hj hjn g' hge hle4
      have hCj_aff := restrictedFamily_isAffineInvariant (k := j) hC
      have hCj_k : restrictedFamily (restrictedFamily C j) k = restrictedFamily C k :=
        restrictedFamily_restrictedFamily hC (by omega) hjn
      have hdist_half : distToFamily g' (restrictedFamily C j) ≤ 1 / (2 * (s : ℝ)) := by
        have h4 : 4 * (1 / (8 * (s : ℝ))) = 1 / (2 * (s : ℝ)) := by field_simp; ring
        linarith
      have hsm := semiSample_small_distance hCj_aff hk1 (by omega : k ≤ j) hδ₀_pos
        (by rw [hCj_k]; exact hδ₀_k) (by rw [hCj_k]; exact generalQueryCount_ge C k δ₀)
        hsq g' hdist_half
      have h164 : (1 / 64 : ℝ) ≤ (s : ℝ) * distToFamily g' (restrictedFamily C j) / 8 := by
        have h1 : (s : ℝ) * (1 / (8 * (s : ℝ))) / 8 = 1 / 64 := by field_simp; norm_num
        have h2 := mul_le_mul_of_nonneg_left hge hs_pos.le
        linarith
      have hpow : q ^ kStar ≤ q ^ j := pow_le_pow_right₀ (by linarith) (by omega)
      have hγj : γ / q ^ j ≤ γ / q ^ kStar :=
        div_le_div_of_nonneg_left hγ_pos.le (pow_pos hqpos kStar) hpow
      linarith

/-- **Theorem A.1** (`thm:semi-sample-based soundness general weak`, `main.tex:1587-1597`):
Dimension-independent semi-sample-based tester for any affine-invariant family locally testable
via the `r`-space test with soundness `c` (without assuming an explicit lower bound on `c`):
with `q * s_k / q^k ≤ 1 / 1000`, `T_k(s_k, C)` has perfect completeness and rejects any `ε`-far
function with positive, `n`-independent probability `min (s_k * ε / 8) (η₀ / 2)`. -/
theorem semiSample_soundness_general_weak {n k r : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hk1 : 1 ≤ k) (hrk : r + 1 ≤ k) (hkn : k ≤ n)
    {c : ℝ → ℝ}
    (hLT : ∀ m, k ≤ m → m ≤ n → IsLocallyTestableViaSubspaceTest (restrictedFamily C m) r c)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, r ≤ j → j ≤ n → δ₀ ≤ codeMinDist (restrictedFamily C j))
    (hsq : (Fintype.card F : ℝ) * (generalQueryCount C k δ₀ : ℝ) /
      (Fintype.card F : ℝ) ^ k ≤ 1 / 1000)
    (h18s_lt : 1 / (8 * (generalQueryCount C k δ₀ : ℝ)) < δ₀ / 6)
    (hc_pos : 0 < c (1 / (8 * (generalQueryCount C k δ₀ : ℝ)))) :
    let s := generalQueryCount C k δ₀
    let η₀ := min (1 / 128 : ℝ)
      (c (1 / (8 * (s : ℝ))) * min (1 / 4 : ℝ) ((s : ℝ) * ((Fintype.card F : ℝ) ^ k)⁻¹ / 8))
    (∀ f ∈ C, semiSampleRejectProb C k s f = 0) ∧
    (∀ (f : (Fin n → F) → F) (ε : ℝ), IsFar f C ε →
      min ((s : ℝ) * ε / 8) (η₀ / 2) ≤ semiSampleRejectProb C k s f) := by
  intro s η₀
  refine ⟨fun f hf ↦ semiSampleRejectProb_eq_zero_of_mem k s hf, fun f ε hfar ↦ ?_⟩
  rw [isFar_iff] at hfar
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s generalQueryCount; positivity
  by_cases hdist : distToFamily f C ≤ 1 / (2 * (s : ℝ))
  · have hsm := semiSample_small_distance hC hk1 hkn hδ₀_pos (hδ₀ k (by omega) hkn)
      (generalQueryCount_ge C k δ₀) hsq f hdist
    have hmono : (s : ℝ) * ε / 8 ≤ (s : ℝ) * distToFamily f C / 8 := by nlinarith
    exact (min_le_left _ _).trans (hmono.trans hsm)
  · push Not at hdist
    -- Pick `kStar ≥ k` large enough that `γ / q^kStar ≤ η₀ / 2` (exists by Archimedean property!)
    set γ := max (40 * (Fintype.card F : ℝ) ^ r / c (1 / (8 * (s : ℝ))))
      (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (s : ℝ))
    have hη₀_pos : 0 < η₀ :=
      lt_min (by norm_num) (mul_pos hc_pos (lt_min (by norm_num) (by positivity)))
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (γ / (η₀ / 2))
    let kStar : ℕ := max k m₀
    have hkStar_big : γ / (Fintype.card F : ℝ) ^ kStar ≤ η₀ / 2 := by
      have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
      have hpow_ge : (m₀ : ℝ) < (Fintype.card F : ℝ) ^ kStar := by
        have h1 : (m₀ : ℝ) < (2 : ℝ) ^ m₀ := by
          have := Nat.lt_two_pow_self (n := m₀)
          exact_mod_cast this
        have h2 : (2 : ℝ) ^ m₀ ≤ (Fintype.card F : ℝ) ^ kStar :=
          (pow_le_pow_left₀ (by norm_num) hq2 m₀).trans
            (pow_le_pow_right₀ (by linarith) (le_max_right k m₀))
        linarith
      rw [div_le_iff₀ (card_field_pow_pos F kStar)]
      have h1 : γ < (m₀ : ℝ) * (η₀ / 2) := (div_lt_iff₀ (by positivity)).mp hm₀
      nlinarith
    have h18 : 1 / (8 * (s : ℝ)) ≤ 1 / (2 * (s : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hlarge := semiSample_large_distance_weak hC hk1 hrk (le_max_left k m₀) hkn hLT hδ₀_pos
      hδ₀ hsq h18s_lt hc_pos hkStar_big n hkn le_rfl f
      (by rw [restrictedFamily_self hC]; linarith)
    rw [restrictedFamily_self hC] at hlarge
    change η₀ / 2 + γ / (Fintype.card F : ℝ) ^ max n kStar ≤ semiSampleRejectProb C k s f at hlarge
    have hγ_nn : 0 ≤ γ / (Fintype.card F : ℝ) ^ max n kStar :=
      div_nonneg hγ_pos.le (card_field_pow_pos F _).le
    exact (min_le_right _ _).trans (by linarith)

end AppendixA

end Papers.arxiv_2605_22813
