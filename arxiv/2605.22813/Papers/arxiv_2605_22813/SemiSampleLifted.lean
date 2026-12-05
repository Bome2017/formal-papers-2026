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
public import Papers.arxiv_2605_22813.Prelims
public import Papers.arxiv_2605_22813.HyperplaneAgreementMain
public import Papers.arxiv_2605_22813.SemiSampleSmallDist
public import Papers.arxiv_2605_22813.SemiSampleGeneral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Sample-Based Testers for Lifted Affine-Invariant Codes (Section 5.2)

This module formalizes Section 5.2 (`main.tex:934-948, 1223-1276`) of `arXiv:2605.22813`:

## Main definitions

* `liftedQueryCount`: the query count $Q_k = \lceil 100 \ln |\mathcal{C}_k| / \delta_0 \rceil + 1$
  for lifted affine-invariant codes.

## Main results

* `liftedQueryCount_small`, `hyperplane_agreement_lifted`, and `semiSample_soundness_lifted`:
  **Lemma 5.8**, **Lemma 5.9**, and **Theorem 5.2** (`th: semi-sample lifted`).
* `counterexample_lifted_rate_only_k_one` and `exists_counterexample_lifted_rate_only_k_one`:
  compiling disproof showing why the rate-only threshold at `main.tex:937` (and `main.tex:1572`,
  `1602`) fails at $k = 1$ without the $q^{-\Theta(1)}$ margin used in the proof
  (`main.tex:1258, 1273`).
-/

public section

namespace Papers.arxiv_2605_22813

open Finset MvPolynomial

section SemiSampleLifted

variable {F : Type*} [Field F] [Fintype F]

/-- Query count $Q_k := \lceil 100 \ln |\mathcal{C}_k| / \delta_0 \rceil + 1$ for lifted
affine-invariant codes (`main.tex:941`). -/
@[expose] noncomputable def liftedQueryCount {t : ℕ} (C : Set ((Fin t → F) → F)) (k : ℕ) (δ₀ : ℝ) :
    ℕ :=
  Nat.ceil (100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀) + 1

omit [Fintype F] in
theorem liftedQueryCount_eq {t : ℕ} (C : Set ((Fin t → F) → F)) (k : ℕ) (δ₀ : ℝ) :
    liftedQueryCount C k δ₀ = Nat.ceil (100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀) + 1 :=
  rfl

omit [Fintype F] in
theorem liftedQueryCount_eq_generalQueryCount {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    {C : Set ((Fin t → F) → F)} (hC : IsAffineInvariant C) (δ₀ : ℝ) :
    liftedQueryCount C k δ₀ = generalQueryCount (liftedCode C n) k δ₀ := by
  rw [liftedQueryCount_eq, generalQueryCount_eq, restrictedFamily_liftedCode htk hkn hC]

omit [Fintype F] in
theorem liftedQueryCount_ge_log {t : ℕ} (C : Set ((Fin t → F) → F)) (k : ℕ) (δ₀ : ℝ) :
    100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀ ≤ (liftedQueryCount C k δ₀ : ℝ) := by
  unfold liftedQueryCount
  have h1 := Nat.le_ceil (100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀)
  push_cast; linarith

/-- **Lemma 5.8** (`lm: q_k small`, `main.tex:1226-1237`):
Under the rate assumption `log_q |C_k| / q^k ≤ δ₀ / (10^6 ln q)` and `k ≥ 11` (subsumed by
`k ≥ 20 t + 100` in `main.tex:1258`), `Q_k / q^k ≤ 1 / 500`. -/
theorem liftedQueryCount_small {t k : ℕ} (hk11 : 11 ≤ k) {C : Set ((Fin t → F) → F)}
    (hCk_ne : (liftedCode C k).Nonempty) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hrate : Real.logb (Fintype.card F : ℝ) ((liftedCode C k).ncard : ℝ) /
        (Fintype.card F : ℝ) ^ k ≤ δ₀ / (10 ^ 6 * Real.log (Fintype.card F : ℝ))) :
    (liftedQueryCount C k δ₀ : ℝ) / (Fintype.card F : ℝ) ^ k ≤ 1 / 500 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hqk_pos : 0 < q ^ k := pow_pos hqpos k
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log ((liftedCode C k).ncard : ℝ) := by
    have h1 : 1 ≤ (liftedCode C k).ncard :=
      Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hCk_ne).ne'
    exact Real.log_nonneg (by exact_mod_cast h1)
  have hlog_le : Real.log ((liftedCode C k).ncard : ℝ) / q ^ k ≤ δ₀ / 10 ^ 6 := by
    rw [Real.logb, div_div] at hrate
    have h1 := mul_le_mul_of_nonneg_right hrate hlogq_pos.le
    have hL : Real.log ((liftedCode C k).ncard : ℝ) / (Real.log q * q ^ k) * Real.log q =
        Real.log ((liftedCode C k).ncard : ℝ) / q ^ k := by field_simp
    have hR : δ₀ / (10 ^ 6 * Real.log q) * Real.log q = δ₀ / 10 ^ 6 := by field_simp
    linarith
  have h100_le : 100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀ / q ^ k ≤ 1 / 10000 := by
    have h1 : 100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀ / q ^ k =
        (100 / δ₀) * (Real.log ((liftedCode C k).ncard : ℝ) / q ^ k) := by ring
    rw [h1]
    calc
      (100 / δ₀) * (Real.log ((liftedCode C k).ncard : ℝ) / q ^ k)
        ≤ (100 / δ₀) * (δ₀ / 10 ^ 6) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 1 / 10000 := by field_simp; norm_num
  have hqk_ge : (2048 : ℝ) ≤ q ^ k := by
    calc (2048 : ℝ) = 2 ^ 11 := by norm_num
      _ ≤ q ^ 11 := pow_le_pow_left₀ (by norm_num) hq2 11
      _ ≤ q ^ k := pow_le_pow_right₀ (by linarith) hk11
  have hceil_lt : (liftedQueryCount C k δ₀ : ℝ) <
      100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀ + 2 := by
    unfold liftedQueryCount
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀ by
      positivity)
    push_cast; linarith
  have hdiv_lt : (liftedQueryCount C k δ₀ : ℝ) / q ^ k ≤
      100 * Real.log ((liftedCode C k).ncard : ℝ) / δ₀ / q ^ k + 2 / q ^ k := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hceil_lt.le hqk_pos.le
  have h2qk : 2 / q ^ k ≤ 2 / 2048 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqk_ge
  linarith

/-- **Lemma 5.9** (`lm: hyperplane affine lifted`, `main.tex:1238-1253`):
Hyperplane agreement specialized to lifted affine-invariant codes `liftedCode C n` given
Kaufman–Minzer local testability (`Theorem 2.5`) with soundness constant `cKM ≥ 0`. -/
theorem hyperplane_agreement_lifted {t k n : ℕ} {C : Set ((Fin t → F) → F)}
    (hC : IsAffineInvariant C) (htk : t ≤ k) (hkn : k ≤ n) (htn : t + 2 ≤ n)
    {cKM : ℝ}
    (hLT : IsLocallyTestableViaSubspaceTest (liftedCode C n) t
      (fun ε ↦ (Fintype.card F : ℝ) ^ (-cKM) * min 1 ((Fintype.card F : ℝ) ^ t * ε)))
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, t ≤ j → j ≤ n → δ₀ ≤ codeMinDist (liftedCode C j))
    (W : Finset (LinearSubspaceK F n (n - 1)))
    (hM : max (8 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (liftedQueryCount C k δ₀ : ℝ))
      (max (160 * (Fintype.card F : ℝ) ^ cKM * (liftedQueryCount C k δ₀ : ℝ))
        (20 * (Fintype.card F : ℝ) ^ (cKM + t))) ≤ (W.card : ℝ))
    (f : (Fin n → F) → F)
    (hclose : ∀ H ∈ W, IsClose (restrictLinear f H) (liftedCode C (n - 1))
      (1 / (8 * (liftedQueryCount C k δ₀ : ℝ)))) :
    IsClose f (liftedCode C n) (1 / (2 * (liftedQueryCount C k δ₀ : ℝ))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set Qk : ℕ := liftedQueryCount C k δ₀
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hQ_pos : (0 : ℝ) < (Qk : ℝ) := by unfold Qk liftedQueryCount; positivity
  have hCk_nt : (liftedCode C k).Nontrivial :=
    nontrivial_of_codeMinDist_pos (lt_of_lt_of_le hδ₀_pos (hδ₀ k htk hkn))
  have h18Q_lt : 1 / (8 * (Qk : ℝ)) < δ₀ / 6 := by
    have hcard_ge2 : 2 ≤ (liftedCode C k).ncard := (Set.one_lt_ncard (Set.toFinite _)).mpr hCk_nt
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((liftedCode C k).ncard : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h1
      exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hcard_ge2))
    have hQ50 : 50 / δ₀ ≤ (Qk : ℝ) :=
      (div_le_div_of_nonneg_right (by linarith) hδ₀_pos.le).trans (liftedQueryCount_ge_log C k δ₀)
    have hmul : 50 ≤ (Qk : ℝ) * δ₀ := (div_le_iff₀ hδ₀_pos).mp hQ50
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hM_eps : 10 ^ 5 * q ^ 4 / (1 / (8 * (Qk : ℝ))) ≤ (W.card : ℝ) := by
    have hrew : 10 ^ 5 * q ^ 4 / (1 / (8 * (Qk : ℝ))) = 8 * 10 ^ 5 * q ^ 4 * (Qk : ℝ) := by
      field_simp
    rw [hrew]; exact (le_max_left _ _).trans hM
  have hM_c : 20 * q ^ t / (W.card : ℝ) ≤
      q ^ (-cKM) * min 1 (q ^ t * (1 / (8 * (Qk : ℝ)))) := by
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hM
    rw [div_le_iff₀ hW_pos]
    have hcancel : q ^ (-cKM) * q ^ cKM = 1 := by
      rw [← Real.rpow_add hqpos, neg_add_cancel, Real.rpow_zero]
    by_cases hmin : q ^ t * (1 / (8 * (Qk : ℝ))) ≤ 1
    · rw [min_eq_right hmin]
      have hW1 : 160 * q ^ cKM * (Qk : ℝ) ≤ (W.card : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hM
      have h1 : q ^ (-cKM) * (q ^ t * (1 / (8 * (Qk : ℝ)))) * (160 * q ^ cKM * (Qk : ℝ)) =
          20 * q ^ t := by
        have hQne : (Qk : ℝ) ≠ 0 := ne_of_gt hQ_pos
        calc
          q ^ (-cKM) * (q ^ t * (1 / (8 * (Qk : ℝ)))) * (160 * q ^ cKM * (Qk : ℝ))
            = (q ^ (-cKM) * q ^ cKM) * (160 * (Qk : ℝ) / (8 * (Qk : ℝ))) * q ^ t := by ring
          _ = 1 * 20 * q ^ t := by rw [hcancel]; field_simp; ring
          _ = 20 * q ^ t := by ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hW1 (by positivity)
    · push Not at hmin
      rw [min_eq_left hmin.le, mul_one]
      have hW2 : 20 * q ^ (cKM + (t : ℝ)) ≤ (W.card : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hM
      have h1 : q ^ (-cKM) * (20 * q ^ (cKM + (t : ℝ))) = 20 * q ^ t := by
        rw [show q ^ (-cKM) * (20 * q ^ (cKM + (t : ℝ))) =
            20 * (q ^ (-cKM) * q ^ (cKM + (t : ℝ))) by ring,
          ← Real.rpow_add hqpos, show -cKM + (cKM + (t : ℝ)) = (t : ℝ) by ring, Real.rpow_natCast]
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hW2 (by positivity)
  have hagree := hyperplane_agreement_lemma (liftedCode_isAffineInvariant (htk.trans hkn) hC)
    htn hLT (fun j htj hjn ↦ by rw [restrictedFamily_liftedCode htj hjn hC]; exact hδ₀ j htj hjn)
    (by positivity) h18Q_lt W hM_eps hM_c f (fun H hH ↦ by
      rw [restrictedFamily_liftedCode (by omega) (by omega) hC]; exact hclose H hH)
  have h4 : 4 * (1 / (8 * (Qk : ℝ))) = 1 / (2 * (Qk : ℝ)) := by field_simp; ring
  rwa [h4] at hagree

/-- **Theorem 5.2** (`th: semi-sample lifted`, `main.tex:934-948, 1257-1276`):
Semi-sample-based tester for a lifted affine-invariant code $\mathcal{C}_n = \mathcal{C}^{t \nearrow
n}$,
under the proof's quantitative parameter margin (`γ ≤ q^k / 1000`, `main.tex:1258, 1273`) and
Kaufman–Minzer local testability (`Theorem 2.5`) with soundness constant `cKM ≥ 0`. -/
theorem semiSample_soundness_lifted {t k n : ℕ} {C : Set ((Fin t → F) → F)}
    (hC : IsAffineInvariant C) (htk : t + 1 ≤ k) (hkn : k ≤ n)
    {cKM : ℝ}
    (hLT : ∀ m, k < m → m ≤ n →
      IsLocallyTestableViaSubspaceTest (liftedCode C m) t
        (fun ε ↦ (Fintype.card F : ℝ) ^ (-cKM) * min 1 ((Fintype.card F : ℝ) ^ t * ε)))
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j, t ≤ j → j ≤ n → δ₀ ≤ codeMinDist (liftedCode C j))
    (hγ_small :
      let Qk := liftedQueryCount C k δ₀
      let γ := max (16 * 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 * (Qk : ℝ))
        (max (320 * (Fintype.card F : ℝ) ^ cKM * (Qk : ℝ))
          (40 * (Fintype.card F : ℝ) ^ (cKM + t)))
      γ ≤ (Fintype.card F : ℝ) ^ k / 1000) :
    let Qk := liftedQueryCount C k δ₀
    (∀ f ∈ liftedCode C n, semiSampleRejectProb (liftedCode C n) k Qk f = 0) ∧
    (∀ (f : (Fin n → F) → F) (ε : ℝ), IsFar f (liftedCode C n) ε →
      min ((Qk : ℝ) * ε / 8) (1 / 128 : ℝ) ≤ semiSampleRejectProb (liftedCode C n) k Qk f) := by
  intro Qk
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hQ_pos : (0 : ℝ) < (Qk : ℝ) := by unfold Qk liftedQueryCount; positivity
  have hQk_eq : Qk = generalQueryCount (liftedCode C n) k δ₀ :=
    liftedQueryCount_eq_generalQueryCount (by omega) hkn hC δ₀
  have hCk_nt : (liftedCode C k).Nontrivial :=
    nontrivial_of_codeMinDist_pos (lt_of_lt_of_le hδ₀_pos (hδ₀ k (by omega) hkn))
  have h18Q_lt : 1 / (8 * (generalQueryCount (liftedCode C n) k δ₀ : ℝ)) < δ₀ / 6 := by
    rw [← hQk_eq]
    have hcard_ge2 : 2 ≤ (liftedCode C k).ncard := (Set.one_lt_ncard (Set.toFinite _)).mpr hCk_nt
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((liftedCode C k).ncard : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h1
      exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hcard_ge2))
    have hQ50 : 50 / δ₀ ≤ (Qk : ℝ) :=
      (div_le_div_of_nonneg_right (by linarith) hδ₀_pos.le).trans (liftedQueryCount_ge_log C k δ₀)
    have hmul : 50 ≤ (Qk : ℝ) * δ₀ := (div_le_iff₀ hδ₀_pos).mp hQ50
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let c : ℝ → ℝ := fun ε ↦ q ^ (-cKM) * min 1 (q ^ t * ε)
  have hc_pos : 0 < c (1 / (8 * (Qk : ℝ))) :=
    mul_pos (Real.rpow_pos_of_pos hqpos _) (lt_min (by norm_num) (by positivity))
  have h40_le : 40 * q ^ t / c (1 / (8 * (Qk : ℝ))) ≤
      max (320 * q ^ cKM * (Qk : ℝ)) (40 * q ^ (cKM + (t : ℝ))) := by
    rw [div_le_iff₀ hc_pos]
    have hcancel : q ^ (-cKM) * q ^ cKM = 1 := by
      rw [← Real.rpow_add hqpos, neg_add_cancel, Real.rpow_zero]
    by_cases hmin : q ^ t * (1 / (8 * (Qk : ℝ))) ≤ 1
    · have hc_eq : c (1 / (8 * (Qk : ℝ))) = q ^ (-cKM) * (q ^ t * (1 / (8 * (Qk : ℝ)))) := by
        simp only [c, min_eq_right hmin]
      rw [hc_eq]
      have h1 : 320 * q ^ cKM * (Qk : ℝ) * (q ^ (-cKM) * (q ^ t * (1 / (8 * (Qk : ℝ))))) =
          40 * q ^ t := by
        have hQne : (Qk : ℝ) ≠ 0 := ne_of_gt hQ_pos
        calc
          320 * q ^ cKM * (Qk : ℝ) * (q ^ (-cKM) * (q ^ t * (1 / (8 * (Qk : ℝ)))))
            = (q ^ (-cKM) * q ^ cKM) * (320 * (Qk : ℝ) / (8 * (Qk : ℝ))) * q ^ t := by ring
          _ = 1 * 40 * q ^ t := by rw [hcancel]; field_simp; ring
          _ = 40 * q ^ t := by ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hmin
      have hc_eq : c (1 / (8 * (Qk : ℝ))) = q ^ (-cKM) := by
        simp only [c, min_eq_left hmin.le, mul_one]
      rw [hc_eq]
      have h1 : 40 * q ^ (cKM + (t : ℝ)) * q ^ (-cKM) = 40 * q ^ t := by
        rw [show 40 * q ^ (cKM + (t : ℝ)) * q ^ (-cKM) =
            40 * (q ^ (cKM + (t : ℝ)) * q ^ (-cKM)) by ring,
          ← Real.rpow_add hqpos, show cKM + (t : ℝ) + -cKM = (t : ℝ) by ring, Real.rpow_natCast]
      rw [← h1]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hγ_gen :
      max (40 * q ^ t / c (1 / (8 * (generalQueryCount (liftedCode C n) k δ₀ : ℝ))))
        (16 * 10 ^ 5 * q ^ 4 * (generalQueryCount (liftedCode C n) k δ₀ : ℝ)) ≤
      q ^ k / 1000 ∧ 0 < c (1 / (8 * (generalQueryCount (liftedCode C n) k δ₀ : ℝ))) := by
    rw [← hQk_eq]
    refine ⟨max_le (h40_le.trans ((le_max_right _ _).trans hγ_small))
      ((le_max_left _ _).trans hγ_small), hc_pos⟩
  have hgen := semiSample_soundness_general (liftedCode_isAffineInvariant (by omega) hC)
    (by omega : 1 ≤ k) hkn htk (c := c)
    (fun m hkm hmn ↦ by rw [restrictedFamily_liftedCode (by omega) hmn hC]; exact hLT m hkm hmn)
    hδ₀_pos (fun j htj hjn ↦ by rw [restrictedFamily_liftedCode htj hjn hC]; exact hδ₀ j htj hjn)
    hγ_gen h18Q_lt
  rw [← hQk_eq] at hgen
  refine ⟨hgen.1, fun f ε hfar ↦ ?_⟩
  rw [min_comm]
  exact hgen.2 f ε hfar

end SemiSampleLifted

section FormalizationNoteWitness

/-- **Case-1 Disproof Witness for the Literal Rate-Only Threshold at `k = 1`**
(`main.tex:937` in Theorem 5.2 and `main.tex:1572, 1602` in Appendix A):
Over any finite field `F` with `10 ^ 12 ≤ Fintype.card F` (which exists unconditionally, e.g.,
`ZMod p` for a prime `p ≥ 10 ^ 12`), taking `t = 1`, `k = 1`, `n = 2`, and `C = rmCode F 0 1`
(the constant functions on `F^1`), the lift `liftedCode C 2` is the constant code on `F^2`, has
minimum distance `δ₀ = 1` at all dimensions `1 ≤ j ≤ 2`, satisfies both the literal rate threshold
`log_q |C_1| / q^1 ≤ δ₀ / (10^6 log q)` (`main.tex:937`) and `Q_1 / q^1 ≤ 1 / 100`
(`main.tex:1572`), yet the indicator `f` of the punctured first coordinate axis `F^* × {0}` has
`ε := distToFamily f (liftedCode C 2) = (q - 1) / q^2 ≤ 1 / (2 * Q_1)` and strictly violates
`min (Q_1 * ε / 8) (1 / 128) ≤ semiSampleRejectProb (liftedCode C 2) 1 Q_1 f`. -/
theorem counterexample_lifted_rate_only_k_one (F : Type*) [Field F] [Fintype F]
    (hq12 : 10 ^ 12 ≤ Fintype.card F) :
    let C : Set ((Fin 1 → F) → F) := rmCode F 0 1
    let Q₁ : ℕ := liftedQueryCount C 1 1
    IsAffineInvariant C ∧
    (∀ j, 1 ≤ j → j ≤ 2 → codeMinDist (liftedCode C j) = 1) ∧
    Real.logb (Fintype.card F : ℝ) ((liftedCode C 1).ncard : ℝ) / (Fintype.card F : ℝ) ^ 1 ≤
      1 / (10 ^ 6 * Real.log (Fintype.card F : ℝ)) ∧
    (Q₁ : ℝ) / (Fintype.card F : ℝ) ^ 1 ≤ 1 / 100 ∧
    ∃ f : (Fin 2 → F) → F,
      distToFamily f (liftedCode C 2) = ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2 ∧
      distToFamily f (liftedCode C 2) ≤ 1 / (2 * (Q₁ : ℝ)) ∧
      semiSampleRejectProb (liftedCode C 2) 1 Q₁ f <
        min ((Q₁ : ℝ) * distToFamily f (liftedCode C 2) / 8) (1 / 128 : ℝ) := by
  classical
  intro C Q₁
  set q : ℝ := (Fintype.card F : ℝ)
  have hq12R : (10 ^ 12 : ℝ) ≤ q := by
    change (10 ^ 12 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast hq12
  have hqpos : 0 < q := by linarith
  have hq2 : (2 : ℝ) ≤ q := by linarith
  have hC_aff : IsAffineInvariant C := rmCode_isAffineInvariant 1 0
  -- Characterize `rmCode F 0 m` as constant functions
  have hrm0_iff : ∀ (m : ℕ) (g : (Fin m → F) → F), g ∈ rmCode F 0 m ↔ ∃ c : F, g = fun _ ↦ c := by
    intro m g
    constructor
    · intro hg
      obtain ⟨P, hPdeg, rfl⟩ := Cslib.Code.mem_reedMuller.mp hg
      refine ⟨P.coeff 0, funext fun x ↦ ?_⟩
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hPdeg)]
      simp
    · rintro ⟨c, rfl⟩
      exact Cslib.Code.mem_reedMuller.mpr ⟨MvPolynomial.C c, by simp, funext fun _ ↦ by simp⟩
  -- Characterize `liftedCode C m` for `m ≥ 1` as constant functions (`rmCode F 0 m`)
  have hlift_eq : ∀ {m : ℕ}, 1 ≤ m → liftedCode C m = rmCode F 0 m := by
    intro m hm
    ext g
    rw [mem_liftedCode_iff, hrm0_iff]
    constructor
    · intro hg
      refine ⟨g 0, funext fun x ↦ ?_⟩
      by_cases hx : x = 0
      · subst hx; rfl
      · let T : (Fin 1 → F) →ᵃ[F] (Fin m → F) :=
          { toFun := fun z ↦ z 0 • x
            linear := { toFun := fun z ↦ z 0 • x
                        map_add' := fun a b ↦ by simp [add_smul]
                        map_smul' := fun r a ↦ by simp [mul_smul] }
            map_vadd' := fun p v ↦ by simp [vadd_eq_add, add_smul] }
        have hT_inj : Function.Injective T := fun a b hab ↦ by
          ext i; fin_cases i
          have hsub : (a 0 - b 0) • x = 0 := by
            rw [sub_smul, sub_eq_zero]; exact hab
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx)
        obtain ⟨c, hc⟩ := (hrm0_iff 1 (g ∘ T)).mp (hg T hT_inj)
        have h0 := congrFun hc (fun _ ↦ 0)
        have h1 := congrFun hc (fun _ ↦ 1)
        simp only [Function.comp_apply, T, AffineMap.coe_mk, zero_smul, one_smul] at h0 h1
        exact h1.trans h0.symm
    · rintro ⟨c, rfl⟩ T _
      exact (hrm0_iff 1 _).mpr ⟨c, rfl⟩
  -- Minimum distance of `rmCode F 0 m` (`m ≥ 1`) is `1`
  have hmd1 : ∀ j, 1 ≤ j → j ≤ 2 → codeMinDist (liftedCode C j) = 1 := fun j hj _ ↦ by
    rw [hlift_eq hj]
    have hnt : (rmCode F 0 j).Nontrivial := by
      refine ⟨fun _ ↦ 0, (hrm0_iff j _).mpr ⟨0, rfl⟩, fun _ ↦ 1, (hrm0_iff j _).mpr ⟨1, rfl⟩, ?_⟩
      intro h; exact zero_ne_one (congrFun h 0)
    refine le_antisymm (codeMinDist_le_one hnt) ?_
    have h1 := rmCode_minDist_ge (F := F) j 0
    simpa using h1
  -- `|liftedCode C 1| = q`
  have hcard1 : (liftedCode C 1).ncard = Fintype.card F := by
    rw [hlift_eq le_rfl]
    have heq : rmCode F 0 1 = Set.range (fun (c : F) (_ : Fin 1 → F) ↦ c) := by
      ext g; rw [hrm0_iff]; exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
    rw [heq, Set.ncard_range_of_injective (fun a b h ↦ congrFun h 0), Nat.card_eq_fintype_card]
  -- Elementary bound `Real.log q ≤ 4 * q ^ (1 / 4)`
  have hlog_ub : Real.log q ≤ 4 * q ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (q ^ (1 / 4 : ℝ)) ≤ q ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hqpos _)
    rw [Real.log_rpow hqpos] at h1
    linarith
  have hq34_ge : (10 ^ 9 : ℝ) ≤ q ^ (3 / 4 : ℝ) := by
    have h1 : ((10 ^ 12 : ℝ)) ^ (3 / 4 : ℝ) ≤ q ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hq12R (by norm_num)
    have h2 : ((10 ^ 12 : ℝ)) ^ (3 / 4 : ℝ) = 10 ^ 9 := by
      rw [show (10 ^ 12 : ℝ) = (10 : ℝ) ^ ((12 : ℕ) : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show ((12 : ℕ) : ℝ) * (3 / 4) = ((9 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have h106_log : 10 ^ 6 * Real.log q ≤ q := by
    have hprod : q ^ (1 / 4 : ℝ) * q ^ (3 / 4 : ℝ) = q := by
      rw [← Real.rpow_add hqpos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hqpos (1 / 4 : ℝ)]
  have hrate : Real.logb q ((liftedCode C 1).ncard : ℝ) / q ^ 1 ≤ 1 / (10 ^ 6 * Real.log q) := by
    rw [hcard1, pow_one, Real.logb_self_eq_one (by linarith : (1 : ℝ) < q)]
    exact one_div_le_one_div_of_le (by positivity) h106_log
  -- Bounds on `Q₁`: `1950 ≤ Q₁` and `Q₁ ≤ 400 * q ^ (1 / 4) + 2 ≤ q / 100`
  have hQ1_ge : (1950 : ℝ) ≤ (Q₁ : ℝ) := by
    have hq_239 : (2 : ℝ) ^ 39 ≤ q := by linarith [show (2 : ℝ) ^ 39 = 549755813888 by norm_num]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this; exact this
    have hlogq_ge : (19.5 : ℝ) ≤ Real.log q := by
      calc (19.5 : ℝ) = 39 * (1 / 2) := by norm_num
        _ ≤ 39 * Real.log 2 := by linarith
        _ = Real.log ((2 : ℝ) ^ 39) := (Real.log_pow 2 39).symm
        _ ≤ Real.log q := Real.log_le_log (by positivity) hq_239
    have h1 : 100 * Real.log q ≤ (Q₁ : ℝ) := by
      have := liftedQueryCount_ge_log C 1 1
      rw [hcard1, div_one] at this; exact this
    linarith
  have hQ1_le : (Q₁ : ℝ) ≤ 400 * q ^ (1 / 4 : ℝ) + 2 := by
    have hceil : (Q₁ : ℝ) < 100 * Real.log q + 2 := by
      unfold Q₁ liftedQueryCount
      rw [hcard1, div_one]
      have := Nat.ceil_lt_add_one (show 0 ≤ 100 * Real.log q by positivity)
      push_cast; linarith
    linarith
  have hQ1_div_q : (Q₁ : ℝ) / q ^ 1 ≤ 1 / 100 := by
    rw [pow_one, div_le_iff₀ hqpos]
    have hprod : q ^ (1 / 4 : ℝ) * q ^ (3 / 4 : ℝ) = q := by
      rw [← Real.rpow_add hqpos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hqpos (1 / 4 : ℝ)]
  -- Counterexample function `f = 1_{F^* × {0}}`
  let f : (Fin 2 → F) → F := fun x ↦ if x 0 ≠ 0 ∧ x 1 = 0 then 1 else 0
  have hf_dist : distToFamily f (liftedCode C 2) = (q - 1) / q ^ 2 := by
    rw [hlift_eq (by omega)]
    have hcard_supp : (Finset.univ.filter fun x : Fin 2 → F ↦ x 0 ≠ 0 ∧ x 1 = 0).card =
        Fintype.card F - 1 := by
      refine Finset.card_bij (fun x _ ↦ x 0)
        (fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ _⟩)
        (fun x hx y hy h ↦ by
          ext i; fin_cases i
          · exact h
          · exact (Finset.mem_filter.mp hx).2.2.trans (Finset.mem_filter.mp hy).2.2.symm)
        (fun a ha ↦ ⟨![a, 0], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_erase.mp ha).1, rfl⟩, rfl⟩) |>.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hdist0 : relHammingDist f (fun _ ↦ 0) = (q - 1) / q ^ 2 := by
      rw [relHammingDist_eq_div]
      have hhd : hammingDist f (fun _ ↦ 0) = Fintype.card F - 1 := by
        have heq : (Finset.univ.filter fun x : Fin 2 → F ↦ f x ≠ 0) =
            Finset.univ.filter fun x : Fin 2 → F ↦ x 0 ≠ 0 ∧ x 1 = 0 := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs with h <;> simp [h]
        change (Finset.univ.filter fun x : Fin 2 → F ↦ f x ≠ 0).card = _
        rw [heq, hcard_supp]
      rw [hhd, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    refine le_antisymm ?_ ?_
    · rw [← hdist0]
      exact distToFamily_le ((hrm0_iff 2 _).mpr ⟨0, rfl⟩)
    · rw [le_distToFamily_iff ⟨fun _ ↦ 0, (hrm0_iff 2 _).mpr ⟨0, rfl⟩⟩]
      intro g hg
      obtain ⟨c, rfl⟩ := (hrm0_iff 2 g).mp hg
      by_cases hc0 : c = 0
      · subst hc0; exact le_of_eq hdist0.symm
      · rw [relHammingDist_eq_div]
        have hsub : (Finset.univ.filter fun x : Fin 2 → F ↦ ¬ (x 0 ≠ 0 ∧ x 1 = 0)) ⊆
            Finset.univ.filter fun x : Fin 2 → F ↦ f x ≠ c := by
          intro x hx
          have hnot := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp [f, hnot, Ne.symm hc0]
        have hcompl := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 2 → F))) (p := fun x : Fin 2 → F ↦ x 0 ≠ 0 ∧ x 1 = 0)
        rw [hcard_supp, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcompl
        have hhd_ge : Fintype.card F ^ 2 - (Fintype.card F - 1) ≤ hammingDist f (fun _ ↦ c) := by
          have := Finset.card_le_card hsub; change _ ≤ (Finset.univ.filter fun x ↦ f x ≠ c).card
          omega
        have hle_nat : Fintype.card F - 1 ≤ Fintype.card F ^ 2 - (Fintype.card F - 1) := by
          have : 2 * Fintype.card F ≤ Fintype.card F ^ 2 := by nlinarith
          omega
        have hcast : (q - 1) ≤ (hammingDist f (fun _ ↦ c) : ℝ) := by
          have h1 : (Fintype.card F - 1 : ℕ) ≤ hammingDist f (fun _ ↦ c) := hle_nat.trans hhd_ge
          have h2 : ((Fintype.card F - 1 : ℕ) : ℝ) ≤ (hammingDist f (fun _ ↦ c) : ℝ) := by
            exact_mod_cast h1
          rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one] at h2
        exact div_le_div_of_nonneg_right hcast (by positivity)
  -- `semiSampleRejectProb (liftedCode C 2) 1 Q₁ f ≤ 1 / (q + 1)`
  have hrej_le : semiSampleRejectProb (liftedCode C 2) 1 Q₁ f ≤ 1 / (q + 1) := by
    rw [semiSampleRejectProb_eq_div]
    let _ : Fintype (LinearSubspaceK F 2 1) := fintypeLinearSubspaceK F 2 1
    let A₀ : LinearSubspaceK F 2 1 :=
      ⟨Submodule.span F {![(1 : F), 0]}, by
        have hne : (![(1 : F), 0] : Fin 2 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
        exact finrank_span_singleton hne⟩
    have hzero_other : ∀ A : LinearSubspaceK F 2 1, A ≠ A₀ →
        sampleBasedRejectProb (restrictedFamily (liftedCode C 2) 1) Q₁ (restrictLinear f A) =
          0 := by
      intro A hne
      rw [restrictedFamily_liftedCode le_rfl (by omega) hC_aff, hlift_eq le_rfl]
      refine sampleBasedRejectProb_eq_zero_of_mem Q₁ ?_
      refine (hrm0_iff 1 _).mpr ⟨0, funext fun z ↦ ?_⟩
      rw [restrictLinear_apply]
      have hmem : linearEmbed A z ∈ A.1 := by rw [linearEmbed_apply]; exact (linearParam A z).2
      simp only [f]
      have hnot : ¬ (linearEmbed A z 0 ≠ 0 ∧ linearEmbed A z 1 = 0) := by
        rintro ⟨h0, h1⟩
        apply hne
        apply Subtype.ext
        have hle : A₀.1 ≤ A.1 := by
          rw [Submodule.span_singleton_le_iff_mem]
          have hvec : ![(1 : F), 0] = (linearEmbed A z 0)⁻¹ • linearEmbed A z := by
            ext i; fin_cases i
            · simp [inv_mul_cancel₀ h0]
            · simp [h1]
          rw [hvec]; exact A.1.smul_mem _ hmem
        exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [A₀.2, A.2])).symm
      simp [hnot]
    have hsum_le : ∑ A : LinearSubspaceK F 2 1,
        sampleBasedRejectProb (restrictedFamily (liftedCode C 2) 1) Q₁ (restrictLinear f A) ≤
          1 := by
      rw [Finset.sum_eq_single A₀ (fun A _ hne ↦ hzero_other A hne)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact sampleBasedRejectProb_le_one _ _ _
    have hcard_lines : (Fintype.card (LinearSubspaceK F 2 1) : ℝ) = q + 1 := by
      have h := card_hyperplanes F (n := 2) (by omega)
      have hsub : 2 - 1 = 1 := rfl
      rw [hsub] at h
      change (Fintype.card (LinearSubspaceK F 2 1) : ℝ) = (q ^ 2 - 1) / (q - 1) at h
      rw [h]
      have hq1 : q - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hcard_lines]
    exact div_le_div_of_nonneg_right hsum_le (by linarith)
  refine ⟨hC_aff, hmd1, hrate, hQ1_div_q, f, hf_dist, ?_, ?_⟩
  · rw [hf_dist]
    have hQ1_q : (Q₁ : ℝ) ≤ q / 100 := by
      have h1 := hQ1_div_q
      rw [pow_one, div_le_iff₀ hqpos] at h1
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [hf_dist]
    refine lt_of_le_of_lt hrej_le (lt_min ?_ ?_)
    · rw [mul_div_assoc', div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hq1_mul : (Q₁ : ℝ) * (q - 1) * (q + 1) = (Q₁ : ℝ) * (q ^ 2 - 1) := by ring
      rw [hq1_mul]
      have hq2_ge : (2 : ℝ) ≤ q ^ 2 := by nlinarith
      have hmul : (1950 : ℝ) * (q ^ 2 - 1) ≤ (Q₁ : ℝ) * (q ^ 2 - 1) :=
        mul_le_mul_of_nonneg_right hQ1_ge (by linarith)
      linarith
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith

/-- Unconditional existence of a finite field `F` with `10 ^ 12 ≤ Fintype.card F` inhabiting
`counterexample_lifted_rate_only_k_one`. -/
theorem exists_counterexample_lifted_rate_only_k_one :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      10 ^ 12 ≤ Fintype.card (ZMod p) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (10 ^ 12)
  have _ : NeZero p := ⟨hp_prime.ne_zero⟩
  exact ⟨p, ⟨hp_prime⟩, by rwa [ZMod.card p]⟩

end FormalizationNoteWitness

end Papers.arxiv_2605_22813
