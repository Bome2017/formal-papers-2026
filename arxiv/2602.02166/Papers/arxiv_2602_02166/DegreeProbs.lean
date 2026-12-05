module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.DegreeProbs.FactOne
public import Papers.arxiv_2602_02166.DegreeProbs.Products

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Asymptotic Degree-Community Probabilities (`Lemma AB+`)

This module formalizes `Lemma AB+` from Section 3.1 of Mindaugas Bloznelis, *On the strength of
connectedness of unions of random graphs* (`arXiv:2602.02166`), and re-exports the supporting
elementary symmetric bounds (`FactOne`) and product approximations (`Products`).

## Main declarations

* **Lower bounds and growth rates**: `pos_liminf_kappaVal_of_kappaDegVal`,
  `tendsto_div_atTop_of_isBigO_mul_log`.
* **Asymptotic degree-community probabilities**: `tendsto_probReal_activeCommCount_eq_of_div_atTop`,
  `tendsto_probReal_activeCommCount_eq_le_one`, `tendsto_probReal_activeCommCount_eq_of_liminf_pos`,
  `tendsto_probReal_activeCommCount_eq`, `tendsto_probReal_minDegActiveCommCount_eq_of_div_atTop`,
  `tendsto_probReal_minDegActiveCommCount_eq_le_one`,
  `tendsto_probReal_minDegActiveCommCount_eq_of_liminf_pos`,
  `tendsto_probReal_minDegActiveCommCount_eq`,
  `tendsto_probReal_pair_minDegActiveCommCount_eq_of_div_atTop`,
  `tendsto_probReal_pair_minDegActiveCommCount_eq`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 3.1 (`Lemma \ref{AB+}`, `\ref{2025-09-04}`, `\ref{2025-06-21_6+r+r}`,
  `\ref{2025-6-21_9+r}`): `tendsto_probReal_activeCommCount_eq`,
  `tendsto_probReal_minDegActiveCommCount_eq`, `tendsto_probReal_pair_minDegActiveCommCount_eq`,
  and their `_of_div_atTop` generalizations.

## Formalization Notes

In `Lemma \ref{AB+}`, equations `(2025-09-04)` and `(2025-06-21_6+r+r)` for `k ≥ 2` omit the
lower-rate assumptions `0 < liminf κ` and `0 < liminf κ_a`, respectively; counterexamples at `k = 2`
are formalized in `DegreeProbs.Counterexamples`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 5. Asymptotic Degree-Community Probabilities (`Lemma AB+`) -/

section LemmaABPlus

private lemma exists_pos_eventually_gt_of_pos_liminf {f : ℕ → ℝ} (hf_nn : ∀ N, 0 ≤ f N)
    (hlim : 0 < Filter.liminf f atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c < f N :=
  ⟨Filter.liminf f atTop / 2, half_pos hlim,
    Filter.eventually_lt_of_lt_liminf (half_lt_self hlim)
      ⟨0, eventually_map.mpr (Eventually.of_forall hf_nn)⟩⟩

private lemma isBoundedUnder_kappaVal_of_secondMomentVal {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    IsBoundedUnder (· ≤ ·) atTop (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) := by
  obtain ⟨C, hC⟩ := hX2
  refine ⟨Real.sqrt (max C 0), eventually_map.mpr ((eventually_map.mp hC).mono fun N hN ↦ ?_)⟩
  exact (kappaVal_le_sqrt_secondMomentVal (hG N)).trans
    (Real.sqrt_le_sqrt (hN.trans (le_max_left _ _)))

/-- For `1 ≤ a`, if `0 < liminf κ_a` and `E[X_{i_*}^2]` is bounded above, then `0 < liminf κ`. -/
theorem pos_liminf_kappaVal_of_kappaDegVal {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hG : ∀ N i, AEMeasurable (G N i) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop) :
    0 < Filter.liminf (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) atTop := by
  obtain ⟨c, hc, hEv⟩ := exists_pos_eventually_gt_of_pos_liminf
    (fun N ↦ kappaDegVal_nonneg (n N) (m N) (P N) (G N) a) hκa
  have hle : ∀ᶠ N in atTop, c ≤ kappaVal (n N) (m N) (P N) (G N) :=
    hEv.mono fun N hN ↦ hN.le.trans (kappaDegVal_le_kappaVal ha (hG N))
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) :=
    isBoundedUnder_kappaVal_of_secondMomentVal hG hX2
  exact hc.trans_le (Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hle)

/-- From `n → ∞` and `n * log n = O(m)`, both `m / n → ∞` and `m → ∞`. -/
theorem tendsto_div_atTop_of_isBigO_mul_log {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ))) :
    Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop ∧
      Tendsto (fun N ↦ (m N : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hn_log : Tendsto (fun N ↦ (n N : ℝ) * Real.log (n N)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_atTop₀ hlog
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hm_lower
  have hCpos : 0 < C := by
    obtain ⟨N, h1, h2⟩ := ((hn_log.eventually_ge_atTop 1).and hC).exists
    have hnorm : 1 ≤ ‖(n N : ℝ) * Real.log (n N)‖ := h1.trans (Real.le_norm_self _)
    by_contra hle; push Not at hle
    have : C * ‖(m N : ℝ)‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _)
    linarith
  have hdiv_ge : ∀ᶠ N in atTop, Real.log (n N) / C ≤ (m N : ℝ) / (n N : ℝ) := by
    filter_upwards [hC, hn.eventually_ge_atTop 2] with N hN hNn
    have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
    have hlog_nn : 0 ≤ Real.log (n N) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n N))
    have h1 : (n N : ℝ) * Real.log (n N) ≤ C * (m N : ℝ) := by
      simpa [Real.norm_of_nonneg (mul_nonneg hn_pos.le hlog_nn),
        Real.norm_of_nonneg (Nat.cast_nonneg (m N))] using hN
    rw [div_le_div_iff₀ hCpos hn_pos]; nlinarith
  have hdiv : Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hdiv_ge (hlog.atTop_div_const hCpos)
  have hm_atTop : Tendsto (fun N ↦ (m N : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hdiv
    filter_upwards [hn.eventually_ge_atTop 1] with N hNn
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hNn)
  exact ⟨hdiv, hm_atTop⟩

private lemma tendsto_sum_powersetCard_prod_div_pow {m : ℕ → ℕ}
    (a : ∀ N, Fin (m N) → ℝ) (L : ℕ → ℝ) (b : ℕ)
    (ha_nn : ∀ᶠ N in atTop, ∀ i, 0 ≤ a N i)
    (hL_pos : ∀ᶠ N in atTop, 0 < L N)
    (hsum_ratio : Tendsto (fun N ↦ (∑ i : Fin (m N), a N i) / L N) atTop (𝓝 1))
    (hsq_ratio : b ≤ 1 ∨
      Tendsto (fun N ↦ (∑ i : Fin (m N), a N i ^ 2) / (∑ i : Fin (m N), a N i) ^ 2)
        atTop (𝓝 0)) :
    Tendsto (fun N ↦
        (∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard b, ∏ i ∈ B, a N i) /
          (L N ^ b / (b.factorial : ℝ))) atTop (𝓝 1) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, tendsto_const_nhds]
  · rcases eq_or_ne b 1 with rfl | hb1
    · refine hsum_ratio.congr' (Eventually.of_forall fun N ↦ ?_)
      simp [Finset.powersetCard_one]
    · have hb2 : 2 ≤ b := by omega
      have hsq : Tendsto (fun N ↦ (∑ i : Fin (m N), a N i ^ 2) / (∑ i : Fin (m N), a N i) ^ 2)
          atTop (𝓝 0) := hsq_ratio.resolve_left (by omega)
      have hsum_pos : ∀ᶠ N in atTop, 0 < ∑ i : Fin (m N), a N i := by
        filter_upwards [hsum_ratio.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
          hL_pos] with N hrat hL
        exact (div_pos_iff_of_pos_right hL).mp hrat
      let c : ℝ := (b : ℝ) * ((b : ℝ) - 1) / 2
      have hmid : Tendsto (fun N ↦
          ((b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard b,
            ∏ i ∈ B, a N i) / (∑ i : Fin (m N), a N i) ^ b) atTop (𝓝 1) := by
        have hlow_lim : Tendsto (fun N ↦ 1 - c * ((∑ i : Fin (m N), a N i ^ 2) /
            (∑ i : Fin (m N), a N i) ^ 2)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (hsq.const_mul c)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
        · filter_upwards [ha_nn, hsum_pos] with N hNn hS
          have hge := sum_powersetCard_prod_ge hb2 hNn
          have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := by positivity
          have hS_pos : 0 < (∑ i : Fin (m N), a N i) ^ b := pow_pos hS b
          have hmul : (∑ i : Fin (m N), a N i) ^ b -
              c * (∑ i : Fin (m N), a N i ^ 2) * (∑ i : Fin (m N), a N i) ^ (b - 2) ≤
              (b.factorial : ℝ) *
                ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard b, ∏ i ∈ B, a N i := by
            have hge' := mul_le_mul_of_nonneg_left hge hfac_pos.le
            refine le_trans (le_of_eq ?_) hge'
            dsimp only [c]; field_simp [hfac_pos.ne']
          have hpow : (∑ i : Fin (m N), a N i) ^ b =
              (∑ i : Fin (m N), a N i) ^ 2 * (∑ i : Fin (m N), a N i) ^ (b - 2) := by
            rw [← pow_add, show 2 + (b - 2) = b by omega]
          rw [le_div_iff₀ hS_pos, sub_mul, one_mul]
          refine (le_of_eq ?_).trans hmul
          rw [hpow]; field_simp [hS.ne']
        · filter_upwards [ha_nn, hsum_pos] with N hNn hS
          exact (div_le_one (pow_pos hS b)).mpr (factorial_mul_sum_powersetCard_prod_le _ b hNn)
      have hpow_lim : Tendsto (fun N ↦ ((∑ i : Fin (m N), a N i) / L N) ^ b) atTop (𝓝 1) := by
        simpa using hsum_ratio.pow b
      refine (by simpa using (hmid.mul hpow_lim) :
        Tendsto (fun N ↦
          (((b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard b,
            ∏ i ∈ B, a N i) / (∑ i : Fin (m N), a N i) ^ b) *
          (((∑ i : Fin (m N), a N i) / L N) ^ b)) atTop (𝓝 1)).congr' ?_
      filter_upwards [hsum_pos, hL_pos] with N hS hL
      have hfac : (b.factorial : ℝ) ≠ 0 := by positivity
      rw [div_pow]; field_simp [hS.ne', hL.ne', hfac]

private lemma tendsto_prod_one_sub_mul_powerset_exp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (w : ∀ N, Fin (m N) → ℝ) (k : ℕ) (hw_nn : ∀ᶠ N in atTop, ∀ i, 0 ≤ w N i) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
        (∏ i ∈ B, w N i) *
          (∏ j ∈ Finset.univ \ B,
            (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ)))) =
        (∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k, ∏ i ∈ B, w N i) *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) := by
  let L : ℕ → ℝ := fun N ↦ ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)
  let S : ℕ → ℝ := fun N ↦
    ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k, ∏ i ∈ B, w N i
  let LHS : ℕ → ℝ := fun N ↦
    ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
      (∏ i ∈ B, w N i) *
        (∏ j ∈ Finset.univ \ B,
          (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ)))
  let err : ℕ → ℝ := fun N ↦
    if S N = 0 then 0 else LHS N / (S N * Real.exp (-L N)) - 1
  have hUnif := tendsto_uniform_prod_one_sub_div hn hm_upper hSymm hX2 k
  refine ⟨err, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hUnif (ε / 2) (half_pos hε)).and hw_nn)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hUB, hwnn⟩ := hN₀ N hN
    rw [Real.dist_eq, sub_zero]
    by_cases hS0 : S N = 0
    · simp [err, hS0, hε]
    · have hS_pos : 0 < S N := lt_of_le_of_ne
        (Finset.sum_nonneg fun B _ ↦ Finset.prod_nonneg fun i _ ↦ hwnn i) (Ne.symm hS0)
      have hpos_den : 0 < S N * Real.exp (-L N) := mul_pos hS_pos (Real.exp_pos _)
      have hdiff : LHS N - S N * Real.exp (-L N) =
          ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
            (∏ i ∈ B, w N i) * Real.exp (-L N) *
              ((∏ j ∈ Finset.univ \ B,
                  (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ))) *
                Real.exp (L N) - 1) := by
        simp only [LHS, S, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        have hEx : Real.exp (-L N) * Real.exp (L N) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc (∏ i ∈ B, w N i) * (∏ j ∈ Finset.univ \ B,
                (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ))) -
              (∏ i ∈ B, w N i) * Real.exp (-L N)
            = (∏ i ∈ B, w N i) * ((∏ j ∈ Finset.univ \ B,
                (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ))) *
                (Real.exp (-L N) * Real.exp (L N)) - Real.exp (-L N)) := by rw [hEx, mul_one]; ring
          _ = _ := by ring
      have hle : |LHS N - S N * Real.exp (-L N)| ≤ (ε / 2) * (S N * Real.exp (-L N)) := by
        calc |LHS N - S N * Real.exp (-L N)|
            ≤ ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
                |(∏ i ∈ B, w N i) * Real.exp (-L N) *
                  ((∏ j ∈ Finset.univ \ B,
                      (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ))) *
                    Real.exp (L N) - 1)| := by
              rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
                (∏ i ∈ B, w N i) * Real.exp (-L N) * (ε / 2) := by
              refine Finset.sum_le_sum fun B hB ↦ ?_
              have hnn : 0 ≤ (∏ i ∈ B, w N i) * Real.exp (-L N) :=
                mul_nonneg (Finset.prod_nonneg fun i _ ↦ hwnn i) (Real.exp_pos _).le
              rw [abs_mul, abs_of_nonneg hnn]
              dsimp only [L]
              exact mul_le_mul_of_nonneg_left
                (hUB B (Finset.mem_powersetCard.mp hB).2.le).le hnn
          _ = (ε / 2) * (S N * Real.exp (-L N)) := by
              rw [← Finset.sum_mul]
              dsimp only [S]
              rw [← Finset.sum_mul]
              ring
      have hdiv : |LHS N / (S N * Real.exp (-L N)) - 1| ≤ ε / 2 := by
        dsimp only [LHS, S, L] at hpos_den ⊢
        rw [show LHS N / (S N * Real.exp (-L N)) - 1 =
            (LHS N - S N * Real.exp (-L N)) / (S N * Real.exp (-L N)) by
          field_simp [hpos_den.ne'], abs_div, abs_of_pos hpos_den, div_le_iff₀ hpos_den]
        exact hle.trans_eq (by ring)
      simpa [err, hS0] using hdiv.trans_lt (half_lt_self hε)
  · filter_upwards [hw_nn] with N hwnn
    by_cases hS0 : S N = 0
    · have heq0 : ∀ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
          ∏ i ∈ B, w N i = 0 := fun B hB ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦ Finset.prod_nonneg fun i _ ↦ hwnn i).mp
          hS0 B hB
      have hL0 : LHS N = 0 := Finset.sum_eq_zero fun B hB ↦ by simp [heq0 B hB]
      simp [LHS, S, L, err, hS0, hL0]
    · have hden : S N * Real.exp (-L N) ≠ 0 := mul_ne_zero hS0 (Real.exp_pos _).ne'
      dsimp only [LHS, S, L, err] at hden ⊢
      rw [ite_eq_right hS0, add_sub_cancel, neg_mul]
      exact (mul_div_cancel₀ _ (by simpa [neg_mul] using hden)).symm

private lemma mul_err_of_prod_tendsto (S M R : ℕ → ℝ) (hS_nn : ∀ᶠ N in atTop, 0 ≤ S N)
    (hM_nn : ∀ᶠ N in atTop, 0 ≤ M N)
    (hS : Tendsto (fun N ↦ if M N = 0 then 1 else S N / M N) atTop (𝓝 1))
    (hR : ∃ err₁ : ℕ → ℝ, Tendsto err₁ atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      R N = S N * (1 + err₁ N))
    (hzero : ∀ᶠ N in atTop, M N = 0 → S N = 0) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop, R N = M N * (1 + err N) := by
  obtain ⟨err₁, herr₁, hR_eq⟩ := hR
  refine ⟨fun N ↦ ((if M N = 0 then 1 else S N / M N) - 1) +
      (if M N = 0 then 1 else S N / M N) * err₁ N, ?_, ?_⟩
  · convert (hS.sub (tendsto_const_nhds (x := (1 : ℝ)))).add (hS.mul herr₁)
    norm_num
  · filter_upwards [hR_eq, hzero, hS_nn, hM_nn] with N hRN hz _ _
    by_cases h0 : M N = 0
    · have hS0 : S N = 0 := hz h0
      rw [hS0, zero_mul] at hRN
      simp [h0, hRN]
    · rw [hRN, ite_eq_right h0]; field_simp [h0]; ring

private lemma tendsto_powerset_prod_mul_exp {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_sq : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (w : ∀ N, Fin (m N) → ℝ) (κfn : ℕ → ℝ) (k : ℕ)
    (hw_nn : ∀ᶠ N in atTop, ∀ i, 0 ≤ w N i)
    (hκ_nn : ∀ N, 0 ≤ κfn N)
    (hsum_eq : ∀ᶠ N in atTop, (∑ i : Fin (m N), w N i) = ((m N : ℝ) / (n N : ℝ)) * κfn N)
    (hsq_bound : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ N in atTop,
      ∑ i : Fin (m N), w N i ^ 2 ≤ (m N : ℝ) * C₂ / (n N : ℝ) ^ 2)
    (hk : k ≤ 1 ∨
      Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop ∧
      Tendsto (fun N ↦ (m N : ℝ)) atTop atTop ∧ 0 < Filter.liminf κfn atTop) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
        (∏ i ∈ B, w N i) *
          (∏ j ∈ Finset.univ \ B,
            (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ)))) =
        (κfn N ^ k / (k.factorial : ℝ)) * ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) := by
  let S : ℕ → ℝ := fun N ↦
    ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k, ∏ i ∈ B, w N i
  let M₀ : ℕ → ℝ := fun N ↦ (κfn N ^ k / (k.factorial : ℝ)) * ((m N : ℝ) / (n N : ℝ)) ^ k
  obtain ⟨err₁, herr₁, hProd⟩ := tendsto_prod_one_sub_mul_powerset_exp hn hm_sq hSymm hX2 w k hw_nn
  have hS_lim : Tendsto (fun N ↦ if M₀ N = 0 then 1 else S N / M₀ N) atTop (𝓝 1) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
      simp [S, M₀]
    · rcases eq_or_ne k 1 with rfl | hk1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hsum_eq] with N hsum
        have hSM : S N = M₀ N := by
          dsimp only [S, M₀]
          rw [Finset.powersetCard_one, Finset.sum_map]
          simp [hsum, mul_comm]
        split_ifs with h0
        · rfl
        · rw [hSM, div_self h0]
      · obtain ⟨hdiv, hm_atTop, hκ⟩ := hk.resolve_left (by omega)
        obtain ⟨c, hc, hc_ev⟩ := exists_pos_eventually_gt_of_pos_liminf hκ_nn hκ
        obtain ⟨C₂, hC₂_pos, hsqB⟩ := hsq_bound
        let L : ℕ → ℝ := fun N ↦ ((m N : ℝ) / (n N : ℝ)) * κfn N
        have hL_pos : ∀ᶠ N in atTop, 0 < L N := by
          filter_upwards [hc_ev, hdiv.eventually_gt_atTop 0] with N hκN hmn
          exact mul_pos hmn (hc.trans hκN)
        have hsq_lim : Tendsto (fun N ↦ (∑ i : Fin (m N), w N i ^ 2) / (∑ i : Fin (m N), w N i) ^ 2)
            atTop (𝓝 0) := by
          have hup : ∀ᶠ N in atTop, (∑ i : Fin (m N), w N i ^ 2) / (∑ i : Fin (m N), w N i) ^ 2 ≤
              (C₂ / c ^ 2) / (m N : ℝ) := by
            filter_upwards [hsqB, hc_ev, hsum_eq, hn.eventually_ge_atTop 1,
              hm_atTop.eventually_ge_atTop 1] with N hsqN Nκ hS hNn hmN
            have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
            have hm_pos : (0 : ℝ) < (m N : ℝ) := by linarith
            have hden : (m N : ℝ) ^ 2 * c ^ 2 / (n N : ℝ) ^ 2 ≤ (∑ i : Fin (m N), w N i) ^ 2 := by
              rw [hS]
              have h1 : (m N : ℝ) / (n N : ℝ) * c ≤ L N :=
                mul_le_mul_of_nonneg_left Nκ.le (div_nonneg hm_pos.le hn_pos.le)
              calc (m N : ℝ) ^ 2 * c ^ 2 / (n N : ℝ) ^ 2
                  = ((m N : ℝ) / (n N : ℝ) * c) ^ 2 := by ring
                _ ≤ L N ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            have hden_pos : 0 < (m N : ℝ) ^ 2 * c ^ 2 / (n N : ℝ) ^ 2 := by positivity
            calc (∑ i : Fin (m N), w N i ^ 2) / (∑ i : Fin (m N), w N i) ^ 2
                ≤ ((m N : ℝ) * C₂ / (n N : ℝ) ^ 2) / ((m N : ℝ) ^ 2 * c ^ 2 / (n N : ℝ) ^ 2) :=
                  div_le_div₀ (by positivity) hsqN hden_pos hden
              _ = (C₂ / c ^ 2) / (m N : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne', hc.ne']
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_const_nhds.div_atTop hm_atTop) ?_ hup
          exact Eventually.of_forall fun N ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
            (sq_nonneg _)
        have hrat := tendsto_sum_powersetCard_prod_div_pow w L k hw_nn hL_pos
          (tendsto_const_nhds.congr' (by
            filter_upwards [hsum_eq, hL_pos] with N hS hL; rw [hS, div_self hL.ne']))
          (Or.inr hsq_lim)
        refine hrat.congr' ?_
        filter_upwards [hL_pos] with N hL
        have hM_eq : M₀ N = L N ^ k / (k.factorial : ℝ) := by
          dsimp only [M₀, L]; rw [mul_pow]; ring
        have hM_pos : 0 < M₀ N := hM_eq ▸ div_pos (pow_pos hL k) (by positivity)
        split_ifs with h0
        · exact absurd h0 hM_pos.ne'
        · dsimp only [S]; rw [hM_eq]
  have hzero : ∀ᶠ N in atTop, M₀ N = 0 → S N = 0 := by
    filter_upwards [hsum_eq, hw_nn] with N hsum hwnn hM0
    rcases eq_or_ne k 0 with rfl | hk0
    · exfalso; simp [M₀] at hM0
    · have hκ_or_mn : κfn N = 0 ∨ (m N : ℝ) / (n N : ℝ) = 0 := by
        have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
        rcases mul_eq_zero.mp hM0 with h1 | h2
        · rcases div_eq_zero_iff.mp h1 with h1' | h1'
          · exact Or.inl (eq_zero_of_pow_eq_zero h1')
          · exact absurd h1' hfac
        · exact Or.inr (eq_zero_of_pow_eq_zero h2)
      have hsum0 : ∑ i : Fin (m N), w N i = 0 := by
        rw [hsum]; rcases hκ_or_mn with h | h <;> simp [h]
      have hwi0 : ∀ i, w N i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hwnn j).mp hsum0 i (Finset.mem_univ i)
      exact Finset.sum_eq_zero fun B hB ↦ Finset.prod_eq_zero_iff.mpr (by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
          rw [(Finset.mem_powersetCard.mp hB).2]; exact Nat.pos_of_ne_zero hk0)
        exact ⟨i, hi, hwi0 i⟩)
  let eExp : ℕ → ℝ := fun N ↦
    Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))
  have hS_nn : ∀ᶠ N in atTop, 0 ≤ S N :=
    hw_nn.mono fun N hwnn ↦ Finset.sum_nonneg fun B _ ↦ Finset.prod_nonneg fun i _ ↦ hwnn i
  have hM₀_nn : ∀ᶠ N in atTop, 0 ≤ M₀ N := Eventually.of_forall fun N ↦
    mul_nonneg (div_nonneg (pow_nonneg (hκ_nn N) k) (by positivity))
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) k)
  obtain ⟨err, herr, hR⟩ := mul_err_of_prod_tendsto S M₀
    (fun N ↦ (∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
      (∏ i ∈ B, w N i) *
        (∏ j ∈ Finset.univ \ B,
          (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ)))) / eExp N)
    hS_nn hM₀_nn hS_lim
    ⟨err₁, herr₁, hProd.mono fun N hN ↦ by
      have he : eExp N ≠ 0 := (Real.exp_pos _).ne'
      dsimp only [eExp] at he ⊢; rw [hN]; field_simp [he]; ring⟩
    hzero
  refine ⟨err, herr, hR.mono fun N hN ↦ ?_⟩
  have he : eExp N ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [M₀, eExp] at hN he ⊢
  calc (∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k, (∏ i ∈ B, w N i) *
          (∏ j ∈ Finset.univ \ B,
            (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ))))
      = ((∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k, (∏ i ∈ B, w N i) *
            (∏ j ∈ Finset.univ \ B,
              (1 - (∫ ω, (nonIsolatedCount (G N j ω) : ℝ) ∂P N) / (n N : ℝ)))) / eExp N) *
          eExp N := (div_mul_cancel₀ _ he).symm
    _ = _ := by rw [hN]; ring

private lemma sum_w_nonIsolated_eq {n m : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) :
    ∑ i : Fin m, (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / (n : ℝ) =
      ((m : ℝ) / (n : ℝ)) * kappaVal n m P G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kappaVal_def]
  · rw [← Finset.sum_div, sum_integral_nonIsolatedCount_eq hm]
    field_simp [(by positivity : (n : ℝ) ≠ 0)]

private lemma exists_secondMoment_bound {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, secondMomentVal (n N) (m N) (P N) (G N) ≤ C := by
  obtain ⟨C, hC⟩ := hX2
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one,
    (eventually_map.mp hC).mono fun N hN ↦ hN.trans (le_max_left _ _)⟩

/-- Asymptotic formula `(κ^k / k!) (m / n)^k exp(-(m / n) κ) (1 + o(1))` for `P{d'(u) = k}` under
`m = o(n^2)` and `E[X_{i_*}^2] = O(1)`, valid for `k ≤ 1` or when `m / n → ∞` and `0 < liminf κ`. -/
theorem tendsto_probReal_activeCommCount_eq_of_div_atTop {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_sq : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (u : ∀ N, Fin (n N)) (k : ℕ)
    (hk : k ≤ 1 ∨ Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop ∧
      0 < Filter.liminf (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) atTop) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) := by
  have hk' : k ≤ 1 ∨ Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop ∧
      Tendsto (fun N ↦ (m N : ℝ)) atTop atTop ∧
      0 < Filter.liminf (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) atTop := by
    rcases hk with hk1 | ⟨hdiv, hκ⟩
    · exact Or.inl hk1
    · refine Or.inr ⟨hdiv, tendsto_atTop_mono' atTop ?_ hdiv, hκ⟩
      filter_upwards [hn.eventually_ge_atTop 1] with N hNn
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hNn)
  let w : ∀ N, Fin (m N) → ℝ := fun N i ↦
    (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ)
  have hsqB : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ N in atTop,
      ∑ i : Fin (m N), w N i ^ 2 ≤ (m N : ℝ) * C₂ / (n N : ℝ) ^ 2 := by
    obtain ⟨C, hC_pos, hC⟩ := exists_secondMoment_bound hX2
    refine ⟨C, hC_pos, hC.mono fun N hN ↦ ?_⟩
    have hG : ∀ i, AEMeasurable (G N i) (P N) := fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
    simp only [w, div_pow, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right ((sum_sq_integral_nonIsolatedCount_le hG).trans
      (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))) (sq_nonneg _)
  obtain ⟨err, herr, hEv⟩ := tendsto_powerset_prod_mul_exp hn hm_sq hSymm hX2 w
    (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) k
    (Eventually.of_forall fun N i ↦ div_nonneg (integral_nonIsolatedCount_nonneg _ _ _)
      (Nat.cast_nonneg _))
    (fun N ↦ kappaVal_nonneg (n N) (m N) (P N) (G N))
    (by filter_upwards [hn.eventually_ge_atTop 1] with N hNn; exact sum_w_nonIsolated_eq hNn _ _)
    hsqB hk'
  refine ⟨err, herr, ?_⟩
  filter_upwards [hEv, hn.eventually_ge_atTop 1] with N hN hNn
  rw [probReal_activeCommCount_eq hNn (hIndep N) (hSymm N) (u N) k]; exact hN

/-- Unconditional `k ≤ 1` asymptotic formula `(κ^k / k!) (m / n)^k exp(-(m / n) κ) (1 + o(1))`
for `P{d'(u) = k}` under `m = o(n^2)` and `E[X_{i_*}^2] = O(1)`. -/
theorem tendsto_probReal_activeCommCount_eq_le_one {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_sq : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (u : ∀ N, Fin (n N)) {k : ℕ} (hk : k ≤ 1) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) :=
  tendsto_probReal_activeCommCount_eq_of_div_atTop hn hm_sq hIndep hSymm hX2 u k (Or.inl hk)

/-- Asymptotic formula `(κ^k / k!) (m / n)^k exp(-(m / n) κ) (1 + o(1))` for `P{d'(u) = k}` under
`n log n = O(m)` and `m = o(n log^2 n)`, valid for `k ≤ 1` or when `0 < liminf κ`. -/
theorem tendsto_probReal_activeCommCount_eq {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (u : ∀ N, Fin (n N)) (k : ℕ)
    (hk : k ≤ 1 ∨ 0 < Filter.liminf (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) atTop) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) :=
  tendsto_probReal_activeCommCount_eq_of_div_atTop hn
    (isLittleO_sq_of_isLittleO_mul_log_sq hn hm_upper) hIndep hSymm hX2 u k
    (hk.imp id fun hκ ↦ ⟨(tendsto_div_atTop_of_isBigO_mul_log hn hm_lower).1, hκ⟩)

/-- Asymptotic formula `(κ^k / k!) (m / n)^k exp(-(m / n) κ) (1 + o(1))` for `P{d'(u) = k}` for
every `k : ℕ` under `n log n = O(m)`, `m = o(n log^2 n)`, and `0 < liminf κ`. -/
theorem tendsto_probReal_activeCommCount_eq_of_liminf_pos {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκ : 0 < Filter.liminf (fun N ↦ kappaVal (n N) (m N) (P N) (G N)) atTop)
    (u : ∀ N, Fin (n N)) (k : ℕ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaVal (n N) (m N) (P N) (G N) ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) :=
  tendsto_probReal_activeCommCount_eq hn hm_upper hm_lower hIndep hSymm hX2 u k (Or.inr hκ)

private lemma sum_w_degCount_eq {n m a : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) :
    ∑ i : Fin m, (∫ ω, (degCount (G i ω) a : ℝ) ∂P) / (n : ℝ) =
      ((m : ℝ) / (n : ℝ)) * kappaDegVal n m P G a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kappaDegVal_def]
  · rw [← Finset.sum_div, sum_integral_degCount_eq hm]; field_simp [(by positivity : (n : ℝ) ≠ 0)]

/-- Asymptotic formula `(κ_a^k / k!) (m / n)^k exp(-(m / n) κ) (1 + o(1))` for
`P{d'_*(u) = d'(u) = k}` under `m = o(n^2)` (`k ≤ 1`, or `m / n → ∞` and `0 < liminf κ_a`). -/
theorem tendsto_probReal_minDegActiveCommCount_eq_of_div_atTop {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_sq : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (u : ∀ N, Fin (n N)) (k : ℕ)
    (hk : k ≤ 1 ∨ Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop ∧
      0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) := by
  have hk' : k ≤ 1 ∨ Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop ∧
      Tendsto (fun N ↦ (m N : ℝ)) atTop atTop ∧
      0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop := by
    rcases hk with hk1 | ⟨hdiv, hκa⟩
    · exact Or.inl hk1
    · refine Or.inr ⟨hdiv, tendsto_atTop_mono' atTop ?_ hdiv, hκa⟩
      filter_upwards [hn.eventually_ge_atTop 1] with N hNn
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hNn)
  let w : ∀ N, Fin (m N) → ℝ := fun N i ↦
    (∫ ω, (degCount (G N i ω) a : ℝ) ∂P N) / (n N : ℝ)
  have hsqB : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ N in atTop,
      ∑ i : Fin (m N), w N i ^ 2 ≤ (m N : ℝ) * C₂ / (n N : ℝ) ^ 2 := by
    obtain ⟨C, hC_pos, hC⟩ := exists_secondMoment_bound hX2
    refine ⟨C, hC_pos, hC.mono fun N hN ↦ ?_⟩
    have hG : ∀ i, AEMeasurable (G N i) (P N) := fun i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
    simp only [w, div_pow, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right ((sum_sq_integral_degCount_le ha hG).trans
      (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))) (sq_nonneg _)
  obtain ⟨err, herr, hEv⟩ := tendsto_powerset_prod_mul_exp hn hm_sq hSymm hX2 w
    (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) k
    (Eventually.of_forall fun N i ↦ div_nonneg (integral_degCount_nonneg _ _ _ _)
      (Nat.cast_nonneg _))
    (fun N ↦ kappaDegVal_nonneg (n N) (m N) (P N) (G N) a)
    (by filter_upwards [hn.eventually_ge_atTop 1] with N hNn; exact sum_w_degCount_eq hNn _ _)
    hsqB hk'
  refine ⟨err, herr, ?_⟩
  filter_upwards [hEv, hn.eventually_ge_atTop 1] with N hN hNn
  rw [probReal_minDegActiveCommCount_eq hNn ha (hIndep N) (hSymm N) (u N) k]; exact hN

/-- Unconditional `k ≤ 1` asymptotic formula `(κ_{a₀}^k / k!) (m / n)^k exp(-(m / n) κ) (1 + o(1))`
for `P{d'_*(u) = d'(u) = k}` (`1 ≤ a₀`) under `m = o(n^2)` and `E[X_{i_*}^2] = O(1)`. -/
theorem tendsto_probReal_minDegActiveCommCount_eq_le_one {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a₀ : ℕ} (ha : 1 ≤ a₀)
    (hn : Tendsto n atTop atTop)
    (hm_sq : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (u : ∀ N, Fin (n N)) {k : ℕ} (hk : k ≤ 1) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a₀ (u N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaDegVal (n N) (m N) (P N) (G N) a₀ ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) :=
  tendsto_probReal_minDegActiveCommCount_eq_of_div_atTop ha hn hm_sq hIndep hSymm hX2 u k
    (Or.inl hk)

/-- Asymptotic formula for `P{d'_*(u) = d'(u) = k}` under `n log n = O(m)` and `m = o(n log^2 n)`,
valid unconditionally for `k ≤ 1` and when `0 < liminf κ_a` for `k ≥ 2`. -/
theorem tendsto_probReal_minDegActiveCommCount_eq {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (u : ∀ N, Fin (n N)) (k : ℕ)
    (hk : k ≤ 1 ∨ 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) :=
  tendsto_probReal_minDegActiveCommCount_eq_of_div_atTop ha hn
    (isLittleO_sq_of_isLittleO_mul_log_sq hn hm_upper) hIndep hSymm hX2 u k
    (hk.imp id fun hκa ↦ ⟨(tendsto_div_atTop_of_isBigO_mul_log hn hm_lower).1, hκa⟩)

/-- Asymptotic formula for `P{d'_*(u) = d'(u) = k}` for every `k : ℕ` under `n log n = O(m)`,
`m = o(n log^2 n)`, `E[X_{i_*}^2] = O(1)`, and `0 < liminf κ_a`. -/
theorem tendsto_probReal_minDegActiveCommCount_eq_of_liminf_pos {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    (u : ∀ N, Fin (n N)) (k : ℕ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (u N) = k} =
        (kappaDegVal (n N) (m N) (P N) (G N) a ^ k / (k.factorial : ℝ)) *
          ((m N : ℝ) / (n N : ℝ)) ^ k *
          Real.exp (-((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) :=
  tendsto_probReal_minDegActiveCommCount_eq ha hn hm_upper hm_lower hIndep hSymm hX2 u k
    (Or.inr hκa)

private lemma p12_nonneg_and_le {n m a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P) (i : Fin m) :
    let p12 := (∫ ω, (degCount (G i ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G i ω) : ℝ)) ∂P) /
      ((n : ℝ) * ((n : ℝ) - 1))
    0 ≤ p12 ∧ p12 ≤ (∫ ω, (degCount (G i ω) a : ℝ) ∂P) / ((n : ℝ) - 1) ∧
      p12 ≤ (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) / ((n : ℝ) - 1) := by
  intro p12
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hi1 := integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (degCount H a : ℝ)
  have hi2 := integrable_of_aemeasurable_simpleGraph (hG i)
    fun H ↦ (degCount H a : ℝ) * ((n : ℝ) - (nonIsolatedCount H : ℝ))
  have h0 : 0 ≤ ∫ ω, (degCount (G i ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G i ω) : ℝ)) ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by
      exact_mod_cast (show nonIsolatedCount (G i ω) ≤ n by
        simpa [Fintype.card_fin] using nonIsolatedCount_le_card (G i ω))))
  have hle : ∫ ω, (degCount (G i ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G i ω) : ℝ)) ∂P ≤
      (n : ℝ) * ∫ ω, (degCount (G i ω) a : ℝ) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono hi2 (hi1.const_mul (n : ℝ)) fun ω ↦ ?_
    dsimp only
    rw [mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hdiv : p12 ≤ (∫ ω, (degCount (G i ω) a : ℝ) ∂P) / ((n : ℝ) - 1) := by
    dsimp only [p12]
    calc (∫ ω, (degCount (G i ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G i ω) : ℝ)) ∂P) /
          ((n : ℝ) * ((n : ℝ) - 1))
        ≤ ((n : ℝ) * ∫ ω, (degCount (G i ω) a : ℝ) ∂P) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hle (mul_pos hn_pos hn1_pos).le
      _ = (∫ ω, (degCount (G i ω) a : ℝ) ∂P) / ((n : ℝ) - 1) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
  exact ⟨div_nonneg h0 (mul_pos hn_pos hn1_pos).le, hdiv,
    hdiv.trans (div_le_div_of_nonneg_right
      (integral_degCount_le_integral_nonIsolatedCount ha hG i) hn1_pos.le)⟩

private lemma sum_p12_eq {n m a : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    (∑ i : Fin m,
        (∫ ω, (degCount (G i ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G i ω) : ℝ)) ∂P) /
          ((n : ℝ) * ((n : ℝ) - 1))) =
      ((n : ℝ) / ((n : ℝ) - 1)) * (((m : ℝ) / (n : ℝ)) * kappaDegVal n m P G a) -
        (∑ i : Fin m, ∫ ω, (degCount (G i ω) a : ℝ) * (nonIsolatedCount (G i ω) : ℝ) ∂P) /
          ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hterm : ∀ i : Fin m,
      (∫ ω, (degCount (G i ω) a : ℝ) * ((n : ℝ) - (nonIsolatedCount (G i ω) : ℝ)) ∂P) =
        (n : ℝ) * (∫ ω, (degCount (G i ω) a : ℝ) ∂P) -
          ∫ ω, (degCount (G i ω) a : ℝ) * (nonIsolatedCount (G i ω) : ℝ) ∂P := fun i ↦ by
    have h1 := (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (degCount H a : ℝ)).const_mul
      (n : ℝ)
    have h2 := integrable_of_aemeasurable_simpleGraph (hG i)
      fun H ↦ (degCount H a : ℝ) * (nonIsolatedCount H : ℝ)
    rw [← integral_const_mul, ← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kappaDegVal_def]
  · rw [sum_integral_degCount_eq hm]; field_simp [hn0, hn1]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ y ∈ t a ∪ s.biUnion t, f y ≤ ∑ y ∈ t a, f y + ∑ y ∈ s.biUnion t, f y := by
      rw [← Finset.sum_union_inter (f := f)]
      exact le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun x _ ↦ hf x)
    exact hun.trans (add_le_add le_rfl ih)

private lemma sum_powersetCard_not_disjoint_le {m k : ℕ} (f : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i) (B₂ : Finset (Fin m)) (hB₂ : B₂.card = k) {δ : ℝ}
    (hf_le : ∀ i, f i ≤ δ) :
    (∑ B₃ ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ h ∈ B₃, f h) -
      (∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k, ∏ h ∈ B₃, f h) ≤
      (k : ℝ) * δ *
        ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1), ∏ h ∈ D, f h := by
  classical
  have hfilter : ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun B₃ ↦ Disjoint B₂ B₃) =
      (Finset.univ \ B₂).powersetCard k := by
    ext B₃
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_sdiff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin m)).powersetCard k)
      (fun B₃ ↦ Disjoint B₂ B₃), hfilter, add_sub_cancel_left]
  let S₀ := (Finset.univ : Finset (Fin m)).powersetCard (k - 1)
  have hsub : ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun B₃ ↦ ¬ Disjoint B₂ B₃) ⊆
      B₂.biUnion (fun x ↦
        ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun B₃ ↦ x ∈ B₃)) := by
    intro B₃ hB₃
    rw [Finset.mem_filter] at hB₃
    obtain ⟨x, hx₂, hx₃⟩ := Finset.not_disjoint_iff.mp hB₃.2
    exact Finset.mem_biUnion.mpr ⟨x, hx₂, Finset.mem_filter.mpr ⟨hB₃.1, hx₃⟩⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun B₃ : Finset (Fin m) ↦ ∏ h ∈ B₃, f h) hsub
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf _
  have h2 := sum_biUnion_le_of_nonneg B₂
    (fun x ↦ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun B₃ ↦ x ∈ B₃))
    (f := fun B₃ : Finset (Fin m) ↦ ∏ h ∈ B₃, f h)
    (fun B₃ ↦ Finset.prod_nonneg fun _ _ ↦ hf _)
  have h3 : ∀ x ∈ B₂,
      ∑ B₃ ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun B₃ ↦ x ∈ B₃),
        ∏ h ∈ B₃, f h ≤ f x * ∑ D ∈ S₀, ∏ h ∈ D, f h := by
    intro x _
    let 𝒯 := ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun B₃ ↦ x ∈ B₃)
    have hinj : Set.InjOn (fun B₃ : Finset (Fin m) ↦ B₃.erase x) 𝒯 := by
      intro A hA B hB hAB
      dsimp only at hAB
      rw [← Finset.insert_erase (Finset.mem_filter.mp hA).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hB).2, hAB]
    have hprod : ∑ B₃ ∈ 𝒯, ∏ h ∈ B₃, f h =
        f x * ∑ D ∈ 𝒯.image (fun B₃ ↦ B₃.erase x), ∏ h ∈ D, f h := by
      rw [Finset.mul_sum, Finset.sum_image (f := fun D : Finset (Fin m) ↦ f x * ∏ h ∈ D, f h)
        (fun A hA B hB ↦ hinj hA hB)]
      refine Finset.sum_congr rfl fun B₃ hB₃ ↦ ?_
      exact (Finset.mul_prod_erase B₃ f (Finset.mem_filter.mp hB₃).2).symm
    have himg : 𝒯.image (fun B₃ ↦ B₃.erase x) ⊆ S₀ := by
      intro D hD
      obtain ⟨B₃, hB₃, rfl⟩ := Finset.mem_image.mp hD
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hB₃
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_erase_of_mem hB₃.2, hB₃.1.2]⟩
    rw [hprod]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf _)
      (hf x)
  calc ∑ B₃ ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun B₃ ↦ ¬ Disjoint B₂ B₃),
          ∏ h ∈ B₃, f h
      ≤ ∑ x ∈ B₂, ∑ B₃ ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).filter
          (fun B₃ ↦ x ∈ B₃), ∏ h ∈ B₃, f h := h1.trans h2
    _ ≤ ∑ x ∈ B₂, f x * ∑ D ∈ S₀, ∏ h ∈ D, f h := Finset.sum_le_sum h3
    _ = (∑ x ∈ B₂, f x) * ∑ D ∈ S₀, ∏ h ∈ D, f h := (Finset.sum_mul _ _ _).symm
    _ ≤ ((B₂.card : ℝ) * δ) * ∑ D ∈ S₀, ∏ h ∈ D, f h :=
        mul_le_mul_of_nonneg_right
          ((Finset.sum_le_sum fun i _ ↦ hf_le i).trans (by simp [nsmul_eq_mul]))
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf _)
    _ = (k : ℝ) * δ * ∑ D ∈ S₀, ∏ h ∈ D, f h := by rw [hB₂]

private lemma mul_err_of_tendsto_div_one (P M : ℕ → ℝ)
    (hlim : Tendsto (fun N ↦ P N / M N) atTop (𝓝 1))
    (hM : ∀ᶠ N in atTop, M N ≠ 0) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop, P N = M N * (1 + err N) := by
  refine ⟨fun N ↦ P N / M N - 1,
    by simpa using hlim.sub (tendsto_const_nhds (x := (1 : ℝ))), ?_⟩
  filter_upwards [hM] with N hMN
  field_simp [hMN]; ring

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Asymptotic joint probability `P{d'_*(u) = d'(u) = k ∧ d'_*(v) = d'(v) = k}` for `u N ≠ v N`
under `m = o(n^2)`, `m / n → ∞`, `E[X_{i_*}^2] = O(1)`, and `0 < liminf κ_a`. -/
theorem tendsto_probReal_pair_minDegActiveCommCount_eq_of_div_atTop {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_sq : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / (n N : ℝ)) atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    {u v : ∀ N, Fin (n N)} (huv : ∀ᶠ N in atTop, u N ≠ v N) (k : ℕ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (u N) = k ∧
          minDegActiveCommCount (fun i ↦ G N i ω) a (v N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (v N) = k} =
        (kappaDegVal (n N) (m N) (P N) (G N) a ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) *
          ((m N : ℝ) / (n N : ℝ)) ^ (2 * k) *
          Real.exp (-2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) := by
  have hdiv := hm_div
  have hm_atTop : Tendsto (fun N ↦ (m N : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hdiv
    filter_upwards [hn.eventually_ge_atTop 1] with N hNn
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hNn)
  let Hexp : ℕ → ℝ := fun N ↦
    Real.exp (-2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))
  rcases eq_or_ne k 0 with rfl | hk0
  · have hH := tendsto_prod_two_zero_mul_exp hn hm_sq hIndep hSymm hX2 huv
    refine ⟨fun N ↦ (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 0 ∧
        activeCommCount (fun i ↦ G N i ω) (v N) = 0} / Hexp N - 1, ?_, ?_⟩
    · refine (by simpa using hH.sub (tendsto_const_nhds (x := (1 : ℝ))) :
        Tendsto (fun N ↦ (P N).real {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 0 ∧
          activeCommCount (fun i ↦ G N i ω) (v N) = 0} *
          Real.exp (2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) - 1)
          atTop (𝓝 0)).congr' (Eventually.of_forall fun N ↦ ?_)
      dsimp only [Hexp]; rw [div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg]; simp only [neg_mul,
        neg_neg]
    · filter_upwards with N
      have hset : {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = 0 ∧
            activeCommCount (fun i ↦ G N i ω) (u N) = 0 ∧
            minDegActiveCommCount (fun i ↦ G N i ω) a (v N) = 0 ∧
            activeCommCount (fun i ↦ G N i ω) (v N) = 0} =
          {ω | activeCommCount (fun i ↦ G N i ω) (u N) = 0 ∧
            activeCommCount (fun i ↦ G N i ω) (v N) = 0} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
          ⟨Nat.eq_zero_of_le_zero (h1 ▸ minDegActiveCommCount_le_activeCommCount _ ha _), h1,
           Nat.eq_zero_of_le_zero (h2 ▸ minDegActiveCommCount_le_activeCommCount _ ha _), h2⟩⟩
      rw [hset]
      have he : Hexp N ≠ 0 := (Real.exp_pos _).ne'
      simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one, one_mul,
        add_sub_cancel]
      exact (mul_div_cancel₀ _ he).symm
  · obtain ⟨c, hc, hc_ev⟩ := exists_pos_eventually_gt_of_pos_liminf
      (fun N ↦ kappaDegVal_nonneg (n N) (m N) (P N) (G N) a) hκa
    obtain ⟨C₂', hC₂'_pos, hC₂⟩ := exists_secondMoment_bound hX2
    obtain ⟨δ, hδ_lim, hδ_nn, hδ_ev⟩ := tendsto_max_mean_div_eq_zero hn hm_sq hSymm hX2
    let L : ℕ → ℝ := fun N ↦ ((m N : ℝ) / (n N : ℝ)) * kappaDegVal (n N) (m N) (P N) (G N) a
    let M₀ : ℕ → ℝ := fun N ↦ L N ^ k / (k.factorial : ℝ)
    let M : ℕ → ℝ := fun N ↦ M₀ N ^ 2 * Hexp N
    let Kexp : ℕ → ℝ := fun N ↦
      Real.exp (2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N))
    have hHK : ∀ N, Hexp N * Kexp N = 1 := fun N ↦ by
      dsimp only [Hexp, Kexp]
      rw [← Real.exp_add, show -2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N) +
        2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N) = 0 by ring, Real.exp_zero]
    have hL_pos : ∀ᶠ N in atTop, 0 < L N := by
      filter_upwards [hc_ev, hdiv.eventually_gt_atTop 0] with N hκN hmn
      exact mul_pos hmn (hc.trans hκN)
    have hL_atTop : Tendsto L atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hdiv.atTop_mul_const hc)
      filter_upwards [hc_ev, hdiv.eventually_gt_atTop 0] with N hκN hmn
      exact mul_le_mul_of_nonneg_left hκN.le hmn.le
    let p11 : ∀ N, Fin (m N) → ℝ := fun N i ↦
      (∫ ω, (Nat.descFactorial (degCount (G N i ω) a) 2 : ℝ) ∂P N) /
        ((n N : ℝ) * ((n N : ℝ) - 1))
    let p12 : ∀ N, Fin (m N) → ℝ := fun N i ↦
      (∫ ω, (degCount (G N i ω) a : ℝ) * ((n N : ℝ) - (nonIsolatedCount (G N i ω) : ℝ)) ∂P N) /
        ((n N : ℝ) * ((n N : ℝ) - 1))
    let q : ∀ N, Fin (m N) → ℝ := fun N i ↦
      1 - 2 * (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ) +
        (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
          ((n N : ℝ) * ((n N : ℝ) - 1))
    let S1 : ℕ → ℕ → ℝ := fun N s ↦
      ∑ B₁ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard s, ∏ i ∈ B₁, p11 N i
    let S2 : ℕ → ℕ → ℝ := fun N b ↦
      ∑ B ∈ (Finset.univ : Finset (Fin (m N))).powersetCard b, ∏ i ∈ B, p12 N i
    let tildeP0 : ℕ → ℝ := fun N ↦
      ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
        (∏ j ∈ B₂, p12 N j) *
          ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k, ∏ h ∈ B₃, p12 N h
    let barP : ℕ → ℕ → ℝ := fun N s ↦
      ∑ B₁ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard s,
        ∑ B₂ ∈ (Finset.univ \ B₁).powersetCard (k - s),
          ∑ B₃ ∈ (Finset.univ \ (B₁ ∪ B₂)).powersetCard (k - s),
            (∏ i ∈ B₁, p11 N i) * (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) *
              (∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q N l)
    have hp11_nn : ∀ᶠ N in atTop, ∀ i, 0 ≤ p11 N i := by
      filter_upwards [hn.eventually_ge_atTop 2] with N hNn i
      have hn1 : (0 : ℝ) < (n N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
        linarith
      exact div_nonneg (integral_descFactorial_degCount_nonneg _ _ _ _)
        (mul_pos (by exact_mod_cast (by omega : 0 < n N)) hn1).le
    have hp12_nn : ∀ᶠ N in atTop, ∀ i, 0 ≤ p12 N i := by
      filter_upwards [hn.eventually_ge_atTop 2] with N hNn i
      exact (p12_nonneg_and_le hNn ha
        (fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd) i).1
    have hp12_le_2delta : ∀ᶠ N in atTop, ∀ i, p12 N i ≤ 2 * δ N := by
      filter_upwards [hn.eventually_ge_atTop 2, hδ_ev] with N hNn hδ i
      have hle := (p12_nonneg_and_le hNn ha
        (fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd) i).2.2
      have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
      have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
        linarith
      have hfrac : (n N : ℝ) / ((n N : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hn1_pos]; linarith [show (2 : ℝ) ≤ (n N : ℝ) from by exact_mod_cast hNn]
      calc p12 N i ≤ ((∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ)) *
            ((n N : ℝ) / ((n N : ℝ) - 1)) := by
              refine hle.trans_eq ?_; field_simp [hn_pos.ne', hn1_pos.ne']
        _ ≤ δ N * 2 := mul_le_mul (hδ i).1 hfrac (div_nonneg hn_pos.le hn1_pos.le) (hδ_nn N)
        _ = 2 * δ N := mul_comm _ _
    have hn_ratio : Tendsto (fun N ↦ (n N : ℝ) / ((n N : ℝ) - 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N ↦ (1 - 1 / (n N : ℝ))⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp hn))).inv₀ (by norm_num)
      rw [sub_zero, inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [hn.eventually_ge_atTop 2] with N hNn
      have hn0 : (n N : ℝ) ≠ 0 := by exact_mod_cast (by omega : n N ≠ 0)
      have hn1 : (n N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
        linarith
      field_simp [hn0, hn1]
    have hsum_p12_ratio : Tendsto (fun N ↦ (∑ i : Fin (m N), p12 N i) / L N) atTop (𝓝 1) := by
      have herr_lim : Tendsto (fun N ↦
          (∑ i : Fin (m N), ∫ ω, (degCount (G N i ω) a : ℝ) *
            (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / ((n N : ℝ) * ((n N : ℝ) - 1) * L N))
          atTop (𝓝 0) := by
        have hup : ∀ᶠ N in atTop,
            (∑ i : Fin (m N), ∫ ω, (degCount (G N i ω) a : ℝ) *
              (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / ((n N : ℝ) * ((n N : ℝ) - 1) * L N) ≤
              (C₂' / c) / ((n N : ℝ) - 1) := by
          filter_upwards [hC₂, hc_ev, hn.eventually_ge_atTop 2, hdiv.eventually_gt_atTop 0] with
            N hX hκN hNn hmn
          have hG : ∀ j, AEMeasurable (G N j) (P N) :=
            fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd
          have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
          have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
            linarith
          have hm_pos : (0 : ℝ) < (m N : ℝ) := by
            by_contra hm0; have h0 : (m N : ℝ) ≤ 0 := le_of_not_gt hm0
            have : (m N : ℝ) / (n N : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hn_pos.le
            linarith
          have hnum : ∑ i : Fin (m N), ∫ ω, (degCount (G N i ω) a : ℝ) *
              (nonIsolatedCount (G N i ω) : ℝ) ∂P N ≤ (m N : ℝ) * C₂' :=
            (sum_integral_mul_degCount_nonIsolatedCount_le ha hG).trans
              (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _))
          have hL_ge : (m N : ℝ) / (n N : ℝ) * c ≤ L N :=
            mul_le_mul_of_nonneg_left hκN.le hmn.le
          have hden_pos : 0 < (n N : ℝ) * ((n N : ℝ) - 1) * ((m N : ℝ) / (n N : ℝ) * c) := by
            positivity
          calc (∑ i : Fin (m N), ∫ ω, (degCount (G N i ω) a : ℝ) *
                (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / ((n N : ℝ) * ((n N : ℝ) - 1) * L N)
              ≤ ((m N : ℝ) * C₂') / ((n N : ℝ) * ((n N : ℝ) - 1) * ((m N : ℝ) / (n N : ℝ) * c)) :=
                div_le_div₀ (by positivity) hnum hden_pos
                  (mul_le_mul_of_nonneg_left hL_ge (mul_pos hn_pos hn1_pos).le)
            _ = (C₂' / c) / ((n N : ℝ) - 1) := by
                field_simp [hn_pos.ne', hn1_pos.ne', hm_pos.ne', hc.ne']
        have hn1_atTop : Tendsto (fun N ↦ (n N : ℝ) - 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_const_nhds.div_atTop hn1_atTop) ?_ hup
        filter_upwards [hn.eventually_ge_atTop 2, hL_pos] with N hNn hL
        have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
          linarith
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hn1_pos.le) hL.le)
      refine ((by simpa using hn_ratio.sub herr_lim :
        Tendsto (fun N ↦ (n N : ℝ) / ((n N : ℝ) - 1) -
          (∑ i : Fin (m N), ∫ ω, (degCount (G N i ω) a : ℝ) *
            (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / ((n N : ℝ) * ((n N : ℝ) - 1) * L N))
          atTop (𝓝 1))).congr' ?_
      filter_upwards [hn.eventually_ge_atTop 2, hL_pos] with N hNn hL
      have hsum := sum_p12_eq (a := a) hNn (fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd)
      have hn0 : (n N : ℝ) ≠ 0 := by exact_mod_cast (by omega : n N ≠ 0)
      have hn1 : (n N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
        linarith
      dsimp only [p12]; rw [hsum, sub_div, mul_div_assoc, div_self hL.ne', mul_one, div_div]
    have hsq_p12_ratio : Tendsto (fun N ↦
        (∑ i : Fin (m N), p12 N i ^ 2) / (∑ i : Fin (m N), p12 N i) ^ 2) atTop (𝓝 0) := by
      have hup : ∀ᶠ N in atTop,
          (∑ i : Fin (m N), p12 N i ^ 2) / (∑ i : Fin (m N), p12 N i) ^ 2 ≤
            (16 * C₂' / c ^ 2) / (m N : ℝ) := by
        filter_upwards [hC₂, hc_ev, hn.eventually_ge_atTop 2, hm_atTop.eventually_ge_atTop 1,
          hdiv.eventually_gt_atTop 0,
          hsum_p12_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
          hL_pos] with N hX hκN hNn hmN hmn hrat hL
        have hG : ∀ j, AEMeasurable (G N j) (P N) :=
          fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd
        have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
        have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
          linarith
        have hm_pos : (0 : ℝ) < (m N : ℝ) := by linarith
        have hnum : ∑ i : Fin (m N), p12 N i ^ 2 ≤ (m N : ℝ) * C₂' / ((n N : ℝ) - 1) ^ 2 := by
          have hpt : ∀ i, p12 N i ^ 2 ≤ ((∫ ω, (degCount (G N i ω) a : ℝ) ∂P N) /
              ((n N : ℝ) - 1)) ^ 2 := fun i ↦ by
            have hb := p12_nonneg_and_le hNn ha hG i
            exact pow_le_pow_left₀ hb.1 hb.2.1 2
          refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
          simp_rw [div_pow, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right ((sum_sq_integral_degCount_le ha hG).trans
            (mul_le_mul_of_nonneg_left hX hm_pos.le)) (sq_nonneg _)
        have hsum_ge : (m N : ℝ) / (n N : ℝ) * (c / 2) ≤ ∑ i : Fin (m N), p12 N i := by
          have h1 : L N / 2 ≤ ∑ i : Fin (m N), p12 N i := by rw [lt_div_iff₀ hL] at hrat; linarith
          have h2 : (m N : ℝ) / (n N : ℝ) * (c / 2) ≤ L N / 2 := by
            dsimp only [L]
            have := mul_le_mul_of_nonneg_left hκN.le hmn.le
            linarith
          exact h2.trans h1
        have hden : ((m N : ℝ) / (n N : ℝ) * (c / 2)) ^ 2 ≤ (∑ i : Fin (m N), p12 N i) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_ge 2
        have hden_pos : 0 < ((m N : ℝ) / (n N : ℝ) * (c / 2)) ^ 2 := by positivity
        have hfrac : (n N : ℝ) / ((n N : ℝ) - 1) ≤ 2 := by
          rw [div_le_iff₀ hn1_pos]; linarith [show (2 : ℝ) ≤ (n N : ℝ) from by exact_mod_cast hNn]
        calc (∑ i : Fin (m N), p12 N i ^ 2) / (∑ i : Fin (m N), p12 N i) ^ 2
            ≤ ((m N : ℝ) * C₂' / ((n N : ℝ) - 1) ^ 2) /
                (((m N : ℝ) / (n N : ℝ) * (c / 2)) ^ 2) :=
              div_le_div₀ (by positivity) hnum hden_pos hden
          _ = (4 * C₂' / c ^ 2) * ((n N : ℝ) / ((n N : ℝ) - 1)) ^ 2 / (m N : ℝ) := by
              field_simp [hn_pos.ne', hn1_pos.ne', hm_pos.ne', hc.ne']; ring
          _ ≤ (4 * C₂' / c ^ 2) * 2 ^ 2 / (m N : ℝ) := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hn_pos.le hn1_pos.le)
                  hfrac 2) (by positivity)) hm_pos.le
          _ = (16 * C₂' / c ^ 2) / (m N : ℝ) := by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop hm_atTop) ?_ hup
      exact Eventually.of_forall fun _ ↦
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    have hS2_k : Tendsto (fun N ↦ S2 N k / M₀ N) atTop (𝓝 1) :=
      tendsto_sum_powersetCard_prod_div_pow p12 L k hp12_nn hL_pos hsum_p12_ratio
        (Or.inr hsq_p12_ratio)
    have hS2_km1 : Tendsto (fun N ↦ S2 N (k - 1) / (L N ^ (k - 1) / ((k - 1).factorial : ℝ)))
        atTop (𝓝 1) :=
      tendsto_sum_powersetCard_prod_div_pow p12 L (k - 1) hp12_nn hL_pos hsum_p12_ratio
        (Or.inr hsq_p12_ratio)
    have htilde_lim : Tendsto (fun N ↦ tildeP0 N / M₀ N ^ 2) atTop (𝓝 1) := by
      let cRem : ℝ := 2 * (k : ℝ) * (k.factorial : ℝ) / ((k - 1).factorial : ℝ)
      let rem : ℕ → ℝ := fun N ↦
        ((k : ℝ) * (2 * δ N) * S2 N k * S2 N (k - 1)) / M₀ N ^ 2
      have hrem_lim : Tendsto rem atTop (𝓝 0) := by
        have hδL : Tendsto (fun N ↦ δ N / L N) atTop (𝓝 0) := hδ_lim.div_atTop hL_atTop
        have hprod : Tendsto (fun N ↦ cRem * (δ N / L N) * (S2 N k / M₀ N) *
            (S2 N (k - 1) / (L N ^ (k - 1) / ((k - 1).factorial : ℝ)))) atTop (𝓝 0) := by
          simpa using (((tendsto_const_nhds (x := cRem)).mul hδL).mul hS2_k).mul hS2_km1
        refine hprod.congr' ?_
        filter_upwards [hL_pos] with N hL
        have hfac1 : (k.factorial : ℝ) ≠ 0 := by positivity
        have hfac2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
        have hpow : L N ^ k = L N * L N ^ (k - 1) := by
          rw [← pow_succ', show k - 1 + 1 = k by omega]
        dsimp only [rem, M₀, cRem]
        rw [div_pow, hpow]; field_simp [hL.ne', hfac1, hfac2]
      have hlow_lim : Tendsto (fun N ↦ (S2 N k / M₀ N) ^ 2 - rem N) atTop (𝓝 1) := by
        simpa using (hS2_k.pow 2).sub hrem_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim
        (by simpa using hS2_k.pow 2 : Tendsto (fun N ↦ (S2 N k / M₀ N) ^ 2) atTop (𝓝 1)) ?_ ?_
      · filter_upwards [hp12_nn, hp12_le_2delta, hL_pos] with N hp12 hle hL
        have hM₀_pos : 0 < M₀ N := div_pos (pow_pos hL k) (by positivity)
        have hlow : S2 N k ^ 2 - (k : ℝ) * (2 * δ N) * S2 N k * S2 N (k - 1) ≤ tildeP0 N := by
          have hsub : S2 N k ^ 2 - tildeP0 N =
              ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
                (∏ j ∈ B₂, p12 N j) *
                  (S2 N k - ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k, ∏ h ∈ B₃, p12 N h) := by
            dsimp only [S2, tildeP0]; rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun B₂ _ ↦ ?_; ring
          have hle_sum : S2 N k ^ 2 - tildeP0 N ≤
              (k : ℝ) * (2 * δ N) * S2 N k * S2 N (k - 1) := by
            rw [hsub]
            calc ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k, (∏ j ∈ B₂, p12 N j) *
                    (S2 N k - ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k, ∏ h ∈ B₃, p12 N h)
                ≤ ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k, (∏ j ∈ B₂, p12 N j) *
                    ((k : ℝ) * (2 * δ N) * S2 N (k - 1)) := by
                  refine Finset.sum_le_sum fun B₂ hB₂ ↦ mul_le_mul_of_nonneg_left
                    (sum_powersetCard_not_disjoint_le (p12 N) hp12 B₂
                      (Finset.mem_powersetCard.mp hB₂).2 hle)
                    (Finset.prod_nonneg fun _ _ ↦ hp12 _)
              _ = (k : ℝ) * (2 * δ N) * S2 N k * S2 N (k - 1) := by
                  rw [← Finset.sum_mul]; dsimp only [S2]; ring
          linarith
        rw [div_pow, ← sub_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hM₀_pos)]
        exact hlow
      · filter_upwards [hp12_nn, hL_pos] with N hp12 hL
        have hM₀_pos : 0 < M₀ N := div_pos (pow_pos hL k) (by positivity)
        have hup : tildeP0 N ≤ S2 N k ^ 2 := by
          dsimp only [tildeP0, S2]; rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun B₂ _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.powersetCard_mono (Finset.sdiff_subset))
              fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hp12 _)
            (Finset.prod_nonneg fun _ _ ↦ hp12 _)
        rw [div_pow (S2 N k) (M₀ N)]
        exact div_le_div_of_nonneg_right hup (sq_pos_of_pos hM₀_pos).le
    have htilde_pos : ∀ᶠ N in atTop, 0 < tildeP0 N := by
      filter_upwards [htilde_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hL_pos] with N hN hL
      have hM₀_pos : 0 < M₀ N := div_pos (pow_pos hL k) (by positivity)
      exact (div_pos_iff_of_pos_right (sq_pos_of_pos hM₀_pos)).mp hN
    have hUnif2 := tendsto_uniform_prod_two_zero hn hm_sq hSymm hX2 (2 * k)
    have hbarP0_lim : Tendsto (fun N ↦ barP N 0 / M N) atTop (𝓝 1) := by
      have hratio : Tendsto (fun N ↦ barP N 0 / (tildeP0 N * Hexp N)) atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          ((hUnif2 (ε / 2) (half_pos hε)).and (hp12_nn.and htilde_pos))
        refine ⟨N₀, fun N hN ↦ ?_⟩
        obtain ⟨hUB, hp12n, htp⟩ := hN₀ N hN
        have hbar0_eq : barP N 0 =
            ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
              ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k,
                (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) *
                  (∏ l ∈ Finset.univ \ (B₂ ∪ B₃), q N l) := by simp [barP]
        have htilde_eq : tildeP0 N * Hexp N =
            ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
              ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k,
                (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) * Hexp N := by
          simp only [tildeP0, Finset.sum_mul, Finset.mul_sum]
        have hdiff : barP N 0 - tildeP0 N * Hexp N =
            ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
              ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k,
                (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) * Hexp N *
                  ((∏ l ∈ Finset.univ \ (B₂ ∪ B₃), q N l) * Kexp N - 1) := by
          rw [hbar0_eq, htilde_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun B₂ _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun B₃ _ ↦ ?_
          calc (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) *
                  (∏ l ∈ Finset.univ \ (B₂ ∪ B₃), q N l) -
                (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) * Hexp N
              = (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) *
                  ((∏ l ∈ Finset.univ \ (B₂ ∪ B₃), q N l) * (Hexp N * Kexp N) - Hexp N) := by
                rw [hHK N, mul_one]; ring
            _ = _ := by ring
        have hle : |barP N 0 - tildeP0 N * Hexp N| ≤ (ε / 2) * (tildeP0 N * Hexp N) := by
          rw [hdiff]
          calc |∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
                  ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k,
                    (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) * Hexp N *
                      ((∏ l ∈ Finset.univ \ (B₂ ∪ B₃), q N l) * Kexp N - 1)|
              ≤ ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
                  ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k,
                    |(∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) * Hexp N *
                      ((∏ l ∈ Finset.univ \ (B₂ ∪ B₃), q N l) * Kexp N - 1)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard k,
                  ∑ B₃ ∈ (Finset.univ \ B₂).powersetCard k,
                    (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) * Hexp N * (ε / 2) := by
                refine Finset.sum_le_sum fun B₂ hB₂ ↦ Finset.sum_le_sum fun B₃ hB₃ ↦ ?_
                have hnn : 0 ≤ (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h) * Hexp N :=
                  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hp12n _)
                    (Finset.prod_nonneg fun _ _ ↦ hp12n _)) (Real.exp_pos _).le
                have hcard : (B₂ ∪ B₃).card ≤ 2 * k := (Finset.card_union_le _ _).trans
                  (by rw [(Finset.mem_powersetCard.mp hB₂).2,
                    (Finset.mem_powersetCard.mp hB₃).2]; omega)
                rw [abs_mul, abs_of_nonneg hnn]
                exact mul_le_mul_of_nonneg_left (hUB (B₂ ∪ B₃) hcard).le hnn
            _ = (ε / 2) * (tildeP0 N * Hexp N) := by
                simp_rw [← Finset.sum_mul]; dsimp only [tildeP0]; simp_rw [← Finset.mul_sum]; ring
        have hden : 0 < tildeP0 N * Hexp N := mul_pos htp (Real.exp_pos _)
        have hHne : Hexp N ≠ 0 := (Real.exp_pos _).ne'
        have hrew : barP N 0 / (tildeP0 N * Hexp N) - 1 =
            (barP N 0 - tildeP0 N * Hexp N) / (tildeP0 N * Hexp N) := by
          field_simp [htp.ne', hHne]
        rw [Real.dist_eq, hrew, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
        exact hle.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hden)
      refine (by simpa using hratio.mul htilde_lim :
        Tendsto (fun N ↦ (barP N 0 / (tildeP0 N * Hexp N)) * (tildeP0 N / M₀ N ^ 2))
          atTop (𝓝 1)).congr' ?_
      filter_upwards [htilde_pos, hL_pos] with N htp hL
      have hM₀_pos : 0 < M₀ N := div_pos (pow_pos hL k) (by positivity)
      have hHne : Hexp N ≠ 0 := (Real.exp_pos _).ne'
      dsimp only [M]; field_simp [htp.ne', hHne, hM₀_pos.ne']
    have hcol_lim : Tendsto (fun N ↦ (∑ s ∈ Finset.Icc 1 k, barP N s) / M N) atTop (𝓝 0) := by
      let uSeq : ℕ → ℝ := fun N ↦
        ((m N : ℝ) * C₂' / ((n N : ℝ) * ((n N : ℝ) - 1))) / L N ^ 2
      have hu_lim : Tendsto uSeq atTop (𝓝 0) := by
        have hup : ∀ᶠ N in atTop, uSeq N ≤ (2 * C₂' / c ^ 2) / (m N : ℝ) := by
          filter_upwards [hc_ev, hn.eventually_ge_atTop 2, hm_atTop.eventually_ge_atTop 1,
            hdiv.eventually_gt_atTop 0] with N hκN hNn hmN hmn
          have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
          have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
            linarith
          have hm_pos : (0 : ℝ) < (m N : ℝ) := by linarith
          have hL2 : ((m N : ℝ) / (n N : ℝ) * c) ^ 2 ≤ L N ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hκN.le hmn.le) 2
          have hden_pos : 0 < ((m N : ℝ) / (n N : ℝ) * c) ^ 2 := by positivity
          have hfrac : (n N : ℝ) / ((n N : ℝ) - 1) ≤ 2 := by
            rw [div_le_iff₀ hn1_pos]; linarith [show (2 : ℝ) ≤ (n N : ℝ) from by exact_mod_cast hNn]
          calc uSeq N ≤ ((m N : ℝ) * C₂' / ((n N : ℝ) * ((n N : ℝ) - 1))) /
                  (((m N : ℝ) / (n N : ℝ) * c) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hL2
            _ = (C₂' / c ^ 2) * ((n N : ℝ) / ((n N : ℝ) - 1)) / (m N : ℝ) := by
                field_simp [hn_pos.ne', hn1_pos.ne', hm_pos.ne', hc.ne']
            _ ≤ (C₂' / c ^ 2) * 2 / (m N : ℝ) := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfrac (by positivity)) hm_pos.le
            _ = (2 * C₂' / c ^ 2) / (m N : ℝ) := by ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_const_nhds.div_atTop hm_atTop) ?_ hup
        filter_upwards [hn.eventually_ge_atTop 2] with N hNn
        have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
          linarith
        exact div_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₂'_pos.le)
          (mul_nonneg (Nat.cast_nonneg _) hn1_pos.le)) (sq_nonneg _)
      simp_rw [Finset.sum_div]
      refine tendsto_finset_sum_zero (Finset.Icc 1 k) (fun s N ↦ barP N s / M N) fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
      let C_s : ℝ := 2 * (k.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (k - s))
      have hterm_lim : Tendsto (fun N ↦ C_s * uSeq N) atTop (𝓝 0) := by
        simpa using hu_lim.const_mul C_s
      have hbound : ∀ᶠ N in atTop, |barP N s / M N| ≤ C_s * uSeq N := by
        filter_upwards [hC₂, hp11_nn, hp12_nn, hn.eventually_ge_atTop 2, hL_pos,
          hUnif2 1 zero_lt_one,
          hsum_p12_ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
          hu_lim.eventually (ge_mem_nhds zero_lt_one)] with
          N hX hp11n hp12n hNn hL hQ hsum12 hu1
        have hG : ∀ j, AEMeasurable (G N j) (P N) :=
          fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd
        have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
        have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
          linarith
        have hM₀_pos : 0 < M₀ N := div_pos (pow_pos hL k) (by positivity)
        have hM_pos : 0 < M N := mul_pos (sq_pos_of_pos hM₀_pos) (Real.exp_pos _)
        have hq_abs : ∀ (B₁ B₂ B₃ : Finset (Fin (m N))),
            B₁.card = s → B₂.card = k - s → B₃.card = k - s →
            |∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q N l| ≤ 2 * Hexp N := by
          intro B₁ B₂ B₃ hc1 hc2 hc3
          have hcard : (B₁ ∪ B₂ ∪ B₃).card ≤ 2 * k :=
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans (by omega)
          have h1 := hQ (B₁ ∪ B₂ ∪ B₃) hcard
          have h2 : |(∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q N l) * Kexp N| ≤ 2 := by
            have := abs_sub_abs_le_abs_sub ((∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q N l) *
              Kexp N) 1
            rw [abs_one] at this; linarith
          rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h2
          calc |∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q N l|
              = (|∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q N l| * Kexp N) * Hexp N := by
                rw [mul_assoc, mul_comm (Kexp N) (Hexp N), hHK N, mul_one]
            _ ≤ 2 * Hexp N := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        let prod3 (B₁ B₂ B₃ : Finset (Fin (m N))) : ℝ :=
          (∏ i ∈ B₁, p11 N i) * (∏ j ∈ B₂, p12 N j) * (∏ h ∈ B₃, p12 N h)
        have hprod3_nn : ∀ B₁ B₂ B₃, 0 ≤ prod3 B₁ B₂ B₃ := fun B₁ B₂ B₃ ↦
          mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hp11n _)
            (Finset.prod_nonneg fun _ _ ↦ hp12n _)) (Finset.prod_nonneg fun _ _ ↦ hp12n _)
        have hbar_abs : |barP N s| ≤ 2 * Hexp N * S1 N s * S2 N (k - s) ^ 2 := by
          dsimp only [barP]
          calc |∑ B₁ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard s,
                  ∑ B₂ ∈ (Finset.univ \ B₁).powersetCard (k - s),
                    ∑ B₃ ∈ (Finset.univ \ (B₁ ∪ B₂)).powersetCard (k - s),
                      prod3 B₁ B₂ B₃ * (∏ l ∈ Finset.univ \ (B₁ ∪ B₂ ∪ B₃), q N l)|
              ≤ ∑ B₁ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard s,
                  ∑ B₂ ∈ (Finset.univ \ B₁).powersetCard (k - s),
                    ∑ B₃ ∈ (Finset.univ \ (B₁ ∪ B₂)).powersetCard (k - s),
                      prod3 B₁ B₂ B₃ * (2 * Hexp N) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B₁ hB₁ ↦ ?_)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B₂ hB₂ ↦ ?_)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B₃ hB₃ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (hprod3_nn B₁ B₂ B₃)]
                exact mul_le_mul_of_nonneg_left (hq_abs B₁ B₂ B₃ (Finset.mem_powersetCard.mp hB₁).2
                  (Finset.mem_powersetCard.mp hB₂).2 (Finset.mem_powersetCard.mp hB₃).2)
                  (hprod3_nn B₁ B₂ B₃)
            _ ≤ ∑ B₁ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard s,
                  ∑ B₂ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard (k - s),
                    ∑ B₃ ∈ (Finset.univ : Finset (Fin (m N))).powersetCard (k - s),
                      prod3 B₁ B₂ B₃ * (2 * Hexp N) := by
                refine Finset.sum_le_sum fun B₁ _ ↦ ?_
                refine (Finset.sum_le_sum fun B₂ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.powersetCard_mono Finset.sdiff_subset) fun B₃ _ _ ↦
                    mul_nonneg (hprod3_nn _ _ _) (by positivity)).trans ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.powersetCard_mono Finset.sdiff_subset) fun B₂ _ _ ↦
                    Finset.sum_nonneg fun B₃ _ ↦ mul_nonneg (hprod3_nn _ _ _) (by positivity)
            _ = 2 * Hexp N * S1 N s * S2 N (k - s) ^ 2 := by
                dsimp only [S1, S2, prod3]; simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
        have hS1_le : S1 N s ≤ ((m N : ℝ) * C₂' / ((n N : ℝ) * ((n N : ℝ) - 1))) ^ s := by
          have h1 := sum_powersetCard_prod_le (m N) s hp11n
          have hfac : (1 : ℝ) ≤ (s.factorial : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos s)
          have hsum1 : ∑ i : Fin (m N), p11 N i ≤
              (m N : ℝ) * C₂' / ((n N : ℝ) * ((n N : ℝ) - 1)) := by
            simp only [p11, ← Finset.sum_div]
            exact div_le_div_of_nonneg_right ((sum_integral_descFactorial_degCount_le ha hG).trans
              (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)))
              (mul_pos hn_pos hn1_pos).le
          exact h1.trans ((div_le_self (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ hp11n _) s)
            hfac).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hp11n _) hsum1 s))
        have hS2_le : S2 N (k - s) ≤ (2 * L N) ^ (k - s) := by
          have h1 := sum_powersetCard_prod_le (m N) (k - s) hp12n
          have hfac : (1 : ℝ) ≤ ((k - s).factorial : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
          have hsum2 : ∑ i : Fin (m N), p12 N i ≤ 2 * L N := by
            rw [div_lt_iff₀ hL] at hsum12; exact hsum12.le
          exact h1.trans ((div_le_self (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ hp12n _) _)
            hfac).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hp12n _) hsum2 _))
        have hu_nn : 0 ≤ uSeq N := div_nonneg (div_nonneg
          (mul_nonneg (Nat.cast_nonneg _) hC₂'_pos.le) (mul_pos hn_pos hn1_pos).le) (sq_nonneg _)
        have hus : uSeq N ^ s ≤ uSeq N := pow_le_of_le_one hu_nn hu1 (by omega)
        have hS12_le : S1 N s * S2 N (k - s) ^ 2 ≤
            (2 : ℝ) ^ (2 * (k - s)) * L N ^ (2 * k) * uSeq N := by
          have hpowL : L N ^ (2 * (k - s)) * (L N ^ 2) ^ s = L N ^ (2 * k) := by
            rw [← pow_mul, ← pow_add, show 2 * (k - s) + 2 * s = 2 * k by omega]
          calc S1 N s * S2 N (k - s) ^ 2
              ≤ ((m N : ℝ) * C₂' / ((n N : ℝ) * ((n N : ℝ) - 1))) ^ s * ((2 * L N) ^ (k - s)) ^ 2 :=
                mul_le_mul hS1_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
                  Finset.prod_nonneg fun _ _ ↦ hp12n _) hS2_le 2)
                  (sq_nonneg _) (pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
                    hC₂'_pos.le) (mul_pos hn_pos hn1_pos).le) s)
            _ = (2 : ℝ) ^ (2 * (k - s)) * (L N ^ (2 * (k - s)) * (L N ^ 2) ^ s) * uSeq N ^ s := by
                have hLne : L N ≠ 0 := hL.ne'
                dsimp only [uSeq]
                simp only [mul_pow, div_pow, ← pow_mul, show (k - s) * 2 = 2 * (k - s) by ring]
                field_simp [hLne]
            _ = (2 : ℝ) ^ (2 * (k - s)) * L N ^ (2 * k) * uSeq N ^ s := by rw [hpowL]
            _ ≤ (2 : ℝ) ^ (2 * (k - s)) * L N ^ (2 * k) * uSeq N :=
                mul_le_mul_of_nonneg_left hus (by positivity)
        rw [abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
        calc |barP N s| ≤ 2 * Hexp N * (S1 N s * S2 N (k - s) ^ 2) := hbar_abs.trans_eq (by ring)
          _ ≤ 2 * Hexp N * ((2 : ℝ) ^ (2 * (k - s)) * L N ^ (2 * k) * uSeq N) :=
              mul_le_mul_of_nonneg_left hS12_le (by positivity)
          _ = C_s * uSeq N * M N := by
              dsimp only [C_s, M, M₀]
              rw [div_pow, ← pow_mul, mul_comm k 2]
              have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hfac]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hterm_lim.neg) hterm_lim
        (hbound.mono fun _ hN ↦ neg_le_of_abs_le hN) (hbound.mono fun _ hN ↦ le_of_abs_le hN)
    have hP_lim : Tendsto (fun N ↦
        (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = k ∧
            activeCommCount (fun i ↦ G N i ω) (u N) = k ∧
            minDegActiveCommCount (fun i ↦ G N i ω) a (v N) = k ∧
            activeCommCount (fun i ↦ G N i ω) (v N) = k} / M N) atTop (𝓝 1) := by
      have hsum_lim : Tendsto (fun N ↦ (barP N 0 + ∑ s ∈ Finset.Icc 1 k, barP N s) / M N)
          atTop (𝓝 1) := by
        simpa [add_div] using hbarP0_lim.add hcol_lim
      refine hsum_lim.congr' ?_
      filter_upwards [hn.eventually_ge_atTop 2, huv] with N hNn hNe
      rw [probReal_pair_minDegActiveCommCount_eq hNn ha (hIndep N) (hSymm N) hNe k]
      congr 1
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), show Finset.Ico 1 (k + 1) = Finset.Icc 1 k
        from rfl]
    obtain ⟨err, herr, hEv⟩ := mul_err_of_tendsto_div_one _ M hP_lim (by
      filter_upwards [hL_pos] with N hL
      have hM₀_pos : 0 < M₀ N := div_pos (pow_pos hL k) (by positivity)
      exact (mul_pos (sq_pos_of_pos hM₀_pos) (Real.exp_pos _)).ne')
    refine ⟨err, herr, hEv.mono fun N hN ↦ ?_⟩
    rw [hN]; dsimp only [M, M₀, L, Hexp]
    rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]; ring

/-- Asymptotic joint probability `P{d'_*(u) = d'(u) = k ∧ d'_*(v) = d'(v) = k}` for `u N ≠ v N`
under `n log n = O(m)`, `m = o(n log^2 n)`, `E[X_{i_*}^2] = O(1)`, and `0 < liminf κ_a`. -/
theorem tendsto_probReal_pair_minDegActiveCommCount_eq {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))} {a : ℕ} (ha : 1 ≤ a)
    (hn : Tendsto n atTop atTop)
    (hm_upper : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N)))
    (hκa : 0 < Filter.liminf (fun N ↦ kappaDegVal (n N) (m N) (P N) (G N) a) atTop)
    {u v : ∀ N, Fin (n N)} (huv : ∀ᶠ N in atTop, u N ≠ v N) (k : ℕ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      (P N).real {ω | minDegActiveCommCount (fun i ↦ G N i ω) a (u N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (u N) = k ∧
          minDegActiveCommCount (fun i ↦ G N i ω) a (v N) = k ∧
          activeCommCount (fun i ↦ G N i ω) (v N) = k} =
        (kappaDegVal (n N) (m N) (P N) (G N) a ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) *
          ((m N : ℝ) / (n N : ℝ)) ^ (2 * k) *
          Real.exp (-2 * ((m N : ℝ) / (n N : ℝ)) * kappaVal (n N) (m N) (P N) (G N)) *
            (1 + err N) :=
  tendsto_probReal_pair_minDegActiveCommCount_eq_of_div_atTop ha hn
    (isLittleO_sq_of_isLittleO_mul_log_sq hn hm_upper)
    (tendsto_div_atTop_of_isBigO_mul_log hn hm_lower).1 hIndep hSymm hX2 hκa huv k

end LemmaABPlus

end Papers.arxiv_2602_02166

end
