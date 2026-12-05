module

/- Source paper attribution (adapted work):
   Adapted from: Aimin Guo, "Exceptional sets for compositions involving Euler's
   function, the sum-of-divisors function and Dedekind's function", arXiv:2608.19972,
   https://arxiv.org/abs/2608.19972. Copyright (c) 2026 Aimin Guo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2608_19972.Preliminaries

/-!
# Fixed-Threshold Exceptional Sets for `φ(ψ(n))` and `φ(σ(n))`

This module formalizes the quantitative exceptional-set estimates for fixed thresholds `c > 0`:
for `fixedPhiPsiSet c x = {1 ≤ n ≤ x : c * n ≤ φ(ψ(n))}` and
`fixedPhiSigmaSet c x = {1 ≤ n ≤ x : c * n ≤ φ(σ(n))}`, both cardinalities satisfy the upper
bound `O_c(x / (iterLog 3 x)^2)` as `x → +∞`, and in particular are `o(x)`. It also includes
non-vacuity and negative benchmark cardinality bounds at `c = 1`.

## Main declarations

- `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_isBigO`:
  `((fixedPhiPsiSet c x).card : ℝ) =O[atTop] (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2)` for `c > 0`.
- `Papers.arxiv_2608_19972.card_fixedPhiSigmaSet_isBigO`:
  `((fixedPhiSigmaSet c x).card : ℝ) =O[atTop] (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2)` for `c > 0`.
- `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_isLittleO`:
  `((fixedPhiPsiSet c x).card : ℝ) =o[atTop] (fun x : ℝ ↦ x)` for `c > 0`.
- `Papers.arxiv_2608_19972.card_fixedPhiSigmaSet_isLittleO`:
  `((fixedPhiSigmaSet c x).card : ℝ) =o[atTop] (fun x : ℝ ↦ x)` for `c > 0`.
- `Papers.arxiv_2608_19972.fixed_threshold_exceptional_sets`: combined statement of all four
  asymptotic estimates for fixed `c > 0`.
- `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_one_39270_pos`,
  `Papers.arxiv_2608_19972.card_fixedPhiPsiSet_one_six_le`: concrete non-vacuity and upper-bound
  witnesses at `c = 1`.

## Source correspondence

- `main.tex` (`arXiv:2608.19972`):
  - Section 1 (`\label{thm:fixed-c}`, `\label{main-thm}`, `\label{eq:phi-sigma-fixed-c}`) and
    Section 3 (lines 902–1257): `card_fixedPhiPsiSet_isBigO`, `card_fixedPhiSigmaSet_isBigO`,
    `card_fixedPhiPsiSet_isLittleO`, `card_fixedPhiSigmaSet_isLittleO`,
    `fixed_threshold_exceptional_sets`.
  - Acknowledgments (line 1705, `n = 39270`): `card_fixedPhiPsiSet_one_39270_pos`; negative
    benchmark (`n = 6`, via `six_notMem_fixedPhiPsiSet_one`): `card_fixedPhiPsiSet_one_six_le`.
-/

@[expose] public section

namespace Papers.arxiv_2608_19972

open Asymptotics Filter Finset
open scoped Topology

private lemma card_fixedThresholdSet_isBigO
    {c : ℝ} (hc : 0 < c) (f : ℕ → ℕ) (A : ℝ → Finset ℕ)
    (hA : ∀ x : ℝ, ∀ n : ℕ,
      n ∈ A x ↔ 1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ c * (n : ℝ) ≤ (Nat.totient (f n) : ℝ))
    (hf_ge : ∀ n : ℕ, n ≤ f n)
    (hdiv : ∃ c₀ > 0, ∃ C_E > 0, ∃ X₁ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₁ ∧
      ∀ x : ℝ, X₁ ≤ x →
        ∃ E ⊆ Finset.Icc 1 ⌊x⌋₊,
          (E.card : ℝ) ≤ C_E * (x / (iterLog 3 x) ^ 2) ∧
          ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
            ∀ (p a : ℕ), p.Prime → (p ^ a : ℝ) < c₀ * (iterLog 2 x / iterLog 3 x) →
              p ^ a ∣ n.totient ∧ p ^ a ∣ f n)
    (hmom : ∃ C_f > 0, ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) / (n : ℝ)) ^ 2 ≤ C_f * x) :
    (fun x : ℝ ↦ ((A x).card : ℝ)) =O[atTop] (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2) := by
  obtain ⟨c₀, hc₀, C_E, hCE_pos, X₁, hX₁_exp, hE_spec⟩ := hdiv
  obtain ⟨C_f, hCf_pos, hCf⟩ := hmom
  obtain ⟨Y₀, hY₀_gt1, hMert⟩ := exists_prod_prime_lt_one_sub_inv_lt_inv_log
  let y : ℝ → ℝ := fun x ↦ c₀ * (iterLog 2 x / iterLog 3 x)
  have hev_y : ∀ᶠ x : ℝ in atTop, Y₀ ≤ y x :=
    (tendsto_smallDivisorThreshold_atTop hc₀).eventually (eventually_ge_atTop Y₀)
  have hev_half : ∀ᶠ x : ℝ in atTop, (1 / 2) * iterLog 3 x ≤ Real.log (y x) :=
    eventually_half_iterLog_three_le_log_smallDivisorThreshold hc₀
  refine IsBigO.of_bound (C_E + 4 * C_f / c ^ 2) ?_
  filter_upwards [eventually_ge_atTop X₁, hev_y, hev_half] with x hxX₁ hxy hy_half
  have hx_exp : Real.exp (Real.exp (Real.exp 1)) < x := lt_of_lt_of_le hX₁_exp hxX₁
  have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).le.trans hx_exp.le
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hlog3_gt1 : 1 < iterLog 3 x := one_lt_iterLog_three_of_exp_exp_exp_lt hx_exp
  have hlog3_pos : 0 < iterLog 3 x := zero_lt_one.trans hlog3_gt1
  have hy_gt1 : 1 < y x := hY₀_gt1.trans_le hxy
  have hlogy_pos : 0 < Real.log (y x) := Real.log_pos hy_gt1
  obtain ⟨E, _, hE_card, hE_div⟩ := hE_spec x hxX₁
  have hMert_x : ∏ p ∈ Nat.primesBelow ⌈y x⌉₊, (1 - 1 / (p : ℝ)) < 1 / Real.log (y x) :=
    hMert (y x) hxy
  have hB_elem : ∀ n ∈ A x \ E,
      (c * Real.log (y x)) ^ 2 ≤ ((f n : ℝ) / (n : ℝ)) ^ 2 := by
    intro n hn
    rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnE⟩
    rw [hA] at hnA
    rcases hnA with ⟨hn1, hn_fl, hcn_le⟩
    have hnI : n ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨hn1, hn_fl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hfn_pos_nat : 0 < f n := hn1.trans (hf_ge n)
    have hfn_ne : f n ≠ 0 := hfn_pos_nat.ne'
    have hfn_pos : (0 : ℝ) < (f n : ℝ) := Nat.cast_pos.mpr hfn_pos_nat
    have hdiv_primes : ∀ p : ℕ, p.Prime → (p : ℝ) < y x → p ∣ f n := by
      intro p hp hpy
      have hp1 : (p ^ 1 : ℝ) < c₀ * (iterLog 2 x / iterLog 3 x) := by simpa [y] using hpy
      simpa using (hE_div n hnI hnE p 1 hp hp1).2
    have htot_le : (Nat.totient (f n) : ℝ) ≤
        (f n : ℝ) * ∏ p ∈ Nat.primesBelow ⌈y x⌉₊, (1 - 1 / (p : ℝ)) :=
      totient_le_mul_prod_prime_lt hfn_ne hdiv_primes
    have htot_lt : (Nat.totient (f n) : ℝ) < (f n : ℝ) / Real.log (y x) := by
      calc
        (Nat.totient (f n) : ℝ)
            ≤ (f n : ℝ) * ∏ p ∈ Nat.primesBelow ⌈y x⌉₊, (1 - 1 / (p : ℝ)) := htot_le
        _ < (f n : ℝ) * (1 / Real.log (y x)) := mul_lt_mul_of_pos_left hMert_x hfn_pos
        _ = (f n : ℝ) / Real.log (y x) := by ring
    have hmul_lt : c * (n : ℝ) * Real.log (y x) < (f n : ℝ) :=
      (lt_div_iff₀ hlogy_pos).mp (hcn_le.trans_lt htot_lt)
    have hratio_lt : c * Real.log (y x) < (f n : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      calc
        c * Real.log (y x) * (n : ℝ) = c * (n : ℝ) * Real.log (y x) := by ring
        _ < (f n : ℝ) := hmul_lt
    exact pow_le_pow_left₀ (mul_nonneg hc.le hlogy_pos.le) hratio_lt.le 2
  have hB_sub : A x \ E ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro n hn
    have hnA := (Finset.mem_sdiff.mp hn).1
    rw [hA] at hnA
    exact Finset.mem_Icc.mpr ⟨hnA.1, hnA.2.1⟩
  have hsum_B : ((A x \ E).card : ℝ) * (c * Real.log (y x)) ^ 2 ≤ C_f * x := by
    calc
      ((A x \ E).card : ℝ) * (c * Real.log (y x)) ^ 2
          = ∑ _ ∈ A x \ E, (c * Real.log (y x)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ A x \ E, ((f n : ℝ) / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum hB_elem
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦ sq_nonneg _
      _ ≤ C_f * x := hCf x hx1
  have hden_lb : c ^ 2 * ((iterLog 3 x) ^ 2 / 4) ≤ (c * Real.log (y x)) ^ 2 := by
    have hhalf_sq : ((1 / 2 : ℝ) * iterLog 3 x) ^ 2 ≤ (Real.log (y x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hy_half 2
    calc
      c ^ 2 * ((iterLog 3 x) ^ 2 / 4)
          = c ^ 2 * ((1 / 2 : ℝ) * iterLog 3 x) ^ 2 := by ring
      _ ≤ c ^ 2 * (Real.log (y x)) ^ 2 :=
            mul_le_mul_of_nonneg_left hhalf_sq (sq_nonneg c)
      _ = (c * Real.log (y x)) ^ 2 := by ring
  have hB_card : ((A x \ E).card : ℝ) ≤ (4 * C_f / c ^ 2) * (x / (iterLog 3 x) ^ 2) := by
    have hcy_pos : 0 < (c * Real.log (y x)) ^ 2 := sq_pos_of_pos (mul_pos hc hlogy_pos)
    have hlb_pos : 0 < c ^ 2 * ((iterLog 3 x) ^ 2 / 4) := by positivity
    calc
      ((A x \ E).card : ℝ)
          ≤ (C_f * x) / (c * Real.log (y x)) ^ 2 := (le_div_iff₀ hcy_pos).mpr hsum_B
      _ ≤ (C_f * x) / (c ^ 2 * ((iterLog 3 x) ^ 2 / 4)) :=
            div_le_div_of_nonneg_left (mul_nonneg hCf_pos.le hx0) hlb_pos hden_lb
      _ = (4 * C_f / c ^ 2) * (x / (iterLog 3 x) ^ 2) := by
            field_simp [hc.ne', hlog3_pos.ne']
  have hA_sub : A x ⊆ (A x \ E) ∪ E := by
    intro n hn
    by_cases hnE : n ∈ E
    · exact Finset.mem_union_right _ hnE
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn, hnE⟩)
  have hA_card : ((A x).card : ℝ) ≤ (C_E + 4 * C_f / c ^ 2) * (x / (iterLog 3 x) ^ 2) := by
    have hcard_nat : (A x).card ≤ (A x \ E).card + E.card :=
      (Finset.card_le_card hA_sub).trans (Finset.card_union_le _ _)
    have hcard_real : ((A x).card : ℝ) ≤ ((A x \ E).card : ℝ) + (E.card : ℝ) := by
      exact_mod_cast hcard_nat
    calc
      ((A x).card : ℝ)
          ≤ ((A x \ E).card : ℝ) + (E.card : ℝ) := hcard_real
      _ ≤ (4 * C_f / c ^ 2) * (x / (iterLog 3 x) ^ 2) + C_E * (x / (iterLog 3 x) ^ 2) :=
            add_le_add hB_card hE_card
      _ = (C_E + 4 * C_f / c ^ 2) * (x / (iterLog 3 x) ^ 2) := by ring
  have hnorm_rhs : ‖x / (iterLog 3 x) ^ 2‖ = x / (iterLog 3 x) ^ 2 :=
    Real.norm_of_nonneg (div_nonneg hx0 (sq_nonneg _))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), hnorm_rhs]
  exact hA_card

private lemma isLittleO_of_isBigO_div_iterLog_three_sq {F : ℝ → ℝ}
    (hF : F =O[atTop] (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2)) :
    F =o[atTop] (fun x : ℝ ↦ x) := by
  have ho_div : (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2) =o[atTop] (fun x : ℝ ↦ x) := by
    rw [isLittleO_iff]
    intro ε hε
    have ht_inv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (iterLog 3 x) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_iterLog_atTop 3))
    have hev_inv : ∀ᶠ x : ℝ in atTop, (1 : ℝ) / (iterLog 3 x) ^ 2 < ε :=
      ht_inv.eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hev_inv] with x hx0 hx_inv
    rw [Real.norm_of_nonneg (div_nonneg hx0 (sq_nonneg _)), Real.norm_of_nonneg hx0]
    calc
      x / (iterLog 3 x) ^ 2 = ((1 : ℝ) / (iterLog 3 x) ^ 2) * x := by ring
      _ ≤ ε * x := mul_le_mul_of_nonneg_right hx_inv.le hx0
  exact hF.trans_isLittleO ho_div

/-- Quantitative exceptional-set bound for `φ(ψ(n))`: for every fixed `c > 0`,
`#{1 ≤ n ≤ x : φ(ψ(n)) ≥ c * n} = O_c(x / (iterLog 3 x)^2)` as `x → +∞`. -/
theorem card_fixedPhiPsiSet_isBigO {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((fixedPhiPsiSet c x).card : ℝ)) =O[atTop]
      (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2) :=
  card_fixedThresholdSet_isBigO hc ArithmeticFunction.dedekindPsi (fixedPhiPsiSet c)
    (fun _ _ ↦ mem_fixedPhiPsiSet) self_le_dedekindPsi div_lemma second_moment_dedekindPsi_le

/-- Quantitative exceptional-set bound for `φ(σ(n))`: for every fixed `c > 0`,
`#{1 ≤ n ≤ x : φ(σ(n)) ≥ c * n} = O_c(x / (iterLog 3 x)^2)` as `x → +∞`. -/
theorem card_fixedPhiSigmaSet_isBigO {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((fixedPhiSigmaSet c x).card : ℝ)) =O[atTop]
      (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2) :=
  card_fixedThresholdSet_isBigO hc (ArithmeticFunction.sigma 1) (fixedPhiSigmaSet c)
    (fun _ _ ↦ mem_fixedPhiSigmaSet) self_le_sigma_one div_lemma1 second_moment_sigma_one_le

/-- Density-zero bound for `φ(ψ(n))`: for every fixed `c > 0`,
`#{1 ≤ n ≤ x : φ(ψ(n)) ≥ c * n} = o(x)` as `x → +∞`. -/
theorem card_fixedPhiPsiSet_isLittleO {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((fixedPhiPsiSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) :=
  isLittleO_of_isBigO_div_iterLog_three_sq (card_fixedPhiPsiSet_isBigO hc)

/-- Density-zero bound for `φ(σ(n))`: for every fixed `c > 0`,
`#{1 ≤ n ≤ x : φ(σ(n)) ≥ c * n} = o(x)` as `x → +∞`. -/
theorem card_fixedPhiSigmaSet_isLittleO {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((fixedPhiSigmaSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) :=
  isLittleO_of_isBigO_div_iterLog_three_sq (card_fixedPhiSigmaSet_isBigO hc)

/-- Combined fixed-threshold exceptional-set theorem: for every `c > 0`, both
`#{1 ≤ n ≤ x : φ(ψ(n)) ≥ c * n}` and `#{1 ≤ n ≤ x : φ(σ(n)) ≥ c * n}` are
`O_c(x / (iterLog 3 x)^2)` and in particular `o(x)` as `x → +∞`. -/
theorem fixed_threshold_exceptional_sets {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((fixedPhiPsiSet c x).card : ℝ)) =O[atTop]
      (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2) ∧
    (fun x : ℝ ↦ ((fixedPhiSigmaSet c x).card : ℝ)) =O[atTop]
      (fun x : ℝ ↦ x / (iterLog 3 x) ^ 2) ∧
    (fun x : ℝ ↦ ((fixedPhiPsiSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) ∧
    (fun x : ℝ ↦ ((fixedPhiSigmaSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) :=
  ⟨card_fixedPhiPsiSet_isBigO hc, card_fixedPhiSigmaSet_isBigO hc,
    card_fixedPhiPsiSet_isLittleO hc, card_fixedPhiSigmaSet_isLittleO hc⟩

/-- Non-vacuity witness at `c = 1`: `fixedPhiPsiSet 1 39270` is nonempty (`card ≥ 1`), since
Soundararajan's counterexample `n = 39270` satisfies `39270 < φ(ψ(39270))`. -/
theorem card_fixedPhiPsiSet_one_39270_pos : 1 ≤ (fixedPhiPsiSet 1 39270).card :=
  Finset.card_pos.mpr ⟨39270, mem_fixedPhiPsiSet_one_39270⟩

/-- Negative cardinality witness at `c = 1` and `x = 6`: since `6 ∉ fixedPhiPsiSet 1 6`,
at most `5` integers in `[1, 6]` belong to `fixedPhiPsiSet 1 6`. -/
theorem card_fixedPhiPsiSet_one_six_le : (fixedPhiPsiSet 1 6).card ≤ 5 := by
  have hsub : fixedPhiPsiSet 1 6 ⊆ Finset.Icc 1 5 := by
    intro n hn
    have hn_mem := hn
    rw [mem_fixedPhiPsiSet] at hn
    have hfl : ⌊(6 : ℝ)⌋₊ = 6 := by norm_num
    rw [hfl] at hn
    have hne : n ≠ 6 := by
      rintro rfl
      exact six_notMem_fixedPhiPsiSet_one hn_mem
    exact Finset.mem_Icc.mpr ⟨hn.1, by omega⟩
  exact (Finset.card_le_card hsub).trans (by simp)

end Papers.arxiv_2608_19972
