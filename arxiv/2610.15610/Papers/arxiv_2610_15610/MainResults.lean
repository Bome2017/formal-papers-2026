module

public import Papers.arxiv_2610_15610.BlockLowerBound
public import Papers.arxiv_2610_15610.UpperBounds

/-!
# Main Theorems on Exact Orders of Diagonal and Minimax Recovery

This module formalizes the main theorems of Solodky and Volynets (`arXiv:2610.15610v1`),
combining the upper bounds for `S^\theta` summation methods with the bulk and turning-point block
lower bounds:

1. **Threshold reduction and finite-support `ℓ^p` norm helpers**: extending small-`δ` lower
   bounds to `(0, 1)` via monotonicity in `δ`.
2. **Minimax lower bound (Theorem 3.1, item (ii))**:
   `minimaxError s p μ δ ≥ c δ^{e_{\mathrm{tr}}}` for all `s ≥ 4/3` or `p ≤ 4/3`.
3. **Finite diagonal lower bound (Theorem 3.1, item (i), Eq. (3.5))**:
   `diagError s p μ δ Ω ν ≥ c δ^{e_{\mathrm{tr}}}` for every nonempty finite `Ω ⊂ ℕ` and every
   real weight sequence `ν`, with `c = c(s, p, μ) > 0` independent of `Ω`, `ν`, and `card(Ω)`,
   covering both the regular regime and the non-convex/unbalanced regime `s < 4/3 < p`.
4. **Upper bounds for `S^\theta` methods and minimax risk (Theorem 3.1, items (ii)--(iii),
   Eq. (3.6))**: matching `O(δ^{e_{\mathrm{tr}}})` rates away from
   `s = 4/3, p = 4/3` and `O(δ^{e_{\mathrm{tr}}} (log(e / δ))^{1/4})` at the critical lines.
5. **Well-posedness and ill-posedness dichotomy (Remark 5.2)**: exact `O(δ)`
   minimax accuracy for `1 ≤ p < 4/3` (`s ≠ 4/3`) versus `e_{\mathrm{tr}} < 1` for `p > 4/3`.
6. **Numerical example parameters (Section 6)**: exact parameter verification at
   `s = p = 2, μ = 4` (`β = 15/4`, `ρ = 4`, `e_{\mathrm{tr}} = 15/16`) and the order-`4`
   Zygmund method.

## Main declarations

* `Papers.arxiv_2610_15610.minimaxError_lower_bound`
* `Papers.arxiv_2610_15610.diagError_lower_bound`
* `Papers.arxiv_2610_15610.thetaMethod_optTruncation_upper`
* `Papers.arxiv_2610_15610.minimaxError_order`
* `Papers.arxiv_2610_15610.main_diagonal_recovery_theorem`
* `Papers.arxiv_2610_15610.wellPosed_order_delta_of_lt_four_thirds`
* `Papers.arxiv_2610_15610.illPosed_strict_exponent_of_gt_four_thirds`
* `Papers.arxiv_2610_15610.numerical_example_s2_p2_mu4_params`

## Source correspondence

* `HerMin_20261011_en.tex` (`arXiv:2610.15610v1`):
  - Section 3, Theorem 3.1:
    - Item (i), Eq. (3.5): `Papers.arxiv_2610_15610.diagError_lower_bound`.
    - Item (ii), Eq. (3.6): `Papers.arxiv_2610_15610.minimaxError_lower_bound`,
      `Papers.arxiv_2610_15610.minimaxError_order`.
    - Item (iii): `Papers.arxiv_2610_15610.thetaMethod_optTruncation_upper`.
    - Full Theorem 3.1: `Papers.arxiv_2610_15610.main_diagonal_recovery_theorem`.
  - Section 5.1 (Proof of Theorem 3.1): proved directly via
    `two_point_minimaxError_lower`, `exists_block_hermite_lower_bounds`, and
    `optTruncation_accuracy_bound`.
  - Section 5, Remark 5.2:
    `Papers.arxiv_2610_15610.wellPosed_order_delta_of_lt_four_thirds`,
    `Papers.arxiv_2610_15610.illPosed_strict_exponent_of_gt_four_thirds`.
  - Section 6:
    `Papers.arxiv_2610_15610.numerical_example_s2_p2_mu4_params`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2610_15610

/-! ### 1. Threshold reduction in `δ` and finite-support `ℓ^p` helpers -/

private lemma lower_bound_of_small_delta {s p : ℝ≥0∞} {μ : ℝ} (hμ : max 0 (barAExp s) < μ)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {E : ℝ → ℝ≥0∞}
    (hE_mono : ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → δ₁ ≤ δ₂ → δ₂ < 1 → E δ₁ ≤ E δ₂)
    {c : ℝ} (hc : 0 < c)
    (hsmall : ∀ {δ : ℝ}, 0 < δ → δ < (N₀ : ℝ) ^ (-rhoExp s p μ) →
      ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ E δ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal
      (min c ((c / 2) * (N₀ : ℝ) ^ (-betaExp s μ)) * δ ^ trExp s p μ) ≤ E δ := by
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  have hβ_pos : 0 < betaExp s μ := betaExp_pos hbarA_lt
  have hρ_pos : 0 < rhoExp s p μ := rhoExp_pos hbarA_lt
  have he_pos : 0 < trExp s p μ := trExp_pos hbarA_lt
  have he_le1 : trExp s p μ ≤ 1 := trExp_le_one hbarA_lt
  have hN₀_ge1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hN₀_pos : (0 : ℝ) < N₀ := by positivity
  let δ₀ : ℝ := (N₀ : ℝ) ^ (-rhoExp s p μ)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hN₀_pos _
  let c' : ℝ := min c ((c / 2) * (N₀ : ℝ) ^ (-betaExp s μ))
  change ENNReal.ofReal (c' * δ ^ trExp s p μ) ≤ E δ
  by_cases hlt : δ < δ₀
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hsmall hδ0 hlt)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hδ0.le _)
  · push Not at hlt
    have hhalf_pos : 0 < δ₀ / 2 := half_pos hδ₀_pos
    have hhalf_lt_δ₀ : δ₀ / 2 < δ₀ := half_lt_self hδ₀_pos
    have hhalf_le_δ : δ₀ / 2 ≤ δ := hhalf_lt_δ₀.le.trans hlt
    have h2_pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-trExp s p μ) := by
      have h1 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-trExp s p μ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg he_le1)
      rwa [Real.rpow_neg_one, ← one_div] at h1
    have hδ₀_pow : δ₀ ^ trExp s p μ = (N₀ : ℝ) ^ (-betaExp s μ) := by
      dsimp [δ₀]
      rw [← Real.rpow_mul hN₀_pos.le]
      congr 1
      rw [trExp_def]
      have hρ_ne : rhoExp s p μ ≠ 0 := hρ_pos.ne'
      field_simp [hρ_ne]
    have hhalf_pow :
        (δ₀ / 2) ^ trExp s p μ = (2 : ℝ) ^ (-trExp s p μ) * (N₀ : ℝ) ^ (-betaExp s μ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hδ₀_pos.le (by positivity), hδ₀_pow,
        ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two, neg_one_mul, mul_comm]
    have hδ_pow_le1 : δ ^ trExp s p μ ≤ 1 :=
      Real.rpow_le_one hδ0.le hδ1.le he_pos.le
    have hconst_le : c' * δ ^ trExp s p μ ≤ c * (δ₀ / 2) ^ trExp s p μ := by
      calc
        c' * δ ^ trExp s p μ
          ≤ ((c / 2) * (N₀ : ℝ) ^ (-betaExp s μ)) * 1 :=
            mul_le_mul (min_le_right _ _) hδ_pow_le1 (Real.rpow_nonneg hδ0.le _) (by positivity)
        _ = c * ((1 / 2 : ℝ) * (N₀ : ℝ) ^ (-betaExp s μ)) := by ring
        _ ≤ c * ((2 : ℝ) ^ (-trExp s p μ) * (N₀ : ℝ) ^ (-betaExp s μ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hN₀_pos.le _)) hc.le
        _ = c * (δ₀ / 2) ^ trExp s p μ := by rw [hhalf_pow]
    exact (ENNReal.ofReal_le_ofReal hconst_le).trans
      ((hsmall hhalf_pos hhalf_lt_δ₀).trans (hE_mono hhalf_pos hhalf_le_δ hδ1))

private lemma optTruncation_ge_of_delta_lt {s p : ℝ≥0∞} {μ : ℝ} (hμ : max 0 (barAExp s) < μ)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_lt : δ < (N₀ : ℝ) ^ (-rhoExp s p μ)) :
    N₀ ≤ optTruncation s p μ δ := by
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  have hρ_pos : 0 < rhoExp s p μ := rhoExp_pos hbarA_lt
  have hN₀_pos : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  rw [optTruncation_def]
  have h1 : ((N₀ : ℝ) ^ (-rhoExp s p μ)) ^ (-(1 / rhoExp s p μ)) < δ ^ (-(1 / rhoExp s p μ)) :=
    Real.rpow_lt_rpow_of_neg hδ0 hδ_lt (neg_neg_iff_pos.mpr (one_div_pos.mpr hρ_pos))
  rw [← Real.rpow_mul hN₀_pos.le,
    show -rhoExp s p μ * -(1 / rhoExp s p μ) = 1 by field_simp [hρ_pos.ne'],
    Real.rpow_one] at h1
  exact Nat.le_of_lt (Nat.cast_lt.mp (h1.trans_le (Nat.le_ceil _)))

private lemma lp_finset_sum_single_apply (p : ℝ≥0∞) (S : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ S, c j • lp.single (E := fun _ : ℕ ↦ ℝ) (p := p) j (1 : ℝ)) k =
      if k ∈ S then c k else 0 := by
  classical
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro hk'
      exact absurd hk hk'
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
    simp [Pi.single_eq_of_ne hkj]

private lemma lp_norm_finset_sum_single_le {p : ℝ≥0∞} (hp : 1 ≤ p) (S : Finset ℕ) (c : ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ k ∈ S, |c k| ≤ M) :
    ‖∑ j ∈ S, c j • lp.single (E := fun _ : ℕ ↦ ℝ) (p := p) j (1 : ℝ)‖ ≤
      M * (S.card : ℝ) ^ (p⁻¹).toReal := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let ξ : lp (fun _ : ℕ ↦ ℝ) p :=
    ∑ j ∈ S, c j • lp.single (E := fun _ : ℕ ↦ ℝ) (p := p) j (1 : ℝ)
  change ‖ξ‖ ≤ M * (S.card : ℝ) ^ (p⁻¹).toReal
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
    rw [lp.norm_eq_ciSup]
    refine ciSup_le fun k ↦ ?_
    rw [Real.norm_eq_abs, lp_finset_sum_single_apply]
    split_ifs with hk
    · exact hc k hk
    · simpa using hM
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have htsum := lp.norm_rpow_eq_tsum hp0 ξ
    simp_rw [Real.norm_eq_abs] at htsum
    have hsupp : ∀ k ∉ S, |ξ k| ^ p.toReal = 0 := fun k hk ↦ by
      dsimp [ξ]
      simp only [lp_finset_sum_single_apply, hk, ↓reduceIte, abs_zero, Real.zero_rpow hp0.ne']
    have hsum : ∑ k ∈ S, |ξ k| ^ p.toReal ≤ (S.card : ℝ) * M ^ p.toReal := by
      calc
        ∑ k ∈ S, |ξ k| ^ p.toReal
          ≤ ∑ _k ∈ S, M ^ p.toReal := Finset.sum_le_sum fun k hk ↦ by
              have hξk : ξ k = c k := by
                dsimp [ξ]
                simp only [lp_finset_sum_single_apply, hk, ↓reduceIte]
              rw [hξk]
              exact Real.rpow_le_rpow (abs_nonneg _) (hc k hk) hp0.le
        _ = (S.card : ℝ) * M ^ p.toReal := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [tsum_eq_sum hsupp] at htsum
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum
      (one_div_nonneg.mpr hp0.le)
    rw [← htsum, ← Real.rpow_mul (norm_nonneg ξ), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
      ← Real.rpow_mul hM, mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
    rw [ENNReal.toReal_inv, ← one_div, mul_comm]
    exact hpow

private lemma sum_ite_mem_eq_sum_inter (A B : Finset ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ A, if k ∈ B then g k else 0) = ∑ k ∈ A ∩ B, g k := by
  rw [← Finset.sum_filter]
  congr 1

/-! ### 2. Minimax lower bound (Theorem 3.1, item (ii)) -/

/-- **Minimax lower bound (Theorem 3.1, item (ii))**: for `1 ≤ s, p ≤ ∞`, `μ > max(0, \bar a(s))`,
and `s ≥ 4/3` or `p ≤ 4/3`, there exists `c > 0` depending only on `s, p, μ` such that
`\mathcal{E}_\delta(W_s^\mu, \Psi, C(\mathbb R), \ell_p) \ge c \delta^{e_{\mathrm{tr}}}`
for every `0 < δ < 1`. -/
theorem minimaxError_lower_bound {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ)
    (hsp : (4 / 3 : ℝ≥0∞) ≤ s ∨ p ≤ (4 / 3 : ℝ≥0∞)) :
    ∃ c > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ minimaxError s p μ δ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  have hμ_pos : 0 < μ := (le_max_left 0 (barAExp s)).trans_lt hμ
  by_cases hp43 : p ≤ (4 / 3 : ℝ≥0∞)
  · refine ⟨Real.pi ^ (-(1 / 4 : ℝ)), Real.rpow_pos_of_pos Real.pi_pos _, fun {δ} hδ0 hδ1 ↦ ?_⟩
    let g : Lp ℝ 2 (volume : Measure ℝ) := δ • TauCeti.hermiteFunctionLp ℝ 0
    let ξ : lp (fun _ : ℕ ↦ ℝ) p :=
      δ • lp.single (E := fun _ : ℕ ↦ ℝ) (p := p) 0 (1 : ℝ)
    have hg_mem : g ∈ weightedWienerBall s μ :=
      smul_mem_weightedWienerBall hs0 (by rw [abs_of_pos hδ0]; exact hδ1.le)
        (hermiteFunctionLp_zero_mem_weightedWienerBall s μ)
    have hξ_eq : ∀ k : ℕ, ξ k = hermiteCoeff g k := fun k ↦ by
      dsimp [ξ, g]
      rw [hermiteCoeff_smul, hermiteCoeff_hermiteFunctionLp]
      by_cases hk : k = 0 <;> simp [hk]
    have hξ_norm : ‖ξ‖ ≤ δ := by
      dsimp [ξ]
      rw [norm_smul, lp.norm_single hp_pos, Real.norm_of_nonneg hδ0.le]
      simp
    have hg_norm : eLpNorm (g : ℝ → ℝ) ⊤ volume =
        ENNReal.ofReal (Real.pi ^ (-(1 / 4 : ℝ)) * δ ^ trExp s p μ) := by
      dsimp [g]
      rw [eLpNorm_congr_ae (Lp.coeFn_smul δ (TauCeti.hermiteFunctionLp ℝ 0)),
        eLpNorm_const_smul, eLpNorm_hermiteFunctionLp_zero, Real.eNorm_eq_ofReal_abs,
        abs_of_pos hδ0, ← ENNReal.ofReal_mul hδ0.le, trExp_eq_one_of_le hp_pos hp43 hbarA_lt,
        Real.rpow_one, mul_comm]
    exact hg_norm ▸ two_point_minimaxError_lower hg_mem hξ_eq hξ_norm
  · have hp_gt : (4 / 3 : ℝ≥0∞) < p := lt_of_not_ge hp43
    have hs43 : (4 / 3 : ℝ≥0∞) ≤ s := hsp.resolve_right hp43
    have hbarA_eq : barAExp s = aExp s := barAExp_eq_aExp hs43
    have haPlus_eq : aPlusExp p = aExp p := aPlusExp_eq_aExp hp_gt.le
    have hβ_pos : 0 < betaExp s μ := betaExp_pos hbarA_lt
    have hρ_pos : 0 < rhoExp s p μ := rhoExp_pos hbarA_lt
    obtain ⟨_, _, _, _, N₀, hN₀1, hblk⟩ := exists_block_hermite_lower_bounds
    let c_small : ℝ := (1 / 10 : ℝ) * (3 : ℝ) ^ (-μ) * (2 : ℝ) ^ (-betaExp s μ)
    have hc_small : 0 < c_small := by positivity
    refine ⟨min c_small ((c_small / 2) * (N₀ : ℝ) ^ (-betaExp s μ)),
      lt_min hc_small (by positivity), fun {δ} hδ0 hδ1 ↦ ?_⟩
    refine lower_bound_of_small_delta hμ hN₀1
      (fun _ h₁₂ _ ↦ minimaxError_mono_delta h₁₂) hc_small
      (fun {δ'} hδ'0 hδ'_lt ↦ ?_) hδ0 hδ1
    have hδ'1 : δ' < 1 := hδ'_lt.trans_le
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN₀1) (neg_nonpos.mpr hρ_pos.le))
    let N : ℕ := optTruncation s p μ δ'
    have hN_ge_N₀ : N₀ ≤ N := optTruncation_ge_of_delta_lt hμ hN₀1 hδ'0 hδ'_lt
    have hN1 : 1 ≤ N := hN₀1.trans hN_ge_N₀
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    let Λ : Finset ℕ := Finset.Ico N (2 * N)
    have hΛ_sub : Λ ⊆ Finset.Icc N (3 * N) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    have hΛ_card : Λ.card = N := by simp [Λ]; omega
    let g : Lp ℝ 2 (volume : Measure ℝ) := blockTestFn s μ N Λ
    obtain ⟨hg_mem, hg_supp, hg_eLp⟩ := ((hblk hN_ge_N₀).2 Λ hΛ_sub hΛ_card).2.2 hs hμ_pos
    let ξ : lp (fun _ : ℕ ↦ ℝ) p :=
      ∑ k ∈ Λ, hermiteCoeff g k • lp.single (E := fun _ : ℕ ↦ ℝ) (p := p) k (1 : ℝ)
    have hξ_eq : ∀ k : ℕ, ξ k = hermiteCoeff g k := fun k ↦ by
      rw [lp_finset_sum_single_apply]
      split_ifs with hk
      · rfl
      · exact (hg_supp k hk).symm
    have hξ_norm : ‖ξ‖ ≤ δ' := by
      let M : ℝ := (3 * (N : ℝ)) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal)
      have hM_nn : 0 ≤ M := by positivity
      have hc_le : ∀ k ∈ Λ, |hermiteCoeff g k| ≤ M := fun k hk ↦ by
        dsimp [g]
        simp only [hermiteCoeff_blockTestFn, hk, ↓reduceIte, blockTestCoeff_def,
          abs_mul, abs_nonZeroSign, mul_one]
        rw [Real.abs_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * N),
          Real.abs_rpow_of_nonneg hN_pos.le,
          abs_of_pos (by positivity : (0 : ℝ) < 3 * N),
          abs_of_pos hN_pos]
      have h3_le1 : (3 : ℝ) ^ (-μ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hμ_pos.le)
      have hexp_eq : -μ + -(s⁻¹).toReal + (p⁻¹).toReal = -rhoExp s p μ := by
        rw [rhoExp_def, betaExp_def, hbarA_eq, haPlus_eq, aExp_def, aExp_def]
        ring
      have hN_low : δ' ^ (-(1 / rhoExp s p μ)) ≤ (N : ℝ) := inv_rpow_le_optTruncation s p μ δ'
      have hN_pow_le : (N : ℝ) ^ (-rhoExp s p μ) ≤ δ' := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ'0 _) hN_low
          (neg_nonpos.mpr hρ_pos.le)
        rwa [← Real.rpow_mul hδ'0.le,
          show -(1 / rhoExp s p μ) * -rhoExp s p μ = 1 by field_simp [hρ_pos.ne'],
          Real.rpow_one] at h1
      calc
        ‖ξ‖ ≤ M * (Λ.card : ℝ) ^ (p⁻¹).toReal := lp_norm_finset_sum_single_le hp Λ _ hM_nn hc_le
        _ = (3 : ℝ) ^ (-μ) *
              ((N : ℝ) ^ (-μ) * (N : ℝ) ^ (-(s⁻¹).toReal) * (N : ℝ) ^ (p⁻¹).toReal) := by
            dsimp [M]
            rw [hΛ_card, Real.mul_rpow zero_le_three hN_pos.le]
            ring
        _ = (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-rhoExp s p μ) := by
            rw [← hexp_eq, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        _ ≤ 1 * δ' := mul_le_mul h3_le1 hN_pow_le (Real.rpow_nonneg hN_pos.le _) zero_le_one
        _ = δ' := one_mul δ'
    have hN_high : (N : ℝ) ≤ 2 * δ' ^ (-(1 / rhoExp s p μ)) :=
      optTruncation_le_two_mul hbarA_lt hδ'0 hδ'1.le
    have hN_beta : (2 : ℝ) ^ (-betaExp s μ) * δ' ^ trExp s p μ ≤ (N : ℝ) ^ (-betaExp s μ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hN_pos hN_high (neg_nonpos.mpr hβ_pos.le)
      rwa [Real.mul_rpow zero_le_two (Real.rpow_nonneg hδ'0.le _), ← Real.rpow_mul hδ'0.le,
        show -(1 / rhoExp s p μ) * -betaExp s μ = trExp s p μ by rw [trExp_def]; ring] at h1
    have hconst_le : c_small * δ' ^ trExp s p μ ≤
        (1 / 10 : ℝ) * (3 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ + 3 / 4 - (s⁻¹).toReal) := by
      have hexp_b : -μ + 3 / 4 - (s⁻¹).toReal = -betaExp s μ := by
        rw [betaExp_def, hbarA_eq, aExp_def]; ring
      rw [hexp_b]
      calc
        c_small * δ' ^ trExp s p μ
          = ((1 / 10 : ℝ) * (3 : ℝ) ^ (-μ)) *
              ((2 : ℝ) ^ (-betaExp s μ) * δ' ^ trExp s p μ) := by dsimp [c_small]; ring
        _ ≤ ((1 / 10 : ℝ) * (3 : ℝ) ^ (-μ)) * (N : ℝ) ^ (-betaExp s μ) :=
            mul_le_mul_of_nonneg_left hN_beta (by positivity)
    exact (ENNReal.ofReal_le_ofReal hconst_le).trans
      (hg_eLp.trans (two_point_minimaxError_lower hg_mem hξ_eq hξ_norm))

/-! ### 3. Lower bound for all finite diagonal methods (Theorem 3.1, item (i)) -/

/-- **Finite diagonal method lower bound (Theorem 3.1, item (i), `\eqref{eq:diaglow}`)**: for
`1 ≤ s, p ≤ ∞` and `μ > max(0, \bar a(s))`, there exists `c = c(s, p, μ) > 0` depending neither on
`Ω`, nor on `ν`, nor on `card(Ω)` such that for every finite nonempty `Ω ⊂ ℕ`, every
`ν : ℕ → ℝ`, and every `0 < δ < 1`,
`e_\delta(W_s^\mu, \psi_\nu G_\Omega, C(\mathbb R), \ell_p) \ge c \delta^{e_{\mathrm{tr}}}`. -/
theorem diagError_lower_bound {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ) :
    ∃ c > 0, ∀ (Ω : Finset ℕ), Ω.Nonempty → ∀ (ν : ℕ → ℝ) {δ : ℝ}, 0 < δ → δ < 1 →
      ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ diagError s p μ δ Ω ν := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  by_cases hsp : (4 / 3 : ℝ≥0∞) ≤ s ∨ p ≤ (4 / 3 : ℝ≥0∞)
  · obtain ⟨c, hc, hmin⟩ := minimaxError_lower_bound hs hp hμ hsp
    exact ⟨c, hc, fun Ω _ ν {δ} hδ0 hδ1 ↦
      (hmin hδ0 hδ1).trans (minimaxError_le_diagError s p μ δ Ω ν)⟩
  · push Not at hsp
    obtain ⟨hs43, hp43⟩ := hsp
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
    have hμ_pos : 0 < μ := (le_max_left 0 (barAExp s)).trans_lt hμ
    have hbarA_eq : barAExp s = bExp s := barAExp_eq_bExp hs0 hs43.le
    have haPlus_eq : aPlusExp p = aExp p := aPlusExp_eq_aExp hp43.le
    have hβ_pos : 0 < betaExp s μ := betaExp_pos hbarA_lt
    have hρ_pos : 0 < rhoExp s p μ := rhoExp_pos hbarA_lt
    obtain ⟨κ, hκ, c₁, hc₁, N₀, hN₀1, hblk⟩ := exists_block_hermite_lower_bounds
    have hκ_pos : 0 < κ := hκ.1
    let c_a : ℝ :=
      (1 / 2 : ℝ) * (3 : ℝ) ^ (-μ) * κ ^ (1 - (s⁻¹).toReal) * c₁ * (2 : ℝ) ^ (-betaExp s μ)
    let c_b : ℝ := (1 / 2 : ℝ) * (1 / (4 * Real.sqrt Real.pi)) * (3 : ℝ) ^ (-(1 / 4 : ℝ))
    let c_small : ℝ := min c_a c_b
    have hc_a : 0 < c_a :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos hκ_pos _)) hc₁) (Real.rpow_pos_of_pos (by norm_num) _)
    have hc_b : 0 < c_b := by positivity
    have hc_small : 0 < c_small := lt_min hc_a hc_b
    refine ⟨min c_small ((c_small / 2) * (N₀ : ℝ) ^ (-betaExp s μ)),
      lt_min hc_small (by positivity), fun Ω _ ν {δ} hδ0 hδ1 ↦ ?_⟩
    refine lower_bound_of_small_delta hμ hN₀1
      (fun _ h₁₂ _ ↦ diagError_mono_delta h₁₂ Ω ν) hc_small
      (fun {δ'} hδ'0 hδ'_lt ↦ ?_) hδ0 hδ1
    have hδ'1 : δ' < 1 := hδ'_lt.trans_le
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN₀1) (neg_nonpos.mpr hρ_pos.le))
    let M : ℕ := optTruncation s p μ δ'
    have hM_ge_N₀ : N₀ ≤ M := optTruncation_ge_of_delta_lt hμ hN₀1 hδ'0 hδ'_lt
    have hM1 : 1 ≤ M := le_trans hN₀1 hM_ge_N₀
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    let Ω_M : Finset ℕ := Finset.Icc M (3 * M)
    have hΩ_M_card : Ω_M.card = 2 * M + 1 := by simp [Ω_M]; omega
    let ν' : ℕ → ℝ := fun k ↦ if k ∈ Ω then ν k else 0
    let K_set : Finset ℕ := Ω_M.filter fun k ↦ |1 - ν' k| < 1 / 2
    have hpart : K_set.card + (Ω_M \ K_set).card = 2 * M + 1 := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), hΩ_M_card]
    have hs_inv_le1 : (s⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hs)
    have hp_inv_le1 : (p⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp)
    by_cases hcase : M ≤ (Ω_M \ K_set).card
    · obtain ⟨Λ, hΛ_sub, hΛ_card⟩ := Finset.exists_subset_card_eq hcase
      have hΛ_ΩM : Λ ⊆ Ω_M := hΛ_sub.trans Finset.sdiff_subset
      obtain ⟨W, hW_sub, xW, hW_card, hW_pt⟩ := ((hblk hM_ge_N₀).2 Λ hΛ_ΩM hΛ_card).2.1
      have hW_pos : (0 : ℝ) < W.card :=
        lt_of_lt_of_le (mul_pos hκ_pos (Real.rpow_pos_of_pos hM_pos _)) hW_card
      let scale_a : ℝ := (3 * (M : ℝ)) ^ (-μ) * (W.card : ℝ) ^ (-(s⁻¹).toReal)
      have hscale_a : 0 < scale_a := by dsimp [scale_a]; positivity
      let a : ℕ → ℝ := fun k ↦
        if k ∈ W then
          scale_a * nonZeroSign ((1 - ν' k) * TauCeti.hermiteFunction k xW)
        else 0
      let f : Lp ℝ 2 (volume : Measure ℝ) := lpFromFiniteSupport W a
      have hf_mem : f ∈ weightedWienerBall s μ := by
        rw [mem_weightedWienerBall_iff]
        refine ⟨memWeightedWienerSpace_lpFromFiniteSupport s μ W a, ?_⟩
        have hcoeff : ∀ k ∈ W, polyWeight μ k * |a k| ≤ (W.card : ℝ) ^ (-(s⁻¹).toReal) := by
          intro k hk
          have hk_Icc := Finset.mem_Icc.mp (hΛ_ΩM (hW_sub hk))
          have hk_pos_nat : 0 < k := Nat.lt_of_lt_of_le hM1 hk_Icc.1
          rw [polyWeight_eq_of_pos μ hk_pos_nat]
          dsimp [a, scale_a]
          simp only [hk, ↓reduceIte, abs_mul, abs_nonZeroSign, mul_one]
          rw [Real.abs_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * M),
            Real.abs_rpow_of_nonneg hW_pos.le,
            abs_of_pos (by positivity : (0 : ℝ) < 3 * M),
            abs_of_pos hW_pos]
          have hk_le : (k : ℝ) ^ μ ≤ (3 * (M : ℝ)) ^ μ :=
            Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk_Icc.2) hμ_pos.le
          have hcancel : (3 * (M : ℝ)) ^ μ * (3 * (M : ℝ)) ^ (-μ) = 1 := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < 3 * M), add_neg_cancel, Real.rpow_zero]
          calc
            (k : ℝ) ^ μ * ((3 * (M : ℝ)) ^ (-μ) * (W.card : ℝ) ^ (-(s⁻¹).toReal))
              ≤ (3 * (M : ℝ)) ^ μ * ((3 * (M : ℝ)) ^ (-μ) * (W.card : ℝ) ^ (-(s⁻¹).toReal)) := by
                gcongr
            _ = ((3 * (M : ℝ)) ^ μ * (3 * (M : ℝ)) ^ (-μ)) *
                  (W.card : ℝ) ^ (-(s⁻¹).toReal) := by ring
            _ = (W.card : ℝ) ^ (-(s⁻¹).toReal) := by rw [hcancel, one_mul]
        calc
          weightedWienerNorm s μ (lpFromFiniteSupport W a)
            ≤ (W.card : ℝ) ^ (-(s⁻¹).toReal) * (W.card : ℝ) ^ (s⁻¹).toReal :=
              weightedWienerNorm_lpFromFiniteSupport_le hs0 W a (by positivity) hcoeff
          _ = 1 := by rw [← Real.rpow_add hW_pos, neg_add_cancel, Real.rpow_zero]
      let g : ℝ → ℝ := fun x ↦ ∑ k ∈ W, a k * TauCeti.hermiteFunction k x
      have hg_cont : Continuous g :=
        continuous_finsetSum W fun k _ ↦ continuous_const.mul (TauCeti.continuous_hermiteFunction k)
      have hae : (f : ℝ → ℝ) =ᵐ[volume] g := coeFn_lpFromFiniteSupport W a
      let u : C(ℝ, ℝ) :=
        diagMethod Ω ν (fun k ↦ hermiteCoeff f k + (0 : lp (fun _ : ℕ ↦ ℝ) p) k)
      have hu_eq : ∀ x : ℝ, u x = ∑ k ∈ W, ν' k * a k * TauCeti.hermiteFunction k x := by
        intro x
        dsimp [u, f]
        simp only [add_zero, hermiteCoeff_lpFromFiniteSupport, mul_ite, mul_zero, ite_mul, zero_mul]
        rw [sum_ite_mem_eq_sum_inter Ω W (fun k ↦ ν k * a k * TauCeti.hermiteFunction k x),
          Finset.inter_comm,
          ← sum_ite_mem_eq_sum_inter W Ω (fun k ↦ ν k * a k * TauCeti.hermiteFunction k x)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkΩ : k ∈ Ω <;> simp [ν', hkΩ]
      have hat_xW : (1 / 2 : ℝ) * scale_a * c₁ * (M : ℝ) ^ (-(1 / 12 : ℝ)) * (W.card : ℝ) ≤
          |g xW - u xW| := by
        have hdiff : g xW - u xW =
            ∑ k ∈ W, scale_a * (|(1 - ν' k) * TauCeti.hermiteFunction k xW|) := by
          rw [hu_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp [a]
          simp only [hk, ↓reduceIte]
          rw [← nonZeroSign_mul_self ((1 - ν' k) * TauCeti.hermiteFunction k xW)]
          ring
        rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        calc
          (1 / 2 : ℝ) * scale_a * c₁ * (M : ℝ) ^ (-(1 / 12 : ℝ)) * (W.card : ℝ)
            = ∑ _k ∈ W, (scale_a * ((1 / 2 : ℝ) * (c₁ * (M : ℝ) ^ (-(1 / 12 : ℝ))))) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ k ∈ W, scale_a * |(1 - ν' k) * TauCeti.hermiteFunction k xW| := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ hscale_a.le
                have hk_sdiff := Finset.mem_sdiff.mp (hΛ_sub (hW_sub hk))
                have h1ν : 1 / 2 ≤ |1 - ν' k| := by
                  have hnot : ¬|1 - ν' k| < 1 / 2 := fun hlt ↦
                    hk_sdiff.2 (Finset.mem_filter.mpr ⟨hk_sdiff.1, hlt⟩)
                  linarith
                rw [abs_mul]
                exact mul_le_mul h1ν (hW_pt k hk) (by positivity) (by positivity)
      have hW_pow : κ ^ (1 - (s⁻¹).toReal) * (M : ℝ) ^ ((1 - (s⁻¹).toReal) / 3) ≤
          (W.card : ℝ) ^ (1 - (s⁻¹).toReal) := by
        have h1 := Real.rpow_le_rpow (by positivity) hW_card (sub_nonneg.mpr hs_inv_le1)
        rwa [Real.mul_rpow hκ_pos.le (Real.rpow_nonneg hM_pos.le _),
          ← Real.rpow_mul hM_pos.le,
          show (1 / 3 : ℝ) * (1 - (s⁻¹).toReal) = (1 - (s⁻¹).toReal) / 3 by ring] at h1
      have hM_high : (M : ℝ) ≤ 2 * δ' ^ (-(1 / rhoExp s p μ)) :=
        optTruncation_le_two_mul hbarA_lt hδ'0 hδ'1.le
      have hM_beta : (2 : ℝ) ^ (-betaExp s μ) * δ' ^ trExp s p μ ≤ (M : ℝ) ^ (-betaExp s μ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hM_pos hM_high (neg_nonpos.mpr hβ_pos.le)
        rwa [Real.mul_rpow zero_le_two (Real.rpow_nonneg hδ'0.le _), ← Real.rpow_mul hδ'0.le,
          show -(1 / rhoExp s p μ) * -betaExp s μ = trExp s p μ by rw [trExp_def]; ring] at h1
      have hsmall_le : c_small * δ' ^ trExp s p μ ≤ |g xW - u xW| := by
        have hexp_b : -μ + -(1 / 12 : ℝ) + (1 - (s⁻¹).toReal) / 3 = -betaExp s μ := by
          rw [betaExp_def, hbarA_eq, bExp_def]; ring
        have hexp_w : -(s⁻¹).toReal + 1 = 1 - (s⁻¹).toReal := by ring
        calc
          c_small * δ' ^ trExp s p μ
            ≤ c_a * δ' ^ trExp s p μ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hδ'0.le _)
          _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (-μ) * κ ^ (1 - (s⁻¹).toReal) * c₁ *
                ((2 : ℝ) ^ (-betaExp s μ) * δ' ^ trExp s p μ) := by dsimp [c_a]; ring
          _ ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (-μ) * κ ^ (1 - (s⁻¹).toReal) * c₁ *
                (M : ℝ) ^ (-betaExp s μ) :=
              mul_le_mul_of_nonneg_left hM_beta (by positivity)
          _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (-μ) * c₁ * (M : ℝ) ^ (-μ + -(1 / 12 : ℝ)) *
                (κ ^ (1 - (s⁻¹).toReal) * (M : ℝ) ^ ((1 - (s⁻¹).toReal) / 3)) := by
              rw [← hexp_b, Real.rpow_add hM_pos]; ring
          _ ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (-μ) * c₁ * (M : ℝ) ^ (-μ + -(1 / 12 : ℝ)) *
                (W.card : ℝ) ^ (1 - (s⁻¹).toReal) :=
              mul_le_mul_of_nonneg_left hW_pow (by positivity)
          _ = (1 / 2 : ℝ) * scale_a * c₁ * (M : ℝ) ^ (-(1 / 12 : ℝ)) * (W.card : ℝ) := by
              dsimp [scale_a]
              rw [← hexp_w, Real.rpow_add hW_pos, Real.rpow_one, Real.rpow_add hM_pos,
                Real.mul_rpow zero_le_three hM_pos.le]
              ring
          _ ≤ |g xW - u xW| := hat_xW
      exact (ENNReal.ofReal_le_ofReal hsmall_le).trans
        ((ofReal_abs_le_eLpNorm_sub_of_ae_eq hg_cont u.continuous hae xW).trans
          (le_diagError_of_mem Ω ν hf_mem (by simp [hδ'0.le])))
    · have hK_ge : M + 2 ≤ K_set.card := by omega
      have hK_pos : (0 : ℝ) < K_set.card := by exact_mod_cast (show 0 < K_set.card by omega)
      have hM_le_K : (M : ℝ) ≤ (K_set.card : ℝ) := by exact_mod_cast (show M ≤ K_set.card by omega)
      let x₀ : ℝ := bulkPoint M
      have hx₀ : ∀ k ∈ Ω_M,
          (1 / (4 * Real.sqrt Real.pi)) * (3 * (M : ℝ)) ^ (-(1 / 4 : ℝ)) ≤
            |TauCeti.hermiteFunction k x₀| := by
        intro k hk
        have hk_Icc := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.lt_of_lt_of_le hM1 hk_Icc.1)
        have hrpow : (3 * (M : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast hk_Icc.2) (by norm_num)
        calc
          (1 / (4 * Real.sqrt Real.pi)) * (3 * (M : ℝ)) ^ (-(1 / 4 : ℝ))
            ≤ (1 / (4 * Real.sqrt Real.pi)) * (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ ≤ |TauCeti.hermiteFunction k x₀| := (hblk hM_ge_N₀).1 k hk
      let scale_b : ℝ := δ' * (K_set.card : ℝ) ^ (-(p⁻¹).toReal)
      have hscale_b : 0 < scale_b := by dsimp [scale_b]; positivity
      let ξ : lp (fun _ : ℕ ↦ ℝ) p :=
        ∑ k ∈ K_set,
          (scale_b * nonZeroSign (ν' k * TauCeti.hermiteFunction k x₀)) •
            lp.single (E := fun _ : ℕ ↦ ℝ) (p := p) k (1 : ℝ)
      have hξ_norm : ‖ξ‖ ≤ δ' := by
        have hc_le : ∀ k ∈ K_set,
            |scale_b * nonZeroSign (ν' k * TauCeti.hermiteFunction k x₀)| ≤ scale_b := by
          intro k _
          rw [abs_mul, abs_nonZeroSign, mul_one,
            abs_of_pos (mul_pos hδ'0 (Real.rpow_pos_of_pos hK_pos _))]
        calc
          ‖ξ‖ ≤ scale_b * (K_set.card : ℝ) ^ (p⁻¹).toReal :=
                lp_norm_finset_sum_single_le hp K_set _ hscale_b.le hc_le
          _ = δ' * ((K_set.card : ℝ) ^ (-(p⁻¹).toReal) * (K_set.card : ℝ) ^ (p⁻¹).toReal) := by
                dsimp [scale_b]; ring
          _ = δ' := by rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      let f0 : Lp ℝ 2 (volume : Measure ℝ) := 0
      have hf0_mem : f0 ∈ weightedWienerBall s μ := zero_mem_weightedWienerBall s μ
      have hK_ν : ∀ k ∈ K_set, 1 / 2 ≤ ν' k := by
        intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        have hsub : 1 - ν' k ≤ |1 - ν' k| := le_abs_self _
        linarith
      have hK_Ω : ∀ k ∈ K_set, k ∈ Ω ∧ ν' k = ν k := by
        intro k hk
        have hpos : 0 < ν' k := by linarith [hK_ν k hk]
        by_cases hkΩ : k ∈ Ω
        · exact ⟨hkΩ, by simp [ν', hkΩ]⟩
        · exfalso; simp [ν', hkΩ] at hpos
      let u : C(ℝ, ℝ) := diagMethod Ω ν (fun k ↦ hermiteCoeff f0 k + ξ k)
      have hu_x₀ :
          (1 / 2 : ℝ) * (1 / (4 * Real.sqrt Real.pi)) * (3 * (M : ℝ)) ^ (-(1 / 4 : ℝ)) *
            δ' * (K_set.card : ℝ) ^ (1 - (p⁻¹).toReal) ≤
            |(0 : ℝ) - u x₀| := by
        have hu_eq : u x₀ =
            ∑ k ∈ K_set, scale_b * |ν' k * TauCeti.hermiteFunction k x₀| := by
          dsimp [u, f0]
          have hcoeff0 : ∀ k : ℕ, hermiteCoeff (0 : Lp ℝ 2 (volume : Measure ℝ)) k = 0 := fun k ↦ by
            rw [hermiteCoeff_def]; simp
          simp only [hcoeff0, zero_add]
          have hξ_apply : ∀ k : ℕ, ξ k =
              if k ∈ K_set then scale_b * nonZeroSign (ν' k * TauCeti.hermiteFunction k x₀)
              else 0 := fun k ↦
            lp_finset_sum_single_apply p K_set
              (fun j ↦ scale_b * nonZeroSign (ν' j * TauCeti.hermiteFunction j x₀)) k
          simp_rw [hξ_apply]
          simp only [mul_ite, mul_zero, ite_mul, zero_mul]
          rw [sum_ite_mem_eq_sum_inter Ω K_set
                (fun k ↦ ν k * (scale_b * nonZeroSign (ν' k * TauCeti.hermiteFunction k x₀)) *
                  TauCeti.hermiteFunction k x₀),
              Finset.inter_comm,
              ← sum_ite_mem_eq_sum_inter K_set Ω
                (fun k ↦ ν k * (scale_b * nonZeroSign (ν' k * TauCeti.hermiteFunction k x₀)) *
                  TauCeti.hermiteFunction k x₀)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkΩ : k ∈ Ω := (hK_Ω k hk).1
          simp only [hkΩ, ↓reduceIte]
          rw [← (hK_Ω k hk).2,
            ← nonZeroSign_mul_self (ν' k * TauCeti.hermiteFunction k x₀)]
          ring
        rw [zero_sub, abs_neg, hu_eq,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        calc
          (1 / 2 : ℝ) * (1 / (4 * Real.sqrt Real.pi)) * (3 * (M : ℝ)) ^ (-(1 / 4 : ℝ)) *
              δ' * (K_set.card : ℝ) ^ (1 - (p⁻¹).toReal)
            = ∑ _k ∈ K_set,
                (scale_b * ((1 / 2 : ℝ) *
                  ((1 / (4 * Real.sqrt Real.pi)) * (3 * (M : ℝ)) ^ (-(1 / 4 : ℝ))))) := by
                dsimp [scale_b]
                rw [Finset.sum_const, nsmul_eq_mul,
                  show (1 : ℝ) - (p⁻¹).toReal = 1 + -(p⁻¹).toReal by ring,
                  Real.rpow_add hK_pos, Real.rpow_one]
                ring
          _ ≤ ∑ k ∈ K_set, scale_b * |ν' k * TauCeti.hermiteFunction k x₀| := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ hscale_b.le
                have hν_pos : 0 < ν' k := by linarith [hK_ν k hk]
                rw [abs_mul, abs_of_pos hν_pos]
                exact mul_le_mul (hK_ν k hk) (hx₀ k (Finset.mem_filter.mp hk).1)
                  (by positivity) hν_pos.le
      have hK_pow : (M : ℝ) ^ (1 - (p⁻¹).toReal) ≤ (K_set.card : ℝ) ^ (1 - (p⁻¹).toReal) :=
        Real.rpow_le_rpow hM_pos.le hM_le_K (sub_nonneg.mpr hp_inv_le1)
      have hM_low : δ' ^ (-(1 / rhoExp s p μ)) ≤ (M : ℝ) :=
        inv_rpow_le_optTruncation s p μ δ'
      have hM_ap : δ' ^ trExp s p μ ≤ δ' * (M : ℝ) ^ aPlusExp p := by
        have ha_nn : 0 ≤ aPlusExp p := aPlusExp_nonneg p
        have h1 : (δ' ^ (-(1 / rhoExp s p μ))) ^ aPlusExp p ≤ (M : ℝ) ^ aPlusExp p :=
          Real.rpow_le_rpow (by positivity) hM_low ha_nn
        rw [← Real.rpow_mul hδ'0.le] at h1
        calc
          δ' ^ trExp s p μ
            = δ' ^ ((1 : ℝ) + -(1 / rhoExp s p μ) * aPlusExp p) := by
                congr 1
                have hbal := one_sub_aPlusExp_div_rhoExp (p := p) hbarA_lt
                linarith [show (1 : ℝ) + -(1 / rhoExp s p μ) * aPlusExp p =
                  1 - aPlusExp p / rhoExp s p μ by ring]
          _ = δ' * (δ' ^ (-(1 / rhoExp s p μ) * aPlusExp p)) := by
                rw [Real.rpow_add hδ'0, Real.rpow_one]
          _ ≤ δ' * (M : ℝ) ^ aPlusExp p := mul_le_mul_of_nonneg_left h1 hδ'0.le
      have hsmall_le : c_small * δ' ^ trExp s p μ ≤ |(0 : ℝ) - u x₀| := by
        have hexp_a : -(1 / 4 : ℝ) + (1 - (p⁻¹).toReal) = aPlusExp p := by
          rw [haPlus_eq, aExp_def]; ring
        calc
          c_small * δ' ^ trExp s p μ
            ≤ c_b * δ' ^ trExp s p μ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hδ'0.le _)
          _ ≤ c_b * (δ' * (M : ℝ) ^ aPlusExp p) :=
              mul_le_mul_of_nonneg_left hM_ap (by positivity)
          _ = (1 / 2 : ℝ) * (1 / (4 * Real.sqrt Real.pi)) * (3 : ℝ) ^ (-(1 / 4 : ℝ)) *
                δ' * ((M : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ) ^ (1 - (p⁻¹).toReal)) := by
                dsimp [c_b]
                rw [← Real.rpow_add hM_pos, hexp_a]
                ring
          _ ≤ (1 / 2 : ℝ) * (1 / (4 * Real.sqrt Real.pi)) * (3 : ℝ) ^ (-(1 / 4 : ℝ)) *
                δ' * ((M : ℝ) ^ (-(1 / 4 : ℝ)) * (K_set.card : ℝ) ^ (1 - (p⁻¹).toReal)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hK_pow (by positivity)
          _ = (1 / 2 : ℝ) * (1 / (4 * Real.sqrt Real.pi)) * (3 * (M : ℝ)) ^ (-(1 / 4 : ℝ)) *
                δ' * (K_set.card : ℝ) ^ (1 - (p⁻¹).toReal) := by
                rw [Real.mul_rpow zero_le_three hM_pos.le]; ring
          _ ≤ |(0 : ℝ) - u x₀| := hu_x₀
      have hae0 : (f0 : ℝ → ℝ) =ᵐ[volume] (fun _ : ℝ ↦ (0 : ℝ)) := Lp.coeFn_zero ℝ 2 volume
      exact (ENNReal.ofReal_le_ofReal hsmall_le).trans
        ((ofReal_abs_le_eLpNorm_sub_of_ae_eq continuous_const u.continuous hae0 x₀).trans
          (le_diagError_of_mem Ω ν hf0_mem hξ_norm))

/-! ### 4. Upper bounds and exact minimax orders (Theorem 3.1, items (ii) and (iii)) -/

/-- **Upper bound for `S^\theta` methods at `N_* = ⌈δ^{-1/ρ}⌉` (Theorem 3.1, item (iii))**:
every fixed method of class `S^\theta` with `θ > β` at truncation level
`N_* = optTruncation s p μ δ` has diagonal recovery error at most `C δ^{e_{\mathrm{tr}}}` for
`s ≠ 4/3, p ≠ 4/3` and at most `C δ^{e_{\mathrm{tr}}} (log(e / δ))^{1/4}` for
`s = 4/3` or `p = 4/3`. -/
theorem thetaMethod_optTruncation_upper {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ) {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsThetaMethod θ Cν ν) (hθ : betaExp s μ < θ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      (s ≠ (4 / 3 : ℝ≥0∞) ∧ p ≠ (4 / 3 : ℝ≥0∞) →
        diagError s p μ δ (Finset.range (optTruncation s p μ δ + 1))
          (ν (optTruncation s p μ δ)) ≤
          ENNReal.ofReal (C * δ ^ trExp s p μ)) ∧
      (s = (4 / 3 : ℝ≥0∞) ∨ p = (4 / 3 : ℝ≥0∞) →
        diagError s p μ δ (Finset.range (optTruncation s p μ δ + 1))
          (ν (optTruncation s p μ δ)) ≤
          ENNReal.ofReal
            (C * δ ^ trExp s p μ * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ))) := by
  obtain ⟨c, hc, hopt⟩ := optTruncation_accuracy_bound hs hp hμ hν hθ
  refine ⟨c, hc, fun {δ} hδ0 hδ1 ↦ ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩⟩
  · refine diagError_le_of_forall fun f hf ξ hξ ↦ ?_
    rw [← summationMethod_def]
    exact ((hopt hδ0 hδ1).2 hf hξ).1 hne
  · refine diagError_le_of_forall fun f hf ξ hξ ↦ ?_
    rw [← summationMethod_def]
    exact ((hopt hδ0 hδ1).2 hf hξ).2 heq

/-- **Exact minimax error order (Theorem 3.1, item (ii), `\eqref{eq:regular-minimax}`)**: for
`1 ≤ s, p ≤ ∞`, `μ > max(0, \bar a(s))`, and `s ≥ 4/3` or `p ≤ 4/3`, there exist `c, C > 0`
depending only on `s, p, μ` such that for all `0 < δ < 1`,
`c δ^{e_{\mathrm{tr}}} ≤ \mathcal{E}_\delta(W_s^\mu, \Psi, C(\mathbb R), \ell_p) ≤`
`C δ^{e_{\mathrm{tr}}}` when `s ≠ 4/3, p ≠ 4/3`, and with `(log(e / δ))^{1/4}` on the upper bound
when `s = 4/3` or `p = 4/3`. -/
theorem minimaxError_order {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ)
    (hsp : (4 / 3 : ℝ≥0∞) ≤ s ∨ p ≤ (4 / 3 : ℝ≥0∞)) :
    ∃ c > 0, ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ minimaxError s p μ δ ∧
      (s ≠ (4 / 3 : ℝ≥0∞) ∧ p ≠ (4 / 3 : ℝ≥0∞) →
        minimaxError s p μ δ ≤ ENNReal.ofReal (C * δ ^ trExp s p μ)) ∧
      (s = (4 / 3 : ℝ≥0∞) ∨ p = (4 / 3 : ℝ≥0∞) →
        minimaxError s p μ δ ≤
          ENNReal.ofReal
            (C * δ ^ trExp s p μ * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ))) := by
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  have hβ_pos : 0 < betaExp s μ := betaExp_pos hbarA_lt
  obtain ⟨c, hc, hlow⟩ := minimaxError_lower_bound hs hp hμ hsp
  have hF_theta : IsThetaMethod (betaExp s μ + 1) 1 fourierMultiplier :=
    isThetaMethod_fourierMultiplier (by linarith) zero_lt_one
  obtain ⟨C, hC, hup⟩ := thetaMethod_optTruncation_upper hs hp hμ hF_theta (by linarith)
  refine ⟨c, hc, C, hC, fun {δ} hδ0 hδ1 ↦ ⟨hlow hδ0 hδ1, fun hne ↦ ?_, fun heq ↦ ?_⟩⟩
  · exact (minimaxError_le_diagError s p μ δ _ _).trans ((hup hδ0 hδ1).1 hne)
  · exact (minimaxError_le_diagError s p μ δ _ _).trans ((hup hδ0 hδ1).2 heq)

/-- **Main theorem on diagonal and minimax recovery (Theorem 3.1, `\label{thm:diag}`)**: for
`1 ≤ s, p ≤ ∞` and `μ > max(0, \bar a(s))`:
- **(i)** Every nonempty finite diagonal method `(Ω, ν)` has error `≥ c δ^{e_{\mathrm{tr}}}` on
  `(0, 1)`, with `c = c(s, p, μ) > 0` independent of `Ω`, `ν`, and `card(Ω)`.
- **(ii)** When `s ≥ 4/3` or `p ≤ 4/3`, the minimax error `\mathcal{E}_\delta` satisfies
  `c δ^{e_{\mathrm{tr}}} ≤ \mathcal{E}_\delta ≤ C δ^{e_{\mathrm{tr}}}` for `s ≠ 4/3, p ≠ 4/3`
  and `c δ^{e_{\mathrm{tr}}} ≤ \mathcal{E}_\delta ≤ C δ^{e_{\mathrm{tr}}} (log(e / δ))^{1/4}`
  for `s = 4/3` or `p = 4/3`.
- **(iii)** Every fixed method of class `S^\theta` with `θ > β` at `N_* = ⌈δ^{-1/ρ}⌉` achieves
  the matching upper bound. -/
theorem main_diagonal_recovery_theorem {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ) :
    (∃ c > 0, ∀ (Ω : Finset ℕ), Ω.Nonempty → ∀ (ν : ℕ → ℝ) {δ : ℝ}, 0 < δ → δ < 1 →
      ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ diagError s p μ δ Ω ν) ∧
    (((4 / 3 : ℝ≥0∞) ≤ s ∨ p ≤ (4 / 3 : ℝ≥0∞)) →
      ∃ c > 0, ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ minimaxError s p μ δ ∧
        (s ≠ (4 / 3 : ℝ≥0∞) ∧ p ≠ (4 / 3 : ℝ≥0∞) →
          minimaxError s p μ δ ≤ ENNReal.ofReal (C * δ ^ trExp s p μ)) ∧
        (s = (4 / 3 : ℝ≥0∞) ∨ p = (4 / 3 : ℝ≥0∞) →
          minimaxError s p μ δ ≤
            ENNReal.ofReal
              (C * δ ^ trExp s p μ * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ)))) ∧
    (∀ {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}, IsThetaMethod θ Cν ν → betaExp s μ < θ →
      ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        (s ≠ (4 / 3 : ℝ≥0∞) ∧ p ≠ (4 / 3 : ℝ≥0∞) →
          diagError s p μ δ (Finset.range (optTruncation s p μ δ + 1))
            (ν (optTruncation s p μ δ)) ≤
            ENNReal.ofReal (C * δ ^ trExp s p μ)) ∧
        (s = (4 / 3 : ℝ≥0∞) ∨ p = (4 / 3 : ℝ≥0∞) →
          diagError s p μ δ (Finset.range (optTruncation s p μ δ + 1))
            (ν (optTruncation s p μ δ)) ≤
            ENNReal.ofReal
              (C * δ ^ trExp s p μ * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ)))) :=
  ⟨diagError_lower_bound hs hp hμ,
    fun hsp ↦ minimaxError_order hs hp hμ hsp,
    fun hν hθ ↦ thetaMethod_optTruncation_upper hs hp hμ hν hθ⟩

/-! ### 5. Well-posedness and ill-posedness dichotomy (Remark 5.2, `\label{rem:wellposed}`) -/

/-- **Well-posedness for `1 ≤ p < 4/3` and `s ≠ 4/3` (Remark 5.2)**: when `p < 4/3` and
`s ≠ 4/3`, `e_{\mathrm{tr}} = 1`, the minimax error satisfies `c δ ≤ \mathcal{E}_\delta ≤ C δ`,
and every method in `S^\theta` (`θ > β`) at `N_* = ⌈δ^{-1/ρ}⌉` achieves `O(δ)` accuracy. -/
theorem wellPosed_order_delta_of_lt_four_thirds {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hs_ne : s ≠ (4 / 3 : ℝ≥0∞)) (hp_lt : p < (4 / 3 : ℝ≥0∞)) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ) :
    trExp s p μ = 1 ∧
    (∃ c > 0, ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ENNReal.ofReal (c * δ) ≤ minimaxError s p μ δ ∧
      minimaxError s p μ δ ≤ ENNReal.ofReal (C * δ)) ∧
    (∀ {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}, IsThetaMethod θ Cν ν → betaExp s μ < θ →
      ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        diagError s p μ δ (Finset.range (optTruncation s p μ δ + 1))
          (ν (optTruncation s p μ δ)) ≤
          ENNReal.ofReal (C * δ)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  have he1 : trExp s p μ = 1 := trExp_eq_one_of_le hp0 hp_lt.le hbarA_lt
  obtain ⟨c, hc, C, hC, hord⟩ := minimaxError_order hs hp hμ (Or.inr hp_lt.le)
  refine ⟨he1, ⟨c, hc, C, hC, fun {δ} hδ0 hδ1 ↦ ?_⟩, fun hν hθ ↦ ?_⟩
  · have h := hord hδ0 hδ1
    rw [he1, Real.rpow_one] at h
    exact ⟨h.1, h.2.1 ⟨hs_ne, hp_lt.ne⟩⟩
  · obtain ⟨C', hC', hup⟩ := thetaMethod_optTruncation_upper hs hp hμ hν hθ
    refine ⟨C', hC', fun {δ} hδ0 hδ1 ↦ ?_⟩
    have h := (hup hδ0 hδ1).1 ⟨hs_ne, hp_lt.ne⟩
    rwa [he1, Real.rpow_one] at h

/-- **Ill-posedness for `p > 4/3` (Remark 5.2)**: when `p > 4/3` and `μ > max(0, \bar a(s))`,
`0 < e_{\mathrm{tr}} < 1`, so `δ^{e_{\mathrm{tr}}} / δ → ∞` as `δ → 0+` and the order `O(δ)`
is attained by no finite diagonal method (and, for `s ≥ 4/3`, by no recovery operator). -/
theorem illPosed_strict_exponent_of_gt_four_thirds {s p : ℝ≥0∞} (hs : 1 ≤ s)
    (hp_gt : (4 / 3 : ℝ≥0∞) < p) {μ : ℝ} (hμ : max 0 (barAExp s) < μ) :
    0 < trExp s p μ ∧ trExp s p μ < 1 ∧
    (∃ c > 0, ∀ (Ω : Finset ℕ), Ω.Nonempty → ∀ (ν : ℕ → ℝ) {δ : ℝ}, 0 < δ → δ < 1 →
      ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ diagError s p μ δ Ω ν) ∧
    ((4 / 3 : ℝ≥0∞) ≤ s →
      ∃ c > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        ENNReal.ofReal (c * δ ^ trExp s p μ) ≤ minimaxError s p μ δ) := by
  have h1_le_43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
      show (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp1 : 1 ≤ p := h1_le_43.trans hp_gt.le
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  have hβ_pos : 0 < betaExp s μ := betaExp_pos hbarA_lt
  have hρ_pos : 0 < rhoExp s p μ := rhoExp_pos hbarA_lt
  have ha_pos : 0 < aPlusExp p := by
    rw [aPlusExp_eq_aExp hp_gt.le, aExp_def]
    have h43_inv : (((4 / 3 : ℝ≥0∞)⁻¹)).toReal = 3 / 4 := by
      have h : (4 / 3 : ℝ≥0∞)⁻¹ = 3 / 4 :=
        ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))
      rw [h, ENNReal.toReal_div]; norm_num
    have hp_inv_lt : (p⁻¹).toReal < 3 / 4 := by
      simpa only [h43_inv] using
        ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr (by norm_num))
          (ENNReal.inv_lt_inv.mpr hp_gt)
    linarith
  have he_lt1 : trExp s p μ < 1 := by
    rw [trExp_def, div_lt_one hρ_pos, rhoExp_def]
    linarith
  exact ⟨trExp_pos hbarA_lt, he_lt1, diagError_lower_bound hs hp1 hμ,
    fun hs43 ↦ minimaxError_lower_bound hs hp1 hμ (Or.inl hs43)⟩

/-! ### 6. Numerical example parameters (Section 6, `\label{sec:numerics}`) -/

/-- **Exact exponents and `S^4` methods for the Section 6 benchmark (`s = p = 2`, `μ = 4`)**:
at `s = 2, p = 2, μ = 4`, `\bar a(2) = a_+(2) = 1/4`, `β = 15/4`, `ρ = 4`,
`e_{\mathrm{tr}} = 15/16`, both the Fourier method and the Zygmund method `ν_k^N = 1 - (k / N)^4`
belong to `S^4` with `4 > β`, and at `N_\delta = ⌈δ^{-1/4}⌉` both achieve the optimal minimax
rate `O(δ^{15/16})`. -/
theorem numerical_example_s2_p2_mu4_params :
    barAExp 2 = 1 / 4 ∧
    aPlusExp 2 = 1 / 4 ∧
    betaExp 2 4 = 15 / 4 ∧
    rhoExp 2 2 4 = 4 ∧
    trExp 2 2 4 = 15 / 16 ∧
    IsThetaMethod 4 1 (zygmundMultiplier 4) ∧
    IsThetaMethod 4 1 fourierMultiplier ∧
    betaExp 2 4 < 4 ∧
    (∃ c > 0, ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ENNReal.ofReal (c * δ ^ (15 / 16 : ℝ)) ≤ minimaxError 2 2 4 δ ∧
      minimaxError 2 2 4 δ ≤ ENNReal.ofReal (C * δ ^ (15 / 16 : ℝ))) := by
  have h2_inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have h43_lt2 : (4 / 3 : ℝ≥0∞) < 2 := by
    rw [show (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hbarA2 : barAExp 2 = 1 / 4 := by
    rw [barAExp_eq_aExp h43_lt2.le, aExp_def, h2_inv]; norm_num
  have ha2 : aPlusExp 2 = 1 / 4 := by
    rw [aPlusExp_eq_aExp h43_lt2.le, aExp_def, h2_inv]; norm_num
  have hβ2 : betaExp 2 4 = 15 / 4 := by
    rw [betaExp_def, hbarA2]; norm_num
  have hρ2 : rhoExp 2 2 4 = 4 := by
    rw [rhoExp_def, hβ2, ha2]; norm_num
  have he2 : trExp 2 2 4 = 15 / 16 := by
    rw [trExp_def, hβ2, hρ2]; norm_num
  have hμ : max 0 (barAExp 2) < 4 := by
    rw [hbarA2]; norm_num
  obtain ⟨c, hc, C, hC, hord⟩ := minimaxError_order one_le_two one_le_two hμ (Or.inl h43_lt2.le)
  refine ⟨hbarA2, ha2, hβ2, hρ2, he2,
    isThetaMethod_zygmundMultiplier (by norm_num),
    isThetaMethod_fourierMultiplier (by norm_num) zero_lt_one,
    by rw [hβ2]; norm_num,
    c, hc, C, hC, fun {δ} hδ0 hδ1 ↦ ?_⟩
  have h := hord hδ0 hδ1
  rw [he2] at h
  exact ⟨h.1, h.2.1 ⟨h43_lt2.ne', h43_lt2.ne'⟩⟩

end Papers.arxiv_2610_15610

end
