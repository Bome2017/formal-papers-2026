module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.PolyBootstrapping

/-!
# Logarithmic Generating and Saddlepoint Expansions with Order-$d$ Cancellation

Formalizes the logarithmic polynomial expansions `\eqref{defalpha}` and `\eqref{defbeta}` and
their exact order-$d$ cancellation identity in Sections 4.1.1 and 4.1.2 of `arXiv:2607.14792v1`.

## Main declarations

- `Papers.arxiv_2607_14792.nonnegSaddleCoeff_one_eq`: closed form $c_1 = p(0)/p(1)$.
- `Papers.arxiv_2607_14792.nonnegLogGenCoeff`,
  `Papers.arxiv_2607_14792.truncLogGenCoeff`,
  `Papers.arxiv_2607_14792.exists_log_genFun_polyExpansion_comparison`,
  `Papers.arxiv_2607_14792.truncLogGenCoeff_sub_nonnegLogGenCoeff`: logarithmic generating
  function expansions $\alpha_i, \alpha^{[d]}_i$ and exact order-$d$ difference.
- `Papers.arxiv_2607_14792.normSaddleShiftCoeff`,
  `Papers.arxiv_2607_14792.nonnegLogSaddleCoeff`,
  `Papers.arxiv_2607_14792.truncLogSaddleCoeff`,
  `Papers.arxiv_2607_14792.truncLogSaddleCoeff_eq_nonnegLogSaddleCoeff`,
  `Papers.arxiv_2607_14792.truncLogSaddleCoeff_sub_nonnegLogSaddleCoeff`,
  `Papers.arxiv_2607_14792.exists_log_saddlepoint_div_polyExpansion_comparison`: logarithmic
  saddlepoint expansions $\beta_i, \beta^{[d]}_i$ and exact order-$(d-1)$ difference.
- `Papers.arxiv_2607_14792.log_saddlepoint_cancellation`: exact cancellation of terms up to
  order $d$ in $(N \log G_d - N' \log G) - (K \log b_d - K' \log b)$.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Sections 4.1.1–4.1.2
  (`\eqref{defalpha}`, `\eqref{defbeta}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology Finset Asymptotics
open scoped Nat

/-! ### 1. Logarithmic expansions and order-$d$ cancellation -/

section LogarithmicCancellation

private lemma isLittleO_pow_nhds_zero {j k : ℕ} (h : k < j) :
    (fun x : ℝ ↦ x ^ j) =o[𝓝 0] fun x ↦ x ^ k := by
  have htend : Tendsto (fun x : ℝ ↦ x ^ (j - k)) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (by omega : j - k ≠ 0)] using
      ((continuous_pow (j - k)).continuousAt (x := (0 : ℝ))).tendsto
  have ho1 : (fun x : ℝ ↦ x ^ (j - k)) =o[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    (isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mpr (by simpa using htend)
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ k) (𝓝 0)).mul_isLittleO ho1).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add, Nat.add_sub_cancel' h.le])
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma isBigO_pow_nhds_zero {j k : ℕ} (h : k ≤ j) :
    (fun x : ℝ ↦ x ^ j) =O[𝓝 0] fun x ↦ x ^ k := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_nhds_zero hlt).isBigO

private lemma log_one_add_sub_isBigO :
    (fun u : ℝ ↦ Real.log (1 + u) - u) =O[𝓝 0] fun u ↦ u ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u)
  have hg : ContDiffAt ℝ ((1 + 1 : ℕ) : ℕ) g 0 :=
    (Real.contDiffAt_log.mpr (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hg1 : iteratedDeriv 1 g 0 = 1 := by
    have hd : HasDerivAt g ((1 + (0 : ℝ))⁻¹ * (0 + 1)) 0 :=
      (Real.hasDerivAt_log (by norm_num)).comp 0
        ((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0))
    simpa [iteratedDeriv_one] using hd.deriv
  refine (taylor_zero_isBigO (n := 1) hg).congr' (Eventually.of_forall fun u ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [Finset.sum_range_succ, Finset.sum_range_one, hg1]; simp [g]

/-- First-order saddlepoint coefficient $c_1 = p(0)/p(1)$ expressed via `nonnegStepLaw`. -/
theorem nonnegSaddleCoeff_one_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h2 : 0 < μ.real {2}) :
    nonnegSaddleCoeff μ 1 = (nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1} := by
  rw [nonnegSaddleCoeff_def, saddleCoeff_one]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
    nonnegInvTilt_zero μ h0 h2.ne', nonnegStepLaw_real_singleton]
  field_simp [(sub_pos.mpr h0).ne']

/-- Expansion coefficients $\alpha_i$ of $\log(G(b_n) / p(0))$ in powers of $q_n$. -/
noncomputable def nonnegLogGenCoeff (μ : Measure ℕ) : ℕ → ℝ := compPolyCoeff
    (fun r ↦ iteratedDeriv r
      (fun x ↦ Real.log (nonnegGenFun μ x / (nonnegStepLaw μ).real {0})) 0 / (r ! : ℝ))
    (nonnegSaddleCoeff μ)

/-- Definitional unfolding of `Papers.arxiv_2607_14792.nonnegLogGenCoeff`. -/
theorem nonnegLogGenCoeff_def (μ : Measure ℕ) : nonnegLogGenCoeff μ = compPolyCoeff
      (fun r ↦ iteratedDeriv r
        (fun x ↦ Real.log (nonnegGenFun μ x / (nonnegStepLaw μ).real {0})) 0 / (r ! : ℝ))
      (nonnegSaddleCoeff μ) := by rfl

/-- Expansion coefficients $\alpha^{[d]}_i$ of $\log(G_d(b_{d,n}) / p_d(0))$ in powers of $q_n$.
-/
noncomputable def truncLogGenCoeff (μ : Measure ℕ) (d : ℕ) : ℕ → ℝ := compPolyCoeff
    (fun r ↦ iteratedDeriv r
      (fun x ↦ Real.log (truncGenFun μ d x / (truncStepLaw μ d).real {0})) 0 / (r ! : ℝ))
    (truncSaddleCoeff μ d)

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncLogGenCoeff`. -/
theorem truncLogGenCoeff_def (μ : Measure ℕ) (d : ℕ) : truncLogGenCoeff μ d = compPolyCoeff
      (fun r ↦ iteratedDeriv r
        (fun x ↦ Real.log (truncGenFun μ d x / (truncStepLaw μ d).real {0})) 0 / (r ! : ℝ))
      (truncSaddleCoeff μ d) := by rfl

/-- Logarithmic generating function expansions and exact order-$d$ comparison
`\eqref{defalpha}` (`main.tex` line 589). -/
theorem exists_log_genFun_polyExpansion_comparison (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {d : ℕ} (hd : 2 ≤ d) {b b_d q : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1) (hbd : ∀ᶠ n in atTop, b_d n ∈ Set.Icc 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = q n)
    (heqd : ∀ᶠ n in atTop, truncTiltRatio μ d (b_d n) = q n) (hq : Tendsto q atTop (𝓝 0)) :
    nonnegLogGenCoeff μ 0 = 0 ∧ truncLogGenCoeff μ d 0 = 0 ∧
      HasPolyExpansion (fun n ↦ Real.log (nonnegGenFun μ (b n) / (nonnegStepLaw μ).real {0}))
        q d (nonnegLogGenCoeff μ) ∧
      HasPolyExpansion (fun n ↦ Real.log (truncGenFun μ d (b_d n) / (truncStepLaw μ d).real {0}))
        q d (truncLogGenCoeff μ d) ∧ (∀ i < d, truncLogGenCoeff μ d i = nonnegLogGenCoeff μ i) ∧
      truncLogGenCoeff μ d d - nonnegLogGenCoeff μ d =
        (d : ℝ) * (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
          ((nonnegStepLaw μ).real {1}) ^ d -
          ((nonnegStepLaw μ).real {d} / (nonnegStepLaw μ).real {0}) *
            (nonnegSaddleCoeff μ 1) ^ d := by
  let p := fun i : ℕ ↦ (nonnegStepLaw μ).real {i}
  let pd0 := (truncStepLaw μ d).real {0}
  let F : ℝ → ℝ := fun x ↦ nonnegGenFun μ x / p 0
  let Fd : ℝ → ℝ := fun x ↦ truncGenFun μ d x / pd0
  let L : ℝ → ℝ := fun x ↦ Real.log (F x)
  let Ld : ℝ → ℝ := fun x ↦ Real.log (Fd x)
  have hp0_pos : 0 < p 0 := nonnegStepLaw_pos_of_pos h0 h1
  have hF0 : F 0 = 1 := by
    dsimp [F, p]; rw [nonnegGenFun_zero, nonnegStepLaw_real_singleton]
    exact div_self (div_pos h1 (sub_pos.mpr h0)).ne'
  have hFd0 : Fd 0 = 1 := by
    dsimp [Fd, pd0]
    rw [truncGenFun_def, Finset.sum_eq_single 0
      (fun i _ hi0 ↦ by simp [zero_pow hi0])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp only [pow_zero, mul_one, truncStepLaw_real_singleton, show 0 < d by omega, ↓reduceIte,
      zero_add]
    exact div_self (div_pos h1 (trunc_sum_pos h1 d (by omega))).ne'
  have hAG : AnalyticAt ℝ (nonnegGenFun μ) 0 := analyticOnNhd_nonnegGenFun μ h0 0 (by simp)
  have hAF : AnalyticAt ℝ F 0 := hAG.div_const
  have hAFd : AnalyticAt ℝ Fd 0 := (analyticOnNhd_truncGenFun μ d 0 (Set.mem_univ 0)).div_const
  have hCL : ContDiffAt ℝ (d : ℕ) L 0 :=
    (Real.contDiffAt_log.mpr (by rw [hF0]; exact one_ne_zero)).comp 0 hAF.contDiffAt
  have hCLd : ContDiffAt ℝ (d : ℕ) Ld 0 :=
    (Real.contDiffAt_log.mpr (by rw [hFd0]; exact one_ne_zero)).comp 0 hAFd.contDiffAt
  have hFd_eq : ∀ x, Fd x = ∑ i ∈ Finset.range d, (p i / p 0) * x ^ i := fun x ↦ by
    have h1sub : 1 - μ.real {0} ≠ 0 := (sub_pos.mpr h0).ne'
    have hS_ne : ∑ j ∈ Finset.range d, μ.real {j + 1} ≠ 0 := (trunc_sum_pos h1 d (by omega)).ne'
    have hpd0_eq : pd0 = truncNormFactor μ d * p 0 := by
      dsimp [pd0, p]
      simp only [truncStepLaw_real_singleton, truncNormFactor_def,
        nonnegStepLaw_real_singleton, show 0 < d by omega, ↓reduceIte, zero_add]
      field_simp [h1sub, hS_ne]
    have htn_ne : truncNormFactor μ d ≠ 0 := by
      rw [truncNormFactor_def]; exact div_ne_zero h1sub hS_ne
    dsimp [Fd]; rw [truncGenFun_eq_mul_sum, hpd0_eq, mul_div_mul_left _ _ htn_ne, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [p]; ring
  have hF_coeff : ∀ k : ℕ, iteratedDeriv k F 0 / (k ! : ℝ) = p k / p 0 := fun k ↦ by
    have hFeq : F = fun x ↦ (p 0)⁻¹ * nonnegGenFun μ x := funext fun _ ↦ div_eq_inv_mul _ _
    have hmul : iteratedDeriv k F 0 = iteratedDeriv k (nonnegGenFun μ) 0 / p 0 := by
      rw [hFeq, iteratedDeriv_const_mul_field, div_eq_inv_mul]
    rw [hmul, iteratedDeriv_nonnegGenFun_zero μ h0 k]; dsimp [p]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hF_ord : (fun x ↦ F x - Fd x - (p d / p 0) * x ^ d) =O[𝓝 0] fun x ↦ x ^ (d + 1) := by
    refine (taylor_zero_isBigO (n := d) (hAF.contDiffAt (n := ((d + 1 : ℕ) : ℕ)))).congr'
      (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [Finset.sum_range_succ, hFd_eq, hF_coeff d,
      Finset.sum_congr rfl fun k _ ↦ by rw [hF_coeff k]]; ring
  have hF_bigO : (fun x ↦ F x - Fd x) =O[𝓝 0] fun x ↦ x ^ d :=
    ((hF_ord.trans (isBigO_pow_nhds_zero (by omega : d ≤ d + 1))).add
      ((isBigO_refl _ _).const_mul_left (p d / p 0))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ rfl)
  have hpos_ev : ∀ᶠ x in 𝓝 0, 0 < F x ∧ 0 < Fd x :=
    (hAF.continuousAt.eventually (Ioi_mem_nhds (by rw [hF0]; exact zero_lt_one))).and
      (hAFd.continuousAt.eventually (Ioi_mem_nhds (by rw [hFd0]; exact zero_lt_one)))
  have hinv_O1 : (fun x ↦ (Fd x)⁻¹) =O[𝓝 0] (1 : ℝ → ℝ) :=
    (hAFd.continuousAt.inv₀ (by rw [hFd0]; exact one_ne_zero)).isBigO_one ℝ
  have hinv_sub1 : (fun x ↦ (Fd x)⁻¹ - 1) =O[𝓝 0] fun x ↦ x := by
    have h1 : (fun x ↦ 1 - Fd x) =O[𝓝 0] fun x ↦ x := by
      simpa [hFd0] using hAFd.differentiableAt.hasDerivAt.isBigO_sub.neg_left
    refine (h1.mul hinv_O1).congr' ?_ (Eventually.of_forall fun _ ↦ by simp)
    filter_upwards [hpos_ev] with x hx; field_simp [hx.2.ne']
  let R : ℝ → ℝ := fun x ↦ (F x - Fd x) / Fd x
  have hR_bigO : R =O[𝓝 0] fun x ↦ x ^ d := by
    simpa [R, div_eq_mul_inv] using hF_bigO.mul hinv_O1
  have hR_ord : (fun x ↦ R x - (p d / p 0) * x ^ d) =O[𝓝 0] fun x ↦ x ^ (d + 1) := by
    have ht2 : (fun x ↦ (p d / p 0) * x ^ d * ((Fd x)⁻¹ - 1)) =O[𝓝 0] fun x ↦ x ^ (d + 1) :=
      (((isBigO_refl (fun x : ℝ ↦ x ^ d) (𝓝 0)).const_mul_left (p d / p 0)).mul
        hinv_sub1).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_succ])
    refine ((by simpa using hF_ord.mul hinv_O1 :
        (fun x ↦ (F x - Fd x - (p d / p 0) * x ^ d) * (Fd x)⁻¹) =O[𝓝 0] _).add ht2).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [R]; rw [div_eq_mul_inv]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hR0 : Tendsto R (𝓝 0) (𝓝 0) := by
    have ho : R =o[𝓝 0] (1 : ℝ → ℝ) :=
      (hR_bigO.trans_isLittleO (isLittleO_pow_nhds_zero (by omega : 0 < d))).congr_right
        fun _ ↦ pow_zero _
    simpa using (isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mp ho
  have hlogR : (fun x ↦ Real.log (1 + R x) - R x) =O[𝓝 0] fun x ↦ x ^ (d + 1) :=
    ((log_one_add_sub_isBigO.comp_tendsto hR0).trans
      ((hR_bigO.pow 2).congr_right fun x ↦ (pow_mul x d 2).symm)).trans
      (isBigO_pow_nhds_zero (by omega : d + 1 ≤ d * 2))
  have hL_diff : (fun x ↦ L x - Ld x - (p d / p 0) * x ^ d) =o[𝓝 0] fun x ↦ x ^ d := by
    refine ((hlogR.add hR_ord).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)).trans_isLittleO
      (isLittleO_pow_nhds_zero (Nat.lt_succ_self d))
    filter_upwards [hpos_ev] with x hx; dsimp only [L, Ld, R]
    have h1R : 1 + (F x - Fd x) / Fd x = F x / Fd x := by field_simp [hx.2.ne']; ring
    rw [h1R, Real.log_div hx.1.ne' hx.2.ne']; ring
  have hL_coeff : ∀ k ≤ d, (iteratedDeriv k L 0 - iteratedDeriv k Ld 0) / (k ! : ℝ) =
        if k = d then p d / p 0 else 0 := by
    intro k hk; let c : ℕ → ℝ := fun j ↦ if j = d then p d / p 0 else 0
    have ho : (fun x ↦ (L x - Ld x) - ∑ j ∈ Finset.range (d + 1), c j * x ^ j) =o[𝓝 0]
        fun x ↦ x ^ d := by
      refine hL_diff.congr' (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      rw [Finset.sum_eq_single d (fun j _ hjd ↦ by simp [c, hjd])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot)]
      simp [c]
    have hsub : iteratedDeriv k (fun x ↦ L x - Ld x) 0 =
        iteratedDeriv k L 0 - iteratedDeriv k Ld 0 := by
      rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
      exact iteratedDerivWithin_sub (Set.mem_univ 0) uniqueDiffOn_univ
        (hCL.of_le (by exact_mod_cast hk)).contDiffWithinAt
        (hCLd.of_le (by exact_mod_cast hk)).contDiffWithinAt
    simpa [c, hsub] using taylorCoeff_eq_of_isLittleO (hCL.sub hCLd) ho k hk
  have hℓ1 : iteratedDeriv 1 L 0 / ((1)! : ℝ) = p 1 / p 0 := by
    have hdL : HasDerivAt L ((F 0)⁻¹ * (deriv (nonnegGenFun μ) 0 / p 0)) 0 :=
      (Real.hasDerivAt_log (by rw [hF0]; exact one_ne_zero)).comp 0
        ((hAG.differentiableAt.hasDerivAt).div_const (p 0))
    have hdG : deriv (nonnegGenFun μ) 0 = p 1 := by
      simpa [iteratedDeriv_one, p] using iteratedDeriv_nonnegGenFun_zero μ h0 1
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, hdL.deriv, hF0, hdG]; ring
  have hpoly := exists_nonneg_and_trunc_saddlepoint_polyExpansion μ h0 h1 h2 hd hb hbd heq heqd hq
  have hcmp := compPolyCoeff_comparison (d := d) (by omega)
    (ℓ := fun r ↦ iteratedDeriv r L 0 / (r ! : ℝ))
    (ℓ' := fun r ↦ iteratedDeriv r Ld 0 / (r ! : ℝ))
    (c := nonnegSaddleCoeff μ) (c' := truncSaddleCoeff μ d) (δ := -(p d / p 0))
    hpoly.1 hpoly.2.1 hpoly.2.2.2.2.2.1 hpoly.2.2.2.2.2.2
    (fun r hr ↦ by
      have hc := hL_coeff r hr.le; simp only [hr.ne, ↓reduceIte, sub_div, sub_eq_zero] at hc
      exact hc.symm)
    (by have hc := hL_coeff d le_rfl; simp only [↓reduceIte, sub_div] at hc; linarith)
    (fun hd1 ↦ absurd hd1 (by omega))
  rw [nonnegLogGenCoeff_def, truncLogGenCoeff_def]
  refine ⟨by
      rw [compPolyCoeff_zero]
      simp only [Nat.factorial_zero, Nat.cast_one, div_one]
      change Real.log (F 0) = 0; rw [hF0, Real.log_one], by
      rw [compPolyCoeff_zero]
      simp only [Nat.factorial_zero, Nat.cast_one, div_one]
      change Real.log (Fd 0) = 0; rw [hFd0, Real.log_one], ?_, ?_, hcmp.1, ?_⟩
  · exact comp_polyExpansion (f := b)
      (g := fun x ↦ Real.log (nonnegGenFun μ x / (nonnegStepLaw μ).real {0}))
      hq hpoly.1 hpoly.2.2.2.1 hCL
  · exact comp_polyExpansion (f := b_d)
      (g := fun x ↦ Real.log (truncGenFun μ d x / (truncStepLaw μ d).real {0}))
      hq hpoly.2.1 hpoly.2.2.2.2.1 hCLd
  · rw [hcmp.2, hℓ1, hpoly.2.2.1]
    have hp1_ne : p 1 ≠ 0 := (nonnegStepLaw_pos_of_pos h0 h2).ne'
    have hp0_pow : (nonnegStepLaw μ).real {0} ^ d =
        (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {0} := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    dsimp only [p] at hp0_pos hp1_ne ⊢; field_simp [hp0_pos.ne', hp1_ne]; rw [hp0_pow]; ring

/-- Simplified difference $\alpha^{[d]}_d - \alpha_d = (d - 1)\frac{p(0)^{d-1}p(d)}{p(1)^d}$. -/
theorem truncLogGenCoeff_sub_nonnegLogGenCoeff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {d : ℕ} (hd : 2 ≤ d) :
    truncLogGenCoeff μ d d - nonnegLogGenCoeff μ d =
      ((d : ℝ) - 1) * (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
        ((nonnegStepLaw μ).real {1}) ^ d := by
  have h := exists_log_genFun_polyExpansion_comparison μ h0 h1 h2 hd
    (b := fun _ ↦ 0) (b_d := fun _ ↦ 0) (q := fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_lt_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ by simp [nonnegTiltRatio_def])
    (Eventually.of_forall fun _ ↦ by simp [truncTiltRatio_def]) tendsto_const_nhds
  rw [h.2.2.2.2.2, nonnegSaddleCoeff_one_eq μ h0 h2, div_pow]
  have hp0 := (nonnegStepLaw_pos_of_pos h0 h1).ne'
  have hp1 := (nonnegStepLaw_pos_of_pos h0 h2).ne'
  have hp0_pow : (nonnegStepLaw μ).real {0} ^ d =
      (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {0} := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [hp0_pow]; field_simp [hp0, hp1]

/-- Shifted normalized saddlepoint coefficients $\tilde{c}_j = c_{j+1}/c_1$ ($j \ge 1$),
$\tilde{c}_0 = 0$. -/
noncomputable def normSaddleShiftCoeff (c : ℕ → ℝ) (c1 : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else c (j + 1) / c1

private lemma hasPolyExpansion_normSaddleShift {f q : ℕ → ℝ} {m : ℕ} {c : ℕ → ℝ} {c1 : ℝ}
    (hc1 : c1 ≠ 0) (hq_ne : ∀ᶠ n in atTop, q n ≠ 0) (hc0 : c 0 = 0) (hc1_eq : c 1 = c1)
    (hf : HasPolyExpansion f q (m + 1) c) :
    HasPolyExpansion (fun n ↦ f n / (c1 * q n) - 1) q m (normSaddleShiftCoeff c c1) := by
  rw [hasPolyExpansion_iff]
  refine ((hasPolyExpansion_iff _ _ _ _).mp (hf.div_const_mul hc1 hq_ne hc0)).congr'
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hlhs : ∑ j ∈ Finset.range (m + 1), (c (j + 1) / c1) * q n ^ j =
      1 + ∑ j ∈ Finset.range m, (c (j + 1 + 1) / c1) * q n ^ (j + 1) := by
    rw [Finset.sum_range_succ']; simp [hc1_eq, div_self hc1, add_comm]
  have hrhs : ∑ j ∈ Finset.range (m + 1), normSaddleShiftCoeff c c1 j * q n ^ j =
      ∑ j ∈ Finset.range m, (c (j + 1 + 1) / c1) * q n ^ (j + 1) := by
    rw [Finset.sum_range_succ']; simp [normSaddleShiftCoeff]
  rw [hlhs, hrhs]; ring

/-- Expansion coefficients $\beta_i$ of $\log(b_n / (c_1 q_n))$ in powers of $q_n$. -/
noncomputable def nonnegLogSaddleCoeff (μ : Measure ℕ) : ℕ → ℝ := compPolyCoeff
    (fun r ↦ iteratedDeriv r (fun u : ℝ ↦ Real.log (1 + u)) 0 / (r ! : ℝ))
    (normSaddleShiftCoeff (nonnegSaddleCoeff μ) (nonnegSaddleCoeff μ 1))

/-- Definitional unfolding of `Papers.arxiv_2607_14792.nonnegLogSaddleCoeff`. -/
theorem nonnegLogSaddleCoeff_def (μ : Measure ℕ) : nonnegLogSaddleCoeff μ = compPolyCoeff
      (fun r ↦ iteratedDeriv r (fun u : ℝ ↦ Real.log (1 + u)) 0 / (r ! : ℝ))
      (normSaddleShiftCoeff (nonnegSaddleCoeff μ) (nonnegSaddleCoeff μ 1)) := by rfl

/-- Expansion coefficients $\beta^{[d]}_i$ of $\log(b_{d,n} / (c_1 q_n))$ in powers of $q_n$. -/
noncomputable def truncLogSaddleCoeff (μ : Measure ℕ) (d : ℕ) : ℕ → ℝ := compPolyCoeff
    (fun r ↦ iteratedDeriv r (fun u : ℝ ↦ Real.log (1 + u)) 0 / (r ! : ℝ))
    (normSaddleShiftCoeff (truncSaddleCoeff μ d) (nonnegSaddleCoeff μ 1))

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncLogSaddleCoeff`. -/
theorem truncLogSaddleCoeff_def (μ : Measure ℕ) (d : ℕ) : truncLogSaddleCoeff μ d = compPolyCoeff
      (fun r ↦ iteratedDeriv r (fun u : ℝ ↦ Real.log (1 + u)) 0 / (r ! : ℝ))
      (normSaddleShiftCoeff (truncSaddleCoeff μ d) (nonnegSaddleCoeff μ 1)) := by rfl

private lemma truncLogSaddleCoeff_cmp (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {d : ℕ} (hd : 2 ≤ d) :
    (∀ i < d - 1, truncLogSaddleCoeff μ d i = nonnegLogSaddleCoeff μ i) ∧
      truncLogSaddleCoeff μ d (d - 1) - nonnegLogSaddleCoeff μ (d - 1) =
        (d : ℝ) * (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
          ((nonnegStepLaw μ).real {1}) ^ d := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u)
  have hg1 : iteratedDeriv 1 g 0 / ((1)! : ℝ) = 1 := by
    have hd' : HasDerivAt g ((1 + (0 : ℝ))⁻¹ * (0 + 1)) 0 :=
      (Real.hasDerivAt_log (by norm_num)).comp 0
        ((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0))
    simpa [iteratedDeriv_one] using hd'.deriv
  have hcmp := saddlepoint_polyExpansion_comparison (d := d) hd
    (a := fun r ↦ iteratedDeriv r (nonnegInvTilt μ) 0 / (r ! : ℝ))
    (a' := fun r ↦ iteratedDeriv r (truncInvTilt μ d) 0 / (r ! : ℝ))
    (fun j hj ↦ by rw [iteratedDeriv_nonnegInvTilt_eq_truncInvTilt μ h0 h1 h2 hd hj])
    (iteratedDeriv_truncInvTilt_sub_nonnegInvTilt μ h0 h1 h2 hd)
  let Δ0 : ℝ := ((d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} /
    ((nonnegStepLaw μ).real {1}) ^ 2) *
    (iteratedDeriv 0 (nonnegInvTilt μ) 0 / ((0)! : ℝ)) ^ (d - 1)
  have hres := compPolyCoeff_comparison (d := d - 1) (by omega)
    (ℓ := fun r ↦ iteratedDeriv r g 0 / (r ! : ℝ))
    (ℓ' := fun r ↦ iteratedDeriv r g 0 / (r ! : ℝ))
    (c := normSaddleShiftCoeff (nonnegSaddleCoeff μ) (nonnegSaddleCoeff μ 1))
    (c' := normSaddleShiftCoeff (truncSaddleCoeff μ d) (nonnegSaddleCoeff μ 1))
    (Δ := Δ0 / nonnegSaddleCoeff μ 1) (δ := 0)
    (by simp [normSaddleShiftCoeff]) (by simp [normSaddleShiftCoeff])
    (fun j hj ↦ by
      by_cases hj0 : j = 0
      · simp [normSaddleShiftCoeff, hj0]
      · simp [normSaddleShiftCoeff, hj0, nonnegSaddleCoeff_def, truncSaddleCoeff_def,
          hcmp.1 (j + 1) (by omega)])
    (by have hd1 : d - 1 ≠ 0 := by omega
        simp only [normSaddleShiftCoeff, hd1, ↓reduceIte, show d - 1 + 1 = d by omega, ← sub_div]
        rw [nonnegSaddleCoeff_def, truncSaddleCoeff_def]; congr 1; exact hcmp.2)
    (fun _ _ ↦ rfl) (sub_self _) (fun _ ↦ Or.inl rfl)
  refine ⟨hres.1, ?_⟩
  have ha0 : iteratedDeriv 0 (nonnegInvTilt μ) 0 / ((0)! : ℝ) =
      (nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1} := by
    have h1' := nonnegSaddleCoeff_one_eq μ h0 h2
    rw [nonnegSaddleCoeff_def, saddleCoeff_one] at h1'; exact h1'
  rw [nonnegLogSaddleCoeff_def, truncLogSaddleCoeff_def, hres.2, hg1,
    nonnegSaddleCoeff_one_eq μ h0 h2]
  dsimp only [Δ0]; rw [ha0, div_pow, zero_mul, add_zero, one_mul, div_mul_div_comm, div_div_div_eq]
  have hp0 := (nonnegStepLaw_pos_of_pos h0 h1).ne'
  have hp1 := (nonnegStepLaw_pos_of_pos h0 h2).ne'
  have hnum : (d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} *
      (nonnegStepLaw μ).real {0} ^ (d - 1) =
      (d : ℝ) * (nonnegStepLaw μ).real {0} ^ d * (nonnegStepLaw μ).real {d} := by
    rw [mul_right_comm _ ((nonnegStepLaw μ).real {d}), mul_assoc (d : ℝ), ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hden : (nonnegStepLaw μ).real {1} ^ 2 * (nonnegStepLaw μ).real {1} ^ (d - 1) =
      (nonnegStepLaw μ).real {1} ^ (d + 1) := by rw [← pow_add, show 2 + (d - 1) = d + 1 by omega]
  have hp0_pow : (nonnegStepLaw μ).real {0} ^ d =
      (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {0} := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hp1_pow : (nonnegStepLaw μ).real {1} ^ (d + 1) =
      (nonnegStepLaw μ).real {1} ^ d * (nonnegStepLaw μ).real {1} := pow_succ _ d
  rw [hnum, hden, hp0_pow, hp1_pow]; field_simp [hp0, hp1]

/-- Agreement of $\beta^{[d]}_i = \beta_i$ for $i < d - 1$ (`\eqref{defbeta}`, `main.tex` line
590). -/
theorem truncLogSaddleCoeff_eq_nonnegLogSaddleCoeff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {d : ℕ} (hd : 2 ≤ d) {i : ℕ} (hi : i < d - 1) :
    truncLogSaddleCoeff μ d i = nonnegLogSaddleCoeff μ i :=
  (truncLogSaddleCoeff_cmp μ h0 h1 h2 hd).1 i hi

/-- Simplified difference $\beta^{[d]}_{d-1} - \beta_{d-1} = \frac{d\,p(0)^{d-1}p(d)}{p(1)^d}$
(`\eqref{defbeta}`, `main.tex` line 590). -/
theorem truncLogSaddleCoeff_sub_nonnegLogSaddleCoeff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {d : ℕ} (hd : 2 ≤ d) :
    truncLogSaddleCoeff μ d (d - 1) - nonnegLogSaddleCoeff μ (d - 1) =
      (d : ℝ) * (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
        ((nonnegStepLaw μ).real {1}) ^ d := (truncLogSaddleCoeff_cmp μ h0 h1 h2 hd).2

/-- Logarithmic saddlepoint ratio expansions and exact order-$(d-1)$ comparison
`\eqref{defbeta}` (`main.tex` line 590). -/
theorem exists_log_saddlepoint_div_polyExpansion_comparison (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {d : ℕ} (hd : 2 ≤ d) {b b_d q : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1) (hbd : ∀ᶠ n in atTop, b_d n ∈ Set.Icc 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = q n)
    (heqd : ∀ᶠ n in atTop, truncTiltRatio μ d (b_d n) = q n)
    (hq : Tendsto q atTop (𝓝 0)) (hq_ne : ∀ᶠ n in atTop, q n ≠ 0) :
    nonnegLogSaddleCoeff μ 0 = 0 ∧ truncLogSaddleCoeff μ d 0 = 0 ∧
      HasPolyExpansion (fun n ↦ Real.log (b n / (nonnegSaddleCoeff μ 1 * q n)))
        q (d - 1) (nonnegLogSaddleCoeff μ) ∧
      HasPolyExpansion (fun n ↦ Real.log (b_d n / (nonnegSaddleCoeff μ 1 * q n)))
        q (d - 1) (truncLogSaddleCoeff μ d) ∧
      (∀ i < d - 1, truncLogSaddleCoeff μ d i = nonnegLogSaddleCoeff μ i) ∧
      truncLogSaddleCoeff μ d (d - 1) - nonnegLogSaddleCoeff μ (d - 1) =
        (d : ℝ) * (nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
          ((nonnegStepLaw μ).real {1}) ^ d := by
  have hpoly := exists_nonneg_and_trunc_saddlepoint_polyExpansion μ h0 h1 h2 hd hb hbd heq heqd hq
  let c1 := nonnegSaddleCoeff μ 1
  have hc1_pos : 0 < c1 := by
    dsimp [c1]; rw [hpoly.2.2.1]
    exact div_pos (nonnegStepLaw_pos_of_pos h0 h1) (nonnegStepLaw_pos_of_pos h0 h2)
  have hdiv1 := hasPolyExpansion_normSaddleShift hc1_pos.ne' hq_ne hpoly.1 rfl
    (hpoly.2.2.2.1.mono (m' := (d - 1) + 1) hq (by omega))
  have hdiv2 := hasPolyExpansion_normSaddleShift hc1_pos.ne' hq_ne hpoly.2.1
    (hpoly.2.2.2.2.2.1 1 (by omega)) (hpoly.2.2.2.2.1.mono (m' := (d - 1) + 1) hq (by omega))
  dsimp only [c1] at hdiv1 hdiv2
  have hg : ContDiffAt ℝ ((d - 1 : ℕ) : ℕ) (fun u : ℝ ↦ Real.log (1 + u)) 0 :=
    (Real.contDiffAt_log.mpr (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp 0
      (contDiffAt_const.add contDiffAt_id)
  rw [nonnegLogSaddleCoeff_def, truncLogSaddleCoeff_def]
  refine ⟨by rw [compPolyCoeff_zero]; simp, by rw [compPolyCoeff_zero]; simp, ?_, ?_,
    fun _ hi ↦ truncLogSaddleCoeff_eq_nonnegLogSaddleCoeff μ h0 h1 h2 hd hi,
    truncLogSaddleCoeff_sub_nonnegLogSaddleCoeff μ h0 h1 h2 hd⟩
  · exact HasPolyExpansion.congr_eventuallyEq
      (c := compPolyCoeff (fun r ↦ iteratedDeriv r (fun u : ℝ ↦ Real.log (1 + u)) 0 / (r ! : ℝ))
        (normSaddleShiftCoeff (nonnegSaddleCoeff μ) (nonnegSaddleCoeff μ 1)))
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [add_sub_cancel])
      (comp_polyExpansion (f := fun n ↦ b n / (nonnegSaddleCoeff μ 1 * q n) - 1)
        (g := fun u : ℝ ↦ Real.log (1 + u)) hq (by simp [normSaddleShiftCoeff]) hdiv1 hg)
  · exact HasPolyExpansion.congr_eventuallyEq
      (c := compPolyCoeff (fun r ↦ iteratedDeriv r (fun u : ℝ ↦ Real.log (1 + u)) 0 / (r ! : ℝ))
        (normSaddleShiftCoeff (truncSaddleCoeff μ d) (nonnegSaddleCoeff μ 1)))
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [add_sub_cancel])
      (comp_polyExpansion (f := fun n ↦ b_d n / (nonnegSaddleCoeff μ 1 * q n) - 1)
        (g := fun u : ℝ ↦ Real.log (1 + u)) hq (by simp [normSaddleShiftCoeff]) hdiv2 hg)

/-- Exact order-$d$ logarithmic cancellation (`\eqref{defalpha}`, `\eqref{defbeta}`,
Sections 4.1.3 & 4.2):
$N \sum_{i=0}^d (\alpha^{[d]}_i - \alpha_i) q^i - K \sum_{i=0}^{d-1} (\beta^{[d]}_i - \beta_i) q^i =
\frac{p(0)^{d-1} p(d)}{p(1)^d} ((d - 1) N q - d K) q^{d-1}$. -/
theorem log_saddlepoint_cancellation (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {d : ℕ} (hd : 2 ≤ d) (N K q : ℝ) :
    N * (∑ i ∈ Finset.range (d + 1), truncLogGenCoeff μ d i * q ^ i -
          ∑ i ∈ Finset.range (d + 1), nonnegLogGenCoeff μ i * q ^ i) -
      K * (∑ i ∈ Finset.range d, truncLogSaddleCoeff μ d i * q ^ i -
            ∑ i ∈ Finset.range d, nonnegLogSaddleCoeff μ i * q ^ i) =
      ((nonnegStepLaw μ).real {0} ^ (d - 1) * (nonnegStepLaw μ).real {d} /
        ((nonnegStepLaw μ).real {1}) ^ d) *
        (((d : ℝ) - 1) * N * q - (d : ℝ) * K) * q ^ (d - 1) := by
  have hlog := exists_log_genFun_polyExpansion_comparison μ h0 h1 h2 hd
    (b := fun _ ↦ 0) (b_d := fun _ ↦ 0) (q := fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_lt_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ by simp [nonnegTiltRatio_def])
    (Eventually.of_forall fun _ ↦ by simp [truncTiltRatio_def]) tendsto_const_nhds
  have hsum1 : ∑ i ∈ Finset.range (d + 1), truncLogGenCoeff μ d i * q ^ i -
      ∑ i ∈ Finset.range (d + 1), nonnegLogGenCoeff μ i * q ^ i =
      (truncLogGenCoeff μ d d - nonnegLogGenCoeff μ d) * q ^ d := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl fun i hi ↦ by rw [hlog.2.2.2.2.1 i (Finset.mem_range.mp hi)]]; ring
  have hsum2 : ∑ i ∈ Finset.range d, truncLogSaddleCoeff μ d i * q ^ i -
      ∑ i ∈ Finset.range d, nonnegLogSaddleCoeff μ i * q ^ i =
      (truncLogSaddleCoeff μ d (d - 1) - nonnegLogSaddleCoeff μ (d - 1)) * q ^ (d - 1) := by
    rw [show Finset.range d = Finset.range ((d - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl fun i hi ↦ by
        rw [truncLogSaddleCoeff_eq_nonnegLogSaddleCoeff μ h0 h1 h2 hd
          (Finset.mem_range.mp hi)]]
    ring
  rw [hsum1, hsum2, truncLogGenCoeff_sub_nonnegLogGenCoeff μ h0 h1 h2 hd,
    truncLogSaddleCoeff_sub_nonnegLogSaddleCoeff μ h0 h1 h2 hd,
    show q ^ d = q ^ (d - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]; ring

end LogarithmicCancellation

end Papers.arxiv_2607_14792
