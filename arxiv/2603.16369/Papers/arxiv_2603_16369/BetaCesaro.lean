module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Bohr phenomenon for certain integral operators and transforms in
   complex Banach spaces", arXiv:2603.16369, https://arxiv.org/abs/2603.16369. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BanachHolomorphy.Basic
public import Papers.arxiv_2603_16369.BohrRadii
public import Papers.arxiv_2603_16369.Preliminaries

/-!
# Bohr Phenomenon for the $\beta$-Cesàro Operator on Complex Banach Spaces

Disk and infinite-dimensional Banach-space Bohr inequalities for the $\beta$-Cesàro operator
($\beta > 0$, $\beta \ne 1$) from Vasudevarao Allu, Raju Biswas, Rajib Mandal, and Hiroshi
Yanagihara, *Bohr phenomenon for certain integral operators and transforms in complex Banach
spaces* (`arXiv:2603.16369`, Sections 1 and 2):

1. **Scalar Disk $\beta$-Cesàro Bohr Inequality and Sharpness**: for every disk Schur function
   $f \in \mathcal{B}$ and radius $r \in (0, R_\beta]$ (where $R_\beta =
   \mathrm{betaCesaroBohrRadius}(\beta)$ is the unique root in $(0, 1)$ of
   $\frac{3(1 - (1 - r)^{1 - \beta})}{1 - \beta} - \frac{2((1 - r)^{-\beta} - 1)}{\beta} = 0$),
   `betaCesaroDiskMajorant_le` bounds `betaCesaroDiskMajorant β f r` by
   $\frac{1}{r}\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$,
   `betaCesaroDiskMajorant_le_integral` extends the bound to $[0, R_\beta]$ via
   $\int_0^1 (1 - tr)^{-\beta}\,dt$, and `exists_isDiskSchur_betaCesaroDiskMajorant_gt`
   establishes sharpness on $(R_\beta, 1)$ via real-parameter Möbius automorphisms.
2. **Banach–Polydisc $\beta$-Cesàro Majorant**: `banachBetaCesaroMajorant` models the
   homogeneous-expansion majorant series $\mathcal{C}_\beta^F(\|z\|)$ for mappings
   $F : X \to (\mathrm{Fin}\,n \to \mathbb{C})$ on an arbitrary complex normed space $X$, together
   with origin evaluation, nonnegativity, summability of both constituent series on $B_X(0, 1)$,
   radial pullback along Hahn–Banach unit norming functionals, and one-dimensional agreement with
   `betaCesaroDiskMajorant`.
3. **Banach–Polydisc $\beta$-Cesàro Bohr Theorem**: `banachBetaCesaroMajorant_le` and
   `banachBetaCesaroMajorant_le_integral` establish the sharp Bohr inequality on
   $\|z\| = r \le R_\beta$ under equal-modulus origin coordinates $|F_j(0)| = \|F(0)\|_\infty$, and
   `exists_banachBetaCesaroMajorant_gt` proves sharpness of $R_\beta$ on $(R_\beta, 1)$ for
   every nontrivial complex normed space $X$ and nonempty target dimension $n \ge 1$.
4. **Infinite-Dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ Non-Vacuity Witness**:
   `exists_infiniteDim_hilbert_betaCesaro_witness` exhibits a genuinely bivariate,
   non-constant holomorphic map on the infinite-dimensional Hilbert space
   $\ell^2(\mathbb{N}; \mathbb{C})$ with all positive-degree homogeneous Taylor terms nonzero that
   simultaneously satisfies every hypothesis and the conclusion of the Banach–polydisc
   $\beta$-Cesàro Bohr inequality.

## Main declarations

- `betaCesaroDiskMajorant_le`,
  `betaCesaroDiskMajorant_le_integral`,
  `exists_isDiskSchur_betaCesaroDiskMajorant_gt`.
- `banachBetaCesaroMajorant`, `banachBetaCesaroMajorant_def`,
  `banachBetaCesaroMajorant_zero`, `banachBetaCesaroMajorant_nonneg`,
  `summable_banachBetaCesaroMajorant_lead`,
  `summable_banachBetaCesaroMajorant_tail`,
  `banachBetaCesaroMajorant_comp_unitNorming`,
  `banachBetaCesaroMajorant_dim_one`.
- `banachBetaCesaroMajorant_le`, `banachBetaCesaroMajorant_le_integral`,
  `exists_banachBetaCesaroMajorant_gt`.
- `exists_infiniteDim_hilbert_betaCesaro_witness`.

## Source correspondence

In `P13_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2603.16369`):

- Section 1, `theoD`: `betaCesaroDiskMajorant_le`,
  `betaCesaroDiskMajorant_le_integral`,
  `exists_isDiskSchur_betaCesaroDiskMajorant_gt`.
- Section 2, $\beta$-Cesàro majorant definition preceding `\label{Th4}`:
  `banachBetaCesaroMajorant`, `banachBetaCesaroMajorant_def`,
  `banachBetaCesaroMajorant_zero`, `banachBetaCesaroMajorant_nonneg`,
  `summable_banachBetaCesaroMajorant_lead`,
  `summable_banachBetaCesaroMajorant_tail`,
  `banachBetaCesaroMajorant_comp_unitNorming`,
  `banachBetaCesaroMajorant_dim_one`.
- Section 2, `\label{g5}`:
  `banachBetaCesaroMajorant_le`, `banachBetaCesaroMajorant_le_integral`,
  `exists_banachBetaCesaroMajorant_gt`,
  `exists_infiniteDim_hilbert_betaCesaro_witness`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Cardinal Interval

namespace Papers.arxiv_2603_16369

open Complex

/-! ### Private series, Gamma, and radial-slice helpers -/

private lemma gamma_div_gamma_add_two_mul_gamma (β : ℝ) (m : ℕ) :
    Real.Gamma ((m : ℝ) + β) / (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β) =
      (m + 1 : ℝ)⁻¹ * betaCesaroWeight β m := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hG : Real.Gamma ((m : ℝ) + 2) = ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) := by
    rw [show (m : ℝ) + 2 = ((m : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hm1]
  rw [hG, betaCesaroWeight_def, div_eq_mul_inv, mul_inv, mul_inv, div_eq_mul_inv, mul_inv]
  ring

private lemma summable_inv_succ_mul_betaCesaroWeight {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹ * betaCesaroWeight β m * r ^ m) := by
  have habs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hdom : Summable (fun m : ℕ ↦ betaCesaroWeight β m * r ^ m) := by
    refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := β) habs).summable.congr
      fun m ↦ ?_
    rw [betaCesaroWeight_eq_multichoose hβ m]
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hdom
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (betaCesaroWeight_nonneg hβ m))
      (pow_nonneg hr.1 m)
  · have hinv : (m + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    calc (m + 1 : ℝ)⁻¹ * betaCesaroWeight β m * r ^ m
        = (m + 1 : ℝ)⁻¹ * (betaCesaroWeight β m * r ^ m) := by ring
      _ ≤ 1 * (betaCesaroWeight β m * r ^ m) :=
          mul_le_mul_of_nonneg_right hinv
            (mul_nonneg (betaCesaroWeight_nonneg hβ m) (pow_nonneg hr.1 m))
      _ = betaCesaroWeight β m * r ^ m := one_mul _

private lemma summable_inv_add_two_mul_sum_Icc_betaCesaroWeight {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun m : ℕ ↦
      (m + 2 : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (m + 1 - k)) *
        r ^ (m + 1)) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hshift := (summable_nat_add_iff 1).mpr (summable_inv_succ_mul_betaCesaroWeight hβ1 hr)
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hshift
  · exact mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ betaCesaroWeight_nonneg hβ _))
      (pow_nonneg hr.1 (m + 1))
  · have hsub : Finset.Icc 1 (m + 1) ⊆ Finset.range (m + 1 + 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    have hsum_le : (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (m + 1 - k)) ≤
        betaCesaroWeight (β + 1) (m + 1) := by
      rw [betaCesaroWeight_def (β + 1) (m + 1),
        show ((m + 1 : ℕ) : ℝ) + (β + 1) = ((m + 1 : ℕ) : ℝ) + β + 1 by ring,
        gamma_ratio_eq_sum_betaCesaroWeight hβ (m + 1)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ betaCesaroWeight_nonneg hβ _
    have hinv_eq : (((m + 1 : ℕ) : ℝ) + 1)⁻¹ = (m + 2 : ℝ)⁻¹ := by push_cast; ring_nf
    rw [hinv_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity)))
      (pow_nonneg hr.1 (m + 1))

private lemma integral_zero_one_inv_one_sub_mul_rpow_eq {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β) =
      (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
  have hcomp := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ (1 : ℝ) / (1 - u) ^ β) r
  simp only [zero_mul, one_mul] at hcomp
  have h1 := tsum_inv_succ_mul_betaCesaroWeight_eq_integral hβ hr
  have h2 := tsum_inv_succ_mul_betaCesaroWeight_eq hβ hβ1 hr
  calc (∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β)
      = (1 / r) * (r * ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β) := by
          rw [← mul_assoc, one_div_mul_cancel hr.1.ne', one_mul]
    _ = (1 / r) * ∫ t in (0 : ℝ)..r, 1 / (1 - t) ^ β := by rw [hcomp]
    _ = (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) := h1.symm.trans h2

private lemma sum_Icc_betaCesaro_reindex {α : Type*} [AddCommMonoid α] (m : ℕ)
    (g : ℕ → ℕ → α) :
    ∑ k ∈ Finset.Icc 1 (m + 1), g (k - 1) (m + 1 - k + 1) =
      ∑ j ∈ Finset.Icc 1 (m + 1), g (m + 1 - j) j := by
  refine Finset.sum_bij (fun k _ ↦ m + 2 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨m + 2 - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1 <;> omega

/-! ### 1. Scalar disk $\beta$-Cesàro Bohr inequality and sharpness -/

section DiskBetaCesaro

/-- Scalar disk $\beta$-Cesàro Bohr inequality: for $0 < \beta \ne 1$, every disk Schur function
`f ∈ Complex.IsDiskSchur`, and $0 < r \le R_\beta$, the radial majorant series
`betaCesaroDiskMajorant β f r` does not exceed
$\frac{1}{r}\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$. -/
theorem betaCesaroDiskMajorant_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ betaCesaroBohrRadius β) :
    betaCesaroDiskMajorant β f r ≤ (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
  have hR := betaCesaroBohrRadius_mem_Ioo hβ hβ1
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, lt_of_le_of_lt hr hR.2⟩
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0.le, hr_Ioo.2⟩
  let x : ℝ := ‖taylorCoeffZero f 0‖
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, by simpa [x, taylorCoeffZero_zero] using hf.norm_le_one (mem_ball_self one_pos)⟩
  have hmaj_sum := summable_betaCesaroDiskMajorant hβ hf.differentiableOn hr_Ico
  have hlead_sum := (summable_inv_succ_mul_betaCesaroWeight hβ hr_Ico).mul_left x
  let tailSeq : ℕ → ℝ := fun n ↦
    (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k)) * r ^ n
  have htail_shift : Summable (fun m : ℕ ↦ tailSeq (m + 1)) := by
    refine (summable_inv_add_two_mul_sum_Icc_betaCesaroWeight hβ hr_Ico).congr fun m ↦ ?_
    dsimp [tailSeq]
    rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
  have htail_sum : Summable tailSeq := (summable_nat_add_iff 1).mp htail_shift
  have hterm_le : ∀ n : ℕ,
      (n + 1 : ℝ)⁻¹ *
          (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) *
          r ^ n ≤
        x * ((n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) + (1 - x ^ 2) * tailSeq n := by
    intro n
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero]
    have hinner : (∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) ≤
        (1 - x ^ 2) * ∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      calc betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖
          ≤ betaCesaroWeight β (n - k) * (1 - x ^ 2) :=
            mul_le_mul_of_nonneg_left (hf.norm_taylorCoeffZero_le hk.1)
              (betaCesaroWeight_nonneg hβ _)
        _ = (1 - x ^ 2) * betaCesaroWeight β (n - k) := mul_comm _ _
    have hinv_nn : 0 ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    have hpow_nn : 0 ≤ r ^ n := pow_nonneg hr0.le n
    dsimp [x, tailSeq] at hinner ⊢
    calc (n + 1 : ℝ)⁻¹ *
            (betaCesaroWeight β n * ‖taylorCoeffZero f 0‖ +
              ∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) * r ^ n
        ≤ (n + 1 : ℝ)⁻¹ *
            (betaCesaroWeight β n * ‖taylorCoeffZero f 0‖ +
              (1 - ‖taylorCoeffZero f 0‖ ^ 2) *
                ∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k)) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinner) hinv_nn) hpow_nn
      _ = ‖taylorCoeffZero f 0‖ * ((n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) +
            (1 - ‖taylorCoeffZero f 0‖ ^ 2) *
              ((n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k)) * r ^ n) := by
          ring
  have htail_tsum : ∑' n : ℕ, tailSeq n =
      (1 / r) * (((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
    rw [htail_sum.tsum_eq_zero_add]
    have h0 : tailSeq 0 = 0 := by simp [tailSeq]
    have hshift_eq : (∑' m : ℕ, tailSeq (m + 1)) =
        ∑' m : ℕ, (m + 2 : ℝ)⁻¹ *
          (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (m + 1 - k)) * r ^ (m + 1) := by
      refine tsum_congr fun m ↦ ?_
      dsimp [tailSeq]
      rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
    rw [h0, zero_add, hshift_eq, tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq hβ hβ1 hr_Ioo]
  rw [betaCesaroDiskMajorant_def]
  calc ∑' n : ℕ, (n + 1 : ℝ)⁻¹ *
          (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) * r ^ n
      ≤ ∑' n : ℕ, (x * ((n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) +
          (1 - x ^ 2) * tailSeq n) :=
        Summable.tsum_le_tsum hterm_le hmaj_sum (hlead_sum.add (htail_sum.mul_left (1 - x ^ 2)))
    _ = x * (∑' n : ℕ, (n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) +
          (1 - x ^ 2) * ∑' n : ℕ, tailSeq n := by
        rw [Summable.tsum_add hlead_sum (htail_sum.mul_left (1 - x ^ 2)), tsum_mul_left,
          tsum_mul_left]
    _ = (1 / r) * ((x ^ 2 + x - 1) * (1 - (1 - r) ^ (1 - β)) / (1 - β) +
          (1 - x ^ 2) * ((1 - r) ^ (-β) - 1) / β) := by
        rw [tsum_inv_succ_mul_betaCesaroWeight_eq hβ hβ1 hr_Ioo, htail_tsum]
        ring
    _ ≤ (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) :=
        betaCesaroQuadMajorant_le hβ hβ1 hx ⟨hr0, hr⟩

/-- Integral formulation of the scalar disk $\beta$-Cesàro Bohr inequality covering $r = 0$:
for $0 < \beta \ne 1$, `f ∈ Complex.IsDiskSchur`, and $r \in [0, R_\beta]$,
`betaCesaroDiskMajorant β f r ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β`. -/
theorem betaCesaroDiskMajorant_le_integral {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc 0 (betaCesaroBohrRadius β)) :
    betaCesaroDiskMajorant β f r ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [betaCesaroDiskMajorant_def, tsum_eq_single 0]
    · simp only [Nat.cast_zero, zero_add, inv_one, one_mul, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, betaCesaroWeight_zero_right hβ, taylorCoeffZero_zero,
        pow_zero, mul_one, mul_zero, sub_zero, Real.one_rpow, div_one,
        intervalIntegral.integral_const, smul_eq_mul]
      linarith [hf.norm_le_one (mem_ball_self one_pos)]
    · intro n hn
      simp [zero_pow hn]
  · have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hr0, lt_of_le_of_lt hr.2 (betaCesaroBohrRadius_mem_Ioo hβ hβ1).2⟩
    rw [integral_zero_one_inv_one_sub_mul_rpow_eq hβ hβ1 hr_Ioo]
    exact betaCesaroDiskMajorant_le hβ hβ1 hf hr0 hr.2

/-- Sharpness of `betaCesaroBohrRadius β` on the unit disk: for $0 < \beta \ne 1$ and
every $r \in (R_\beta, 1)$, there exists a disk Schur function `f ∈ Complex.IsDiskSchur` whose
$\beta$-Cesàro radial majorant strictly exceeds
$\frac{1}{r}\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$. -/
theorem exists_isDiskSchur_betaCesaroDiskMajorant_gt {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (betaCesaroBohrRadius β) 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧
      (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) < betaCesaroDiskMajorant β f r := by
  obtain ⟨lam, hlam, hgt⟩ := exists_betaCesaroMoebius_gt hβ hβ1 hr
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (betaCesaroBohrRadius_mem_Ioo hβ hβ1).1 hr.1, hr.2⟩
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_Ioo.1.le, hr_Ioo.2⟩
  have hlam_Ioo : lam ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hlam.1], hlam.2⟩
  let f : ℂ → ℂ := diskMoebiusSub lam
  have hf_schur : IsDiskSchur f := isDiskSchur_diskMoebiusSub ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩
  refine ⟨f, hf_schur, hgt.trans_eq ?_⟩
  have htc0 : ‖taylorCoeffZero f 0‖ = lam := by
    simp [f, abs_of_pos hlam.1]
  have htcs : ∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZero f k‖ = (1 - lam ^ 2) * lam ^ (k - 1) := by
    intro k hk
    rw [norm_taylorCoeffZero_diskMoebiusSub_succ hlam_Ioo hk, abs_of_pos hlam.1]
  have hlead_sum := (summable_inv_succ_mul_betaCesaroWeight hβ hr_Ico).mul_left lam
  let tailSeq : ℕ → ℝ := fun n ↦
    (n + 1 : ℝ)⁻¹ *
      (∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k) * lam ^ (k - 1)) * r ^ n
  have htail_shift : Summable (fun m : ℕ ↦ tailSeq (m + 1)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      (summable_inv_add_two_mul_sum_Icc_betaCesaroWeight hβ hr_Ico)
    · dsimp [tailSeq]
      exact mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (by positivity))
          (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (betaCesaroWeight_nonneg hβ _) (pow_nonneg hlam.1.le _)))
        (pow_nonneg hr_Ioo.1.le _)
    · dsimp [tailSeq]
      rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦
            mul_le_of_le_one_right (betaCesaroWeight_nonneg hβ _)
              (pow_le_one₀ hlam.1.le hlam.2.le))
          (inv_nonneg.mpr (by positivity)))
        (pow_nonneg hr_Ioo.1.le _)
  have htail_sum : Summable tailSeq := (summable_nat_add_iff 1).mp htail_shift
  have hterm_eq : ∀ n : ℕ,
      (n + 1 : ℝ)⁻¹ *
          (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) *
          r ^ n =
        lam * ((n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) + (1 - lam ^ 2) * tailSeq n := by
    intro n
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero, htc0]
    have hinner : (∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) =
        (1 - lam ^ 2) * ∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k) * lam ^ (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [htcs k hk.1]
      ring
    rw [hinner]
    dsimp [tailSeq]
    ring
  have htail_tsum : ∑' n : ℕ, tailSeq n =
      ∑' m : ℕ, r ^ (m + 1) / (m + 2 : ℝ) *
        ∑ k ∈ Finset.Icc 1 (m + 1), Ring.multichoose β (m + 1 - k) * lam ^ (k - 1) := by
    rw [htail_sum.tsum_eq_zero_add]
    have h0 : tailSeq 0 = 0 := by simp [tailSeq]
    rw [h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    dsimp [tailSeq]
    have hsum_mc : (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (m + 1 - k) * lam ^ (k - 1)) =
        ∑ k ∈ Finset.Icc 1 (m + 1), Ring.multichoose β (m + 1 - k) * lam ^ (k - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [betaCesaroWeight_eq_multichoose hβ]
    rw [hsum_mc, show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
    ring
  symm
  rw [betaCesaroDiskMajorant_def, tsum_congr hterm_eq,
    Summable.tsum_add hlead_sum (htail_sum.mul_left (1 - lam ^ 2)), tsum_mul_left, tsum_mul_left,
    tsum_inv_succ_mul_betaCesaroWeight_eq hβ hβ1 hr_Ioo, htail_tsum]
  ring

end DiskBetaCesaro

/-! ### 2. Banach–polydisc $\beta$-Cesàro majorant and summability -/

section BanachBetaCesaroMajorant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The $\beta$-Cesàro majorant series
$$\mathcal{C}_\beta^F(\|z\|) =
  \sum_{m=0}^\infty \frac{\|F(0)\|_\infty \Gamma(m + \beta)}{\Gamma(m + 2)\Gamma(\beta)} \|z\|^m
  + \sum_{m=0}^\infty \frac{1}{m + 2}
    \sum_{k=1}^{m+1} \frac{\Gamma(k - 1 + \beta)}{\Gamma(k)\Gamma(\beta)}
      \|z\|^{k-1} \|P_{m + 2 - k}(F)(z)\|_\infty$$
associated with a mapping `F : X → Fin n → ℂ` on a complex normed space `X`. -/
noncomputable def banachBetaCesaroMajorant {n : ℕ} (β : ℝ) (F : X → Fin n → ℂ) (z : X) : ℝ :=
  (∑' m : ℕ, (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
      (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ m) +
    ∑' m : ℕ, (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖

/-- Explicit series formula for `banachBetaCesaroMajorant`. -/
theorem banachBetaCesaroMajorant_def {n : ℕ} (β : ℝ) (F : X → Fin n → ℂ) (z : X) :
    banachBetaCesaroMajorant β F z =
      (∑' m : ℕ, (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
          (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ m) +
        ∑' m : ℕ, (1 / (m + 2 : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (m + 1),
            betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) *
              ‖homogeneousTerm F (m + 1 - k + 1) z‖ := by rfl

@[simp, grind =]
theorem banachBetaCesaroMajorant_zero {n : ℕ} {β : ℝ} (hβ : 0 < β) (F : X → Fin n → ℂ) :
    banachBetaCesaroMajorant β F 0 = ‖F 0‖ := by
  rw [banachBetaCesaroMajorant_def]
  have hlead : (∑' m : ℕ, (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
      (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖(0 : X)‖ ^ m) = ‖F 0‖ := by
    rw [tsum_eq_single 0]
    · rw [mul_div_assoc, gamma_div_gamma_add_two_mul_gamma, Nat.cast_zero, zero_add, inv_one,
        one_mul, betaCesaroWeight_zero_right hβ, pow_zero, mul_one, mul_one]
    · intro m hm
      rw [norm_zero, zero_pow hm, mul_zero]
  have htail : (∑' m : ℕ, (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        betaCesaroWeight β (k - 1) * ‖(0 : X)‖ ^ (k - 1) *
          ‖homogeneousTerm F (m + 1 - k + 1) 0‖) = 0 := by
    have h0 : ∀ m : ℕ, (1 / (m + 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          betaCesaroWeight β (k - 1) * ‖(0 : X)‖ ^ (k - 1) *
            ‖homogeneousTerm F (m + 1 - k + 1) 0‖ = 0 := fun m ↦ by
      have hsum : (∑ k ∈ Finset.Icc 1 (m + 1),
          betaCesaroWeight β (k - 1) * ‖(0 : X)‖ ^ (k - 1) *
            ‖homogeneousTerm F (m + 1 - k + 1) 0‖) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        simp [homogeneousTerm_map_zero (by omega : 1 ≤ m + 1 - k + 1)]
      rw [hsum, mul_zero]
    simp only [h0, tsum_zero]
  rw [hlead, htail, add_zero]

/-- Nonnegativity of `banachBetaCesaroMajorant β F z` for `0 < β`. -/
theorem banachBetaCesaroMajorant_nonneg {n : ℕ} {β : ℝ} (hβ : 0 < β) (F : X → Fin n → ℂ)
    (z : X) :
    0 ≤ banachBetaCesaroMajorant β F z := by
  rw [banachBetaCesaroMajorant_def]
  refine add_nonneg (tsum_nonneg fun m ↦ ?_) (tsum_nonneg fun m ↦ ?_)
  · rw [mul_div_assoc, gamma_div_gamma_add_two_mul_gamma]
    exact mul_nonneg
      (mul_nonneg (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (betaCesaroWeight_nonneg hβ m)))
      (pow_nonneg (norm_nonneg z) m)
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg
      (mul_nonneg (betaCesaroWeight_nonneg hβ _) (pow_nonneg (norm_nonneg z) _))
      (norm_nonneg _)

omit [NormedSpace ℂ X] in
/-- Summability of the leading constant-term series in `banachBetaCesaroMajorant` on
`Metric.ball (0 : X) 1` for `0 < β`. -/
theorem summable_banachBetaCesaroMajorant_lead {n : ℕ} {β : ℝ} (hβ : 0 < β) (F : X → Fin n → ℂ)
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable (fun m : ℕ ↦ (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
      (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ m) := by
  have hr : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  refine ((summable_inv_succ_mul_betaCesaroWeight hβ hr).mul_left ‖F 0‖).congr fun m ↦ ?_
  rw [mul_div_assoc, gamma_div_gamma_add_two_mul_gamma]
  ring

/-- Summability of the homogeneous-polynomial tail series in `banachBetaCesaroMajorant` on
`Metric.ball (0 : X) 1` for `0 < β` and `F` complex differentiable on `Metric.ball (0 : X) 1`. -/
theorem summable_banachBetaCesaroMajorant_tail {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable (fun m : ℕ ↦ (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) *
          ‖homogeneousTerm F (m + 1 - k + 1) z‖) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine summable_zero.congr fun m ↦ ?_
    symm
    have hsum : (∑ k ∈ Finset.Icc 1 (m + 1),
        betaCesaroWeight β (k - 1) * ‖(0 : X)‖ ^ (k - 1) *
          ‖homogeneousTerm F (m + 1 - k + 1) 0‖) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      simp [homogeneousTerm_map_zero (by omega : 1 ≤ m + 1 - k + 1)]
    rw [hsum, mul_zero]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let z₀ : X := ((‖z‖ : ℂ))⁻¹ • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hz_pos.le,
        inv_mul_cancel₀ hz_pos.ne']
    have hz_eq : z = (‖z‖ : ℂ) • z₀ :=
      (smul_inv_smul₀ (ofReal_ne_zero.mpr hz_pos.ne') z).symm
    let g : Fin n → ℂ → ℂ := fun i t ↦ F (t • z₀) i
    have hg_diff : ∀ i : Fin n, DifferentiableOn ℂ (g i) (Metric.ball 0 1) := fun i ↦ by
      have hray : DifferentiableOn ℂ (fun t : ℂ ↦ F (t • z₀)) (Metric.ball 0 1) := by
        refine hF.comp (differentiable_id.smul (differentiable_const z₀)).differentiableOn ?_
        intro t ht
        rw [mem_ball_zero_iff, norm_smul, hz₀_norm, mul_one]
        exact mem_ball_zero_iff.mp ht
      exact differentiableOn_pi.mp hray i
    have htc_eq : ∀ (i : Fin n) (s : ℕ),
        homogeneousTerm F s z₀ i = taylorCoeffZero (g i) s := fun i s ↦ by
      have hcoord : DifferentiableOn ℂ (fun x : X ↦ F x i) (Metric.ball 0 1) :=
        differentiableOn_pi.mp hF i
      rw [homogeneousTerm_pi_apply hF (Metric.ball_mem_nhds 0 one_pos) s z₀ i,
        ← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hcoord
          (Metric.ball_mem_nhds 0 one_pos) s z₀, taylorCoeffZero_def]
      dsimp [g]; ring
    have hdom_coord : ∀ i : Fin n, Summable (fun m : ℕ ↦
        (m + 2 : ℝ)⁻¹ *
          (∑ j ∈ Finset.range (m + 2), betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero (g i) j‖) *
            ‖z‖ ^ (m + 1)) := fun i ↦ by
      have hs := (summable_nat_add_iff 1).mpr
        (summable_betaCesaroDiskMajorant hβ (hg_diff i) ⟨hz_pos.le, hz_lt⟩)
      refine hs.congr fun m ↦ ?_
      rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
    have hdom : Summable (fun m : ℕ ↦ ∑ i : Fin n,
        (m + 2 : ℝ)⁻¹ *
          (∑ j ∈ Finset.range (m + 2), betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero (g i) j‖) *
            ‖z‖ ^ (m + 1)) :=
      summable_sum fun i _ ↦ hdom_coord i
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hdom
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)
      exact mul_nonneg
        (mul_nonneg (betaCesaroWeight_nonneg hβ _) (pow_nonneg hz_pos.le _))
        (norm_nonneg _)
    · rw [sum_Icc_betaCesaro_reindex m
        (fun a b ↦ betaCesaroWeight β a * ‖z‖ ^ a * ‖homogeneousTerm F b z‖)]
      have hnorm_sum_le : ∀ j : ℕ,
          ‖homogeneousTerm F j z₀‖ ≤ ∑ i : Fin n, ‖taylorCoeffZero (g i) j‖ := fun j ↦ by
        refine (pi_norm_le_iff_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦ ?_
        rw [htc_eq i j]
        exact Finset.single_le_sum (fun (k : Fin n) _ ↦ norm_nonneg (taylorCoeffZero (g k) j))
          (Finset.mem_univ i)
      have hinner_le : (∑ j ∈ Finset.Icc 1 (m + 1),
          betaCesaroWeight β (m + 1 - j) * ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖) ≤
          ∑ i : Fin n, (∑ j ∈ Finset.range (m + 2),
            betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
        calc ∑ j ∈ Finset.Icc 1 (m + 1),
              betaCesaroWeight β (m + 1 - j) * ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖
            = ∑ j ∈ Finset.Icc 1 (m + 1),
                betaCesaroWeight β (m + 1 - j) * ‖homogeneousTerm F j z₀‖ * ‖z‖ ^ (m + 1) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_Icc] at hj
              have hhom : ‖homogeneousTerm F j z‖ = ‖z‖ ^ j * ‖homogeneousTerm F j z₀‖ := by
                conv_lhs => rw [hz_eq]
                rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hz_pos.le]
              rw [hhom]
              calc betaCesaroWeight β (m + 1 - j) * ‖z‖ ^ (m + 1 - j) *
                    (‖z‖ ^ j * ‖homogeneousTerm F j z₀‖)
                  = betaCesaroWeight β (m + 1 - j) * ‖homogeneousTerm F j z₀‖ *
                      (‖z‖ ^ (m + 1 - j) * ‖z‖ ^ j) := by ring
                _ = betaCesaroWeight β (m + 1 - j) * ‖homogeneousTerm F j z₀‖ *
                      ‖z‖ ^ (m + 1) := by rw [← pow_add, Nat.sub_add_cancel hj.2]
          _ ≤ ∑ j ∈ Finset.Icc 1 (m + 1),
                betaCesaroWeight β (m + 1 - j) *
                  (∑ i : Fin n, ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hnorm_sum_le j) (betaCesaroWeight_nonneg hβ _))
                  (pow_nonneg hz_pos.le _)
          _ = ∑ i : Fin n, (∑ j ∈ Finset.Icc 1 (m + 1),
                betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
          _ ≤ ∑ i : Fin n, (∑ j ∈ Finset.range (m + 2),
                betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
                (pow_nonneg hz_pos.le _)
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
                fun _ _ _ ↦ mul_nonneg (betaCesaroWeight_nonneg hβ _) (norm_nonneg _)
              rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      calc (1 / (m + 2 : ℝ)) *
            ∑ j ∈ Finset.Icc 1 (m + 1),
              betaCesaroWeight β (m + 1 - j) * ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖
          ≤ (1 / (m + 2 : ℝ)) * ∑ i : Fin n, (∑ j ∈ Finset.range (m + 2),
              betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hinner_le (by positivity)
        _ = ∑ i : Fin n, (m + 2 : ℝ)⁻¹ * (∑ j ∈ Finset.range (m + 2),
              betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma banachBetaCesaroMajorant_eq_diskMajorant_of_norm_eq {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {F : X → Fin n → ℂ} {z : X} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hz : ‖z‖ = r)
    (h0 : ‖F 0‖ = ‖taylorCoeffZero f 0‖)
    (hs : ∀ s : ℕ, 1 ≤ s → ‖homogeneousTerm F s z‖ = r ^ s * ‖taylorCoeffZero f s‖) :
    banachBetaCesaroMajorant β F z = betaCesaroDiskMajorant β f r := by
  have hlead_sum : Summable (fun m : ℕ ↦
      (m + 1 : ℝ)⁻¹ * (betaCesaroWeight β m * ‖taylorCoeffZero f 0‖) * r ^ m) := by
    refine ((summable_inv_succ_mul_betaCesaroWeight hβ hr).mul_left ‖taylorCoeffZero f 0‖).congr
      fun m ↦ by ring
  have hfull_sum := summable_betaCesaroDiskMajorant hβ hf hr
  let tailSeq : ℕ → ℝ := fun m ↦
    (m + 1 : ℝ)⁻¹ *
      (∑ j ∈ Finset.Icc 1 m, betaCesaroWeight β (m - j) * ‖taylorCoeffZero f j‖) * r ^ m
  have hsplit : ∀ m : ℕ,
      (m + 1 : ℝ)⁻¹ *
          (∑ j ∈ Finset.range (m + 1), betaCesaroWeight β (m - j) * ‖taylorCoeffZero f j‖) *
          r ^ m =
        (m + 1 : ℝ)⁻¹ * (betaCesaroWeight β m * ‖taylorCoeffZero f 0‖) * r ^ m + tailSeq m := by
    intro m
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero]
    dsimp [tailSeq]; ring
  have htail_sum : Summable tailSeq := by
    refine (hfull_sum.sub hlead_sum).congr fun m ↦ ?_
    linarith [hsplit m]
  have hlead_eq : (∑' m : ℕ, (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
      (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ m) =
      ∑' m : ℕ, (m + 1 : ℝ)⁻¹ * (betaCesaroWeight β m * ‖taylorCoeffZero f 0‖) * r ^ m := by
    refine tsum_congr fun m ↦ ?_
    rw [h0, hz, mul_div_assoc, gamma_div_gamma_add_two_mul_gamma]
    ring
  have htail_eq : (∑' m : ℕ, (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) =
      ∑' m : ℕ, tailSeq m := by
    rw [htail_sum.tsum_eq_zero_add]
    have htail0 : tailSeq 0 = 0 := by simp [tailSeq]
    rw [htail0, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [sum_Icc_betaCesaro_reindex m
      (fun a b ↦ betaCesaroWeight β a * ‖z‖ ^ a * ‖homogeneousTerm F b z‖)]
    have hinner : (∑ j ∈ Finset.Icc 1 (m + 1),
        betaCesaroWeight β (m + 1 - j) * ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖) =
        (∑ j ∈ Finset.Icc 1 (m + 1),
          betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero f j‖) * r ^ (m + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [hz, hs j hj.1]
      calc betaCesaroWeight β (m + 1 - j) * r ^ (m + 1 - j) * (r ^ j * ‖taylorCoeffZero f j‖)
          = betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero f j‖ *
              (r ^ (m + 1 - j) * r ^ j) := by ring
        _ = betaCesaroWeight β (m + 1 - j) * ‖taylorCoeffZero f j‖ * r ^ (m + 1) := by
            rw [← pow_add, Nat.sub_add_cancel hj.2]
    rw [hinner]
    dsimp [tailSeq]
    rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
    ring
  rw [banachBetaCesaroMajorant_def, hlead_eq, htail_eq, ← Summable.tsum_add hlead_sum htail_sum,
    betaCesaroDiskMajorant_def]
  exact tsum_congr fun m ↦ (hsplit m).symm

private lemma pi_norm_const_fin {n : ℕ} [NeZero n] (c : ℂ) :
    ‖fun _ : Fin n ↦ c‖ = ‖c‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun _ ↦ le_rfl)
    (norm_le_pi_norm (fun _ : Fin n ↦ c) 0)

/-- Pullback identity along a Hahn–Banach unit norming functional: for $n \ge 1$, $0 < \beta$,
`f` holomorphic on `Metric.ball (0 : ℂ) 1`, unit vector `z₀ : X`, `l ∈ Complex.unitNormingSet z₀`,
and $r \in [0, 1)$, the Banach–polydisc $\beta$-Cesàro majorant of `fun x _ ↦ f (l x)` at
`(r : ℂ) • z₀` equals `betaCesaroDiskMajorant β f r`. -/
theorem banachBetaCesaroMajorant_comp_unitNorming {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 < β)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) {l : X →L[ℂ] ℂ} (hl : l ∈ unitNormingSet z₀)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    banachBetaCesaroMajorant β (fun x (_ : Fin n) ↦ f (l x)) ((r : ℂ) • z₀) =
      betaCesaroDiskMajorant β f r := by
  let F : X → Fin n → ℂ := fun x _ ↦ f (l x)
  have hl_maps : Set.MapsTo l (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_apply_le_of_mem_unitNormingSet hl x).trans_lt hx
  have hfl_diff : DifferentiableOn ℂ (fun x : X ↦ f (l x)) (Metric.ball 0 1) :=
    hf.comp l.differentiable.differentiableOn hl_maps
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun _ ↦ hfl_diff
  have hz_norm : ‖(r : ℂ) • z₀‖ = r := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg hr.1, hz₀, mul_one]
  have h0_norm : ‖F 0‖ = ‖taylorCoeffZero f 0‖ := by
    dsimp [F]
    rw [map_zero, pi_norm_const_fin, taylorCoeffZero_zero]
  refine banachBetaCesaroMajorant_eq_diskMajorant_of_norm_eq hβ hf hr hz_norm h0_norm ?_
  intro s hs
  have hl_z₀ : l z₀ = 1 := by
    have h1 := (mem_unitNormingSet_iff.mp hl).1
    rwa [hz₀, ofReal_one] at h1
  have hray : (fun t : ℂ ↦ f (l (t • z₀))) = f := by
    ext t; rw [map_smul, hl_z₀, smul_eq_mul, mul_one]
  have hhom_z₀ : homogeneousTerm F s z₀ = fun _ : Fin n ↦ taylorCoeffZero f s := by
    ext j
    rw [homogeneousTerm_pi_apply hF_diff (Metric.ball_mem_nhds 0 one_pos) s z₀ j]
    dsimp [F]
    rw [← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hfl_diff
      (Metric.ball_mem_nhds 0 one_pos) s z₀, hray, taylorCoeffZero_def]
    ring
  rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hr.1, hhom_z₀, pi_norm_const_fin]

end BanachBetaCesaroMajorant

/-- One-dimensional specialization: for `0 < β`, `f : ℂ → ℂ` holomorphic on
`Metric.ball (0 : ℂ) 1`, and `z ∈ Metric.ball (0 : ℂ) 1`, `banachBetaCesaroMajorant` of
`fun w (_ : Fin 1) ↦ f w` at `z` agrees with `betaCesaroDiskMajorant β f ‖z‖`. -/
theorem banachBetaCesaroMajorant_dim_one {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    banachBetaCesaroMajorant β (fun w (_ : Fin 1) ↦ f w) z = betaCesaroDiskMajorant β f ‖z‖ := by
  let F : ℂ → Fin 1 → ℂ := fun w _ ↦ f w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := differentiableOn_pi.mpr fun _ ↦ hf
  have h0_norm : ‖F 0‖ = ‖taylorCoeffZero f 0‖ := by
    dsimp [F]
    rw [pi_norm_const_fin, taylorCoeffZero_zero]
  refine banachBetaCesaroMajorant_eq_diskMajorant_of_norm_eq hβ hf
    ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩ rfl h0_norm fun s _ ↦ ?_
  have hhom_one : homogeneousTerm f s 1 = taylorCoeffZero f s := by
    rw [← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hf
      (Metric.ball_mem_nhds 0 one_pos) s 1]
    have hray : (fun t : ℂ ↦ f (t • (1 : ℂ))) = f := by ext t; simp
    rw [hray, taylorCoeffZero_def]
    ring
  have hhom_z : homogeneousTerm F s z = fun _ : Fin 1 ↦ z ^ s * taylorCoeffZero f s := by
    ext j
    rw [homogeneousTerm_pi_apply hF_diff (Metric.ball_mem_nhds 0 one_pos) s z j]
    dsimp [F]
    have hz1 : z = z • (1 : ℂ) := by simp
    conv_lhs => rw [hz1]
    rw [homogeneousTerm_smul, hhom_one, smul_eq_mul]
  rw [hhom_z, pi_norm_const_fin, norm_mul, norm_pow]

/-! ### 3. Banach–polydisc $\beta$-Cesàro Bohr theorem and sharpness -/

section BanachBetaCesaroTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_homogeneousTerm_le_one_sub_norm_sq {n : ℕ}
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (ha : ∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖) {s : ℕ} (hs : 1 ≤ s) (z : X) :
    ‖homogeneousTerm F s z‖ ≤ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s := by
  have hF0_le : ‖F 0‖ ≤ 1 := mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self one_pos))
  have h1_sub_nn : 0 ≤ 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0), hF0_le]
  by_cases hz0 : z = 0
  · subst hz0
    rw [homogeneousTerm_map_zero hs, norm_zero, norm_zero, zero_pow (by omega), mul_zero]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let z₀ : X := ((‖z‖ : ℂ))⁻¹ • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hz_pos.le,
        inv_mul_cancel₀ hz_pos.ne']
    have hz_eq : z = (‖z‖ : ℂ) • z₀ :=
      (smul_inv_smul₀ (ofReal_ne_zero.mpr hz_pos.ne') z).symm
    have hz₀_bound : ‖homogeneousTerm F s z₀‖ ≤ 1 - ‖F 0‖ ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg h1_sub_nn).mpr fun j ↦ ?_
      let fj : ℂ → ℂ := fun t ↦ F (t • z₀) j
      have hray_maps : Set.MapsTo (fun t : ℂ ↦ t • z₀) (Metric.ball 0 1) (Metric.ball 0 1) := by
        intro t ht
        rw [mem_ball_zero_iff, norm_smul, hz₀_norm, mul_one]
        exact mem_ball_zero_iff.mp ht
      have hfj_schur : IsDiskSchur fj := by
        rw [isDiskSchur_iff]
        refine ⟨differentiableOn_pi.mp
          (hF.comp (differentiable_id.smul (differentiable_const z₀)).differentiableOn hray_maps) j,
          fun t ht ↦ ?_⟩
        exact mem_closure_unitPolydisc_iff_forall.mp (hmaps (hray_maps ht)) j
      have hcoord : DifferentiableOn ℂ (fun x : X ↦ F x j) (Metric.ball 0 1) :=
        differentiableOn_pi.mp hF j
      have hhom_eq : homogeneousTerm F s z₀ j = taylorCoeffZero fj s := by
        rw [homogeneousTerm_pi_apply hF (Metric.ball_mem_nhds 0 one_pos) s z₀ j,
          ← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hcoord
            (Metric.ball_mem_nhds 0 one_pos) s z₀, taylorCoeffZero_def]
        dsimp [fj]; ring
      have hfj0 : ‖taylorCoeffZero fj 0‖ = ‖F 0‖ := by
        simp [fj, taylorCoeffZero_zero, ha j]
      rw [hhom_eq]
      exact (hfj_schur.norm_taylorCoeffZero_le hs).trans_eq (by rw [hfj0])
    calc ‖homogeneousTerm F s z‖
        = ‖homogeneousTerm F s ((‖z‖ : ℂ) • z₀)‖ := by rw [← hz_eq]
      _ = ‖z‖ ^ s * ‖homogeneousTerm F s z₀‖ := by
          rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hz_pos.le]
      _ ≤ ‖z‖ ^ s * (1 - ‖F 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz₀_bound (pow_nonneg hz_pos.le s)
      _ = (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s := mul_comm _ _

/-- **Banach–polydisc $\beta$-Cesàro Bohr inequality**: for $0 < \beta \ne 1$, any holomorphic
mapping `F : X → Fin n → ℂ` on `Metric.ball (0 : X) 1` into `closure (unitPolydisc n)`
satisfying `∀ j, ‖F 0 j‖ = ‖F 0‖`, and any vector `z : X` with `‖z‖ = r` and
`0 < r ≤ betaCesaroBohrRadius β`, the majorant `banachBetaCesaroMajorant β F z`
does not exceed $\frac{1}{r}\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$. -/
theorem banachBetaCesaroMajorant_le {n : ℕ} {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (ha : ∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖)
    {z : X} {r : ℝ} (hz : ‖z‖ = r) (hr0 : 0 < r) (hr : r ≤ betaCesaroBohrRadius β) :
    banachBetaCesaroMajorant β F z ≤ (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
  have hR := betaCesaroBohrRadius_mem_Ioo hβ hβ1
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, lt_of_le_of_lt hr hR.2⟩
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0.le, hr_Ioo.2⟩
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, hz]; exact hr_Ioo.2
  let x : ℝ := ‖F 0‖
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self one_pos))⟩
  have hlead_eq : (∑' m : ℕ, (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
      (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ m) =
      x * ((1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β))) := by
    have hcongr : (∑' m : ℕ, (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
        (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ m) =
        x * ∑' m : ℕ, (m + 1 : ℝ)⁻¹ * betaCesaroWeight β m * r ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp [x]
      rw [hz, mul_div_assoc, gamma_div_gamma_add_two_mul_gamma]
      ring
    rw [hcongr, tsum_inv_succ_mul_betaCesaroWeight_eq hβ hβ1 hr_Ioo]
  have htail_le : (∑' m : ℕ, (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) ≤
      (1 - x ^ 2) * ((1 / r) *
        (((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β))) := by
    have hsum_lhs := summable_banachBetaCesaroMajorant_tail hβ hF hz_ball
    have hsum_rhs :=
      (summable_inv_add_two_mul_sum_Icc_betaCesaroWeight hβ hr_Ico).mul_left (1 - x ^ 2)
    have hterm : ∀ m : ℕ,
        (1 / (m + 2 : ℝ)) * ∑ k ∈ Finset.Icc 1 (m + 1),
          betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖ ≤
        (1 - x ^ 2) * ((m + 2 : ℝ)⁻¹ *
          (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (m + 1 - k)) * r ^ (m + 1)) := by
      intro m
      have hinner : (∑ k ∈ Finset.Icc 1 (m + 1),
          betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) ≤
          (1 - x ^ 2) * (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (k - 1)) * r ^ (m + 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hhom := norm_homogeneousTerm_le_one_sub_norm_sq hF hmaps ha
          (s := m + 1 - k + 1) (by omega) z
        rw [hz] at hhom ⊢
        calc betaCesaroWeight β (k - 1) * r ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
            ≤ betaCesaroWeight β (k - 1) * r ^ (k - 1) * ((1 - x ^ 2) * r ^ (m + 1 - k + 1)) :=
              mul_le_mul_of_nonneg_left hhom
                (mul_nonneg (betaCesaroWeight_nonneg hβ _) (pow_nonneg hr0.le _))
          _ = (1 - x ^ 2) * betaCesaroWeight β (k - 1) *
                (r ^ (k - 1) * r ^ (m + 1 - k + 1)) := by ring
          _ = (1 - x ^ 2) * betaCesaroWeight β (k - 1) * r ^ (m + 1) := by
              rw [← pow_add, show k - 1 + (m + 1 - k + 1) = m + 1 by omega]
      rw [← sum_Icc_betaCesaroWeight_sub_one_eq β (m + 1)]
      calc (1 / (m + 2 : ℝ)) * ∑ k ∈ Finset.Icc 1 (m + 1),
              betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
          ≤ (1 / (m + 2 : ℝ)) *
              ((1 - x ^ 2) * (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (k - 1)) *
                r ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (1 - x ^ 2) * ((m + 2 : ℝ)⁻¹ *
              (∑ k ∈ Finset.Icc 1 (m + 1), betaCesaroWeight β (k - 1)) * r ^ (m + 1)) := by
            ring
    exact (Summable.tsum_le_tsum hterm hsum_lhs hsum_rhs).trans_eq
      (by rw [tsum_mul_left, tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq hβ hβ1 hr_Ioo])
  rw [banachBetaCesaroMajorant_def, hlead_eq]
  calc x * ((1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β))) +
          ∑' m : ℕ, (1 / (m + 2 : ℝ)) * ∑ k ∈ Finset.Icc 1 (m + 1),
            betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
      ≤ x * ((1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β))) +
          (1 - x ^ 2) * ((1 / r) *
            (((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β))) :=
        add_le_add le_rfl htail_le
    _ = (1 / r) * ((x ^ 2 + x - 1) * (1 - (1 - r) ^ (1 - β)) / (1 - β) +
          (1 - x ^ 2) * ((1 - r) ^ (-β) - 1) / β) := by ring
    _ ≤ (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) :=
        betaCesaroQuadMajorant_le hβ hβ1 hx ⟨hr0, hr⟩

/-- Integral formulation of the Banach–polydisc $\beta$-Cesàro Bohr inequality covering `r = 0`:
for $0 < \beta \ne 1$, any holomorphic mapping `F : X → Fin n → ℂ` on `Metric.ball (0 : X) 1` into
`closure (unitPolydisc n)` satisfying `∀ j, ‖F 0 j‖ = ‖F 0‖`, and any `z : X` with
`‖z‖ = r` and `r ≤ betaCesaroBohrRadius β`,
`banachBetaCesaroMajorant β F z ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β`. -/
theorem banachBetaCesaroMajorant_le_integral {n : ℕ} {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (ha : ∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖)
    {z : X} {r : ℝ} (hz : ‖z‖ = r) (hr : r ≤ betaCesaroBohrRadius β) :
    banachBetaCesaroMajorant β F z ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β := by
  have hr_nn : 0 ≤ r := hz ▸ norm_nonneg z
  rcases eq_or_lt_of_le hr_nn with rfl | hr0
  · rw [norm_eq_zero.mp hz, banachBetaCesaroMajorant_zero hβ]
    simp only [mul_zero, sub_zero, Real.one_rpow, div_one, intervalIntegral.integral_const,
      smul_eq_mul]
    linarith [mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self one_pos))]
  · have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hr0, lt_of_le_of_lt hr (betaCesaroBohrRadius_mem_Ioo hβ hβ1).2⟩
    rw [integral_zero_one_inv_one_sub_mul_rpow_eq hβ hβ1 hr_Ioo]
    exact banachBetaCesaroMajorant_le hβ hβ1 hF hmaps ha hz hr0 hr

/-- **Sharpness of `betaCesaroBohrRadius β` on complex normed spaces**: for every
nontrivial complex normed space `X`, positive target dimension `n` (`[NeZero n]`), parameters
$0 < \beta \ne 1$, and radius $r \in (R_\beta, 1)$, there exist a holomorphic mapping
`F : X → Fin n → ℂ` on `Metric.ball (0 : X) 1` into `closure (unitPolydisc n)` with
equal-modulus origin coordinates `∀ j, ‖F 0 j‖ = ‖F 0‖` and a vector `z : X` of norm `r` at which
`banachBetaCesaroMajorant β F z` strictly exceeds
$\frac{1}{r}\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$. -/
theorem exists_banachBetaCesaroMajorant_gt [Nontrivial X] {n : ℕ} [NeZero n]
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (betaCesaroBohrRadius β) 1) :
    ∃ (F : X → Fin n → ℂ) (z : X),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)) ∧
      (∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖) ∧
      ‖z‖ = r ∧
      (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) < banachBetaCesaroMajorant β F z := by
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (betaCesaroBohrRadius_mem_Ioo hβ hβ1).1 hr.1, hr.2⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z₀ : X := ((‖v‖ : ℂ))⁻¹ • v
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀_norm.symm ▸ one_ne_zero)
  obtain ⟨l, hl⟩ := unitNormingSet_nonempty hz₀_ne
  obtain ⟨f, hf, hgt⟩ := exists_isDiskSchur_betaCesaroDiskMajorant_gt hβ hβ1 hr
  let F : X → Fin n → ℂ := fun x _ ↦ f (l x)
  let z : X := (r : ℂ) • z₀
  have hl_maps : Set.MapsTo l (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_apply_le_of_mem_unitNormingSet hl x).trans_lt hx
  refine ⟨F, z, ?_, ?_, ?_, ?_, ?_⟩
  · exact differentiableOn_pi.mpr fun _ ↦
      hf.differentiableOn.comp l.differentiable.differentiableOn hl_maps
  · intro x hx
    exact mem_closure_unitPolydisc_iff_forall.mpr fun _ ↦ hf.norm_le_one (hl_maps hx)
  · intro j
    dsimp [F]
    exact (pi_norm_const_fin (f (l 0))).symm
  · change ‖(r : ℂ) • z₀‖ = r
    rw [norm_smul, norm_real, Real.norm_of_nonneg hr_Ioo.1.le, hz₀_norm, mul_one]
  · change (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) <
      banachBetaCesaroMajorant β (fun x _ ↦ f (l x)) ((r : ℂ) • z₀)
    rwa [banachBetaCesaroMajorant_comp_unitNorming hβ hf.differentiableOn hz₀_norm hl
      ⟨hr_Ioo.1.le, hr_Ioo.2⟩]

end BanachBetaCesaroTheorem

/-! ### 4. Infinite-dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ non-vacuity witness -/

section HilbertWitness

private noncomputable def lpTwoCoordLM (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lpTwoCoordLM_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpTwoCoordLM i x = x i := rfl

private noncomputable def lpTwoCoordCLM (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  (lpTwoCoordLM i).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x i

@[simp]
private lemma lpTwoCoordCLM_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpTwoCoordCLM i x = x i := rfl

private lemma aleph0_le_rank_lp_two_nat :
    ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hli : LinearIndependent ℂ (fun k : ℕ ↦ lp.single 2 k (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have heval := congr_arg (lpTwoCoordLM i) hc
    rw [map_sum, map_zero] at heval
    have hsum : (∑ k ∈ s, (lpTwoCoordLM i) (c k • lp.single 2 k (1 : ℂ))) = c i := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, lpTwoCoordLM_apply, lp.coeFn_single, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro k _ hki
        rw [map_smul, lpTwoCoordLM_apply, lp.coeFn_single, Pi.single_eq_of_ne hki.symm, smul_zero]
      · intro hi_not
        exact absurd hi hi_not
    exact hsum ▸ heval
  exact hli.aleph0_le_rank

/-- **Infinite-dimensional intended-domain witness on $\ell^2(\mathbb{N}; \mathbb{C})$**:
for every $0 < \beta \ne 1$, the complex Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` has infinite complex
dimension (`ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`) and admits a genuinely non-constant
holomorphic mapping `F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ` on `Metric.ball 0 1` into
`closure (unitPolydisc 2)` with `0 < ‖F 0‖ < 1`, equal-modulus origin coordinates, and
`homogeneousTerm F s ≠ 0` for all `s ≥ 1`, together with a nonzero vector `z` in the interior of
the $\beta$-Cesàro Bohr ball (`0 < ‖z‖ ≤ betaCesaroBohrRadius β`) satisfying the
$\beta$-Cesàro Bohr inequality with strictly positive majorant. -/
theorem exists_infiniteDim_hilbert_betaCesaro_witness {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) :
    ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    1 < Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ (F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ) (z : lp (fun _ : ℕ ↦ ℂ) 2),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc 2)) ∧
      0 < ‖F 0‖ ∧ ‖F 0‖ < 1 ∧
      (∀ j : Fin 2, ‖F 0 j‖ = ‖F 0‖) ∧
      (∀ s : ℕ, 1 ≤ s → homogeneousTerm F s ≠ 0) ∧
      z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 ∧
      0 < ‖z‖ ∧ ‖z‖ ≤ betaCesaroBohrRadius β ∧
      0 < banachBetaCesaroMajorant β F z ∧
      banachBetaCesaroMajorant β F z ≤
        (1 / ‖z‖) * ((1 - (1 - ‖z‖) ^ (1 - β)) / (1 - β)) := by
  refine ⟨aleph0_le_rank_lp_two_nat, one_lt_rank_lp_two_nat, ?_⟩
  let m₁₂ : ℂ → ℂ := diskMoebiusSub (1 / 2)
  have hm_schur : IsDiskSchur m₁₂ := isDiskSchur_diskMoebiusSub ⟨by norm_num, by norm_num⟩
  let F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ :=
    fun x j ↦ m₁₂ (lpTwoCoordCLM (j : ℕ) x)
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let z : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 / 3 : ℂ)
  have hcoord_maps : ∀ i : ℕ,
      Set.MapsTo (lpTwoCoordCLM i) (Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1)
        (Metric.ball (0 : ℂ) 1) := fun i x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (lp.norm_apply_le_norm (by norm_num) x i).trans_lt hx
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun j ↦
      hm_schur.differentiableOn.comp (lpTwoCoordCLM (j : ℕ)).differentiable.differentiableOn
        (hcoord_maps (j : ℕ))
  have hF_maps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc 2)) := fun x hx ↦
    mem_closure_unitPolydisc_iff_forall.mpr fun j ↦ hm_schur.norm_le_one (hcoord_maps (j : ℕ) hx)
  have hF0_eq : F 0 = fun _ : Fin 2 ↦ (1 / 2 : ℂ) := by
    ext j
    simp [F, m₁₂]
  have hF0_norm : ‖F 0‖ = 1 / 2 := by
    rw [hF0_eq, pi_norm_const_fin]
    norm_num
  have ha : ∀ j : Fin 2, ‖F 0 j‖ = ‖F 0‖ := fun j ↦ by
    rw [hF0_eq, pi_norm_const_fin]
  have hhom_ne : ∀ s : ℕ, 1 ≤ s → homogeneousTerm F s ≠ 0 := by
    intro s hs hzero
    have he₀ : homogeneousTerm F s e₀ 0 = 0 := by
      rw [hzero]; rfl
    have hcoord0 : DifferentiableOn ℂ (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ F x 0) (Metric.ball 0 1) :=
      differentiableOn_pi.mp hF_diff 0
    have hray : (fun t : ℂ ↦ F (t • e₀) 0) = m₁₂ := by
      ext t
      simp [F, e₀]
    have hval : homogeneousTerm F s e₀ 0 = taylorCoeffZero m₁₂ s := by
      rw [homogeneousTerm_pi_apply hF_diff (Metric.ball_mem_nhds 0 one_pos) s e₀ 0,
        ← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hcoord0
          (Metric.ball_mem_nhds 0 one_pos) s e₀, hray, taylorCoeffZero_def]
      ring
    have hnorm_pos : 0 < ‖taylorCoeffZero m₁₂ s‖ := by
      rw [norm_taylorCoeffZero_diskMoebiusSub_succ ⟨by norm_num, by norm_num⟩ hs]
      positivity
    rw [hval] at he₀
    exact hnorm_pos.ne' (by rw [he₀, norm_zero])
  have hz_norm : ‖z‖ = 1 / 3 := by
    dsimp [z]
    rw [lp.norm_single (by norm_num)]
    norm_num
  have hz_ball : z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hz_le_R : ‖z‖ ≤ betaCesaroBohrRadius β := by
    rw [hz_norm]
    exact (one_third_lt_betaCesaroBohrRadius hβ hβ1).le
  have hmaj_pos : 0 < banachBetaCesaroMajorant β F z := by
    rw [banachBetaCesaroMajorant_def]
    have hlead_sum := summable_banachBetaCesaroMajorant_lead hβ F hz_ball
    have hm0 : 0 < (‖F 0‖ * Real.Gamma (((0 : ℕ) : ℝ) + β) /
        (Real.Gamma (((0 : ℕ) : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ 0 := by
      rw [mul_div_assoc, gamma_div_gamma_add_two_mul_gamma, Nat.cast_zero, zero_add, inv_one,
        one_mul, betaCesaroWeight_zero_right hβ, pow_zero, mul_one, mul_one, hF0_norm]
      norm_num
    have hlead_pos : 0 < ∑' m : ℕ, (‖F 0‖ * Real.Gamma ((m : ℝ) + β) /
        (Real.Gamma ((m : ℝ) + 2) * Real.Gamma β)) * ‖z‖ ^ m :=
      lt_of_lt_of_le hm0
        (hlead_sum.le_tsum 0 fun m _ ↦ by
          rw [mul_div_assoc, gamma_div_gamma_add_two_mul_gamma]
          exact mul_nonneg
            (mul_nonneg (norm_nonneg _)
              (mul_nonneg (inv_nonneg.mpr (by positivity)) (betaCesaroWeight_nonneg hβ m)))
            (pow_nonneg (norm_nonneg z) m))
    have htail_nn : 0 ≤ ∑' m : ℕ, (1 / (m + 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          betaCesaroWeight β (k - 1) * ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖ :=
      tsum_nonneg fun m ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (betaCesaroWeight_nonneg hβ _) (pow_nonneg (norm_nonneg z) _))
          (norm_nonneg _))
    linarith
  have hbohr : banachBetaCesaroMajorant β F z ≤
      (1 / ‖z‖) * ((1 - (1 - ‖z‖) ^ (1 - β)) / (1 - β)) :=
    banachBetaCesaroMajorant_le hβ hβ1 hF_diff hF_maps ha rfl (by rw [hz_norm]; norm_num) hz_le_R
  exact ⟨F, z, hF_diff, hF_maps, by rw [hF0_norm]; norm_num, by rw [hF0_norm]; norm_num,
    ha, hhom_ne, hz_ball, by rw [hz_norm]; norm_num, hz_le_R, hmaj_pos, hbohr⟩

end HilbertWitness

end Papers.arxiv_2603_16369
