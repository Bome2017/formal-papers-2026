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
# Bohr Phenomenon for the Classical Cesàro Operator on Complex Banach Spaces

Disk and infinite-dimensional Banach-space Bohr inequalities for the classical Cesàro operator
from Vasudevarao Allu, Raju Biswas, Rajib Mandal, and Hiroshi Yanagihara, *Bohr phenomenon for
certain integral operators and transforms in complex Banach spaces* (`arXiv:2603.16369`,
Sections 1 and 2):

1. **Scalar Disk Cesàro Bohr Inequality and Sharpness**: for every disk Schur function
   $f \in \mathcal{B}$ and radius $r \in (0, R]$ (where $R = \mathrm{cesaroBohrRadius} \approx
   0.533589$ is the unique root in $(0, 1)$ of $3(1 - r)\log\frac{1}{1 - r} - 2r = 0$),
   `cesaroDiskMajorant_le` bounds `cesaroDiskMajorant f r` by $\frac{1}{r}\log\frac{1}{1 - r}$,
   `cesaroDiskMajorant_le_integral` extends the bound to $[0, R]$ via
   $\int_0^1 \frac{1}{1 - tr}\,dt$, and `exists_isDiskSchur_cesaroDiskMajorant_gt` establishes
   sharpness on $(R, 1)$ via real-parameter Möbius automorphisms.
2. **Banach–Polydisc Cesàro Majorant**: `banachCesaroMajorant` models the homogeneous-expansion
   majorant series $\mathcal{C}_F(\|z\|)$ for mappings
   $F : X \to (\mathrm{Fin}\,n \to \mathbb{C})$ on an arbitrary complex normed space $X$, together
   with origin evaluation, nonnegativity, summability of both constituent series on $B_X(0, 1)$,
   radial pullback along Hahn–Banach unit norming functionals, and one-dimensional agreement with
   `cesaroDiskMajorant`.
3. **Banach–Polydisc Cesàro Bohr Theorem**: `banachCesaroMajorant_le` and
   `banachCesaroMajorant_le_integral` establish the sharp Bohr inequality on $\|z\| = r \le R$
   under equal-modulus origin coordinates $|F_j(0)| = \|F(0)\|_\infty$, and
   `exists_banachCesaroMajorant_gt` proves sharpness of $R$ on $(R, 1)$ for every nontrivial
   complex normed space $X$ and nonempty target dimension $n \ge 1$.
4. **Infinite-Dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ Non-Vacuity Witness**:
   `exists_infiniteDim_hilbert_cesaro_witness` exhibits a genuinely bivariate, non-constant
   holomorphic map on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$
   with all positive-degree homogeneous Taylor terms nonzero that simultaneously satisfies every
   hypothesis and the conclusion of the Banach–polydisc Cesàro Bohr inequality.

## Main declarations

- `cesaroDiskMajorant_le`, `cesaroDiskMajorant_le_integral`,
  `exists_isDiskSchur_cesaroDiskMajorant_gt`.
- `banachCesaroMajorant`, `banachCesaroMajorant_def`, `banachCesaroMajorant_zero`,
  `banachCesaroMajorant_nonneg`, `summable_banachCesaroMajorant_lead`,
  `summable_banachCesaroMajorant_tail`, `banachCesaroMajorant_comp_unitNorming`,
  `banachCesaroMajorant_dim_one`.
- `banachCesaroMajorant_le`, `banachCesaroMajorant_le_integral`,
  `exists_banachCesaroMajorant_gt`.
- `exists_infiniteDim_hilbert_cesaro_witness`.

## Source correspondence

In `P13_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2603.16369`):

- Section 1, `theoA`: `cesaroDiskMajorant_le`, `cesaroDiskMajorant_le_integral`,
  `exists_isDiskSchur_cesaroDiskMajorant_gt`.
- Section 2, Cesàro majorant definition preceding `\label{Th1}`: `banachCesaroMajorant`,
  `banachCesaroMajorant_def`, `banachCesaroMajorant_zero`, `banachCesaroMajorant_nonneg`,
  `summable_banachCesaroMajorant_lead`, `summable_banachCesaroMajorant_tail`,
  `banachCesaroMajorant_comp_unitNorming`, `banachCesaroMajorant_dim_one`.
- Section 2, `\label{e5}`:
  `banachCesaroMajorant_le`, `banachCesaroMajorant_le_integral`,
  `exists_banachCesaroMajorant_gt`, `exists_infiniteDim_hilbert_cesaro_witness`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Cardinal Interval

namespace Papers.arxiv_2603_16369

open Complex

/-! ### Private series, integral, and radial-slice helpers -/

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma summable_pow_div_succ {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ r ^ n / (n + 1 : ℝ)) :=
  Summable.of_nonneg_of_le (fun n ↦ div_nonneg (pow_nonneg hr.1 n) (by positivity))
    (fun n ↦ div_le_self (pow_nonneg hr.1 n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    (summable_geometric_of_lt_one hr.1 hr.2)

private lemma hasSum_pow_div_succ {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ r ^ n / (n + 1 : ℝ)) ((1 / r) * Real.log (1 / (1 - r))) := by
  have habs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  have hval : (1 / r) * (-Real.log (1 - r)) = (1 / r) * Real.log (1 / (1 - r)) := by
    rw [one_div (1 - r), Real.log_inv]
  rw [← hval]
  refine ((Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (1 / r)).congr_fun fun n ↦ ?_
  rw [pow_succ']
  field_simp [hr.1.ne']

private lemma hasSum_nat_mul_pow_div_succ {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n / (n + 1 : ℝ))
      (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) := by
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 / (1 - r)) := by
    rw [one_div]; exact hasSum_geometric_of_lt_one hr.1.le hr.2
  refine (hgeom.sub (hasSum_pow_div_succ hr)).congr_fun fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; ring

private lemma hasSum_nat_succ_mul_pow_succ_div_add_two {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) / (m + 2 : ℝ))
      (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_nat_mul_pow_div_succ hr)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]

private lemma integral_zero_one_inv_one_sub_mul_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, 1 / (1 - t * r)) = (1 / r) * Real.log (1 / (1 - r)) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / r) * Real.log (1 - t * r)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (1 - t * r)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun t ht h0 ↦ by nlinarith [ht.1, ht.2, hr.1, hr.2, show 1 - t * r = 0 from h0]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (1 - t * r)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htr_ne : 1 - t * r ≠ 0 := by nlinarith [ht.1, ht.2, hr.1, hr.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
      simpa using ((hasDerivAt_id t).mul_const r).const_sub (1 : ℝ)
    exact ((hlin.log htr_ne).const_mul (-(1 / r))).congr_deriv
      (by field_simp [hr.1.ne', htr_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, one_mul, zero_mul, sub_zero, Real.log_one, mul_zero, one_div, Real.log_inv]
  ring

private lemma sum_Icc_cesaro_reindex {α : Type*} [AddCommMonoid α] (m : ℕ) (g : ℕ → ℕ → α) :
    ∑ k ∈ Finset.Icc 1 (m + 1), g (k - 1) (m + 1 - k + 1) =
      ∑ j ∈ Finset.Icc 1 (m + 1), g (m + 1 - j) j := by
  refine Finset.sum_bij (fun k _ ↦ m + 2 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨m + 2 - j, by rw [Finset.mem_Icc]; omega, by omega⟩
  · intro k hk; rw [Finset.mem_Icc] at hk; congr 1 <;> omega

private lemma eq_norm_smul_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {z : X} (hz : z ≠ 0) :
    ∃ z₀ : X, ‖z₀‖ = 1 ∧ z = (‖z‖ : ℂ) • z₀ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨((‖z‖ : ℂ))⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
  · rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hz_pos.ne'), one_smul]

private lemma ray_mapsTo_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) :
    Set.MapsTo (fun t : ℂ ↦ t • z₀) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : X) 1) := by
  intro t ht
  rw [mem_ball_zero_iff, norm_smul, hz₀, mul_one]
  exact mem_ball_zero_iff.mp ht

private lemma homogeneousTerm_ray_eq_taylorCoeffZero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (s : ℕ) (z₀ : X) (j : Fin n) :
    homogeneousTerm F s z₀ j = taylorCoeffZero (fun t : ℂ ↦ F (t • z₀) j) s := by
  rw [homogeneousTerm_pi_apply hF (Metric.ball_mem_nhds 0 one_pos) s z₀ j,
    ← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm (differentiableOn_pi.mp hF j)
      (Metric.ball_mem_nhds 0 one_pos) s z₀, taylorCoeffZero_def]
  ring

/-! ### 1. Scalar disk Cesàro Bohr inequality and sharpness -/

section DiskCesaro

/-- Scalar disk Cesàro Bohr inequality: for every disk Schur function `f ∈ Complex.IsDiskSchur`
and radius `0 < r ≤ cesaroBohrRadius`, the radial majorant series `cesaroDiskMajorant f r`
does not exceed $\frac{1}{r}\log\frac{1}{1 - r}$. -/
theorem cesaroDiskMajorant_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ cesaroBohrRadius) :
    cesaroDiskMajorant f r ≤ (1 / r) * Real.log (1 / (1 - r)) := by
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, lt_of_le_of_lt hr cesaroBohrRadius_mem_Ioo.2⟩
  let x : ℝ := ‖taylorCoeffZero f 0‖
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _,
      by simpa [x, taylorCoeffZero_zero] using hf.norm_le_one (mem_ball_self one_pos)⟩
  have hmaj_sum := summable_cesaroDiskMajorant hf.differentiableOn ⟨hr0.le, hr_Ioo.2⟩
  have hlead_hasSum := (hasSum_pow_div_succ hr_Ioo).mul_left x
  have htail_hasSum := (hasSum_nat_mul_pow_div_succ hr_Ioo).mul_left (1 - x ^ 2)
  have hterm_le : ∀ n : ℕ,
      (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n ≤
        x * (r ^ n / (n + 1 : ℝ)) + (1 - x ^ 2) * ((n : ℝ) * r ^ n / (n + 1 : ℝ)) := by
    intro n
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
    have hinner : (∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖) ≤ (1 - x ^ 2) * (n : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖
          ≤ ∑ _k ∈ Finset.Icc 1 n, (1 - x ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ hf.norm_taylorCoeffZero_le (Finset.mem_Icc.mp hk).1
        _ = (1 - x ^ 2) * (n : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    have hinv_nn : 0 ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    dsimp only [x] at hinner ⊢
    calc (n + 1 : ℝ)⁻¹ *
            (‖taylorCoeffZero f 0‖ + ∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖) * r ^ n
        ≤ (n + 1 : ℝ)⁻¹ *
            (‖taylorCoeffZero f 0‖ + (1 - ‖taylorCoeffZero f 0‖ ^ 2) * (n : ℝ)) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinner) hinv_nn) (pow_nonneg hr0.le n)
      _ = ‖taylorCoeffZero f 0‖ * (r ^ n / (n + 1 : ℝ)) +
            (1 - ‖taylorCoeffZero f 0‖ ^ 2) * ((n : ℝ) * r ^ n / (n + 1 : ℝ)) := by ring
  rw [cesaroDiskMajorant_def]
  calc ∑' n : ℕ, (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n
      ≤ ∑' n : ℕ, (x * (r ^ n / (n + 1 : ℝ)) +
          (1 - x ^ 2) * ((n : ℝ) * r ^ n / (n + 1 : ℝ))) :=
        Summable.tsum_le_tsum hterm_le hmaj_sum (hlead_hasSum.summable.add htail_hasSum.summable)
    _ = (x / r) * Real.log (1 / (1 - r)) +
          (1 - x ^ 2) * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) := by
        rw [Summable.tsum_add hlead_hasSum.summable htail_hasSum.summable, hlead_hasSum.tsum_eq,
          htail_hasSum.tsum_eq]
        ring
    _ ≤ (1 / r) * Real.log (1 / (1 - r)) := cesaroQuadMajorant_le hx ⟨hr0, hr⟩

/-- Integral formulation of the scalar disk Cesàro Bohr inequality covering `r = 0`: for every
disk Schur function `f ∈ Complex.IsDiskSchur` and `r ∈ Set.Icc 0 cesaroBohrRadius`,
`cesaroDiskMajorant f r ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r)`. -/
theorem cesaroDiskMajorant_le_integral {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc 0 cesaroBohrRadius) :
    cesaroDiskMajorant f r ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [cesaroDiskMajorant_def, tsum_eq_single 0]
    · simp only [Nat.cast_zero, zero_add, inv_one, one_mul, Finset.range_one,
        Finset.sum_singleton, taylorCoeffZero_zero, pow_zero, mul_one, mul_zero, sub_zero,
        div_one, intervalIntegral.integral_const, smul_eq_mul]
      linarith [hf.norm_le_one (mem_ball_self one_pos)]
    · intro n hn; simp [zero_pow hn]
  · have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, lt_of_le_of_lt hr.2 cesaroBohrRadius_mem_Ioo.2⟩
    rw [integral_zero_one_inv_one_sub_mul_eq hr_Ioo]
    exact cesaroDiskMajorant_le hf hr0 hr.2

/-- Sharpness of `cesaroBohrRadius` on the unit disk: for every `r ∈ Set.Ioo cesaroBohrRadius 1`,
there exists a disk Schur function `f ∈ Complex.IsDiskSchur` whose Cesàro radial majorant
strictly exceeds $\frac{1}{r}\log\frac{1}{1 - r}$. -/
theorem exists_isDiskSchur_cesaroDiskMajorant_gt {r : ℝ}
    (hr : r ∈ Set.Ioo cesaroBohrRadius 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧
      (1 / r) * Real.log (1 / (1 - r)) < cesaroDiskMajorant f r := by
  obtain ⟨lam, hlam, hgt⟩ := exists_cesaroMoebiusSeries_gt hr
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨(lt_trans cesaroBohrRadius_mem_Ioo.1 hr.1).le, hr.2⟩
  have hlam_Ioo : lam ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hlam.1], hlam.2⟩
  let f : ℂ → ℂ := diskMoebiusSub lam
  have hf_schur : IsDiskSchur f := isDiskSchur_diskMoebiusSub ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩
  refine ⟨f, hf_schur, hgt.trans_eq ?_⟩
  have htc0 : ‖taylorCoeffZero f 0‖ = lam := by simp [f, abs_of_pos hlam.1]
  have htcs : ∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZero f k‖ = (1 - lam ^ 2) * lam ^ (k - 1) :=
    fun k hk ↦ by rw [norm_taylorCoeffZero_diskMoebiusSub_succ hlam_Ioo hk, abs_of_pos hlam.1]
  have hfull_sum := summable_cesaroDiskMajorant hf_schur.differentiableOn hr_Ico
  have hlead_sum : Summable (fun n : ℕ ↦ lam * r ^ n / (n + 1 : ℝ)) :=
    ((summable_pow_div_succ hr_Ico).mul_left lam).congr fun _ ↦ by ring
  let tailSeq : ℕ → ℝ := fun n ↦
    (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 n, (1 - lam ^ 2) * lam ^ (k - 1)) * r ^ n
  have hterm_eq : ∀ n : ℕ,
      (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n =
        lam * r ^ n / (n + 1 : ℝ) + tailSeq n := by
    intro n
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp), htc0,
      Finset.sum_congr rfl fun k hk ↦ htcs k (Finset.mem_Icc.mp hk).1]
    dsimp only [tailSeq]; ring
  have htail_sum : Summable tailSeq :=
    (hfull_sum.sub hlead_sum).congr fun n ↦ by linarith [hterm_eq n]
  have htail_tsum : ∑' n : ℕ, tailSeq n =
      ∑' m : ℕ, (1 / (m + 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (m + 1), r ^ (m + 1) * lam ^ (m + 1 - k) * (1 - lam ^ 2) := by
    rw [htail_sum.tsum_eq_zero_add, show tailSeq 0 = 0 by simp [tailSeq], zero_add]
    refine tsum_congr fun m ↦ ?_
    dsimp only [tailSeq]
    rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring,
      sum_Icc_cesaro_reindex m (fun a _ ↦ (1 - lam ^ 2) * lam ^ a), mul_assoc, Finset.sum_mul,
      one_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  symm
  rw [cesaroDiskMajorant_def, tsum_congr hterm_eq, Summable.tsum_add hlead_sum htail_sum,
    htail_tsum]

end DiskCesaro

/-! ### 2. Banach–polydisc Cesàro majorant and summability -/

section BanachCesaroMajorant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The Cesàro majorant series
$$\mathcal{C}_F(\|z\|) =
  \sum_{m=0}^\infty \frac{\|F(0)\|_\infty \|z\|^m}{m + 1}
  + \sum_{m=0}^\infty \frac{1}{m + 2}
    \sum_{k=1}^{m+1} \|z\|^{k-1} \|P_{m + 2 - k}(F)(z)\|_\infty$$
associated with a mapping `F : X → Fin n → ℂ` on a complex normed space `X`. -/
noncomputable def banachCesaroMajorant {n : ℕ} (F : X → Fin n → ℂ) (z : X) : ℝ :=
  (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m / (m + 1 : ℝ)) +
    ∑' m : ℕ, (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖

/-- Explicit series formula for `banachCesaroMajorant`. -/
theorem banachCesaroMajorant_def {n : ℕ} (F : X → Fin n → ℂ) (z : X) :
    banachCesaroMajorant F z =
      (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m / (m + 1 : ℝ)) +
        ∑' m : ℕ, (1 / (m + 2 : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖ :=
  by rfl

private lemma banachCesaroMajorant_tail_term_zero {n : ℕ} (F : X → Fin n → ℂ) (m : ℕ) :
    (1 / (m + 2 : ℝ)) * ∑ k ∈ Finset.Icc 1 (m + 1),
      ‖(0 : X)‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) 0‖ = 0 := by
  have hsum : (∑ k ∈ Finset.Icc 1 (m + 1),
      ‖(0 : X)‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) 0‖) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have h0 : homogeneousTerm F (m + 1 - k + 1) 0 = 0 := homogeneousTerm_map_zero (by omega)
      simp [h0]
  rw [hsum, mul_zero]

@[simp, grind =]
theorem banachCesaroMajorant_zero {n : ℕ} (F : X → Fin n → ℂ) :
    banachCesaroMajorant F 0 = ‖F 0‖ := by
  rw [banachCesaroMajorant_def]
  have hlead : (∑' m : ℕ, ‖F 0‖ * ‖(0 : X)‖ ^ m / (m + 1 : ℝ)) = ‖F 0‖ := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; rw [norm_zero, zero_pow hm, mul_zero, zero_div]
  rw [hlead, tsum_congr (banachCesaroMajorant_tail_term_zero F), tsum_zero, add_zero]

/-- Nonnegativity of `banachCesaroMajorant F z`. -/
theorem banachCesaroMajorant_nonneg {n : ℕ} (F : X → Fin n → ℂ) (z : X) :
    0 ≤ banachCesaroMajorant F z := by
  rw [banachCesaroMajorant_def]
  exact add_nonneg
    (tsum_nonneg fun m ↦
      div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) m)) (by positivity))
    (tsum_nonneg fun _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (norm_nonneg _)))

omit [NormedSpace ℂ X] in
/-- Summability of the leading constant-term series in `banachCesaroMajorant` on
`Metric.ball (0 : X) 1`. -/
theorem summable_banachCesaroMajorant_lead {n : ℕ} (F : X → Fin n → ℂ)
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable (fun m : ℕ ↦ ‖F 0‖ * ‖z‖ ^ m / (m + 1 : ℝ)) := by
  have hr : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  exact ((summable_pow_div_succ hr).mul_left ‖F 0‖).congr fun _ ↦ by ring

/-- Summability of the homogeneous-polynomial tail series in `banachCesaroMajorant` on
`Metric.ball (0 : X) 1` for `F` complex differentiable on `Metric.ball (0 : X) 1`. -/
theorem summable_banachCesaroMajorant_tail {n : ℕ}
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable (fun m : ℕ ↦ (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) := by
  by_cases hz0 : z = 0
  · subst hz0
    exact summable_zero.congr fun m ↦ (banachCesaroMajorant_tail_term_zero F m).symm
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    obtain ⟨z₀, hz₀_norm, hz_eq⟩ := eq_norm_smul_unit hz0
    let g : Fin n → ℂ → ℂ := fun i t ↦ F (t • z₀) i
    have hg_diff : ∀ i : Fin n, DifferentiableOn ℂ (g i) (Metric.ball 0 1) := fun i ↦
      (differentiableOn_pi.mp hF i).comp
        (differentiable_id.smul (differentiable_const z₀)).differentiableOn
        (ray_mapsTo_ball hz₀_norm)
    have hdom_coord : ∀ i : Fin n, Summable (fun m : ℕ ↦
        (m + 2 : ℝ)⁻¹ * (∑ j ∈ Finset.range (m + 2), ‖taylorCoeffZero (g i) j‖) *
          ‖z‖ ^ (m + 1)) := fun i ↦ by
      have hs := (summable_nat_add_iff 1).mpr
        (summable_cesaroDiskMajorant (hg_diff i) ⟨hz_pos.le, hz_lt⟩)
      exact hs.congr fun m ↦ by rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]
    have hdom : Summable (fun m : ℕ ↦ ∑ i : Fin n,
        (m + 2 : ℝ)⁻¹ * (∑ j ∈ Finset.range (m + 2), ‖taylorCoeffZero (g i) j‖) *
          ‖z‖ ^ (m + 1)) :=
      summable_sum fun i _ ↦ hdom_coord i
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hz_pos.le _) (norm_nonneg _)))
      (fun m ↦ ?_) hdom
    rw [sum_Icc_cesaro_reindex m (fun a b ↦ ‖z‖ ^ a * ‖homogeneousTerm F b z‖)]
    have hnorm_sum_le : ∀ j : ℕ,
        ‖homogeneousTerm F j z₀‖ ≤ ∑ i : Fin n, ‖taylorCoeffZero (g i) j‖ := fun j ↦
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦ by
        rw [homogeneousTerm_ray_eq_taylorCoeffZero hF j z₀ i]
        exact Finset.single_le_sum (f := fun i : Fin n ↦ ‖taylorCoeffZero (g i) j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hinner_le : (∑ j ∈ Finset.Icc 1 (m + 1),
        ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖) ≤
        ∑ i : Fin n, (∑ j ∈ Finset.range (m + 2), ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
      calc ∑ j ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖
          = ∑ j ∈ Finset.Icc 1 (m + 1), ‖homogeneousTerm F j z₀‖ * ‖z‖ ^ (m + 1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            have hhom : ‖homogeneousTerm F j z‖ = ‖z‖ ^ j * ‖homogeneousTerm F j z₀‖ := by
              conv_lhs => rw [hz_eq]
              rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hz_pos.le]
            rw [hhom]
            calc ‖z‖ ^ (m + 1 - j) * (‖z‖ ^ j * ‖homogeneousTerm F j z₀‖)
                = ‖homogeneousTerm F j z₀‖ * (‖z‖ ^ (m + 1 - j) * ‖z‖ ^ j) := by ring
              _ = ‖homogeneousTerm F j z₀‖ * ‖z‖ ^ (m + 1) := by
                  rw [← pow_add, Nat.sub_add_cancel hj.2]
        _ ≤ ∑ j ∈ Finset.Icc 1 (m + 1),
              (∑ i : Fin n, ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hnorm_sum_le j) (pow_nonneg hz_pos.le _)
        _ = ∑ i : Fin n,
              (∑ j ∈ Finset.Icc 1 (m + 1), ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ ≤ ∑ i : Fin n,
              (∑ j ∈ Finset.range (m + 2), ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
            refine Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz_pos.le _)
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ norm_nonneg _
            rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    calc (1 / (m + 2 : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖
        ≤ (1 / (m + 2 : ℝ)) * ∑ i : Fin n,
            (∑ j ∈ Finset.range (m + 2), ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = ∑ i : Fin n, (m + 2 : ℝ)⁻¹ *
            (∑ j ∈ Finset.range (m + 2), ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma banachCesaroMajorant_eq_diskMajorant_of_norm_eq {n : ℕ}
    {F : X → Fin n → ℂ} {z : X} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hz : ‖z‖ = r)
    (h0 : ‖F 0‖ = ‖taylorCoeffZero f 0‖)
    (hs : ∀ s : ℕ, 1 ≤ s → ‖homogeneousTerm F s z‖ = r ^ s * ‖taylorCoeffZero f s‖) :
    banachCesaroMajorant F z = cesaroDiskMajorant f r := by
  have hlead_sum : Summable (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹ * ‖taylorCoeffZero f 0‖ * r ^ m) :=
    ((summable_pow_div_succ hr).mul_left ‖taylorCoeffZero f 0‖).congr fun _ ↦ by ring
  have hfull_sum := summable_cesaroDiskMajorant hf hr
  let tailSeq : ℕ → ℝ := fun m ↦
    (m + 1 : ℝ)⁻¹ * (∑ j ∈ Finset.Icc 1 m, ‖taylorCoeffZero f j‖) * r ^ m
  have hsplit : ∀ m : ℕ,
      (m + 1 : ℝ)⁻¹ * (∑ j ∈ Finset.range (m + 1), ‖taylorCoeffZero f j‖) * r ^ m =
        (m + 1 : ℝ)⁻¹ * ‖taylorCoeffZero f 0‖ * r ^ m + tailSeq m := fun m ↦ by
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
    dsimp only [tailSeq]; ring
  have htail_sum : Summable tailSeq :=
    (hfull_sum.sub hlead_sum).congr fun m ↦ by linarith [hsplit m]
  have hlead_eq : (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m / (m + 1 : ℝ)) =
      ∑' m : ℕ, (m + 1 : ℝ)⁻¹ * ‖taylorCoeffZero f 0‖ * r ^ m :=
    tsum_congr fun _ ↦ by rw [h0, hz]; ring
  have htail_eq : (∑' m : ℕ, (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) =
      ∑' m : ℕ, tailSeq m := by
    rw [htail_sum.tsum_eq_zero_add, show tailSeq 0 = 0 by simp [tailSeq], zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [sum_Icc_cesaro_reindex m (fun a b ↦ ‖z‖ ^ a * ‖homogeneousTerm F b z‖)]
    have hinner : (∑ j ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖) =
        (∑ j ∈ Finset.Icc 1 (m + 1), ‖taylorCoeffZero f j‖) * r ^ (m + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [hz, hs j hj.1]
      calc r ^ (m + 1 - j) * (r ^ j * ‖taylorCoeffZero f j‖)
          = ‖taylorCoeffZero f j‖ * (r ^ (m + 1 - j) * r ^ j) := by ring
        _ = ‖taylorCoeffZero f j‖ * r ^ (m + 1) := by rw [← pow_add, Nat.sub_add_cancel hj.2]
    rw [hinner]
    dsimp only [tailSeq]
    rw [show ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) by push_cast; ring]; ring
  rw [banachCesaroMajorant_def, hlead_eq, htail_eq, ← Summable.tsum_add hlead_sum htail_sum,
    cesaroDiskMajorant_def]
  exact tsum_congr fun m ↦ (hsplit m).symm

private lemma pi_norm_const_fin {n : ℕ} [NeZero n] (c : ℂ) :
    ‖fun _ : Fin n ↦ c‖ = ‖c‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun _ ↦ le_rfl)
    (norm_le_pi_norm (fun _ : Fin n ↦ c) 0)

/-- Pullback identity along a Hahn–Banach unit norming functional: for `n ≥ 1`, `f` holomorphic
on `Metric.ball (0 : ℂ) 1`, unit vector `z₀ : X`, `l ∈ Complex.unitNormingSet z₀`, and
`r ∈ Set.Ico (0 : ℝ) 1`, the Banach–polydisc Cesàro majorant of `fun x _ ↦ f (l x)` at
`(r : ℂ) • z₀` equals `cesaroDiskMajorant f r`. -/
theorem banachCesaroMajorant_comp_unitNorming {n : ℕ} [NeZero n]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) {l : X →L[ℂ] ℂ} (hl : l ∈ unitNormingSet z₀)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    banachCesaroMajorant (fun x (_ : Fin n) ↦ f (l x)) ((r : ℂ) • z₀) =
      cesaroDiskMajorant f r := by
  let F : X → Fin n → ℂ := fun x _ ↦ f (l x)
  have hl_maps : Set.MapsTo l (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_apply_le_of_mem_unitNormingSet hl x).trans_lt hx
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun _ ↦ hf.comp l.differentiable.differentiableOn hl_maps
  have hz_norm : ‖(r : ℂ) • z₀‖ = r := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg hr.1, hz₀, mul_one]
  have h0_norm : ‖F 0‖ = ‖taylorCoeffZero f 0‖ := by
    dsimp only [F]; rw [map_zero, pi_norm_const_fin, taylorCoeffZero_zero]
  refine banachCesaroMajorant_eq_diskMajorant_of_norm_eq hf hr hz_norm h0_norm fun s _ ↦ ?_
  have hl_z₀ : l z₀ = 1 := by
    have h1 := (mem_unitNormingSet_iff.mp hl).1
    rwa [hz₀, ofReal_one] at h1
  have hhom_z₀ : homogeneousTerm F s z₀ = fun _ : Fin n ↦ taylorCoeffZero f s := by
    ext j
    rw [homogeneousTerm_ray_eq_taylorCoeffZero hF_diff s z₀ j]
    have hray : (fun t : ℂ ↦ F (t • z₀) j) = f := by
      ext t; dsimp only [F]; rw [map_smul, hl_z₀, smul_eq_mul, mul_one]
    rw [hray]
  rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hr.1, hhom_z₀, pi_norm_const_fin]

end BanachCesaroMajorant

/-- One-dimensional specialization: for `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` and
`z ∈ Metric.ball (0 : ℂ) 1`, `banachCesaroMajorant` of `fun w (_ : Fin 1) ↦ f w` at `z` agrees
with `cesaroDiskMajorant f ‖z‖`. -/
theorem banachCesaroMajorant_dim_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    banachCesaroMajorant (fun w (_ : Fin 1) ↦ f w) z = cesaroDiskMajorant f ‖z‖ := by
  let F : ℂ → Fin 1 → ℂ := fun w _ ↦ f w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := differentiableOn_pi.mpr fun _ ↦ hf
  have h0_norm : ‖F 0‖ = ‖taylorCoeffZero f 0‖ := by
    dsimp only [F]; rw [pi_norm_const_fin, taylorCoeffZero_zero]
  refine banachCesaroMajorant_eq_diskMajorant_of_norm_eq hf
    ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩ rfl h0_norm fun s _ ↦ ?_
  have hhom_z : homogeneousTerm F s z = fun _ : Fin 1 ↦ z ^ s * taylorCoeffZero f s := by
    ext j
    have hz1 : z = z • (1 : ℂ) := by simp
    conv_lhs => rw [hz1]
    rw [homogeneousTerm_smul, Pi.smul_apply, smul_eq_mul,
      homogeneousTerm_ray_eq_taylorCoeffZero hF_diff s 1 j]
    have hray : (fun t : ℂ ↦ F (t • (1 : ℂ)) j) = f := by ext t; simp [F]
    rw [hray]
  rw [hhom_z, pi_norm_const_fin, norm_mul, norm_pow]

/-! ### 3. Banach–polydisc Cesàro Bohr theorem and sharpness -/

section BanachCesaroTheorem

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
    rw [homogeneousTerm_map_zero hs, norm_zero]
    exact mul_nonneg h1_sub_nn (pow_nonneg (norm_nonneg _) s)
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨z₀, hz₀_norm, hz_eq⟩ := eq_norm_smul_unit hz0
    have hz₀_bound : ‖homogeneousTerm F s z₀‖ ≤ 1 - ‖F 0‖ ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg h1_sub_nn).mpr fun j ↦ ?_
      let fj : ℂ → ℂ := fun t ↦ F (t • z₀) j
      have hray_maps := ray_mapsTo_ball hz₀_norm
      have hfj_schur : IsDiskSchur fj := by
        rw [isDiskSchur_iff]
        refine ⟨(differentiableOn_pi.mp hF j).comp
          (differentiable_id.smul (differentiable_const z₀)).differentiableOn hray_maps,
          fun t ht ↦ mem_closure_unitPolydisc_iff_forall.mp (hmaps (hray_maps ht)) j⟩
      have hfj0 : ‖taylorCoeffZero fj 0‖ = ‖F 0‖ := by simp [fj, taylorCoeffZero_zero, ha j]
      rw [homogeneousTerm_ray_eq_taylorCoeffZero hF s z₀ j]
      exact (hfj_schur.norm_taylorCoeffZero_le hs).trans_eq (by rw [hfj0])
    calc ‖homogeneousTerm F s z‖
        = ‖homogeneousTerm F s ((‖z‖ : ℂ) • z₀)‖ := by rw [← hz_eq]
      _ = ‖z‖ ^ s * ‖homogeneousTerm F s z₀‖ := by
          rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hz_pos.le]
      _ ≤ ‖z‖ ^ s * (1 - ‖F 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz₀_bound (pow_nonneg hz_pos.le s)
      _ = (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s := mul_comm _ _

/-- **Banach–polydisc Cesàro Bohr inequality**: for any holomorphic mapping
`F : X → Fin n → ℂ` on `Metric.ball (0 : X) 1` into `closure (unitPolydisc n)` satisfying
`∀ j, ‖F 0 j‖ = ‖F 0‖`, and any vector `z : X` with `‖z‖ = r` and `0 < r ≤ cesaroBohrRadius`,
the majorant `banachCesaroMajorant F z` does not exceed $\frac{1}{r}\log\frac{1}{1 - r}$. -/
theorem banachCesaroMajorant_le {n : ℕ} {F : X → Fin n → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (ha : ∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖)
    {z : X} {r : ℝ} (hz : ‖z‖ = r) (hr0 : 0 < r) (hr : r ≤ cesaroBohrRadius) :
    banachCesaroMajorant F z ≤ (1 / r) * Real.log (1 / (1 - r)) := by
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, lt_of_le_of_lt hr cesaroBohrRadius_mem_Ioo.2⟩
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := by rw [mem_ball_zero_iff, hz]; exact hr_Ioo.2
  let x : ℝ := ‖F 0‖
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self one_pos))⟩
  have hlead_eq : (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m / (m + 1 : ℝ)) =
      (x / r) * Real.log (1 / (1 - r)) := by
    have hcongr : (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m / (m + 1 : ℝ)) =
        x * ∑' m : ℕ, r ^ m / (m + 1 : ℝ) := by
      rw [← tsum_mul_left]; refine tsum_congr fun _ ↦ by dsimp only [x]; rw [hz]; ring
    rw [hcongr, (hasSum_pow_div_succ hr_Ioo).tsum_eq]; ring
  have htail_le : (∑' m : ℕ, (1 / (m + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) ≤
      (1 - x ^ 2) * (1 / (1 - r) - (1 / r) * Real.log (1 / (1 - r))) := by
    have hsum_lhs := summable_banachCesaroMajorant_tail hF hz_ball
    have hsum_rhs := (hasSum_nat_succ_mul_pow_succ_div_add_two hr_Ioo).mul_left (1 - x ^ 2)
    have hterm : ∀ m : ℕ,
        (1 / (m + 2 : ℝ)) * ∑ k ∈ Finset.Icc 1 (m + 1),
          ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖ ≤
        (1 - x ^ 2) * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1) / (m + 2 : ℝ)) := by
      intro m
      have hinner : (∑ k ∈ Finset.Icc 1 (m + 1),
          ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) ≤
          (1 - x ^ 2) * ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) := by
        calc ∑ k ∈ Finset.Icc 1 (m + 1),
              ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
            ≤ ∑ _k ∈ Finset.Icc 1 (m + 1), (1 - x ^ 2) * r ^ (m + 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_Icc] at hk
              have hhom := norm_homogeneousTerm_le_one_sub_norm_sq hF hmaps ha
                (s := m + 1 - k + 1) (by omega) z
              rw [hz] at hhom ⊢
              calc r ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
                  ≤ r ^ (k - 1) * ((1 - x ^ 2) * r ^ (m + 1 - k + 1)) :=
                    mul_le_mul_of_nonneg_left hhom (pow_nonneg hr0.le _)
                _ = (1 - x ^ 2) * (r ^ (k - 1) * r ^ (m + 1 - k + 1)) := by ring
                _ = (1 - x ^ 2) * r ^ (m + 1) := by
                    rw [← pow_add, show k - 1 + (m + 1 - k + 1) = m + 1 by omega]
          _ = (1 - x ^ 2) * ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      calc (1 / (m + 2 : ℝ)) * ∑ k ∈ Finset.Icc 1 (m + 1),
              ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
          ≤ (1 / (m + 2 : ℝ)) * ((1 - x ^ 2) * ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (1 - x ^ 2) * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1) / (m + 2 : ℝ)) := by ring
    exact (Summable.tsum_le_tsum hterm hsum_lhs hsum_rhs.summable).trans_eq hsum_rhs.tsum_eq
  rw [banachCesaroMajorant_def, hlead_eq]
  exact (add_le_add le_rfl htail_le).trans (cesaroQuadMajorant_le hx ⟨hr0, hr⟩)

/-- Integral formulation of the Banach–polydisc Cesàro Bohr inequality covering `r = 0`: for any
holomorphic mapping `F : X → Fin n → ℂ` on `Metric.ball (0 : X) 1` into
`closure (unitPolydisc n)` satisfying `∀ j, ‖F 0 j‖ = ‖F 0‖`, and any `z : X` with `‖z‖ = r`
and `r ≤ cesaroBohrRadius`, `banachCesaroMajorant F z ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r)`. -/
theorem banachCesaroMajorant_le_integral {n : ℕ} {F : X → Fin n → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (ha : ∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖)
    {z : X} {r : ℝ} (hz : ‖z‖ = r) (hr : r ≤ cesaroBohrRadius) :
    banachCesaroMajorant F z ≤ ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) := by
  rcases eq_or_lt_of_le (hz ▸ norm_nonneg z : 0 ≤ r) with rfl | hr0
  · rw [norm_eq_zero.mp hz, banachCesaroMajorant_zero]
    simp only [mul_zero, sub_zero, div_one, intervalIntegral.integral_const, smul_eq_mul]
    linarith [mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self one_pos))]
  · rw [integral_zero_one_inv_one_sub_mul_eq ⟨hr0, lt_of_le_of_lt hr cesaroBohrRadius_mem_Ioo.2⟩]
    exact banachCesaroMajorant_le hF hmaps ha hz hr0 hr

/-- **Sharpness of `cesaroBohrRadius` on complex normed spaces**: for every nontrivial complex
normed space `X`, positive target dimension `n` (`[NeZero n]`), and radius
`r ∈ Set.Ioo cesaroBohrRadius 1`, there exist a holomorphic mapping `F : X → Fin n → ℂ` on
`Metric.ball (0 : X) 1` into `closure (unitPolydisc n)` with equal-modulus origin coordinates
`∀ j, ‖F 0 j‖ = ‖F 0‖` and a vector `z : X` of norm `r` at which `banachCesaroMajorant F z`
strictly exceeds $\frac{1}{r}\log\frac{1}{1 - r}$. -/
theorem exists_banachCesaroMajorant_gt [Nontrivial X] {n : ℕ} [NeZero n]
    {r : ℝ} (hr : r ∈ Set.Ioo cesaroBohrRadius 1) :
    ∃ (F : X → Fin n → ℂ) (z : X),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)) ∧
      (∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖) ∧
      ‖z‖ = r ∧
      (1 / r) * Real.log (1 / (1 - r)) < banachCesaroMajorant F z := by
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans cesaroBohrRadius_mem_Ioo.1 hr.1, hr.2⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨z₀, hz₀_norm, -⟩ := eq_norm_smul_unit hv
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀_norm.symm ▸ one_ne_zero)
  obtain ⟨l, hl⟩ := unitNormingSet_nonempty hz₀_ne
  obtain ⟨f, hf, hgt⟩ := exists_isDiskSchur_cesaroDiskMajorant_gt hr
  have hl_maps : Set.MapsTo l (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_apply_le_of_mem_unitNormingSet hl x).trans_lt hx
  refine ⟨fun x _ ↦ f (l x), (r : ℂ) • z₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact differentiableOn_pi.mpr fun _ ↦
      hf.differentiableOn.comp l.differentiable.differentiableOn hl_maps
  · intro x hx
    exact mem_closure_unitPolydisc_iff_forall.mpr fun _ ↦ hf.norm_le_one (hl_maps hx)
  · intro _; exact (pi_norm_const_fin (f (l 0))).symm
  · rw [norm_smul, norm_real, Real.norm_of_nonneg hr_Ioo.1.le, hz₀_norm, mul_one]
  · rwa [banachCesaroMajorant_comp_unitNorming hf.differentiableOn hz₀_norm hl
      ⟨hr_Ioo.1.le, hr_Ioo.2⟩]

end BanachCesaroTheorem

/-! ### 4. Infinite-dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ non-vacuity witness -/

section HilbertWitness

private noncomputable def lpTwoCoordCLM (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x i

@[simp]
private lemma lpTwoCoordCLM_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpTwoCoordCLM i x = x i := rfl

private lemma aleph0_le_rank_lp_two_nat :
    ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hli : LinearIndependent ℂ (fun k : ℕ ↦ lp.single 2 k (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have heval := congr_arg (lpTwoCoordCLM i) hc
    rw [map_sum, map_zero] at heval
    have hsum : (∑ k ∈ s, lpTwoCoordCLM i (c k • lp.single 2 k (1 : ℂ))) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [map_smul, lp.single_apply, hki]
      · intro hi_not; exact absurd hi hi_not
    exact hsum ▸ heval
  exact hli.aleph0_le_rank

/-- **Infinite-dimensional intended-domain witness on $\ell^2(\mathbb{N}; \mathbb{C})$**:
the complex Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` has infinite complex dimension
(`ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`) and admits a genuinely non-constant holomorphic
mapping `F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ` on `Metric.ball 0 1` into
`closure (unitPolydisc 2)` with `0 < ‖F 0‖ < 1`, equal-modulus origin coordinates, and
`homogeneousTerm F s ≠ 0` for all `s ≥ 1`, together with a nonzero vector `z` in the interior of
the Cesàro Bohr ball (`0 < ‖z‖ ≤ cesaroBohrRadius`) satisfying the Cesàro Bohr inequality with
strictly positive majorant. -/
theorem exists_infiniteDim_hilbert_cesaro_witness :
    ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    1 < Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ (F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ) (z : lp (fun _ : ℕ ↦ ℂ) 2),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc 2)) ∧
      0 < ‖F 0‖ ∧ ‖F 0‖ < 1 ∧
      (∀ j : Fin 2, ‖F 0 j‖ = ‖F 0‖) ∧
      (∀ s : ℕ, 1 ≤ s → homogeneousTerm F s ≠ 0) ∧
      z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 ∧
      0 < ‖z‖ ∧ ‖z‖ ≤ cesaroBohrRadius ∧
      0 < banachCesaroMajorant F z ∧
      banachCesaroMajorant F z ≤ (1 / ‖z‖) * Real.log (1 / (1 - ‖z‖)) := by
  refine ⟨aleph0_le_rank_lp_two_nat, one_lt_rank_lp_two_nat, ?_⟩
  let m₁₂ : ℂ → ℂ := diskMoebiusSub (1 / 2)
  have hm_schur : IsDiskSchur m₁₂ := isDiskSchur_diskMoebiusSub ⟨by norm_num, by norm_num⟩
  let F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ := fun x j ↦ m₁₂ (lpTwoCoordCLM (j : ℕ) x)
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let z : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 / 2 : ℂ)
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
  have hF0_eq : F 0 = fun _ : Fin 2 ↦ (1 / 2 : ℂ) := by ext j; simp [F, m₁₂]
  have hF0_norm : ‖F 0‖ = 1 / 2 := by rw [hF0_eq, pi_norm_const_fin]; norm_num
  have ha : ∀ j : Fin 2, ‖F 0 j‖ = ‖F 0‖ := fun _ ↦ by rw [hF0_eq, pi_norm_const_fin]
  have hhom_ne : ∀ s : ℕ, 1 ≤ s → homogeneousTerm F s ≠ 0 := by
    intro s hs hzero
    have he₀ : homogeneousTerm F s e₀ 0 = 0 := by rw [hzero]; rfl
    have hray : (fun t : ℂ ↦ F (t • e₀) 0) = m₁₂ := by ext t; simp [F, e₀]
    have hval : homogeneousTerm F s e₀ 0 = taylorCoeffZero m₁₂ s := by
      rw [homogeneousTerm_ray_eq_taylorCoeffZero hF_diff s e₀ 0, hray]
    have hnorm_pos : 0 < ‖taylorCoeffZero m₁₂ s‖ := by
      rw [norm_taylorCoeffZero_diskMoebiusSub_succ ⟨by norm_num, by norm_num⟩ hs]; positivity
    rw [hval] at he₀
    exact hnorm_pos.ne' (by rw [he₀, norm_zero])
  have hz_norm : ‖z‖ = 1 / 2 := by dsimp only [z]; rw [lp.norm_single (by norm_num)]; norm_num
  have hz_ball : z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hz_le_R : ‖z‖ ≤ cesaroBohrRadius := by rw [hz_norm]; linarith [cesaroBohrRadius_bounds.1]
  have hmaj_pos : 0 < banachCesaroMajorant F z := by
    rw [banachCesaroMajorant_def]
    have hlead_pos : 0 < ∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m / (m + 1 : ℝ) :=
      lt_of_lt_of_le (show 0 < ‖F 0‖ * ‖z‖ ^ 0 / ((0 : ℕ) + 1 : ℝ) by rw [hF0_norm]; norm_num)
        ((summable_banachCesaroMajorant_lead F hz_ball).le_tsum 0 fun m _ ↦
          div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) m)) (by positivity))
    have htail_nn : 0 ≤ ∑' m : ℕ, (1 / (m + 2 : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖ :=
      tsum_nonneg fun _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (norm_nonneg _))
    linarith
  have hbohr : banachCesaroMajorant F z ≤ (1 / ‖z‖) * Real.log (1 / (1 - ‖z‖)) :=
    banachCesaroMajorant_le hF_diff hF_maps ha rfl (by rw [hz_norm]; norm_num) hz_le_R
  exact ⟨F, z, hF_diff, hF_maps, by rw [hF0_norm]; norm_num, by rw [hF0_norm]; norm_num,
    ha, hhom_ne, hz_ball, by rw [hz_norm]; norm_num, hz_le_R, hmaj_pos, hbohr⟩

end HilbertWitness

end Papers.arxiv_2603_16369
