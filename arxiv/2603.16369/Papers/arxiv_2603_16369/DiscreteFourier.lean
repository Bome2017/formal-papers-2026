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
# Bohr Phenomenon for the Discrete Fourier Transform on Complex Banach Spaces

Disk and Banach-space Bohr inequalities for the discrete Fourier transform from Vasudevarao Allu,
Raju Biswas, Rajib Mandal, and Hiroshi Yanagihara, *Bohr phenomenon for certain integral operators
and transforms in complex Banach spaces* (`arXiv:2603.16369`, Sections 1 and 2):

1. **Scalar Disk Bohr Inequality and Sharpness**: `dftDiskMajorant_le` bounds `dftDiskMajorant f r`
   by $\frac{1}{1 - r}$ for every disk Schur function $f \in \mathcal{B}$ and $r \in [0, 1/3]$, and
   `exists_isDiskSchur_dftDiskMajorant_gt` proves sharpness of $1/3$ on $(1/3, 1)$ via Möbius
   automorphisms.
2. **Banach–Polydisc Majorant API**: `banachDftMajorant` models $\mathcal{F}_F(\|z\|)$ for
   $F : X \to (\mathrm{Fin}\,n \to \mathbb{C})$ on any complex normed space $X$, together with
   origin evaluation, nonnegativity, summability of both constituent series on $B_X(0, 1)$, radial
   pullback along Hahn–Banach unit norming functionals, and one-dimensional agreement with
   `dftDiskMajorant`.
3. **Banach–Polydisc Bohr Theorem**: `banachDftMajorant_le` proves
   $\mathcal{F}_F(\|z\|) \le \frac{1}{1 - r}$ on $\|z\| = r \le 1/3$ under equal-modulus origin
   coordinates $|F_j(0)| = \|F(0)\|_\infty$, and `exists_banachDftMajorant_gt` proves sharpness on
   $(1/3, 1)$ for every nontrivial complex normed space $X$ and $n \ge 1$.
4. **Infinite-Dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ Witness**:
   `exists_infiniteDim_hilbert_dft_witness` constructs a bivariate non-constant holomorphic map on
   $\ell^2(\mathbb{N}; \mathbb{C})$ with all positive-degree homogeneous terms nonzero satisfying
   every hypothesis and conclusion of the Banach–polydisc discrete Fourier transform Bohr theorem.

## Main declarations

- `dftDiskMajorant_le`, `exists_isDiskSchur_dftDiskMajorant_gt`.
- `banachDftMajorant`, `banachDftMajorant_def`, `banachDftMajorant_zero`,
  `banachDftMajorant_nonneg`, `summable_banachDftMajorant_lead`,
  `summable_banachDftMajorant_tail`, `banachDftMajorant_comp_unitNorming`,
  `banachDftMajorant_dim_one`.
- `banachDftMajorant_le`, `exists_banachDftMajorant_gt`.
- `exists_infiniteDim_hilbert_dft_witness`.

## Source correspondence

In `P13_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2603.16369`):

- Section 1, `theoC`: `dftDiskMajorant_le`, `exists_isDiskSchur_dftDiskMajorant_gt`.
- Section 2, majorant definition preceding `\label{Th3}`: `banachDftMajorant`,
  `banachDftMajorant_def`, `banachDftMajorant_zero`, `banachDftMajorant_nonneg`,
  `summable_banachDftMajorant_lead`, `summable_banachDftMajorant_tail`,
  `banachDftMajorant_comp_unitNorming`, `banachDftMajorant_dim_one`.
- Section 2, `\label{f3}`: `banachDftMajorant_le`,
  `exists_banachDftMajorant_gt`, `exists_infiniteDim_hilbert_dft_witness`.

## Formalization Notes

None.
-/

public section

open Metric Set
open scoped Cardinal

namespace Papers.arxiv_2603_16369

open Complex

/-! ### Private series, reindexing, and radial-slice helpers -/

private lemma hasSum_succ_mul_pow_Ico {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r ^ m) (1 / (1 - r) ^ 2) := by
  have hgeom := hasSum_geometric_of_lt_one hr.1 hr.2
  have hnorm : Summable (fun n : ℕ ↦ ‖r ^ n‖) :=
    hgeom.summable.congr fun n ↦ (Real.norm_of_nonneg (pow_nonneg hr.1 n)).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hnorm hnorm
  have hval : (1 - r)⁻¹ * (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by rw [one_div, sq, mul_inv]
  rw [hgeom.tsum_eq, hval] at hcauchy
  refine hcauchy.congr_fun fun m ↦ ?_
  have hinner : (∑ k ∈ Finset.range (m + 1), r ^ k * r ^ (m - k)) =
      ∑ _k ∈ Finset.range (m + 1), r ^ m :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma hasSum_succ_mul_pow_succ_Ico {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) (r / (1 - r) ^ 2) := by
  rw [show r / (1 - r) ^ 2 = r * (1 / (1 - r) ^ 2) by ring]
  refine ((hasSum_succ_mul_pow_Ico hr).mul_left r).congr_fun fun m ↦ ?_
  rw [pow_succ']; ring

private lemma hasSum_natCast_mul_pow_Ico {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
  (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hasSum_succ_mul_pow_succ_Ico hr)

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma sum_Icc_dft_reindex {α : Type*} [AddCommMonoid α] (m : ℕ) (g : ℕ → ℕ → α) :
    ∑ k ∈ Finset.Icc 1 (m + 1), g (k - 1) (m + 1 - k + 1) =
      ∑ j ∈ Finset.Icc 1 (m + 1), g (m + 1 - j) j := by
  refine Finset.sum_bij (fun k _ ↦ m + 2 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨m + 2 - j, by rw [Finset.mem_Icc]; omega, by omega⟩
  · intro k hk; rw [Finset.mem_Icc] at hk; congr 1 <;> omega

private lemma pi_norm_const_fin {n : ℕ} [NeZero n] (c : ℂ) :
    ‖fun _ : Fin n ↦ c‖ = ‖c‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun _ ↦ le_rfl)
    (norm_le_pi_norm (fun _ : Fin n ↦ c) 0)

private lemma exists_unit_direction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {z : X} (hz : z ≠ 0) :
    ∃ z₀ : X, ‖z₀‖ = 1 ∧ z = (‖z‖ : ℂ) • z₀ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨((‖z‖ : ℂ))⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
  · rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hz_pos.ne'), one_smul]

private lemma mapsTo_smul_ball_of_norm_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) :
    Set.MapsTo (fun t : ℂ ↦ t • z₀) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro t ht
  rw [mem_ball_zero_iff, norm_smul, hz₀, mul_one]
  exact mem_ball_zero_iff.mp ht

private lemma homogeneousTerm_pi_eq_taylorCoeffZero_ray {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {n : ℕ} {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (z₀ : X) (s : ℕ) (i : Fin n) :
    homogeneousTerm F s z₀ i = taylorCoeffZero (fun t : ℂ ↦ F (t • z₀) i) s := by
  have hcoord := differentiableOn_pi.mp hF i
  rw [homogeneousTerm_pi_apply hF (Metric.ball_mem_nhds 0 one_pos) s z₀ i,
    ← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hcoord
      (Metric.ball_mem_nhds 0 one_pos) s z₀, taylorCoeffZero_def]
  ring

/-! ### 1. Scalar disk discrete Fourier transform Bohr inequality and sharpness -/

section DiskDft

/-- Scalar disk discrete Fourier transform Bohr inequality: for every disk Schur function
`f ∈ Complex.IsDiskSchur` and radius `r ∈ [0, 1 / 3]`, the majorant series `dftDiskMajorant f r`
does not exceed `1 / (1 - r)`. -/
theorem dftDiskMajorant_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    dftDiskMajorant f r ≤ 1 / (1 - r) := by
  have hr_lt : r < 1 := by linarith [hr.2]
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1, hr_lt⟩
  let x : ℝ := ‖taylorCoeffZero f 0‖
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    simpa [x, taylorCoeffZero_zero] using hf.norm_le_one (mem_ball_self one_pos)
  have hmaj_sum := summable_dftDiskMajorant hf.differentiableOn hr_Ico
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 / (1 - r)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hr.1 hr_lt
  have htail_hasSum := hasSum_natCast_mul_pow_Ico hr_Ico
  have hlead_sum : Summable (fun n : ℕ ↦ x * r ^ n) := hgeom.summable.mul_left x
  have htail_sum : Summable (fun n : ℕ ↦ (1 - x ^ 2) * ((n : ℝ) * r ^ n)) :=
    htail_hasSum.summable.mul_left (1 - x ^ 2)
  have hterm_le : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n ≤
        x * r ^ n + (1 - x ^ 2) * ((n : ℝ) * r ^ n) := fun n ↦ by
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
    have hinner : (∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖) ≤ (n : ℝ) * (1 - x ^ 2) := by
      calc ∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖
          ≤ ∑ _k ∈ Finset.Icc 1 n, (1 - x ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ hf.norm_taylorCoeffZero_le (Finset.mem_Icc.mp hk).1
        _ = (n : ℝ) * (1 - x ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    dsimp only [x] at hinner ⊢
    calc (‖taylorCoeffZero f 0‖ + ∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖) * r ^ n
        ≤ (‖taylorCoeffZero f 0‖ + (n : ℝ) * (1 - ‖taylorCoeffZero f 0‖ ^ 2)) * r ^ n :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hinner) (pow_nonneg hr.1 n)
      _ = ‖taylorCoeffZero f 0‖ * r ^ n +
            (1 - ‖taylorCoeffZero f 0‖ ^ 2) * ((n : ℝ) * r ^ n) := by ring
  rw [dftDiskMajorant_def]
  calc ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n
      ≤ ∑' n : ℕ, (x * r ^ n + (1 - x ^ 2) * ((n : ℝ) * r ^ n)) :=
        Summable.tsum_le_tsum hterm_le hmaj_sum (hlead_sum.add htail_sum)
    _ = x * (∑' n : ℕ, r ^ n) + (1 - x ^ 2) * ∑' n : ℕ, (n : ℝ) * r ^ n := by
        rw [Summable.tsum_add hlead_sum htail_sum, tsum_mul_left, tsum_mul_left]
    _ = x / (1 - r) + (1 - x ^ 2) * (r / (1 - r) ^ 2) := by
        rw [hgeom.tsum_eq, htail_hasSum.tsum_eq]; ring
    _ ≤ 1 / (1 - r) := dftQuadMajorant_le hx hr

/-- Sharpness of the discrete Fourier transform Bohr radius `1 / 3` on the unit disk: for every
`r ∈ (1 / 3, 1)`, there exists a disk Schur function `f ∈ Complex.IsDiskSchur` whose majorant
`dftDiskMajorant f r` strictly exceeds `1 / (1 - r)`. -/
theorem exists_isDiskSchur_dftDiskMajorant_gt {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧ 1 / (1 - r) < dftDiskMajorant f r := by
  obtain ⟨lam, hlam, hgt⟩ := exists_dftMoebius_gt hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hlam_Ioo : lam ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hlam.1], hlam.2⟩
  let f : ℂ → ℂ := diskMoebiusSub lam
  have hf_schur : IsDiskSchur f := isDiskSchur_diskMoebiusSub ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩
  refine ⟨f, hf_schur, hgt.trans_eq ?_⟩
  have htc0 : ‖taylorCoeffZero f 0‖ = lam := by simp [f, abs_of_pos hlam.1]
  have htcs : ∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZero f k‖ = (1 - lam ^ 2) * lam ^ (k - 1) :=
    fun k hk ↦ by rw [norm_taylorCoeffZero_diskMoebiusSub_succ hlam_Ioo hk, abs_of_pos hlam.1]
  have hlead_sum : Summable (fun n : ℕ ↦ lam * r ^ n) :=
    (summable_geometric_of_lt_one hr0.le hr.2).mul_left lam
  let tailSeq : ℕ → ℝ := fun n ↦
    (∑ k ∈ Finset.Icc 1 n, (1 - lam ^ 2) * lam ^ (k - 1)) * r ^ n
  have hterm_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n =
        lam * r ^ n + tailSeq n := fun n ↦ by
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp), htc0,
      Finset.sum_congr rfl fun k hk ↦ htcs k (Finset.mem_Icc.mp hk).1]
    dsimp only [tailSeq]; ring
  have htail_sum : Summable tailSeq :=
    ((summable_dftDiskMajorant hf_schur.differentiableOn ⟨hr0.le, hr.2⟩).sub hlead_sum).congr
      fun n ↦ by linarith [hterm_eq n]
  have htail_tsum : ∑' n : ℕ, tailSeq n =
      ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1),
        r ^ (n + 1) * lam ^ (n + 1 - k) * (1 - lam ^ 2) := by
    rw [htail_sum.tsum_eq_zero_add, show tailSeq 0 = 0 by simp [tailSeq], zero_add]
    refine tsum_congr fun m ↦ ?_
    dsimp only [tailSeq]
    rw [Finset.sum_mul,
      sum_Icc_dft_reindex m (fun a _ ↦ (1 - lam ^ 2) * lam ^ a * r ^ (m + 1))]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  symm
  rw [dftDiskMajorant_def, tsum_congr hterm_eq, Summable.tsum_add hlead_sum htail_sum, htail_tsum]

end DiskDft

/-! ### 2. Banach–polydisc discrete Fourier transform majorant and summability -/

section BanachDftMajorant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The discrete Fourier transform majorant series
$$\mathcal{F}_F(\|z\|) =
  \sum_{m=0}^\infty \|F(0)\|_\infty \|z\|^m
  + \sum_{m=0}^\infty \sum_{k=1}^{m+1} \|z\|^{k-1} \|P_{m + 2 - k}(F)(z)\|_\infty$$
associated with a mapping `F : X → Fin n → ℂ` on a complex normed space `X`. -/
noncomputable def banachDftMajorant {n : ℕ} (F : X → Fin n → ℂ) (z : X) : ℝ :=
  (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m) +
    ∑' m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1),
      ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖

/-- Explicit series formula for `banachDftMajorant`. -/
theorem banachDftMajorant_def {n : ℕ} (F : X → Fin n → ℂ) (z : X) :
    banachDftMajorant F z =
      (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m) +
        ∑' m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1),
          ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖ := by rfl

/-- Evaluation of `banachDftMajorant F` at the origin equals `‖F 0‖`. -/
@[simp, grind =]
theorem banachDftMajorant_zero {n : ℕ} (F : X → Fin n → ℂ) :
    banachDftMajorant F 0 = ‖F 0‖ := by
  rw [banachDftMajorant_def]
  have hlead : (∑' m : ℕ, ‖F 0‖ * ‖(0 : X)‖ ^ m) = ‖F 0‖ := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; rw [norm_zero, zero_pow hm, mul_zero]
  have htail_fn : (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
      ‖(0 : X)‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) 0‖) = fun _ ↦ 0 := by
    funext m
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [homogeneousTerm_map_zero (by omega)]; simp
  rw [hlead, htail_fn, tsum_zero, add_zero]

/-- Nonnegativity of `banachDftMajorant F z`. -/
theorem banachDftMajorant_nonneg {n : ℕ} (F : X → Fin n → ℂ) (z : X) :
    0 ≤ banachDftMajorant F z := by
  rw [banachDftMajorant_def]
  exact add_nonneg (tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) m))
    (tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg z) _) (norm_nonneg _))

omit [NormedSpace ℂ X] in
/-- Summability of the leading constant-term series in `banachDftMajorant` on
`Metric.ball (0 : X) 1`. -/
theorem summable_banachDftMajorant_lead {n : ℕ} (F : X → Fin n → ℂ)
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable (fun m : ℕ ↦ ‖F 0‖ * ‖z‖ ^ m) :=
  (summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left ‖F 0‖

/-- Summability of the homogeneous-polynomial tail series in `banachDftMajorant` on
`Metric.ball (0 : X) 1` for `F` complex differentiable on `Metric.ball (0 : X) 1`. -/
theorem summable_banachDftMajorant_tail {n : ℕ}
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
      ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine summable_zero.congr fun m ↦ (Finset.sum_eq_zero fun k hk ↦ ?_).symm
    rw [Finset.mem_Icc] at hk
    rw [homogeneousTerm_map_zero (by omega)]; simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    obtain ⟨z₀, hz₀_norm, hz_eq⟩ := exists_unit_direction hz0
    let g : Fin n → ℂ → ℂ := fun i t ↦ F (t • z₀) i
    have hray : DifferentiableOn ℂ (fun t : ℂ ↦ F (t • z₀)) (Metric.ball 0 1) :=
      hF.comp (differentiable_id.smul (differentiable_const z₀)).differentiableOn
        (mapsTo_smul_ball_of_norm_eq_one hz₀_norm)
    have hdom : Summable (fun m : ℕ ↦ ∑ i : Fin n,
        (∑ j ∈ Finset.range (m + 2), ‖taylorCoeffZero (g i) j‖) * ‖z‖ ^ (m + 1)) :=
      summable_sum fun i _ ↦ (summable_nat_add_iff 1).mpr
        (summable_dftDiskMajorant (differentiableOn_pi.mp hray i) ⟨hz_pos.le, hz_lt⟩)
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg hz_pos.le _) (norm_nonneg _)) (fun m ↦ ?_) hdom
    rw [sum_Icc_dft_reindex m (fun a b ↦ ‖z‖ ^ a * ‖homogeneousTerm F b z‖)]
    have hnorm_sum_le : ∀ j : ℕ,
        ‖homogeneousTerm F j z₀‖ ≤ ∑ i : Fin n, ‖taylorCoeffZero (g i) j‖ := fun j ↦ by
      refine (pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun i ↦ ?_
      rw [homogeneousTerm_pi_eq_taylorCoeffZero_ray hF z₀ j i]
      exact Finset.single_le_sum (f := fun k : Fin n ↦ ‖taylorCoeffZero (g k) j‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    calc ∑ j ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (m + 1 - j) * ‖homogeneousTerm F j z‖
        = ∑ j ∈ Finset.Icc 1 (m + 1), ‖homogeneousTerm F j z₀‖ * ‖z‖ ^ (m + 1) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hhom : ‖homogeneousTerm F j z‖ = ‖z‖ ^ j * ‖homogeneousTerm F j z₀‖ := by
            conv_lhs => rw [hz_eq]
            rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hz_pos.le]
          rw [hhom, show ‖z‖ ^ (m + 1 - j) * (‖z‖ ^ j * ‖homogeneousTerm F j z₀‖) =
            ‖homogeneousTerm F j z₀‖ * (‖z‖ ^ (m + 1 - j) * ‖z‖ ^ j) by ring,
            ← pow_add, Nat.sub_add_cancel hj.2]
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

private lemma banachDftMajorant_eq_diskMajorant_of_norm_eq {n : ℕ}
    {F : X → Fin n → ℂ} {z : X} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hz : ‖z‖ = r)
    (h0 : ‖F 0‖ = ‖taylorCoeffZero f 0‖)
    (hs : ∀ s : ℕ, 1 ≤ s → ‖homogeneousTerm F s z‖ = r ^ s * ‖taylorCoeffZero f s‖) :
    banachDftMajorant F z = dftDiskMajorant f r := by
  have hlead_sum : Summable (fun m : ℕ ↦ ‖taylorCoeffZero f 0‖ * r ^ m) :=
    (summable_geometric_of_lt_one hr.1 hr.2).mul_left ‖taylorCoeffZero f 0‖
  let tailSeq : ℕ → ℝ := fun m ↦ (∑ j ∈ Finset.Icc 1 m, ‖taylorCoeffZero f j‖) * r ^ m
  have hsplit : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), ‖taylorCoeffZero f j‖) * r ^ m =
        ‖taylorCoeffZero f 0‖ * r ^ m + tailSeq m := fun m ↦ by
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]; dsimp only [tailSeq]; ring
  have htail_sum : Summable tailSeq :=
    ((summable_dftDiskMajorant hf hr).sub hlead_sum).congr fun m ↦ by linarith [hsplit m]
  have hlead_eq : (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m) = ∑' m : ℕ, ‖taylorCoeffZero f 0‖ * r ^ m :=
    tsum_congr fun m ↦ by rw [h0, hz]
  have htail_eq : (∑' m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1),
      ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) = ∑' m : ℕ, tailSeq m := by
    rw [htail_sum.tsum_eq_zero_add, show tailSeq 0 = 0 by simp [tailSeq], zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [sum_Icc_dft_reindex m (fun a b ↦ ‖z‖ ^ a * ‖homogeneousTerm F b z‖)]
    dsimp only [tailSeq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hz, hs j hj.1,
      show r ^ (m + 1 - j) * (r ^ j * ‖taylorCoeffZero f j‖) =
        ‖taylorCoeffZero f j‖ * (r ^ (m + 1 - j) * r ^ j) by ring,
      ← pow_add, Nat.sub_add_cancel hj.2]
  rw [banachDftMajorant_def, hlead_eq, htail_eq, ← Summable.tsum_add hlead_sum htail_sum,
    dftDiskMajorant_def]
  exact tsum_congr fun m ↦ (hsplit m).symm

/-- Pullback identity along a Hahn–Banach unit norming functional: for `n ≥ 1`, `f` holomorphic on
`Metric.ball (0 : ℂ) 1`, unit vector `z₀ : X`, `l ∈ Complex.unitNormingSet z₀`, and `r ∈ [0, 1)`,
the Banach–polydisc discrete Fourier transform majorant of `fun x _ ↦ f (l x)` at `(r : ℂ) • z₀`
equals `dftDiskMajorant f r`. -/
theorem banachDftMajorant_comp_unitNorming {n : ℕ} [NeZero n]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) {l : X →L[ℂ] ℂ} (hl : l ∈ unitNormingSet z₀)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    banachDftMajorant (fun x (_ : Fin n) ↦ f (l x)) ((r : ℂ) • z₀) = dftDiskMajorant f r := by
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
  refine banachDftMajorant_eq_diskMajorant_of_norm_eq hf hr hz_norm h0_norm fun s _ ↦ ?_
  have hl_z₀ : l z₀ = 1 := by
    have h1 := (mem_unitNormingSet_iff.mp hl).1
    rwa [hz₀, ofReal_one] at h1
  have hray : (fun t : ℂ ↦ F (t • z₀) 0) = f := by
    ext t; dsimp only [F]; rw [map_smul, hl_z₀, smul_eq_mul, mul_one]
  have hhom_z₀ : homogeneousTerm F s z₀ = fun _ : Fin n ↦ taylorCoeffZero f s := by
    ext j
    rw [homogeneousTerm_pi_eq_taylorCoeffZero_ray hF_diff z₀ s j]
    exact congrArg (fun g ↦ taylorCoeffZero g s) hray
  rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hr.1, hhom_z₀, pi_norm_const_fin]

end BanachDftMajorant

/-- One-dimensional specialization: for `f : ℂ → ℂ` holomorphic on `Metric.ball (0 : ℂ) 1` and
`z ∈ Metric.ball (0 : ℂ) 1`, `banachDftMajorant` of `fun w (_ : Fin 1) ↦ f w` at `z` agrees with
`dftDiskMajorant f ‖z‖`. -/
theorem banachDftMajorant_dim_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    banachDftMajorant (fun w (_ : Fin 1) ↦ f w) z = dftDiskMajorant f ‖z‖ := by
  let F : ℂ → Fin 1 → ℂ := fun w _ ↦ f w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := differentiableOn_pi.mpr fun _ ↦ hf
  have h0_norm : ‖F 0‖ = ‖taylorCoeffZero f 0‖ := by
    dsimp only [F]; rw [pi_norm_const_fin, taylorCoeffZero_zero]
  refine banachDftMajorant_eq_diskMajorant_of_norm_eq hf
    ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩ rfl h0_norm fun s _ ↦ ?_
  have hhom_one : homogeneousTerm F s 1 = fun _ : Fin 1 ↦ taylorCoeffZero f s := by
    ext j
    rw [homogeneousTerm_pi_eq_taylorCoeffZero_ray hF_diff 1 s j]
    exact congrArg (fun g ↦ taylorCoeffZero g s) (by ext t; simp [F])
  conv_lhs => rw [show z = z • (1 : ℂ) by simp]
  rw [norm_homogeneousTerm_smul, hhom_one, pi_norm_const_fin]

/-! ### 3. Banach–polydisc discrete Fourier transform Bohr theorem and sharpness -/

section BanachDftTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_homogeneousTerm_le_one_sub_norm_sq {n : ℕ}
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (ha : ∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖) {s : ℕ} (hs : 1 ≤ s) (z : X) :
    ‖homogeneousTerm F s z‖ ≤ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s := by
  have hF0_le : ‖F 0‖ ≤ 1 := mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self one_pos))
  have h1_sub_nn : 0 ≤ 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0), hF0_le]
  by_cases hz0 : z = 0
  · subst hz0; simp [homogeneousTerm_map_zero hs, zero_pow (by omega : s ≠ 0)]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨z₀, hz₀_norm, hz_eq⟩ := exists_unit_direction hz0
    have hray_maps := mapsTo_smul_ball_of_norm_eq_one hz₀_norm
    have hray_diff : DifferentiableOn ℂ (fun t : ℂ ↦ F (t • z₀)) (Metric.ball 0 1) :=
      hF.comp (differentiable_id.smul (differentiable_const z₀)).differentiableOn hray_maps
    have hz₀_bound : ‖homogeneousTerm F s z₀‖ ≤ 1 - ‖F 0‖ ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg h1_sub_nn).mpr fun j ↦ ?_
      let fj : ℂ → ℂ := fun t ↦ F (t • z₀) j
      have hfj_schur : IsDiskSchur fj := isDiskSchur_iff.mpr
        ⟨differentiableOn_pi.mp hray_diff j, fun t ht ↦
          mem_closure_unitPolydisc_iff_forall.mp (hmaps (hray_maps ht)) j⟩
      rw [homogeneousTerm_pi_eq_taylorCoeffZero_ray hF z₀ s j]
      exact (hfj_schur.norm_taylorCoeffZero_le hs).trans_eq
        (by simp [fj, taylorCoeffZero_zero, ha j])
    calc ‖homogeneousTerm F s z‖
        = ‖homogeneousTerm F s ((‖z‖ : ℂ) • z₀)‖ := by rw [← hz_eq]
      _ = ‖z‖ ^ s * ‖homogeneousTerm F s z₀‖ := by
          rw [norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hz_pos.le]
      _ ≤ ‖z‖ ^ s * (1 - ‖F 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hz₀_bound (pow_nonneg hz_pos.le s)
      _ = (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s := mul_comm _ _

/-- **Banach–polydisc discrete Fourier transform Bohr inequality**: for any holomorphic mapping
`F : X → Fin n → ℂ` on `Metric.ball (0 : X) 1` into `closure (unitPolydisc n)` satisfying
`∀ j, ‖F 0 j‖ = ‖F 0‖`, and any vector `z : X` with `‖z‖ = r` and `r ≤ 1 / 3`, the majorant
`banachDftMajorant F z` does not exceed `1 / (1 - r)`. -/
theorem banachDftMajorant_le {n : ℕ} {F : X → Fin n → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (ha : ∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖)
    {z : X} {r : ℝ} (hz : ‖z‖ = r) (hr : r ≤ 1 / 3) :
    banachDftMajorant F z ≤ 1 / (1 - r) := by
  have hr_nn : 0 ≤ r := hz ▸ norm_nonneg z
  have hr_lt : r < 1 := by linarith
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := by rw [mem_ball_zero_iff, hz]; exact hr_lt
  let x : ℝ := ‖F 0‖
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self one_pos))⟩
  have hlead_eq : (∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m) = x / (1 - r) := by
    rw [tsum_mul_left, hz, (hasSum_geometric_of_lt_one hr_nn hr_lt).tsum_eq]
    dsimp only [x]; ring
  have htail_hasSum := hasSum_succ_mul_pow_succ_Ico ⟨hr_nn, hr_lt⟩
  have htail_le : (∑' m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1),
      ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) ≤
      (1 - x ^ 2) * (r / (1 - r) ^ 2) := by
    have hterm : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖) ≤
          (1 - x ^ 2) * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) := fun m ↦ by
      calc ∑ k ∈ Finset.Icc 1 (m + 1), ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
          ≤ ∑ _k ∈ Finset.Icc 1 (m + 1), (1 - x ^ 2) * r ^ (m + 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hhom := norm_homogeneousTerm_le_one_sub_norm_sq hF hmaps ha
              (s := m + 1 - k + 1) (by omega) z
            rw [hz] at hhom ⊢
            calc r ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖
                ≤ r ^ (k - 1) * ((1 - x ^ 2) * r ^ (m + 1 - k + 1)) :=
                  mul_le_mul_of_nonneg_left hhom (pow_nonneg hr_nn _)
              _ = (1 - x ^ 2) * (r ^ (k - 1) * r ^ (m + 1 - k + 1)) := by ring
              _ = (1 - x ^ 2) * r ^ (m + 1) := by
                    rw [← pow_add, show k - 1 + (m + 1 - k + 1) = m + 1 by omega]
        _ = (1 - x ^ 2) * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    exact (Summable.tsum_le_tsum hterm (summable_banachDftMajorant_tail hF hz_ball)
      (htail_hasSum.summable.mul_left (1 - x ^ 2))).trans_eq
      (by rw [tsum_mul_left, htail_hasSum.tsum_eq])
  rw [banachDftMajorant_def, hlead_eq]
  exact (add_le_add le_rfl htail_le).trans (dftQuadMajorant_le hx ⟨hr_nn, hr⟩)

/-- **Sharpness of the discrete Fourier transform Bohr radius `1 / 3` on complex normed spaces**:
for every nontrivial complex normed space `X`, positive target dimension `n` (`[NeZero n]`), and
radius `r ∈ (1 / 3, 1)`, there exist a holomorphic mapping `F : X → Fin n → ℂ` on
`Metric.ball (0 : X) 1` into `closure (unitPolydisc n)` with equal-modulus origin coordinates
`∀ j, ‖F 0 j‖ = ‖F 0‖` and a vector `z : X` of norm `r` at which `banachDftMajorant F z` strictly
exceeds `1 / (1 - r)`. -/
theorem exists_banachDftMajorant_gt [Nontrivial X] {n : ℕ} [NeZero n]
    {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ (F : X → Fin n → ℂ) (z : X),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)) ∧
      (∀ j : Fin n, ‖F 0 j‖ = ‖F 0‖) ∧
      ‖z‖ = r ∧
      1 / (1 - r) < banachDftMajorant F z := by
  have hr0 : 0 < r := by linarith [hr.1]
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨z₀, hz₀_norm, _⟩ := exists_unit_direction hv
  obtain ⟨l, hl⟩ := unitNormingSet_nonempty (norm_ne_zero_iff.mp (hz₀_norm.symm ▸ one_ne_zero))
  obtain ⟨f, hf, hgt⟩ := exists_isDiskSchur_dftDiskMajorant_gt hr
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
  · intro j; dsimp only [F]; exact (pi_norm_const_fin (f (l 0))).symm
  · dsimp only [z]
    rw [norm_smul, norm_real, Real.norm_of_nonneg hr0.le, hz₀_norm, mul_one]
  · dsimp only [F, z]
    rwa [banachDftMajorant_comp_unitNorming hf.differentiableOn hz₀_norm hl ⟨hr0.le, hr.2⟩]

end BanachDftTheorem

/-! ### 4. Infinite-dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ non-vacuity witness -/

section HilbertWitness

private noncomputable def lpTwoCoordLM (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma lpTwoCoordLM_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpTwoCoordLM i x = x i := rfl

private noncomputable def lpTwoCoordCLM (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  (lpTwoCoordLM i).mkContinuous 1 fun x ↦ by
    rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x i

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
      · simp [lpTwoCoordLM_apply]
      · intro k _ hki; simp [lpTwoCoordLM_apply, hki]
      · intro hi_not; exact absurd hi hi_not
    exact hsum ▸ heval
  exact hli.aleph0_le_rank

/-- **Infinite-dimensional intended-domain witness on $\ell^2(\mathbb{N}; \mathbb{C})$**:
the complex Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` has infinite complex dimension
(`ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`) and admits a genuinely non-constant holomorphic
mapping `F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ` on `Metric.ball 0 1` into
`closure (unitPolydisc 2)` with `0 < ‖F 0‖ < 1`, equal-modulus origin coordinates, and
`homogeneousTerm F s ≠ 0` for all `s ≥ 1`, together with a nonzero vector `z` satisfying
`0 < ‖z‖ ≤ 1 / 3` and the Banach–polydisc discrete Fourier transform Bohr inequality with strictly
positive majorant. -/
theorem exists_infiniteDim_hilbert_dft_witness :
    ℵ₀ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    1 < Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ (F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ) (z : lp (fun _ : ℕ ↦ ℂ) 2),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc 2)) ∧
      0 < ‖F 0‖ ∧ ‖F 0‖ < 1 ∧
      (∀ j : Fin 2, ‖F 0 j‖ = ‖F 0‖) ∧
      (∀ s : ℕ, 1 ≤ s → homogeneousTerm F s ≠ 0) ∧
      z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 ∧
      0 < ‖z‖ ∧ ‖z‖ ≤ 1 / 3 ∧
      0 < banachDftMajorant F z ∧
      banachDftMajorant F z ≤ 1 / (1 - ‖z‖) := by
  refine ⟨aleph0_le_rank_lp_two_nat, one_lt_rank_lp_two_nat, ?_⟩
  let m₁₂ : ℂ → ℂ := diskMoebiusSub (1 / 2)
  have hm_schur : IsDiskSchur m₁₂ := isDiskSchur_diskMoebiusSub ⟨by norm_num, by norm_num⟩
  let F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ := fun x j ↦ m₁₂ (lpTwoCoordCLM (j : ℕ) x)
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
  have hF0_eq : F 0 = fun _ : Fin 2 ↦ (1 / 2 : ℂ) := by ext j; simp [F, m₁₂]
  have hF0_norm : ‖F 0‖ = 1 / 2 := by rw [hF0_eq, pi_norm_const_fin]; norm_num
  have ha : ∀ j : Fin 2, ‖F 0 j‖ = ‖F 0‖ := fun j ↦ by rw [hF0_eq, pi_norm_const_fin]
  have hhom_ne : ∀ s : ℕ, 1 ≤ s → homogeneousTerm F s ≠ 0 := by
    intro s hs hzero
    have he₀ : homogeneousTerm F s e₀ 0 = 0 := by rw [hzero]; rfl
    have hray : (fun t : ℂ ↦ F (t • e₀) 0) = m₁₂ := by ext t; simp [F, e₀]
    rw [homogeneousTerm_pi_eq_taylorCoeffZero_ray hF_diff e₀ s 0, hray] at he₀
    have hnorm_pos : 0 < ‖taylorCoeffZero m₁₂ s‖ := by
      rw [norm_taylorCoeffZero_diskMoebiusSub_succ ⟨by norm_num, by norm_num⟩ hs]; positivity
    exact hnorm_pos.ne' (by rw [he₀, norm_zero])
  have hz_norm : ‖z‖ = 1 / 3 := by dsimp only [z]; rw [lp.norm_single (by norm_num)]; norm_num
  have hz_ball : z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hz_le : ‖z‖ ≤ 1 / 3 := by rw [hz_norm]
  have hmaj_pos : 0 < banachDftMajorant F z := by
    rw [banachDftMajorant_def]
    have hlead_pos : 0 < ∑' m : ℕ, ‖F 0‖ * ‖z‖ ^ m :=
      lt_of_lt_of_le (by rw [pow_zero, mul_one, hF0_norm]; norm_num)
        ((summable_banachDftMajorant_lead F hz_ball).le_tsum 0 fun m _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) m))
    have htail_nn : 0 ≤ ∑' m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1),
        ‖z‖ ^ (k - 1) * ‖homogeneousTerm F (m + 1 - k + 1) z‖ :=
      tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg (norm_nonneg z) _) (norm_nonneg _)
    linarith
  exact ⟨F, z, hF_diff, hF_maps, by rw [hF0_norm]; norm_num, by rw [hF0_norm]; norm_num, ha,
    hhom_ne, hz_ball, by rw [hz_norm]; norm_num, hz_le, hmaj_pos,
    banachDftMajorant_le hF_diff hF_maps ha rfl hz_le⟩

end HilbertWitness

end Papers.arxiv_2603_16369
