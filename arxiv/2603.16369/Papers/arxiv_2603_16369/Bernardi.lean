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

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Bohr Phenomenon for the Bernardi Integral Operator on Complex Normed and Banach Spaces

Bohr-type majorant inequalities, sharpness theorems, sphere-constancy counterexamples, and
infinite-dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ witnesses for the Bernardi integral operator
in Vasudevarao Allu, Raju Biswas, Rajib Mandal, and Hiroshi Yanagihara, *Bohr phenomenon for
certain integral operators and transforms in complex Banach spaces* (`arXiv:2603.16369`,
Sections 1 and 2):

1. **Scalar Disk Bernardi Bohr Inequality**: sharp majorant bound
   `bernardiDiskMajorant_le` on $[0, R(\beta)]$ for disk Schur functions with an
   $m$-fold zero at the origin and $\beta > -m$, paired with Möbius sharpness
   `exists_isDiskSchur_bernardiDiskMajorant_gt` on $(R(\beta), 1)$.
2. **Banach–Polydisc Bernardi Majorant and Vanishing-Order Equivalence**: the normalized majorant
   `banachBernardiMajorant` and scaled majorant `banachBernardiScaledMajorant` on
   mappings $F : B_X \to \overline{\mathbb{D}^n}$, their summability on $B_X$, 1D specialization to
   `bernardiDiskMajorant`, and equivalence between $F(z) = \sum_{s=m}^\infty P_s(z)$ on
   $B_X$ and vanishing of homogeneous Taylor terms of degree $< m$
   (`hasSum_homogeneousTerm_add_iff_forall_lt_eq_zero`).
3. **Sharp Banach–Polydisc Bernardi Bohr Theorem**: coordinatewise Wiener bound
   `norm_homogeneousTerm_le_one_sub_sq_of_sphere`, repaired sharp upper bound
   `banachBernardiMajorant_le` on $\|z\| = r \le R(\beta)$ assuming only coordinatewise
   norm equality $|(P_m)_j(z_0)| = \|P_m(z_0)\|_\infty$ on $\partial B_X$, and matching Hahn–Banach
   Möbius sharpness `exists_banachBernardiMajorant_gt` on $(R(\beta), 1)$.
4. **Sphere-Constancy Collapse and Sharpness Disproofs**: when $1 < \mathrm{rank}_{\mathbb{C}} X$,
   $n \ge 1$, and $m \ge 1$, adding constancy of $\|P_m(z)\|_\infty$ on $\partial B_X$ forces
   $P_m \equiv 0$ (`homogeneousTerm_eq_zero_of_const_norm_on_sphere`), extending the
   Bernardi majorant bound strictly past $R(\beta)$ to some $r_1 \in (R(\beta), 1)$
   (`exists_gt_bernardiBohrRadius_forall_const_sphere_le` and its concrete specialization
   `counterexample_bernardi_const_sphere_fin2` on $\mathbb{C}^2$), while the paper's
   extremal witness $F_2(z) = f(l_{z_0}(z)) u$ fails sphere constancy
   (`not_const_sphere_bernardi_paper_witness_fin2`).
5. **Infinite-Dimensional Hilbert-Space Witness**: explicit non-vacuous witness
   `exists_infiniteDim_hilbert_bernardi_witness` on $\ell^2(\mathbb{N}; \mathbb{C})$ with
   $n = 2$, $m = 2$, $\beta = 1$, and nonvanishing homogeneous Taylor terms of all degrees
   $s \ge 2$.

## Main declarations

- `bernardiDiskMajorant_le`,
  `exists_isDiskSchur_bernardiDiskMajorant_gt`.
- `banachBernardiMajorant`, `banachBernardiScaledMajorant`,
  `summable_banachBernardiMajorant`,
  `banachBernardiMajorant_const_coord_eq_bernardiDiskMajorant`,
  `banachBernardiMajorant_fin_one_eq_bernardiDiskMajorant`,
  `hasSum_homogeneousTerm_add_iff_forall_lt_eq_zero`.
- `norm_homogeneousTerm_le_one_sub_sq_of_sphere`,
  `banachBernardiMajorant_le`, `banachBernardiScaledMajorant_le`,
  `exists_banachBernardiMajorant_gt`.
- `homogeneousTerm_eq_zero_of_const_norm_on_sphere`,
  `exists_gt_bernardiBohrRadius_forall_const_sphere_le`,
  `counterexample_bernardi_const_sphere_fin2`,
  `not_const_sphere_bernardi_paper_witness_fin2`.
- `exists_infiniteDim_hilbert_bernardi_witness`.

## Source correspondence

In `P13_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2603.16369`):

- Section 1, Theorem B (`theoB`):
  `bernardiDiskMajorant_le`,
  `exists_isDiskSchur_bernardiDiskMajorant_gt`.
- Section 2, Bernardi majorant series and homogeneous expansion:
  `banachBernardiMajorant`, `banachBernardiScaledMajorant`,
  `summable_banachBernardiMajorant`,
  `banachBernardiMajorant_const_coord_eq_bernardiDiskMajorant`,
  `banachBernardiMajorant_fin_one_eq_bernardiDiskMajorant`,
  `hasSum_homogeneousTerm_add_iff_forall_lt_eq_zero`.
- Section 2, `\label{e10}`:
  `norm_homogeneousTerm_le_one_sub_sq_of_sphere`,
  `banachBernardiMajorant_le`, `banachBernardiScaledMajorant_le`,
  `exists_banachBernardiMajorant_gt`,
  `exists_infiniteDim_hilbert_bernardi_witness`.

## Formalization Notes

- Statement discrepancy in `\label{Th2}`: the source statement assumes both coordinatewise norm
  equality $|(P_m)_j(z_0)| = \|P_m(z_0)\|_\infty$ on $\partial B_X$ and constancy of
  $\|P_m(z)\|_\infty$ on $\partial B_X$, and asserts that $R(\beta)$ cannot be improved.
  - The proof of the upper bound does not use constancy of $\|P_m(z)\|_\infty$ on
    $\partial B_X$; dropping that unused hypothesis yields the sharp theorem formalized in
    `banachBernardiMajorant_le` and `exists_banachBernardiMajorant_gt`.
  - When $1 < \mathrm{rank}_{\mathbb{C}} X$, $n \ge 1$, and $m \ge 1$, every positive-degree scalar
    homogeneous polynomial vanishes somewhere on $\partial B_X$, so combining
    $|(P_m)_j(z_0)| = \|P_m(z_0)\|_\infty$ with constancy of $\|P_m(z)\|_\infty$ on $\partial B_X$
    forces $P_m \equiv 0$ (`homogeneousTerm_eq_zero_of_const_norm_on_sphere`). Consequently,
    under the literal hypotheses of `\label{Th2}`, the inequality continues to hold
    for all $\|z\| = r \le r_1$ for some $r_1 \in (R(\beta), 1)$ strictly larger than $R(\beta)$
    (`exists_gt_bernardiBohrRadius_forall_const_sphere_le`,
    `counterexample_bernardi_const_sphere_fin2`), and the extremal mapping
    $F_2(z) = f(l_{z_0}(z)) u$ used in the source sharpness argument does not have constant
    $\|P_m(\cdot)\|_\infty$ on $\partial B_X$
    (`not_const_sphere_bernardi_paper_witness_fin2`).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2603_16369

open Complex

/-! ### Private analytic helpers for disk Schur factorization and functional pullbacks -/

private lemma exists_isDiskSchur_taylorCoeffZero_add {m : ℕ} {f : ℂ → ℂ} (hf : IsDiskSchur f)
    (hzero : ∀ j < m, taylorCoeffZero f j = 0) :
    ∃ g : ℂ → ℂ, IsDiskSchur g ∧ ∀ k : ℕ, taylorCoeffZero g k = taylorCoeffZero f (m + k) := by
  induction m generalizing f with
  | zero =>
    exact ⟨f, hf, fun k ↦ by simp⟩
  | succ m ih =>
    have hf0 : f 0 = 0 := by
      simpa [taylorCoeffZero_zero] using hzero 0 (Nat.zero_lt_succ m)
    have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
        hf.differentiableOn
    have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
      rw [hf0]
      exact fun _ hz ↦ mem_closedBall_zero_iff.mpr (hf.norm_le_one hz)
    have hdf_schur : IsDiskSchur (dslope f 0) :=
      isDiskSchur_iff.mpr ⟨hd, fun _ hz ↦ by
        simpa using norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hmaps hz⟩
    have hdf_tc : ∀ k : ℕ, taylorCoeffZero (dslope f 0) k = taylorCoeffZero f (k + 1) := by
      intro k
      let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else taylorCoeffZero (dslope f 0) (n - 1)
      have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := by
        intro z hz
        have hmul : z * dslope f 0 z = f z := by simpa [hf0] using sub_smul_dslope f 0 z
        rw [← hmul]
        refine (hasSum_nat_add_iff' 1).mp ?_
        simp only [c, Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, sub_zero]
        refine ((hasSum_taylorCoeffZero_mul_pow hd hz).mul_left z).congr_fun fun j ↦ ?_
        rw [ite_eq_right (fun h0 ↦ absurd h0 (Nat.succ_ne_zero j)), Nat.add_sub_cancel, pow_succ]
        ring
      exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)).symm
    have hdf_zero : ∀ j < m, taylorCoeffZero (dslope f 0) j = 0 := fun j hj ↦ by
      rw [hdf_tc j]
      exact hzero (j + 1) (Nat.add_lt_add_right hj 1)
    obtain ⟨g, hg_schur, hg_tc⟩ := ih hdf_schur hdf_zero
    refine ⟨g, hg_schur, fun k ↦ ?_⟩
    rw [hg_tc k, hdf_tc (m + k), Nat.add_right_comm, add_assoc]

private lemma summable_pow_div_bernardi_denom {m : ℕ} {β r : ℝ} (hβ : -(m : ℝ) < β)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ r ^ (m + k + 1) / (β + (m + k + 1 : ℕ))) := by
  have hgeom : Summable (fun k : ℕ ↦ r ^ m * r * r ^ k) :=
    (summable_geometric_of_lt_one hr.1 hr.2).mul_left (r ^ m * r)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
  · have hden : 0 < β + (m + k + 1 : ℕ) := by push_cast; linarith
    exact div_nonneg (pow_nonneg hr.1 _) hden.le
  · have hden : 1 ≤ β + (m + k + 1 : ℕ) := by push_cast; linarith
    calc r ^ (m + k + 1) / (β + (m + k + 1 : ℕ))
        ≤ r ^ (m + k + 1) := div_le_self (pow_nonneg hr.1 _) hden
      _ = r ^ m * r * r ^ k := by rw [pow_add, pow_add, pow_one]; ring

private noncomputable def bernardiExtremalDisk (m : ℕ) (lam : ℝ) (t : ℂ) : ℂ :=
  t ^ m * diskMoebiusSub lam t

private lemma isDiskSchur_bernardiExtremalDisk (m : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    IsDiskSchur (bernardiExtremalDisk m lam) :=
  (isDiskSchur_monomial m).mul (isDiskSchur_diskMoebiusSub hlam)

private lemma taylorCoeffZero_bernardiExtremalDisk (m : ℕ) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-1 : ℝ) 1) (n : ℕ) :
    taylorCoeffZero (bernardiExtremalDisk m lam) n =
      if n < m then 0
      else if n = m then (lam : ℂ)
      else -((1 - lam ^ 2 : ℝ) : ℂ) * (lam : ℂ) ^ (n - m - 1) := by
  let a : ℕ → ℂ := fun k ↦
    if k < m then 0
    else if k = m then (lam : ℂ)
    else -((1 - lam ^ 2 : ℝ) : ℂ) * (lam : ℂ) ^ (k - m - 1)
  have hsum : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * t ^ k) (bernardiExtremalDisk m lam t) := by
    intro t ht
    refine (hasSum_nat_add_iff' m).mp ?_
    have hinit : ∑ i ∈ Finset.range m, a i * t ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [a, Finset.mem_range.mp hi]
    rw [hinit, sub_zero]
    refine ((hasSum_diskMoebiusSub hlam ht).mul_left (t ^ m)).congr_fun fun k ↦ ?_
    rcases k with _ | k
    · simp [a, mul_comm]
    · have hnotlt : ¬ (k + 1 + m < m) := by omega
      have hne : k + 1 + m ≠ m := by omega
      simp only [a, hnotlt, ↓reduceIte, hne, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [add_comm (k + 1) m, pow_add]
      ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-! ### 1. Bernardi Bohr inequality and sharpness on the unit disk -/

section DiskBernardi

/-- For every integer `m ≥ 0`, parameter `β > -m`, disk Schur function `f ∈ Complex.IsDiskSchur`
whose Taylor coefficients at the origin vanish below order `m`, and radius
`r ∈ [0, bernardiBohrRadius m β]`, the normalized Bernardi majorant satisfies
`bernardiDiskMajorant m β f r ≤ r ^ m / (m + β)`. -/
theorem bernardiDiskMajorant_le {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) {f : ℂ → ℂ}
    (hf : IsDiskSchur f) (hzero : ∀ j < m, taylorCoeffZero f j = 0) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (bernardiBohrRadius m β)) :
    bernardiDiskMajorant m β f r ≤ r ^ m / ((m : ℝ) + β) := by
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hr.1, hr.2.trans_lt (bernardiBohrRadius_mem_Ioo hβ).2⟩
  obtain ⟨g, hg, htc⟩ := exists_isDiskSchur_taylorCoeffZero_add hf hzero
  let x : ℝ := ‖taylorCoeffZero f m‖
  have hx_eq : x = ‖taylorCoeffZero g 0‖ := by
    simp [x, htc 0]
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    rw [hx_eq, taylorCoeffZero_zero]
    exact hg.norm_le_one (mem_ball_self zero_lt_one)
  have htail_coeff : ∀ k : ℕ, ‖taylorCoeffZero f (m + (k + 1))‖ ≤ 1 - x ^ 2 := fun k ↦ by
    rw [← htc (k + 1), hx_eq]
    exact hg.norm_taylorCoeffZero_le (Nat.le_add_left 1 k)
  have hsum_maj := summable_bernardiDiskMajorant hβ hf.differentiableOn hr_Ico
  rw [bernardiDiskMajorant_def, hsum_maj.tsum_eq_zero_add]
  have hlead : ‖taylorCoeffZero f (m + 0)‖ / (β + ((m + 0 : ℕ) : ℝ)) * r ^ (m + 0) =
      x * r ^ m / (β + (m : ℝ)) := by
    simp only [add_zero, x]
    ring
  have htail_sum1 : Summable (fun k : ℕ ↦
      ‖taylorCoeffZero f (m + (k + 1))‖ / (β + ((m + (k + 1) : ℕ) : ℝ)) * r ^ (m + (k + 1))) :=
    (summable_nat_add_iff 1).mpr hsum_maj
  have htail_sum2 : Summable (fun k : ℕ ↦
      (1 - x ^ 2) * (r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)))) :=
    (summable_pow_div_bernardi_denom hβ hr_Ico).mul_left (1 - x ^ 2)
  have htail_le : (∑' k : ℕ,
      ‖taylorCoeffZero f (m + (k + 1))‖ / (β + ((m + (k + 1) : ℕ) : ℝ)) * r ^ (m + (k + 1))) ≤
      (1 - x ^ 2) * ∑' k : ℕ, r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_sum1 htail_sum2
    have hden : 0 < β + (m + k + 1 : ℕ) := by push_cast; linarith
    rw [← Nat.add_assoc]
    calc ‖taylorCoeffZero f (m + k + 1)‖ / (β + ((m + k + 1 : ℕ) : ℝ)) * r ^ (m + k + 1)
        ≤ (1 - x ^ 2) / (β + ((m + k + 1 : ℕ) : ℝ)) * r ^ (m + k + 1) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (htail_coeff k) hden.le) (pow_nonneg hr.1 _)
      _ = (1 - x ^ 2) * (r ^ (m + k + 1) / (β + (m + k + 1 : ℕ))) := by ring
  rw [hlead]
  linarith [htail_le, bernardiQuadMajorant_le hβ hx_Icc hr]

/-- Sharpness of `bernardiBohrRadius` on the unit disk: for `β > -m` and every
`r ∈ (bernardiBohrRadius m β, 1)`, there exists a disk Schur function `f ∈ Complex.IsDiskSchur`
with vanishing Taylor coefficients of order `< m` such that
`r ^ m / (m + β) < bernardiDiskMajorant m β f r`. -/
theorem exists_isDiskSchur_bernardiDiskMajorant_gt {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) {r : ℝ}
    (hr : r ∈ Set.Ioo (bernardiBohrRadius m β) 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧ (∀ j < m, taylorCoeffZero f j = 0) ∧
      r ^ m / ((m : ℝ) + β) < bernardiDiskMajorant m β f r := by
  have hr0 : 0 < r := lt_trans (bernardiBohrRadius_mem_Ioo hβ).1 hr.1
  obtain ⟨lam, hlam, hgt⟩ := exists_bernardiMoebius_gt hβ hr
  have hlam_Ioo : lam ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hlam.1], hlam.2⟩
  let f : ℂ → ℂ := bernardiExtremalDisk m lam
  have hf : IsDiskSchur f :=
    isDiskSchur_bernardiExtremalDisk m ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩
  refine ⟨f, hf, fun j hj ↦ ?_, ?_⟩
  · simp [f, taylorCoeffZero_bernardiExtremalDisk m hlam_Ioo j, hj]
  · have hsum := summable_bernardiDiskMajorant hβ hf.differentiableOn ⟨hr0.le, hr.2⟩
    have hlead : ‖taylorCoeffZero f (m + 0)‖ / (β + ((m + 0 : ℕ) : ℝ)) * r ^ (m + 0) =
        lam * r ^ m / (β + (m : ℝ)) := by
      simp only [f, add_zero, taylorCoeffZero_bernardiExtremalDisk m hlam_Ioo m, lt_irrefl,
        ↓reduceIte, norm_real, Real.norm_of_nonneg hlam.1.le]
      ring
    have htail : (∑' k : ℕ,
        ‖taylorCoeffZero f (m + (k + 1))‖ / (β + ((m + (k + 1) : ℕ) : ℝ)) * r ^ (m + (k + 1))) =
        (1 - lam ^ 2) * ∑' k : ℕ, lam ^ k * r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)) := by
      have h1mlam : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hnotlt : ¬ (m + (k + 1) < m) := by omega
      have hne : m + (k + 1) ≠ m := by omega
      have hsub : m + (k + 1) - m - 1 = k := by omega
      simp only [f, taylorCoeffZero_bernardiExtremalDisk m hlam_Ioo (m + (k + 1)), hnotlt,
        ↓reduceIte, hne, hsub, norm_mul, norm_neg, norm_pow, norm_real,
        Real.norm_of_nonneg h1mlam, Real.norm_of_nonneg hlam.1.le]
      rw [← Nat.add_assoc]
      ring
    rw [bernardiDiskMajorant_def, hsum.tsum_eq_zero_add, hlead, htail]
    exact hgt

end DiskBernardi

/-! ### 2. Banach–polydisc Bernardi majorant and vanishing-order characterization -/

section BanachBernardiMajorant

/-- The normalized Bernardi majorant series
$\sum_{s=0}^\infty \frac{\|P_{m+s}(F)(z)\|_\infty}{\beta + m + s}$ for a mapping
`F : X → Fin n → ℂ` at `z : X`. -/
noncomputable def banachBernardiMajorant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (m : ℕ) (β : ℝ) (F : X → Fin n → ℂ) (z : X) : ℝ :=
  ∑' s : ℕ, ‖homogeneousTerm F (m + s) z‖ / (β + ((m + s : ℕ) : ℝ))

/-- Explicit series formula for `banachBernardiMajorant`. -/
theorem banachBernardiMajorant_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (m : ℕ) (β : ℝ) (F : X → Fin n → ℂ) (z : X) :
    banachBernardiMajorant m β F z =
      ∑' s : ℕ, ‖homogeneousTerm F (m + s) z‖ / (β + ((m + s : ℕ) : ℝ)) := by rfl

/-- The scaled Bernardi majorant series
$(1 + \beta) \sum_{s=0}^\infty \frac{\|P_{m+s}(F)(z)\|_\infty}{\beta + m + s}$ incorporating the
normalization factor `1 + β` of the Bernardi integral operator. -/
noncomputable def banachBernardiScaledMajorant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (m : ℕ) (β : ℝ) (F : X → Fin n → ℂ) (z : X) : ℝ :=
  (1 + β) * banachBernardiMajorant m β F z

/-- Explicit formula for `banachBernardiScaledMajorant`. -/
theorem banachBernardiScaledMajorant_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (m : ℕ) (β : ℝ) (F : X → Fin n → ℂ) (z : X) :
    banachBernardiScaledMajorant m β F z = (1 + β) * banachBernardiMajorant m β F z := by rfl

section NormedDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For `1 ≤ m`, `banachBernardiMajorant m β F` vanishes at the origin `0 : X`. -/
theorem banachBernardiMajorant_zero_of_one_le {n m : ℕ} (hm : 1 ≤ m) (β : ℝ)
    (F : X → Fin n → ℂ) :
    banachBernardiMajorant m β F 0 = 0 := by
  rw [banachBernardiMajorant_def]
  have h0 : ∀ s : ℕ, ‖homogeneousTerm F (m + s) 0‖ / (β + ((m + s : ℕ) : ℝ)) = 0 := fun s ↦ by
    rw [homogeneousTerm_map_zero (by omega : 1 ≤ m + s), norm_zero, zero_div]
  simp only [h0, tsum_zero]

@[simp, grind =]
theorem banachBernardiMajorant_succ_zero {n : ℕ} (m : ℕ) (β : ℝ) (F : X → Fin n → ℂ) :
    banachBernardiMajorant (m + 1) β F 0 = 0 :=
  banachBernardiMajorant_zero_of_one_le (Nat.le_add_left 1 m) β F

@[simp, grind =]
theorem banachBernardiMajorant_zero_zero {n : ℕ} (β : ℝ) (F : X → Fin n → ℂ) :
    banachBernardiMajorant 0 β F 0 = ‖F 0‖ / β := by
  rw [banachBernardiMajorant_def, tsum_eq_single 0]
  · simp
  · intro s hs0
    rw [zero_add, homogeneousTerm_map_zero (Nat.pos_of_ne_zero hs0), norm_zero, zero_div]

@[simp, grind =]
theorem banachBernardiMajorant_zero_fun {n : ℕ} (m : ℕ) (β : ℝ) (z : X) :
    banachBernardiMajorant m β (0 : X → Fin n → ℂ) z = 0 := by
  rw [banachBernardiMajorant_def]
  have h0 : ∀ s : ℕ,
      ‖homogeneousTerm (0 : X → Fin n → ℂ) (m + s) z‖ / (β + ((m + s : ℕ) : ℝ)) = 0 := fun s ↦ by
    have hht : homogeneousTerm (0 : X → Fin n → ℂ) (m + s) z = 0 := by
      change homogeneousTerm (fun _ : X ↦ (0 : Fin n → ℂ)) (m + s) z = 0
      rw [← inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm
        (differentiableOn_const (0 : Fin n → ℂ)) univ_mem (m + s) z]
      simp
    rw [hht, norm_zero, zero_div]
  simp only [h0, tsum_zero]

@[simp, grind =]
theorem banachBernardiScaledMajorant_succ_zero {n : ℕ} (m : ℕ) (β : ℝ) (F : X → Fin n → ℂ) :
    banachBernardiScaledMajorant (m + 1) β F 0 = 0 := by
  rw [banachBernardiScaledMajorant_def, banachBernardiMajorant_succ_zero, mul_zero]

@[simp, grind =]
theorem banachBernardiScaledMajorant_zero_zero {n : ℕ} (β : ℝ) (F : X → Fin n → ℂ) :
    banachBernardiScaledMajorant 0 β F 0 = (1 + β) * (‖F 0‖ / β) := by
  rw [banachBernardiScaledMajorant_def, banachBernardiMajorant_zero_zero]

@[simp, grind =]
theorem banachBernardiScaledMajorant_zero_fun {n : ℕ} (m : ℕ) (β : ℝ) (z : X) :
    banachBernardiScaledMajorant m β (0 : X → Fin n → ℂ) z = 0 := by
  rw [banachBernardiScaledMajorant_def, banachBernardiMajorant_zero_fun, mul_zero]

/-- Nonnegativity of `banachBernardiMajorant m β F z` whenever `-(m : ℝ) < β`. -/
theorem banachBernardiMajorant_nonneg {n m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β)
    (F : X → Fin n → ℂ) (z : X) :
    0 ≤ banachBernardiMajorant m β F z := by
  rw [banachBernardiMajorant_def]
  refine tsum_nonneg fun s ↦ ?_
  have hden : 0 < β + ((m + s : ℕ) : ℝ) := by push_cast; linarith
  exact div_nonneg (norm_nonneg _) hden.le

/-- Nonnegativity of `banachBernardiScaledMajorant m β F z` for `-1 ≤ β` and
`-(m : ℝ) < β`. -/
theorem banachBernardiScaledMajorant_nonneg {n m : ℕ} {β : ℝ} (hβ₁ : -1 ≤ β) (hβ : -(m : ℝ) < β)
    (F : X → Fin n → ℂ) (z : X) :
    0 ≤ banachBernardiScaledMajorant m β F z := by
  rw [banachBernardiScaledMajorant_def]
  exact mul_nonneg (by linarith) (banachBernardiMajorant_nonneg hβ F z)

/-- Summability of the terms of `banachBernardiMajorant m β F z` at every point
`z ∈ Metric.ball (0 : X) 1` for `-(m : ℝ) < β` and `F` complex differentiable on
`Metric.ball (0 : X) 1`. -/
theorem summable_banachBernardiMajorant {n m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β)
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    Summable (fun s : ℕ ↦ ‖homogeneousTerm F (m + s) z‖ / (β + ((m + s : ℕ) : ℝ))) := by
  have hnorm_sum : Summable (fun s : ℕ ↦ ‖homogeneousTerm F s z‖) := by
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := {0}) fun s hs ↦ ?_
      have hs0 : s ≠ 0 := by simpa using hs
      rw [homogeneousTerm_map_zero (Nat.pos_of_ne_zero hs0), norm_zero]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      let q : ℝ := (‖z‖ + 1) / 2
      have hq_pos : 0 < q := by dsimp [q]; linarith
      have hzq : ‖z‖ < q := by dsimp [q]; linarith
      have hq_lt : q < 1 := by dsimp [q]; linarith
      let w : X := ((q / ‖z‖ : ℝ) : ℂ) • z
      have hw_mem : w ∈ Metric.ball (0 : X) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_real,
          Real.norm_of_nonneg (div_nonneg hq_pos.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
        exact hq_lt
      have hlim : Tendsto (fun s : ℕ ↦ ‖homogeneousTerm F s w‖) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using
          (hasSum_homogeneousTerm_on_ball zero_lt_one hF hw_mem).summable.tendsto_cofinite_zero.norm
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
      have hgeom : Summable (fun s : ℕ ↦ C * (‖z‖ / q) ^ s) :=
        (summable_geometric_of_lt_one (div_nonneg hz_pos.le hq_pos.le)
          ((div_lt_one hq_pos).mpr hzq)).mul_left C
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hgeom
      have hw_le : (q / ‖z‖) ^ s * ‖homogeneousTerm F s z‖ ≤ C := by
        have hc := mem_closedBall_zero_iff.mp (hC ⟨s, rfl⟩)
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_homogeneousTerm_smul, norm_real,
          Real.norm_of_nonneg (div_nonneg hq_pos.le hz_pos.le)] at hc
        exact hc
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hq_pos s)]
      have h1 : (q / ‖z‖) ^ s * ‖homogeneousTerm F s z‖ * ‖z‖ ^ s =
          ‖homogeneousTerm F s z‖ * q ^ s := by
        rw [div_pow]
        field_simp [hz_pos.ne']
      calc ‖homogeneousTerm F s z‖ * q ^ s
          = ((q / ‖z‖) ^ s * ‖homogeneousTerm F s z‖) * ‖z‖ ^ s := h1.symm
        _ ≤ C * ‖z‖ ^ s := mul_le_mul_of_nonneg_right hw_le (pow_nonneg hz_pos.le s)
  have hshift : Summable (fun s : ℕ ↦ ‖homogeneousTerm F (m + s) z‖) := by
    refine ((summable_nat_add_iff m).mpr hnorm_sum).congr fun s ↦ ?_
    rw [add_comm]
  have hβm : 0 < β + (m : ℝ) := by linarith
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_) (hshift.mul_left (1 / (β + (m : ℝ))))
  · have hden : 0 < β + ((m + s : ℕ) : ℝ) := by push_cast; linarith
    exact div_nonneg (norm_nonneg _) hden.le
  · have hden_ge : β + (m : ℝ) ≤ β + ((m + s : ℕ) : ℝ) := by push_cast; linarith
    calc ‖homogeneousTerm F (m + s) z‖ / (β + ((m + s : ℕ) : ℝ))
        ≤ ‖homogeneousTerm F (m + s) z‖ / (β + (m : ℝ)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hβm hden_ge
      _ = (1 / (β + (m : ℝ))) * ‖homogeneousTerm F (m + s) z‖ := by ring

/-- Equivalence between the shifted homogeneous Taylor expansion
`F z = ∑_{s=0}^∞ P_{m+s}(F)(z)` on `Metric.ball (0 : X) 1` and the vanishing of all homogeneous
Taylor terms of degree strictly less than `m`, for any complex Banach space `Y` and holomorphic
mapping `F : X → Y` on `Metric.ball (0 : X) 1`. -/
theorem hasSum_homogeneousTerm_add_iff_forall_lt_eq_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {F : X → Y} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (m : ℕ) :
    (∀ z ∈ Metric.ball (0 : X) 1,
      HasSum (fun s : ℕ ↦ homogeneousTerm F (m + s) z) (F z)) ↔
      ∀ j < m, ∀ w : X, homogeneousTerm F j w = 0 := by
  refine ⟨fun hsum j hj w ↦ ?_, fun hzero z hz ↦ ?_⟩
  · have hpoly_zero : ∀ z ∈ Metric.ball (0 : X) 1,
        ∑ i ∈ Finset.range m, homogeneousTerm F i z = 0 := by
      intro z hz
      have hfull := (hasSum_nat_add_iff' m).mpr (hasSum_homogeneousTerm_on_ball zero_lt_one hF hz)
      have hshift : HasSum (fun s : ℕ ↦ homogeneousTerm F (m + s) z)
          (F z - ∑ i ∈ Finset.range m, homogeneousTerm F i z) :=
        hfull.congr_fun fun s ↦ by rw [add_comm]
      have heq := (hsum z hz).unique hshift
      exact sub_eq_self.mp heq.symm
    let c : ℝ := (2 * (‖w‖ + 1))⁻¹
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let w' : X := (c : ℂ) • w
    let P : ℂ → Y := fun t ↦ ∑ i ∈ Finset.range m, t ^ i • homogeneousTerm F i w'
    have hP_ball : ∀ t ∈ Metric.ball (0 : ℂ) 1, P t = 0 := by
      intro t ht
      have htw' : t • w' ∈ Metric.ball (0 : X) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_smul, norm_real, Real.norm_of_nonneg hc_pos.le]
        have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
        have hcw : c * ‖w‖ < 1 := by
          dsimp [c]
          rw [inv_mul_lt_iff₀ (by positivity)]
          linarith [norm_nonneg w]
        nlinarith [norm_nonneg t, norm_nonneg w]
      have h0 := hpoly_zero (t • w') htw'
      simpa [P, homogeneousTerm_smul] using h0
    have hP_ev : P =ᶠ[𝓝 (0 : ℂ)] 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hP_ball
    have hderiv_zero : iteratedDeriv j P 0 = 0 := by
      rw [hP_ev.iteratedDeriv_eq]
      change iteratedDeriv j (fun _ : ℂ ↦ (0 : Y)) 0 = 0
      simp
    have hterm_smooth : ∀ i ∈ Finset.range m,
        ContDiffAt ℂ j (fun t : ℂ ↦ t ^ i • homogeneousTerm F i w') 0 := fun i _ ↦
      (contDiffAt_id.pow i).smul contDiffAt_const
    have hclm_deriv : ∀ (i : ℕ) (v : Y),
        iteratedDeriv j (fun t : ℂ ↦ t ^ i • v) 0 =
          (iteratedDeriv j (fun t : ℂ ↦ t ^ i) 0) • v := fun i v ↦ by
      let L : ℂ →L[ℂ] Y := (ContinuousLinearMap.id ℂ ℂ).smulRight v
      have hpow_c : ContDiffAt ℂ j (fun t : ℂ ↦ t ^ i) 0 := ContDiffAt.pow contDiffAt_id i
      have hcomp : (fun t : ℂ ↦ t ^ i • v) = L ∘ (fun t : ℂ ↦ t ^ i) := rfl
      rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
        L.iteratedFDeriv_comp_left hpow_c le_rfl,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ← iteratedDeriv_eq_iteratedFDeriv]
      rfl
    have hderiv_sum : iteratedDeriv j P 0 = (j.factorial : ℂ) • homogeneousTerm F j w' := by
      change iteratedDeriv j (fun t : ℂ ↦ ∑ i ∈ Finset.range m, t ^ i • homogeneousTerm F i w') 0 =
        (j.factorial : ℂ) • homogeneousTerm F j w'
      rw [iteratedDeriv_fun_sum hterm_smooth, Finset.sum_eq_single j]
      · rw [hclm_deriv, iteratedDeriv_fun_pow_zero]
        simp
      · intro i _ hij
        rw [hclm_deriv, iteratedDeriv_fun_pow_zero]
        simp [hij.symm]
      · intro hj_not_mem
        exact absurd (Finset.mem_range.mpr hj) hj_not_mem
    have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hw'_zero : homogeneousTerm F j w' = 0 :=
      (smul_eq_zero.mp (hderiv_sum.symm.trans hderiv_zero)).resolve_left hfac_ne
    rw [homogeneousTerm_smul] at hw'_zero
    have hcj_ne : ((c : ℂ) ^ j) ≠ 0 := pow_ne_zero j (ofReal_ne_zero.mpr hc_pos.ne')
    exact (smul_eq_zero.mp hw'_zero).resolve_left hcj_ne
  · have hfull := (hasSum_nat_add_iff' m).mpr (hasSum_homogeneousTerm_on_ball zero_lt_one hF hz)
    have hinit : ∑ i ∈ Finset.range m, homogeneousTerm F i z = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_range.mp hi) z
    rw [hinit, sub_zero] at hfull
    exact hfull.congr_fun fun s ↦ by rw [add_comm]

end NormedDomain

private lemma homogeneousTerm_pullback_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (l : X →L[ℂ] ℂ) (hl : ‖l‖ ≤ 1) (u : Fin n → ℂ) (s : ℕ) (w : X) (j : Fin n) :
    homogeneousTerm (fun (x : X) (i : Fin n) ↦ f (l x) * u i) s w j =
      taylorCoeffZero f s * (l w) ^ s * u j := by
  have hl_maps : Set.MapsTo l (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (l.le_opNorm x).trans_lt ((mul_le_of_le_one_left (norm_nonneg x) hl).trans_lt hx)
  have hF_diff : DifferentiableOn ℂ (fun (x : X) (i : Fin n) ↦ f (l x) * u i)
      (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun i ↦
      (hf.comp l.differentiable.differentiableOn hl_maps).mul (differentiableOn_const (u i))
  have hφ_diff : DifferentiableOn ℂ (fun x : X ↦ f (l x) * u j) (Metric.ball 0 1) :=
    (hf.comp l.differentiable.differentiableOn hl_maps).mul (differentiableOn_const (u j))
  rw [homogeneousTerm_pi_apply hF_diff (ball_mem_nhds 0 zero_lt_one) s w j,
    ← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hφ_diff
      (ball_mem_nhds 0 zero_lt_one) s w]
  have hray : (fun t : ℂ ↦ f (l (t • w)) * u j) = fun t : ℂ ↦ u j * f (t • l w) := by
    ext t
    rw [map_smul, mul_comm]
  have hf_ray := inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hf
    (ball_mem_nhds 0 zero_lt_one) s (l w)
  have hf_one := inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hf
    (ball_mem_nhds 0 zero_lt_one) s (1 : ℂ)
  have h1 : homogeneousTerm f s (l w) = (l w) ^ s * homogeneousTerm f s 1 := by
    simpa using homogeneousTerm_smul f s (l w) (1 : ℂ)
  have htc : homogeneousTerm f s 1 = taylorCoeffZero f s := by
    rw [← hf_one, taylorCoeffZero_def]
    simp [div_eq_inv_mul]
  rw [hray, iteratedDeriv_const_mul_field]
  calc (s.factorial : ℂ)⁻¹ * (u j * iteratedDeriv s (fun t : ℂ ↦ f (t • l w)) 0)
      = ((s.factorial : ℂ)⁻¹ * iteratedDeriv s (fun t : ℂ ↦ f (t • l w)) 0) * u j := by ring
    _ = homogeneousTerm f s (l w) * u j := by rw [hf_ray]
    _ = taylorCoeffZero f s * (l w) ^ s * u j := by rw [h1, htc]; ring

private lemma norm_pi_eq_of_forall_norm_eq {n : ℕ} [NeZero n] {v : Fin n → ℂ} {c : ℝ}
    (hv : ∀ j : Fin n, ‖v j‖ = c) :
    ‖v‖ = c := by
  have hc : 0 ≤ c := (hv 0) ▸ norm_nonneg (v 0)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hc).mpr fun j ↦ (hv j).le) ?_
  exact (hv 0) ▸ norm_le_pi_norm v (0 : Fin n)

/-- Specialization of `banachBernardiMajorant` to a scalar holomorphic disk function
replicated across `Fin n → ℂ` (`[NeZero n]`): its Banach Bernardi majorant at `z : ℂ` equals
`bernardiDiskMajorant m β f ‖z‖`. -/
theorem banachBernardiMajorant_const_coord_eq_bernardiDiskMajorant {n : ℕ} [NeZero n]
    (m : ℕ) (β : ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (z : ℂ) :
    banachBernardiMajorant m β (fun (w : ℂ) (_ : Fin n) ↦ f w) z =
      bernardiDiskMajorant m β f ‖z‖ := by
  have hid_norm : ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [banachBernardiMajorant_def, bernardiDiskMajorant_def]
  refine tsum_congr fun s ↦ ?_
  have hnorm : ‖homogeneousTerm (fun (w : ℂ) (_ : Fin n) ↦ f w) (m + s) z‖ =
      ‖taylorCoeffZero f (m + s)‖ * ‖z‖ ^ (m + s) := by
    refine norm_pi_eq_of_forall_norm_eq fun j ↦ ?_
    have hcoord := homogeneousTerm_pullback_coord hf (ContinuousLinearMap.id ℂ ℂ) hid_norm
      (fun _ : Fin n ↦ (1 : ℂ)) (m + s) z j
    simp only [ContinuousLinearMap.id_apply, mul_one] at hcoord
    rw [hcoord, norm_mul, norm_pow]
  rw [hnorm]
  ring

/-- One-dimensional specialization (`X = ℂ`, `n = 1`) identifying
`banachBernardiMajorant` with `bernardiDiskMajorant`. -/
theorem banachBernardiMajorant_fin_one_eq_bernardiDiskMajorant (m : ℕ) (β : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (z : ℂ) :
    banachBernardiMajorant m β (fun (w : ℂ) (_ : Fin 1) ↦ f w) z =
      bernardiDiskMajorant m β f ‖z‖ :=
  banachBernardiMajorant_const_coord_eq_bernardiDiskMajorant m β hf z

end BanachBernardiMajorant

/-! ### 3. Repaired sharp Banach–polydisc Bernardi Bohr theorem -/

section BanachBernardiTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma taylorCoeffZero_ray_coord {n : ℕ} {F : X → Fin n → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (z₀ : X) (j : Fin n) (k : ℕ) :
    taylorCoeffZero (fun t : ℂ ↦ F (t • z₀) j) k = homogeneousTerm F k z₀ j := by
  have hφ : DifferentiableOn ℂ (fun x : X ↦ F x j) (Metric.ball 0 1) :=
    differentiableOn_pi.mp hF j
  rw [homogeneousTerm_pi_apply hF (ball_mem_nhds 0 zero_lt_one) k z₀ j,
    ← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hφ
      (ball_mem_nhds 0 zero_lt_one) k z₀,
    taylorCoeffZero_def, div_eq_inv_mul]

/-- Homogeneous Wiener bound on the unit sphere: if `F : X → Fin n → ℂ` is holomorphic on
`Metric.ball (0 : X) 1`, maps `Metric.ball (0 : X) 1` into `closure (unitPolydisc n)`, vanishes to
order `m` at `0`, and satisfies coordinatewise norm equality
`‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖` at `z₀ ∈ Metric.sphere (0 : X) 1`, then
`‖homogeneousTerm F s z₀‖ ≤ 1 - ‖homogeneousTerm F m z₀‖ ^ 2` for every `s ≥ m + 1`. -/
theorem norm_homogeneousTerm_le_one_sub_sq_of_sphere {n m : ℕ} {F : X → Fin n → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (hzero : ∀ j < m, ∀ w : X, homogeneousTerm F j w = 0)
    {z₀ : X} (hz₀ : z₀ ∈ Metric.sphere (0 : X) 1)
    (hPm : ∀ j : Fin n, ‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖)
    {s : ℕ} (hs : m + 1 ≤ s) :
    ‖homogeneousTerm F s z₀‖ ≤ 1 - ‖homogeneousTerm F m z₀‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0s : homogeneousTerm F s z₀ = 0 := Subsingleton.elim _ _
    have h0m : homogeneousTerm F m z₀ = 0 := Subsingleton.elim _ _
    rw [h0s, h0m, norm_zero]
    norm_num
  · have hz₀_norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀
    have hray_schur : ∀ j : Fin n, IsDiskSchur (fun t : ℂ ↦ F (t • z₀) j) := fun j ↦ by
      have hray_maps : Set.MapsTo (fun t : ℂ ↦ t • z₀) (Metric.ball (0 : ℂ) 1)
          (Metric.ball (0 : X) 1) := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_smul, hz₀_norm, mul_one]
        exact mem_ball_zero_iff.mp ht
      refine isDiskSchur_iff.mpr ⟨?_, fun t ht ↦ ?_⟩
      · exact (ContinuousLinearMap.proj j).differentiable.comp_differentiableOn
          (hF.comp (differentiable_id.smul (differentiable_const z₀)).differentiableOn hray_maps)
      · exact mem_closure_unitPolydisc_iff_forall.mp (hmaps (hray_maps ht)) j
    have hcoord_le : ∀ j : Fin n,
        ‖homogeneousTerm F s z₀ j‖ ≤ 1 - ‖homogeneousTerm F m z₀‖ ^ 2 := by
      intro j
      have hj_zero : ∀ i < m, taylorCoeffZero (fun t : ℂ ↦ F (t • z₀) j) i = 0 := fun i hi ↦ by
        rw [taylorCoeffZero_ray_coord hF z₀ j i, hzero i hi z₀, Pi.zero_apply]
      obtain ⟨g, hg, htc⟩ := exists_isDiskSchur_taylorCoeffZero_add (hray_schur j) hj_zero
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      have hk1 : m + 1 + k = m + (k + 1) := by omega
      rw [hk1, ← taylorCoeffZero_ray_coord hF z₀ j (m + (k + 1)), ← htc (k + 1)]
      have hg0 : ‖taylorCoeffZero g 0‖ = ‖homogeneousTerm F m z₀‖ := by
        rw [htc 0, add_zero, taylorCoeffZero_ray_coord hF z₀ j m, hPm j]
      rw [← hg0]
      exact hg.norm_taylorCoeffZero_le (Nat.le_add_left 1 k)
    let j₀ : Fin n := ⟨0, hn_pos⟩
    have hrhs_nonneg : 0 ≤ 1 - ‖homogeneousTerm F m z₀‖ ^ 2 :=
      (norm_nonneg (homogeneousTerm F s z₀ j₀)).trans (hcoord_le j₀)
    exact (pi_norm_le_iff_of_nonneg hrhs_nonneg).mpr hcoord_le

/-- Sharp Banach–polydisc Bernardi Bohr inequality: for `β > -m`, any holomorphic mapping
`F : X → Fin n → ℂ` on `Metric.ball (0 : X) 1` into `closure (unitPolydisc n)` whose homogeneous
Taylor terms of degree `< m` vanish and whose degree-`m` homogeneous term satisfies
`‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖` for all `z₀ ∈ Metric.sphere (0 : X) 1`
and `j : Fin n` obeys `banachBernardiMajorant m β F z ≤ r ^ m / (m + β)` whenever `‖z‖ = r` and
`r ≤ bernardiBohrRadius m β`. -/
theorem banachBernardiMajorant_le {n m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β)
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (hzero : ∀ j < m, ∀ w : X, homogeneousTerm F j w = 0)
    (hPm : ∀ z₀ ∈ Metric.sphere (0 : X) 1, ∀ j : Fin n,
      ‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖)
    {z : X} {r : ℝ} (hz : ‖z‖ = r) (hr : r ≤ bernardiBohrRadius m β) :
    banachBernardiMajorant m β F z ≤ r ^ m / ((m : ℝ) + β) := by
  have hr_nonneg : 0 ≤ r := hz ▸ norm_nonneg z
  have hr_Icc : r ∈ Set.Icc (0 : ℝ) (bernardiBohrRadius m β) := ⟨hr_nonneg, hr⟩
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hr_nonneg, hr.trans_lt (bernardiBohrRadius_mem_Ioo hβ).2⟩
  by_cases hz0 : z = 0
  · subst hz0
    have hr0 : r = 0 := by simpa using hz.symm
    subst hr0
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [banachBernardiMajorant_zero_zero, pow_zero, Nat.cast_zero, zero_add]
      have hβ_pos : 0 < β := by simpa using hβ
      have hF0 : ‖F 0‖ ≤ 1 :=
        mem_closure_unitPolydisc_iff.mp (hmaps (mem_ball_self zero_lt_one))
      exact div_le_div_of_nonneg_right hF0 hβ_pos.le
    · rw [banachBernardiMajorant_zero_of_one_le hm_pos, zero_pow hm_pos.ne', zero_div]
  · have hr_pos : 0 < r := hz ▸ norm_pos_iff.mpr hz0
    let z₀ : X := ((r : ℂ)⁻¹) • z
    have hz₀_sphere : z₀ ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_real,
        Real.norm_of_nonneg hr_pos.le, hz, inv_mul_cancel₀ hr_pos.ne']
    have hz_eq : z = (r : ℂ) • z₀ :=
      (smul_inv_smul₀ (ofReal_ne_zero.mpr hr_pos.ne') z).symm
    have hz_ball : z ∈ Metric.ball (0 : X) 1 := by
      rw [mem_ball_zero_iff, hz]
      exact hr_Ico.2
    let x : ℝ := ‖homogeneousTerm F m z₀‖
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨norm_nonneg _, ?_⟩
      have hbound := norm_homogeneousTerm_le_of_norm_le zero_lt_one hF zero_le_one
        (fun w hw ↦ mem_closure_unitPolydisc_iff.mp (hmaps hw)) m z₀
      simpa [mem_sphere_zero_iff_norm.mp hz₀_sphere] using hbound
    have hsum_maj := summable_banachBernardiMajorant hβ hF hz_ball
    rw [banachBernardiMajorant_def, hsum_maj.tsum_eq_zero_add]
    have hlead : ‖homogeneousTerm F (m + 0) z‖ / (β + ((m + 0 : ℕ) : ℝ)) =
        x * r ^ m / (β + (m : ℝ)) := by
      rw [add_zero, hz_eq, norm_homogeneousTerm_smul, norm_real, Real.norm_of_nonneg hr_pos.le]
      dsimp [x]
      ring
    have htail_sum1 : Summable (fun k : ℕ ↦
        ‖homogeneousTerm F (m + (k + 1)) z‖ / (β + ((m + (k + 1) : ℕ) : ℝ))) :=
      (summable_nat_add_iff 1).mpr hsum_maj
    have htail_sum2 : Summable (fun k : ℕ ↦
        (1 - x ^ 2) * (r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)))) :=
      (summable_pow_div_bernardi_denom hβ hr_Ico).mul_left (1 - x ^ 2)
    have htail_le : (∑' k : ℕ,
        ‖homogeneousTerm F (m + (k + 1)) z‖ / (β + ((m + (k + 1) : ℕ) : ℝ))) ≤
        (1 - x ^ 2) * ∑' k : ℕ, r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_sum1 htail_sum2
      have hden : 0 < β + (m + k + 1 : ℕ) := by push_cast; linarith
      have hwiener := norm_homogeneousTerm_le_one_sub_sq_of_sphere hF hmaps hzero hz₀_sphere
        (hPm z₀ hz₀_sphere) (s := m + k + 1) (by omega)
      rw [← Nat.add_assoc, hz_eq, norm_homogeneousTerm_smul, norm_real,
        Real.norm_of_nonneg hr_pos.le]
      calc (r ^ (m + k + 1) * ‖homogeneousTerm F (m + k + 1) z₀‖) /
            (β + ((m + k + 1 : ℕ) : ℝ))
          ≤ (r ^ (m + k + 1) * (1 - x ^ 2)) / (β + ((m + k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwiener (pow_nonneg hr_pos.le _)) hden.le
        _ = (1 - x ^ 2) * (r ^ (m + k + 1) / (β + (m + k + 1 : ℕ))) := by ring
    rw [hlead]
    linarith [htail_le, bernardiQuadMajorant_le hβ hx_Icc hr_Icc]

/-- Scaled Banach–polydisc Bernardi Bohr inequality for `-1 ≤ β` and `-(m : ℝ) < β`: under the
hypotheses of `banachBernardiMajorant_le`,
`banachBernardiScaledMajorant m β F z ≤ (1 + β) * (r ^ m / (m + β))`. -/
theorem banachBernardiScaledMajorant_le {n m : ℕ} {β : ℝ} (hβ₁ : -1 ≤ β) (hβ : -(m : ℝ) < β)
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hmaps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)))
    (hzero : ∀ j < m, ∀ w : X, homogeneousTerm F j w = 0)
    (hPm : ∀ z₀ ∈ Metric.sphere (0 : X) 1, ∀ j : Fin n,
      ‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖)
    {z : X} {r : ℝ} (hz : ‖z‖ = r) (hr : r ≤ bernardiBohrRadius m β) :
    banachBernardiScaledMajorant m β F z ≤ (1 + β) * (r ^ m / ((m : ℝ) + β)) := by
  rw [banachBernardiScaledMajorant_def]
  exact mul_le_mul_of_nonneg_left
    (banachBernardiMajorant_le hβ hF hmaps hzero hPm hz hr) (by linarith)

/-- Sharpness of `bernardiBohrRadius` in the Banach–polydisc Bernardi Bohr inequality: on
every nontrivial complex normed space `X` with `n ≥ 1`, `β > -m`, and
`r ∈ (bernardiBohrRadius m β, 1)`, there exist a holomorphic mapping `F : X → Fin n → ℂ` on
`Metric.ball (0 : X) 1` into `closure (unitPolydisc n)` and a point `z : X` with `‖z‖ = r`
satisfying all hypotheses of `banachBernardiMajorant_le` while strictly exceeding
`r ^ m / (m + β)`. -/
theorem exists_banachBernardiMajorant_gt [Nontrivial X] {n : ℕ} [NeZero n] {m : ℕ} {β : ℝ}
    (hβ : -(m : ℝ) < β) {r : ℝ} (hr : r ∈ Set.Ioo (bernardiBohrRadius m β) 1) :
    ∃ (F : X → Fin n → ℂ) (z : X),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)) ∧
      (∀ j < m, ∀ w : X, homogeneousTerm F j w = 0) ∧
      (∀ z₀ ∈ Metric.sphere (0 : X) 1, ∀ j : Fin n,
        ‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖) ∧
      ‖z‖ = r ∧
      r ^ m / ((m : ℝ) + β) < banachBernardiMajorant m β F z := by
  have hr_pos : 0 < r := lt_trans (bernardiBohrRadius_mem_Ioo hβ).1 hr.1
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let v₀ : X := ((‖v‖ : ℂ)⁻¹) • v
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm.symm ▸ one_ne_zero)
  obtain ⟨l, hl⟩ := unitNormingSet_nonempty hv₀_ne
  obtain ⟨hl_apply, hl_norm⟩ := mem_unitNormingSet_iff.mp hl
  rw [hv₀_norm, ofReal_one] at hl_apply
  obtain ⟨f, hf_schur, hf_zero, hf_gt⟩ := exists_isDiskSchur_bernardiDiskMajorant_gt hβ hr
  let F : X → Fin n → ℂ := fun w _ ↦ f (l w)
  have hl_maps : Set.MapsTo l (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (norm_apply_le_of_mem_unitNormingSet hl w).trans_lt hw
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun _ ↦
      hf_schur.differentiableOn.comp l.differentiable.differentiableOn hl_maps
  have hF_maps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)) := fun w hw ↦
    mem_closure_unitPolydisc_iff_forall.mpr fun _ ↦ hf_schur.norm_le_one (hl_maps hw)
  have hF_coord : ∀ (s : ℕ) (w : X) (j : Fin n),
      homogeneousTerm F s w j = taylorCoeffZero f s * (l w) ^ s := fun s w j ↦ by
    simpa [F] using
      homogeneousTerm_pullback_coord hf_schur.differentiableOn l hl_norm.le
        (fun _ : Fin n ↦ (1 : ℂ)) s w j
  have hF_norm : ∀ (s : ℕ) (w : X),
      ‖homogeneousTerm F s w‖ = ‖taylorCoeffZero f s‖ * ‖l w‖ ^ s := fun s w ↦
    norm_pi_eq_of_forall_norm_eq fun j ↦ by rw [hF_coord, norm_mul, norm_pow]
  let z : X := (r : ℂ) • v₀
  have hz_norm : ‖z‖ = r := by
    rw [norm_smul, hv₀_norm, mul_one, norm_real, Real.norm_of_nonneg hr_pos.le]
  have hlz : ‖l z‖ = r := by
    rw [map_smul, hl_apply, smul_eq_mul, mul_one, norm_real, Real.norm_of_nonneg hr_pos.le]
  refine ⟨F, z, hF_diff, hF_maps, ?_, ?_, hz_norm, ?_⟩
  · intro j hj w
    ext i
    rw [Pi.zero_apply, hF_coord, hf_zero j hj, zero_mul]
  · intro z₀ _ j
    rw [hF_coord, hF_norm, norm_mul, norm_pow]
  · have heq : banachBernardiMajorant m β F z = bernardiDiskMajorant m β f r := by
      rw [banachBernardiMajorant_def, bernardiDiskMajorant_def]
      refine tsum_congr fun s ↦ ?_
      rw [hF_norm (m + s) z, hlz]
      ring
    rwa [heq]

end BanachBernardiTheorem

/-! ### 4. Sphere-constancy collapse and counterexamples to literal sharpness -/

section SphereConstancyCounterexamples

/-- On any complex normed space `X` of rank strictly greater than `1` with `n ≥ 1` and `m ≥ 1`, if
`F : X → Fin n → ℂ` is complex differentiable on `Metric.ball (0 : X) 1`, has constant
`‖homogeneousTerm F m ·‖` on `Metric.sphere (0 : X) 1`, and satisfies coordinatewise norm equality
`‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖` on `Metric.sphere (0 : X) 1`, then its
degree-`m` homogeneous Taylor term vanishes identically on `X`. -/
theorem homogeneousTerm_eq_zero_of_const_norm_on_sphere
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 1 < Module.rank ℂ X) {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {F : X → Fin n → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hconst : ∃ c : ℝ, ∀ z₀ ∈ Metric.sphere (0 : X) 1, ‖homogeneousTerm F m z₀‖ = c)
    (hPm : ∀ z₀ ∈ Metric.sphere (0 : X) 1, ∀ j : Fin n,
      ‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖) :
    ∀ w : X, homogeneousTerm F m w = 0 := by
  obtain ⟨c, hc⟩ := hconst
  obtain ⟨z₁, hz₁_sphere, hz₁_zero⟩ :=
    exists_mem_sphere_homogeneousTerm_eq_zero hm hX (fun x : X ↦ F x 0)
  have hc_zero : c = 0 := by
    rw [← hc z₁ hz₁_sphere, ← hPm z₁ hz₁_sphere 0,
      homogeneousTerm_pi_apply hF (ball_mem_nhds 0 zero_lt_one) m z₁ 0, hz₁_zero, norm_zero]
  intro w
  by_cases hw0 : w = 0
  · subst hw0
    exact homogeneousTerm_map_zero hm
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let z₀ : X := ((‖w‖ : ℂ)⁻¹) • w
    have hz₀_sphere : z₀ ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_real,
        Real.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hz₀_eq_zero : homogeneousTerm F m z₀ = 0 :=
      norm_eq_zero.mp ((hc z₀ hz₀_sphere).trans hc_zero)
    have hw_eq : w = (‖w‖ : ℂ) • z₀ :=
      (smul_inv_smul₀ (ofReal_ne_zero.mpr hw_pos.ne') w).symm
    rw [hw_eq, homogeneousTerm_smul, hz₀_eq_zero, smul_zero]

/-- Refutation of sharpness of `bernardiBohrRadius` under the additional sphere-constancy
assumption: whenever `1 < Module.rank ℂ X`, `n ≥ 1`, `m ≥ 1`, and `β > -m`, there exists a radius
`r₁ ∈ (bernardiBohrRadius m β, 1)` strictly exceeding `bernardiBohrRadius m β` such that every
holomorphic mapping `F : X → Fin n → ℂ` into `closure (unitPolydisc n)` with vanishing Taylor terms
below order `m`, constant `‖homogeneousTerm F m ·‖` on `Metric.sphere (0 : X) 1`, and coordinatewise
norm equality on `Metric.sphere (0 : X) 1` still satisfies
`banachBernardiMajorant m β F z ≤ r ^ m / (m + β)` for all `‖z‖ = r ≤ r₁`. -/
theorem exists_gt_bernardiBohrRadius_forall_const_sphere_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 1 < Module.rank ℂ X) {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ : -(m : ℝ) < β) :
    ∃ r₁ ∈ Set.Ioo (bernardiBohrRadius m β) 1,
      ∀ F : X → Fin n → ℂ,
        DifferentiableOn ℂ F (Metric.ball 0 1) →
        Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc n)) →
        (∀ j < m, ∀ w : X, homogeneousTerm F j w = 0) →
        (∃ c : ℝ, ∀ z₀ ∈ Metric.sphere (0 : X) 1, ‖homogeneousTerm F m z₀‖ = c) →
        (∀ z₀ ∈ Metric.sphere (0 : X) 1, ∀ j : Fin n,
          ‖homogeneousTerm F m z₀ j‖ = ‖homogeneousTerm F m z₀‖) →
        ∀ (z : X) (r : ℝ), ‖z‖ = r → r ≤ r₁ →
          banachBernardiMajorant m β F z ≤ r ^ m / ((m : ℝ) + β) := by
  obtain ⟨r₁, hr₁_mem, hr₁_le⟩ := exists_bernardi_zeroLead_gt hβ
  refine ⟨r₁, hr₁_mem, fun F hF hmaps _hzero hconst hPm z r hz hr ↦ ?_⟩
  have hPm_zero := homogeneousTerm_eq_zero_of_const_norm_on_sphere hX hm hF hconst hPm
  have hr_nonneg : 0 ≤ r := hz ▸ norm_nonneg z
  have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr_nonneg, hr.trans_lt hr₁_mem.2⟩
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr_Ico.2
  have hsum_maj := summable_banachBernardiMajorant hβ hF hz_ball
  rw [banachBernardiMajorant_def, hsum_maj.tsum_eq_zero_add]
  have hlead : ‖homogeneousTerm F (m + 0) z‖ / (β + ((m + 0 : ℕ) : ℝ)) = 0 := by
    rw [add_zero, hPm_zero z, norm_zero, zero_div]
  have htail_sum1 : Summable (fun k : ℕ ↦
      ‖homogeneousTerm F (m + (k + 1)) z‖ / (β + ((m + (k + 1) : ℕ) : ℝ))) :=
    (summable_nat_add_iff 1).mpr hsum_maj
  have htail_le : (∑' k : ℕ,
      ‖homogeneousTerm F (m + (k + 1)) z‖ / (β + ((m + (k + 1) : ℕ) : ℝ))) ≤
      ∑' k : ℕ, r ^ (m + k + 1) / (β + (m + k + 1 : ℕ)) := by
    refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_sum1
      (summable_pow_div_bernardi_denom hβ hr_Ico)
    have hden : 0 < β + (m + k + 1 : ℕ) := by push_cast; linarith
    have hcauchy := norm_homogeneousTerm_le_of_norm_le zero_lt_one hF zero_le_one
      (fun w hw ↦ mem_closure_unitPolydisc_iff.mp (hmaps hw)) (m + k + 1) z
    rw [hz, div_one, one_mul] at hcauchy
    rw [← Nat.add_assoc]
    exact div_le_div_of_nonneg_right hcauchy hden.le
  rw [hlead, zero_add]
  exact htail_le.trans (hr₁_le r ⟨hr_nonneg, hr⟩)

private lemma one_lt_rank_fin_two_complex : 1 < Module.rank ℂ (Fin 2 → ℂ) := by
  let e₀ : Fin 2 → ℂ := Pi.single 0 1
  let e₁ : Fin 2 → ℂ := Pi.single 1 1
  have hli : LinearIndependent ℂ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · have h0 := congr_arg (fun x : Fin 2 → ℂ ↦ x 0) hc
      simpa [Fin.sum_univ_two, e₀, e₁] using h0
    · have h1 := congr_arg (fun x : Fin 2 → ℂ ↦ x 1) hc
      simpa [Fin.sum_univ_two, e₀, e₁] using h1
  have hle : ((2 : ℕ) : Cardinal) ≤ Module.rank ℂ (Fin 2 → ℂ) :=
    (Module.le_rank_iff (R := ℂ) (M := Fin 2 → ℂ) (n := 2)).mpr ⟨![e₀, e₁], hli⟩
  exact lt_of_lt_of_le (by norm_num) hle

/-- Concrete two-dimensional counterexample on the Banach space `Fin 2 → ℂ` (`n = 2`, `m = 1`,
`β = 1`): `1 < Module.rank ℂ (Fin 2 → ℂ)` holds and there exists `r₁ ∈ (bernardiBohrRadius 1 1, 1)`
such that every mapping `F : (Fin 2 → ℂ) → Fin 2 → ℂ` satisfying the sphere-constancy hypothesis
along with the remaining hypotheses at `m = 1, β = 1` satisfies
`banachBernardiMajorant 1 1 F z ≤ r ^ 1 / (1 + 1)` for all `‖z‖ = r ≤ r₁`. -/
theorem counterexample_bernardi_const_sphere_fin2 :
    1 < Module.rank ℂ (Fin 2 → ℂ) ∧
    ∃ r₁ ∈ Set.Ioo (bernardiBohrRadius 1 1) 1,
      ∀ F : (Fin 2 → ℂ) → Fin 2 → ℂ,
        DifferentiableOn ℂ F (Metric.ball 0 1) →
        Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc 2)) →
        (∀ j < 1, ∀ w : Fin 2 → ℂ, homogeneousTerm F j w = 0) →
        (∃ c : ℝ, ∀ z₀ ∈ Metric.sphere (0 : Fin 2 → ℂ) 1, ‖homogeneousTerm F 1 z₀‖ = c) →
        (∀ z₀ ∈ Metric.sphere (0 : Fin 2 → ℂ) 1, ∀ j : Fin 2,
          ‖homogeneousTerm F 1 z₀ j‖ = ‖homogeneousTerm F 1 z₀‖) →
        ∀ (z : Fin 2 → ℂ) (r : ℝ), ‖z‖ = r → r ≤ r₁ →
          banachBernardiMajorant 1 1 F z ≤ r ^ 1 / ((1 : ℝ) + 1) := by
  refine ⟨one_lt_rank_fin_two_complex, ?_⟩
  simpa using exists_gt_bernardiBohrRadius_forall_const_sphere_le (n := 2) (m := 1) (β := 1)
    one_lt_rank_fin_two_complex (le_refl 1) (by norm_num)

private lemma not_const_sphere_bernardi_paper_witness
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 1 < Module.rank ℂ X) {n : ℕ} [NeZero n] {m : ℕ} (hm : 1 ≤ m)
    {z₀ : X} (hz₀ : z₀ ∈ Metric.sphere (0 : X) 1)
    {l : X →L[ℂ] ℂ} (hl : l ∈ unitNormingSet z₀)
    {u : Fin n → ℂ} (hu : ∀ j : Fin n, ‖u j‖ = 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ c : ℝ, ∀ w₀ ∈ Metric.sphere (0 : X) 1,
      ‖homogeneousTerm (fun (w : X) (j : Fin n) ↦
        (l w) ^ m * diskMoebiusSub lam (l w) * u j) m w₀‖ = c := by
  intro hconst
  have hz₀_norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀
  obtain ⟨hl_apply, hl_norm⟩ := mem_unitNormingSet_iff.mp hl
  rw [hz₀_norm, ofReal_one] at hl_apply
  have hlam_Ioo : lam ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hlam.1], hlam.2⟩
  let f : ℂ → ℂ := bernardiExtremalDisk m lam
  have hf_schur : IsDiskSchur f :=
    isDiskSchur_bernardiExtremalDisk m ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩
  let F : X → Fin n → ℂ := fun w j ↦ (l w) ^ m * diskMoebiusSub lam (l w) * u j
  have hl_maps : Set.MapsTo l (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (norm_apply_le_of_mem_unitNormingSet hl w).trans_lt hw
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun j ↦
      (hf_schur.differentiableOn.comp l.differentiable.differentiableOn hl_maps).mul
        (differentiableOn_const (u j))
  have hF_coord : ∀ (w : X) (j : Fin n), homogeneousTerm F m w j = (lam : ℂ) * (l w) ^ m * u j := by
    intro w j
    have hc := homogeneousTerm_pullback_coord hf_schur.differentiableOn l hl_norm.le u m w j
    have htc_m : taylorCoeffZero f m = (lam : ℂ) := by
      simp [f, taylorCoeffZero_bernardiExtremalDisk m hlam_Ioo m]
    simpa [F, f, bernardiExtremalDisk, htc_m] using hc
  have hPm : ∀ w₀ ∈ Metric.sphere (0 : X) 1, ∀ j : Fin n,
      ‖homogeneousTerm F m w₀ j‖ = ‖homogeneousTerm F m w₀‖ := by
    intro w₀ _ j
    have hj : ∀ i : Fin n, ‖homogeneousTerm F m w₀ i‖ = lam * ‖l w₀‖ ^ m := fun i ↦ by
      rw [hF_coord, norm_mul, norm_mul, hu i, mul_one, norm_pow, norm_real,
        Real.norm_of_nonneg hlam.1.le]
    rw [hj j, norm_pi_eq_of_forall_norm_eq hj]
  have hzero := homogeneousTerm_eq_zero_of_const_norm_on_sphere hX hm hF_diff hconst hPm z₀
  have h0_coord : homogeneousTerm F m z₀ 0 = 0 := by rw [hzero, Pi.zero_apply]
  have h0_norm : ‖homogeneousTerm F m z₀ 0‖ = lam := by
    rw [hF_coord z₀ 0, hl_apply, one_pow, mul_one, norm_mul, hu 0, mul_one, norm_real,
      Real.norm_of_nonneg hlam.1.le]
  rw [h0_coord, norm_zero] at h0_norm
  exact hlam.1.ne h0_norm

/-- On `Fin 2 → ℂ` at `m = 1`, for any unit vector `z₀ ∈ Metric.sphere (0 : Fin 2 → ℂ) 1`, unit
norming functional `l ∈ unitNormingSet z₀`, unimodular vector `u : Fin 2 → ℂ` (`∀ j, ‖u j‖ = 1`),
and parameter `lam ∈ (0, 1)`, the extremal pullback mapping
`F₂(w) := fun j ↦ l w * diskMoebiusSub lam (l w) * u j` does not have constant
`‖homogeneousTerm F₂ 1 ·‖` on `Metric.sphere (0 : Fin 2 → ℂ) 1`. -/
theorem not_const_sphere_bernardi_paper_witness_fin2
    {z₀ : Fin 2 → ℂ} (hz₀ : z₀ ∈ Metric.sphere (0 : Fin 2 → ℂ) 1)
    {l : (Fin 2 → ℂ) →L[ℂ] ℂ} (hl : l ∈ unitNormingSet z₀)
    {u : Fin 2 → ℂ} (hu : ∀ j : Fin 2, ‖u j‖ = 1)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ c : ℝ, ∀ w₀ ∈ Metric.sphere (0 : Fin 2 → ℂ) 1,
      ‖homogeneousTerm (fun (w : Fin 2 → ℂ) (j : Fin 2) ↦
        l w * diskMoebiusSub lam (l w) * u j) 1 w₀‖ = c := by
  simpa only [pow_one] using
    not_const_sphere_bernardi_paper_witness one_lt_rank_fin_two_complex (le_refl 1) hz₀ hl hu hlam

end SphereConstancyCounterexamples

/-! ### 5. Infinite-dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ non-vacuity witness -/

section InfiniteDimHilbertWitness

/-- Explicit infinite-dimensional Hilbert-space witness on `lp (fun _ : ℕ ↦ ℂ) 2` (`n = 2`,
`m = 2`, `β = 1`): `lp (fun _ : ℕ ↦ ℂ) 2` has complex rank strictly greater than `1`, and there
exists a holomorphic mapping `F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ` on `Metric.ball 0 1` into
`closure (unitPolydisc 2)` with vanishing homogeneous Taylor terms of order `< 2`, nonvanishing
homogeneous Taylor terms of every order `s ≥ 2`, coordinatewise norm equality for `P_2` across the
unit sphere, non-constancy of `‖P_2(·)‖` on the unit sphere, and the Bernardi Bohr bound on
`‖z‖ ≤ bernardiBohrRadius 2 1`. -/
theorem exists_infiniteDim_hilbert_bernardi_witness :
    1 < Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ∃ F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ,
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc 2)) ∧
      (∀ j < 2, ∀ w : lp (fun _ : ℕ ↦ ℂ) 2, homogeneousTerm F j w = 0) ∧
      homogeneousTerm F 2 ≠ 0 ∧
      (∀ s ≥ 2, homogeneousTerm F s ≠ 0) ∧
      (∀ z₀ ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1, ∀ j : Fin 2,
        ‖homogeneousTerm F 2 z₀ j‖ = ‖homogeneousTerm F 2 z₀‖) ∧
      (¬ ∃ c : ℝ, ∀ z₀ ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1,
        ‖homogeneousTerm F 2 z₀‖ = c) ∧
      ∀ z : lp (fun _ : ℕ ↦ ℂ) 2, ‖z‖ ≤ bernardiBohrRadius 2 1 →
        banachBernardiMajorant 2 1 F z ≤ ‖z‖ ^ 2 / ((2 : ℝ) + 1) := by
  refine ⟨one_lt_rank_lp_two_nat, ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_sphere : e₀ ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 :=
    mem_sphere_zero_iff_norm.mpr he₀_norm
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm.symm ▸ one_ne_zero)
  obtain ⟨l, hl⟩ := unitNormingSet_nonempty he₀_ne
  obtain ⟨hl_apply, hl_norm⟩ := mem_unitNormingSet_iff.mp hl
  rw [he₀_norm, ofReal_one] at hl_apply
  let u : Fin 2 → ℂ := ![1, Complex.I]
  have hu : ∀ j : Fin 2, ‖u j‖ = 1 := fun j ↦ by
    fin_cases j <;> simp [u]
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlam_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let f : ℂ → ℂ := bernardiExtremalDisk 2 (1 / 2)
  have hf_schur : IsDiskSchur f :=
    isDiskSchur_bernardiExtremalDisk 2 ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩
  let F : lp (fun _ : ℕ ↦ ℂ) 2 → Fin 2 → ℂ :=
    fun w j ↦ (l w) ^ 2 * diskMoebiusSub (1 / 2) (l w) * u j
  have hl_maps : Set.MapsTo l (Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (norm_apply_le_of_mem_unitNormingSet hl w).trans_lt hw
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun j ↦
      (hf_schur.differentiableOn.comp l.differentiable.differentiableOn hl_maps).mul
        (differentiableOn_const (u j))
  have hF_maps : Set.MapsTo F (Metric.ball 0 1) (closure (unitPolydisc 2)) := fun w hw ↦
    mem_closure_unitPolydisc_iff_forall.mpr fun j ↦ by
      dsimp [F]
      rw [norm_mul, hu j, mul_one]
      exact hf_schur.norm_le_one (hl_maps hw)
  have hF_coord : ∀ (s : ℕ) (w : lp (fun _ : ℕ ↦ ℂ) 2) (j : Fin 2),
      homogeneousTerm F s w j = taylorCoeffZero f s * (l w) ^ s * u j := fun s w j ↦
    homogeneousTerm_pullback_coord hf_schur.differentiableOn l hl_norm.le u s w j
  have hF_zero : ∀ j < 2, ∀ w : lp (fun _ : ℕ ↦ ℂ) 2, homogeneousTerm F j w = 0 := by
    intro j hj w
    ext i
    rw [Pi.zero_apply, hF_coord, taylorCoeffZero_bernardiExtremalDisk 2 hlam_Ioo j]
    simp [hj]
  have hF_ne : ∀ s ≥ 2, homogeneousTerm F s ≠ 0 := by
    intro s hs h0
    have heval : homogeneousTerm F s e₀ 0 = 0 := by rw [h0]; rfl
    rw [hF_coord s e₀ 0, hl_apply, one_pow, mul_one] at heval
    have hu0 : u 0 = 1 := rfl
    rw [hu0, mul_one] at heval
    have htc := taylorCoeffZero_bernardiExtremalDisk 2 hlam_Ioo s
    change taylorCoeffZero f s = _ at htc
    rw [htc] at heval
    have hnotlt : ¬ (s < 2) := by omega
    simp only [hnotlt, ↓reduceIte] at heval
    by_cases hs2 : s = 2
    · simp only [hs2, ↓reduceIte] at heval
      norm_num at heval
    · simp only [hs2, ↓reduceIte] at heval
      have hne1 : -((1 - (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by norm_num
      have hne2 : ((1 / 2 : ℝ) : ℂ) ^ (s - 2 - 1) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      exact mul_ne_zero hne1 hne2 heval
  have hPm : ∀ z₀ ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1, ∀ j : Fin 2,
      ‖homogeneousTerm F 2 z₀ j‖ = ‖homogeneousTerm F 2 z₀‖ := by
    intro z₀ _ j
    have hj : ∀ i : Fin 2, ‖homogeneousTerm F 2 z₀ i‖ = ‖taylorCoeffZero f 2‖ * ‖l z₀‖ ^ 2 :=
      fun i ↦ by rw [hF_coord, norm_mul, norm_mul, hu i, mul_one, norm_pow]
    rw [hj j, norm_pi_eq_of_forall_norm_eq hj]
  refine ⟨F, hF_diff, hF_maps, hF_zero, hF_ne 2 (le_refl 2), hF_ne, hPm,
    not_const_sphere_bernardi_paper_witness one_lt_rank_lp_two_nat (by omega) he₀_sphere hl hu
      hlam,
    fun z hz ↦ banachBernardiMajorant_le (by norm_num) hF_diff hF_maps hF_zero hPm rfl hz⟩

end InfiniteDimHilbertWitness

end Papers.arxiv_2603_16369

