/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen-Cung, Binh T. Nguyen,
   "Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices", arXiv:2608.29823 (v1),
   https://arxiv.org/abs/2608.29823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29823.Hankel

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Rank- and Inertia-Sensitive Coefficient Bound for Hankel Operators

Formalizes the second half of Section 3 of `arXiv:2608.29823v1`
(*Inertia-Sensitive Kreiss Bounds for $J$-Selfadjoint Matrices*), establishing the trace
identity (`\eqref{eq:hankel-trace}`) and the rank- and inertia-sensitive Hankel coefficient
estimate:
for a finite-rank selfadjoint Hankel operator $H = [b_{i+j}]_{i,j \ge 0}$ on
$\ell^2(\mathbb{N}_0)$ whose generating function $F(w) = \sum_{m \ge 0} b_m w^m$ extends
continuously to $\overline{\mathbb{D}}$,
$$
(k+1)|b_k| \le \min\{\mathrm{rank}(H), 2\kappa_-(H)+1, 2\kappa_+(H)+1\}
\max_{|w|=1} |F(w)|.
$$

## Main declarations

- `Papers.arxiv_2608_29823.hankel_trace_eq`: boundary trace identity
  $\sum_{j \ge 0} b_{2j} = (F(1) + F(-1)) / 2$ (`\eqref{eq:hankel-trace}`).
- `Papers.arxiv_2608_29823.negEigenCount_eq_card_neg_eigenvalues` and
  `Papers.arxiv_2608_29823.posEigenCount_eq_card_pos_eigenvalues`: spectral characterization of
  $\kappa_-(H)$ and $\kappa_+(H)$ for finite-rank selfadjoint operators.
- `Papers.arxiv_2608_29823.hankel_effective_coeff_bound`: Lemma .
- `Papers.arxiv_2608_29823.hankel_effective_nonvacuity_witness`: unconditional non-degenerate
  rank-$1$ witness instantiating `hankel_effective_coeff_bound`.

## Source correspondence

- `main.tex` (`arXiv:2608.29823v1`):
  - : `hankel_trace_eq`.
  - : `hankel_effective_coeff_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Real
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2608_29823

/-! ### Part 1: Finite-Rank Selfadjoint Spectral Representation -/

private lemma range_finiteDimensional_of_hankelRank {H : Ell2 →L[ℂ] Ell2}
    (hrank : hankelRank H ≠ 0 ∨ LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2) = ⊥) :
    FiniteDimensional ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)) := by
  rcases hrank with hne | hbot
  · rw [hankelRank_def] at hne
    exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)
  · rw [hbot]
    infer_instance

private lemma exists_spectral_decomp {H : Ell2 →L[ℂ] Ell2}
    (hfin : FiniteDimensional ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)))
    (hsa : IsSelfAdjoint H) :
    ∃ (r : ℕ) (v : Fin r → Ell2) (lam : Fin r → ℝ),
      r = hankelRank H ∧
      Orthonormal ℂ v ∧
      (∀ i : Fin r, H (v i) = (lam i : ℂ) • v i) ∧
      (∀ x : Ell2, H x = ∑ i : Fin r, ((lam i : ℂ) * ⟪v i, x⟫_ℂ) • v i) := by
  let K : Submodule ℂ Ell2 := LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)
  have hsym : (H : Ell2 →ₗ[ℂ] Ell2).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have hinv : ∀ u ∈ K, (H : Ell2 →ₗ[ℂ] Ell2) u ∈ K := fun u _ ↦ LinearMap.mem_range_self _ u
  let T : K →ₗ[ℂ] K := (H : Ell2 →ₗ[ℂ] Ell2).restrict hinv
  have hTsym : T.IsSymmetric := hsym.restrict_invariant hinv
  set r := Module.finrank ℂ K
  have hr_eq : r = hankelRank H := by rw [hankelRank_def]
  let b := hTsym.eigenvectorBasis (n := r) rfl
  let lam : Fin r → ℝ := hTsym.eigenvalues rfl
  let v : Fin r → Ell2 := fun i ↦ (b i : Ell2)
  refine ⟨r, v, lam, hr_eq, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have hij := orthonormal_iff_ite.mp b.orthonormal i j
    simpa [v, Submodule.coe_inner] using hij
  · intro i
    have hbi : T (b i) = (lam i : ℂ) • b i := hTsym.apply_eigenvectorBasis rfl i
    exact congrArg (Subtype.val : K → Ell2) hbi
  · intro x
    let y : K := ⟨H x, LinearMap.mem_range_self _ x⟩
    have hy_repr : ∑ i : Fin r, ⟪b i, y⟫_ℂ • b i = y := b.sum_repr' y
    have hy_val : H x = ∑ i : Fin r, ⟪b i, y⟫_ℂ • v i := by
      have h1 := congrArg (Subtype.val : K → Ell2) hy_repr
      simpa [y, v] using h1.symm
    rw [hy_val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner_i : ⟪b i, y⟫_ℂ = (lam i : ℂ) * ⟪v i, x⟫_ℂ := by
      have h1 : ⟪b i, y⟫_ℂ = ⟪v i, (H : Ell2 →ₗ[ℂ] Ell2) x⟫_ℂ := rfl
      rw [h1, ← hsym (v i) x]
      have hvi : (H : Ell2 →ₗ[ℂ] Ell2) (v i) = (lam i : ℂ) • v i :=
        congrArg (Subtype.val : K → Ell2) (hTsym.apply_eigenvectorBasis rfl i)
      rw [hvi, inner_smul_left]
      simp [Complex.conj_ofReal]
    exact congrArg (· • v i) hinner_i

private lemma summable_hankelSeq_mul_pow_aux (H : Ell2 →L[ℂ] Ell2) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℕ ↦ hankelSeq H m * w ^ m) :=
  (summable_hankelSeq_mul_pow H hw).of_norm

private lemma circleMaxNorm_nonneg {F : ℂ → ℂ} : 0 ≤ circleMaxNorm F :=
  Real.sSup_nonneg' ⟨‖F 1‖, ⟨1, by simp, rfl⟩, norm_nonneg _⟩

private lemma norm_le_circleMaxNorm {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F (closedBall 0 1)) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    ‖F w‖ ≤ circleMaxNorm F := by
  have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖F z‖) (sphere (0 : ℂ) 1) :=
    continuous_norm.comp_continuousOn (hF_cont.mono sphere_subset_closedBall)
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖F z‖) '' sphere (0 : ℂ) 1) :=
    (hcomp.image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨w, hw, rfl⟩

private lemma tsum_inner_basis_sq_eq_norm_sq (w : Ell2) :
    HasSum (fun j : ℕ ↦ ‖⟪stdBasis j, w⟫_ℂ‖ ^ 2) (‖w‖ ^ 2) := by
  have hs := lp.hasSum_norm (p := 2) (by norm_num) w
  have hs2 : HasSum (fun j : ℕ ↦ ‖w j‖ ^ 2) (‖w‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat] using hs
  refine hs2.congr_fun fun j ↦ ?_
  rw [inner_stdBasis_left]

private lemma summable_inner_basis_prod (u w : Ell2) :
    Summable (fun j : ℕ ↦ ⟪u, stdBasis j⟫_ℂ * ⟪stdBasis j, w⟫_ℂ) := by
  refine Summable.of_norm_bounded_eventually
    (g := fun j : ℕ ↦ (‖⟪stdBasis j, u⟫_ℂ‖ ^ 2 + ‖⟪stdBasis j, w⟫_ℂ‖ ^ 2) / 2)
    (((tsum_inner_basis_sq_eq_norm_sq u).summable.add
      (tsum_inner_basis_sq_eq_norm_sq w).summable).div_const 2) ?_
  refine Filter.Eventually.of_forall fun j ↦ ?_
  rw [norm_mul, inner_stdBasis_right, norm_star, ← inner_stdBasis_left]
  linarith [sq_nonneg (‖⟪stdBasis j, u⟫_ℂ‖ - ‖⟪stdBasis j, w⟫_ℂ‖)]

private lemma tsum_inner_basis_prod_eq (u w : Ell2) :
    ∑' j : ℕ, ⟪u, stdBasis j⟫_ℂ * ⟪stdBasis j, w⟫_ℂ = ⟪u, w⟫_ℂ := by
  have hs : HasSum (fun j : ℕ ↦ w j • stdBasis j) w := by
    have h1 := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top w
    refine h1.congr_fun fun j ↦ ?_
    rw [stdBasis_def, ← lp.single_smul, smul_eq_mul, mul_one]
  have hcont : Continuous fun z : Ell2 ↦ ⟪u, z⟫_ℂ := continuous_const.inner continuous_id
  have hlim := (hcont.continuousAt.tendsto.comp hs.tendsto_sum_nat)
  dsimp only [Function.comp_def] at hlim
  have hsum_fn : (fun n : ℕ ↦ ⟪u, ∑ j ∈ Finset.range n, w j • stdBasis j⟫_ℂ) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range n, ⟪u, stdBasis j⟫_ℂ * ⟪stdBasis j, w⟫_ℂ := by
    ext n
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_stdBasis_left, mul_comm]
  rw [hsum_fn] at hlim
  exact tendsto_nhds_unique (summable_inner_basis_prod u w).hasSum.tendsto_sum_nat hlim

/-! ### Part 2: Trace Identity and Eigenvalue Sum Bounds -/

private lemma hankel_diag_tsum_eq_sum_eigenvalues {H : Ell2 →L[ℂ] Ell2}
    (hH : IsHankelOperator H) {r : ℕ} {v : Fin r → Ell2} {lam : Fin r → ℝ}
    (horth : Orthonormal ℂ v)
    (hdecomp : ∀ x : Ell2, H x = ∑ i : Fin r, ((lam i : ℂ) * ⟪v i, x⟫_ℂ) • v i) :
    Summable (fun j : ℕ ↦ ‖hankelSeq H (2 * j)‖) ∧
      ∑' j : ℕ, hankelSeq H (2 * j) = ∑ i : Fin r, (lam i : ℂ) := by
  have hseq := (isHankelOperator_iff_hankelSeq H).mp hH
  have hterm : ∀ j : ℕ, hankelSeq H (2 * j) =
      ∑ i : Fin r, (lam i : ℂ) * (⟪v i, stdBasis j⟫_ℂ * ⟪stdBasis j, v i⟫_ℂ) := by
    intro j
    have hj : hankelSeq H (2 * j) = ⟪stdBasis j, H (stdBasis j)⟫_ℂ := by
      rw [hseq j j, two_mul]
    rw [hj, hdecomp (stdBasis j), inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]
    ring
  have hsumm_i : ∀ i : Fin r,
      Summable (fun j : ℕ ↦ ‖(lam i : ℂ) * (⟪v i, stdBasis j⟫_ℂ * ⟪stdBasis j, v i⟫_ℂ)‖) := by
    intro i
    have hs := (summable_inner_basis_prod (v i) (v i)).norm.mul_left ‖(lam i : ℂ)‖
    refine hs.congr fun j ↦ ?_
    rw [← norm_mul]
  have hsumm_norm : Summable (fun j : ℕ ↦ ‖hankelSeq H (2 * j)‖) := by
    refine Summable.of_norm_bounded (summable_sum (s := Finset.univ) fun i _ ↦ hsumm_i i) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_norm, hterm j]
    exact (norm_sum_le _ _).trans (by simp)
  have htsum_eq : ∑' j : ℕ, hankelSeq H (2 * j) = ∑ i : Fin r, (lam i : ℂ) := by
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum fun i _ ↦
      (summable_inner_basis_prod (v i) (v i)).mul_left (lam i : ℂ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tsum_mul_left, tsum_inner_basis_prod_eq (v i) (v i)]
    have hnorm1 : ⟪v i, v i⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, horth.1 i]
      norm_num
    rw [hnorm1, mul_one]
  exact ⟨hsumm_norm, htsum_eq⟩

private lemma hankelGenFun_even_sum {H : Ell2 →L[ℂ] Ell2} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (hankelGenFun H (r : ℂ) + hankelGenFun H (-(r : ℂ))) / 2 =
      ∑' j : ℕ, hankelSeq H (2 * j) * ((r : ℂ) ^ 2) ^ j := by
  have habs_r : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have habs_nr : ‖(-(r : ℂ))‖ < 1 := by simpa using habs_r
  have hs1 := summable_hankelSeq_mul_pow_aux H habs_r
  have hs2 := summable_hankelSeq_mul_pow_aux H habs_nr
  have hsum_add := hs1.add hs2
  rw [hankelGenFun_def, hankelGenFun_def, ← hs1.tsum_add hs2]
  have hpair : ∀ j : ℕ,
      (hankelSeq H (2 * j) * (r : ℂ) ^ (2 * j) + hankelSeq H (2 * j) * (-(r : ℂ)) ^ (2 * j)) +
        (hankelSeq H (2 * j + 1) * (r : ℂ) ^ (2 * j + 1) +
          hankelSeq H (2 * j + 1) * (-(r : ℂ)) ^ (2 * j + 1)) =
      2 * (hankelSeq H (2 * j) * ((r : ℂ) ^ 2) ^ j) := by
    intro j
    have heven : (-(r : ℂ)) ^ (2 * j) = (r : ℂ) ^ (2 * j) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    have hodd : (-(r : ℂ)) ^ (2 * j + 1) = -((r : ℂ) ^ (2 * j + 1)) := by
      rw [pow_succ, heven]
      ring
    rw [heven, hodd, pow_mul]
    ring
  have h_even : Summable (fun j : ℕ ↦ hankelSeq H (2 * j) * (r : ℂ) ^ (2 * j) +
      hankelSeq H (2 * j) * (-(r : ℂ)) ^ (2 * j)) :=
    hsum_add.comp_injective fun a b h ↦ by omega
  have h_odd : Summable (fun j : ℕ ↦ hankelSeq H (2 * j + 1) * (r : ℂ) ^ (2 * j + 1) +
      hankelSeq H (2 * j + 1) * (-(r : ℂ)) ^ (2 * j + 1)) :=
    hsum_add.comp_injective fun a b h ↦ by omega
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ b ∈ Finset.range (2 * N),
      (hankelSeq H b * (r : ℂ) ^ b + hankelSeq H b * (-(r : ℂ)) ^ b)) atTop
      (𝓝 (∑' b : ℕ, (hankelSeq H b * (r : ℂ) ^ b + hankelSeq H b * (-(r : ℂ)) ^ b))) := by
    have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    exact hsum_add.hasSum.tendsto_sum_nat.comp hmul2
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      2 * (hankelSeq H (2 * j) * ((r : ℂ) ^ 2) ^ j)) atTop
      (𝓝 (∑' j : ℕ, 2 * (hankelSeq H (2 * j) * ((r : ℂ) ^ 2) ^ j))) := by
    have hs_pair : Summable (fun j : ℕ ↦ 2 * (hankelSeq H (2 * j) * ((r : ℂ) ^ 2) ^ j)) := by
      simpa only [hpair] using h_even.add h_odd
    exact hs_pair.hasSum.tendsto_sum_nat
  have hpart : (fun N : ℕ ↦ ∑ b ∈ Finset.range (2 * N),
      (hankelSeq H b * (r : ℂ) ^ b + hankelSeq H b * (-(r : ℂ)) ^ b)) =
      fun N : ℕ ↦ ∑ j ∈ Finset.range N, 2 * (hankelSeq H (2 * j) * ((r : ℂ) ^ 2) ^ j) := by
    ext N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        ← hpair N]
      ring
  rw [hpart] at hlim1
  rw [tendsto_nhds_unique hlim1 hlim2, tsum_mul_left]
  ring

/-- Boundary trace identity (`\eqref{eq:hankel-trace}`):
for a finite-rank selfadjoint Hankel operator $H = [b_{i+j}]_{i,j \ge 0}$ whose generating
function $F(w) = \sum_{m \ge 0} b_m w^m$ extends continuously to $\overline{\mathbb{D}}$,
$\sum_{j \ge 0} b_{2j} = (F(1) + F(-1)) / 2$. -/
theorem hankel_trace_eq {H : Ell2 →L[ℂ] Ell2} {F : ℂ → ℂ}
    (hH : IsHankelOperator H) (hsa : IsSelfAdjoint H)
    (hfin : FiniteDimensional ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)))
    (hF_cont : ContinuousOn F (closedBall 0 1))
    (hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H w) :
    ∑' j : ℕ, hankelSeq H (2 * j) = (F 1 + F (-1)) / 2 := by
  obtain ⟨r, v, lam, _, horth, _, hdecomp⟩ := exists_spectral_decomp hfin hsa
  obtain ⟨hsumm_even, _⟩ := hankel_diag_tsum_eq_sum_eigenvalues hH horth hdecomp
  have hlhs : Tendsto (fun t : ℝ ↦ (F (t : ℂ) + F (-(t : ℂ))) / 2) (𝓝[<] (1 : ℝ))
      (𝓝 ((F 1 + F (-1)) / 2)) := by
    have h1 : ContinuousWithinAt F (closedBall 0 1) 1 := hF_cont 1 (by simp)
    have h2 : ContinuousWithinAt F (closedBall 0 1) (-1) := hF_cont (-1) (by simp)
    have hmap1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ ↦ (t : ℂ) := Complex.continuous_ofReal
        simpa using (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
        simp [Complex.norm_real, Real.norm_of_nonneg ht0.le, ht1.le]
    have hmap2 : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[closedBall (0 : ℂ) 1] (-1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ ↦ -(t : ℂ) := Complex.continuous_ofReal.neg
        simpa using (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
        simp [Complex.norm_real, Real.norm_of_nonneg ht0.le, ht1.le]
    exact ((h1.tendsto.comp hmap1).add (h2.tendsto.comp hmap2)).div_const 2
  have hrhs : Tendsto (fun t : ℝ ↦ ∑' j : ℕ, hankelSeq H (2 * j) * ((t : ℂ) ^ 2) ^ j)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑' j : ℕ, hankelSeq H (2 * j))) := by
    refine tendsto_tsum_of_dominated_convergence hsumm_even (fun j ↦ ?_) ?_
    · have hc : Continuous fun t : ℝ ↦ hankelSeq H (2 * j) * ((t : ℂ) ^ 2) ^ j := by fun_prop
      simpa using (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩ j
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hpow : (t ^ 2) ^ j ≤ 1 := pow_le_one₀ (sq_nonneg t) (by nlinarith)
      exact mul_le_of_le_one_right (norm_nonneg _) hpow
  have heq : (fun t : ℝ ↦ (F (t : ℂ) + F (-(t : ℂ))) / 2) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun t : ℝ ↦ ∑' j : ℕ, hankelSeq H (2 * j) * ((t : ℂ) ^ 2) ^ j) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      simp [Complex.norm_real, Real.norm_of_nonneg ht0.le, ht1]
    have hnt_ball : -(t : ℂ) ∈ ball (0 : ℂ) 1 := by
      simp [Complex.norm_real, Real.norm_of_nonneg ht0.le, ht1]
    rw [hF_eq (t : ℂ) ht_ball, hF_eq (-(t : ℂ)) hnt_ball, hankelGenFun_even_sum ht0 ht1]
  exact (tendsto_nhds_unique (hlhs.congr' heq) hrhs).symm

/-! ### Part 3: Trace-Norm Bounds and Effective Coefficient Estimate -/

private lemma card_neg_eigenvalues_le_negEigenCount {H : Ell2 →L[ℂ] Ell2}
    {r : ℕ} {v : Fin r → Ell2} {lam : Fin r → ℝ}
    (horth : Orthonormal ℂ v)
    (hdecomp : ∀ x : Ell2, H x = ∑ i : Fin r, ((lam i : ℂ) * ⟪v i, x⟫_ℂ) • v i) :
    (Finset.univ.filter fun i : Fin r ↦ lam i < 0).card ≤ negEigenCount H := by
  let Sneg : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ lam i < 0
  let L : Submodule ℂ Ell2 := Submodule.span ℂ (v '' (Sneg : Set (Fin r)))
  have hlin : LinearIndependent ℂ (fun i : Sneg ↦ v i.1) :=
    horth.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : (v '' (Sneg : Set (Fin r))) = Set.range (fun i : Sneg ↦ v i.1) := by
    ext x; simp
  have hfinL : FiniteDimensional ℂ L := by
    rw [show L = Submodule.span ℂ (Set.range fun i : Sneg ↦ v i.1) by simp [L, himg]]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hdimL : Module.finrank ℂ L = Sneg.card := by
    rw [show L = Submodule.span ℂ (Set.range fun i : Sneg ↦ v i.1) by simp [L, himg],
      finrank_span_eq_card hlin, Fintype.card_coe]
  have hneg_form : ∀ x ∈ L, x ≠ 0 → (⟪x, H x⟫_ℂ).re < 0 := by
    intro x hx hx0
    rw [show L = Submodule.span ℂ (Set.range fun i : Sneg ↦ v i.1) by simp [L, himg],
      Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, rfl⟩
    have hx_inner : ⟪∑ i : Sneg, c i • v i.1, H (∑ i : Sneg, c i • v i.1)⟫_ℂ =
        ∑ i : Sneg, (lam i.1 : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
      have hH_sum : H (∑ i : Sneg, c i • v i.1) =
          ∑ i : Sneg, ((lam i.1 : ℂ) * c i) • v i.1 := by
        rw [hdecomp]
        have hinner_v : ∀ j : Fin r, ⟪v j, ∑ i : Sneg, c i • v i.1⟫_ℂ =
            if hj : j ∈ Sneg then c ⟨j, hj⟩ else 0 := by
          intro j
          rw [inner_sum]
          by_cases hj : j ∈ Sneg
          · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
            · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, horth.1 j]
              norm_num
            · intro k _ hkj
              have hne : j ≠ k.1 := fun h ↦ hkj (Subtype.ext h.symm)
              rw [inner_smul_right, horth.2 hne, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [dite_eq_right hj]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hne : j ≠ k.1 := fun h ↦ hj (h ▸ k.2)
            rw [inner_smul_right, horth.2 hne, mul_zero]
        simp_rw [hinner_v]
        have hsub : (∑ j : Fin r, ((lam j : ℂ) * (if hj : j ∈ Sneg then c ⟨j, hj⟩ else 0)) • v j) =
            ∑ j ∈ Sneg, ((lam j : ℂ) * (if hj : j ∈ Sneg then c ⟨j, hj⟩ else 0)) • v j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Sneg) fun j _ hj ↦ ?_
          rw [dite_eq_right hj, mul_zero, zero_smul]
        rw [hsub]
        refine Finset.sum_bij (fun j hj ↦ ⟨j, hj⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
          (fun i _ ↦ ⟨i.1, i.2, rfl⟩) fun j hj ↦ ?_
        rw [dite_eq_left hj]
      rw [hH_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, horth.1 i.1]
        norm_num
        calc (starRingEnd ℂ) (c i) * ((lam i.1 : ℂ) * c i)
          _ = (lam i.1 : ℂ) * (c i * (starRingEnd ℂ) (c i)) := by ring
          _ = (lam i.1 : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [Complex.ofReal_pow]
      · intro k _ hki
        have hne : i.1 ≠ k.1 := fun h ↦ hki (Subtype.ext h.symm)
        rw [inner_smul_left, inner_smul_right, horth.2 hne, mul_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hre : (⟪∑ i : Sneg, c i • v i.1, H (∑ i : Sneg, c i • v i.1)⟫_ℂ).re =
        ∑ i : Sneg, lam i.1 * ‖c i‖ ^ 2 := by
      rw [hx_inner]
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have hcsum : (c.sum fun i a ↦ a • v i.1) = ∑ i : Sneg, c i • v i.1 :=
      Finsupp.sum_fintype _ _ fun _ ↦ zero_smul ℂ _
    rw [hcsum, hre]
    have hsome_ne : ∃ i : Sneg, c i ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hx0 (by rw [hcsum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hall0 i])
    rcases hsome_ne with ⟨i0, hci0⟩
    have hle_all : ∀ i : Sneg, lam i.1 * ‖c i‖ ^ 2 ≤ 0 := fun i ↦
      mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp i.2).2.le (sq_nonneg _)
    have hlt0 : lam i0.1 * ‖c i0‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (Finset.mem_filter.mp i0.2).2 (sq_pos_of_pos (norm_pos_iff.mpr hci0))
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset Sneg)
      (fun i : Sneg ↦ lam i.1 * ‖c i‖ ^ 2) (Finset.mem_univ i0)
    have hrest : ∑ i ∈ (Finset.univ : Finset Sneg).erase i0, lam i.1 * ‖c i‖ ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hle_all i
    linarith
  have hbdd : BddAbove {d : ℕ | ∃ L : Submodule ℂ Ell2, FiniteDimensional ℂ L ∧
      Module.finrank ℂ L = d ∧ ∀ x ∈ L, x ≠ 0 → (⟪x, H x⟫_ℂ).re < 0} := by
    refine ⟨r, ?_⟩
    rintro d ⟨L', hfin', rfl, hneg'⟩
    have hinj : Function.Injective ((H : Ell2 →ₗ[ℂ] Ell2).domRestrict L') := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hx0' : (x : Ell2) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      have hlt := hneg' x x.2 hx0'
      have hHx : H (x : Ell2) = 0 := hx
      rw [hHx, inner_zero_right, Complex.zero_re] at hlt
      exact lt_irrefl 0 hlt
    have hrange_le : LinearMap.range ((H : Ell2 →ₗ[ℂ] Ell2).domRestrict L') ≤
        LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2) := by
      rintro y ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
    have hfr_eq : Module.finrank ℂ L' =
        Module.finrank ℂ (LinearMap.range ((H : Ell2 →ₗ[ℂ] Ell2).domRestrict L')) :=
      (LinearEquiv.ofInjective _ hinj).finrank_eq
    let B : Submodule ℂ Ell2 := Submodule.span ℂ (Set.range v)
    have hB_fin : FiniteDimensional ℂ B := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    have hle : LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2) ≤ B := by
      rintro _ ⟨x, rfl⟩
      change H x ∈ B
      rw [hdecomp x]
      exact Submodule.sum_mem B fun i _ ↦ Submodule.smul_mem B _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfin_rng : FiniteDimensional ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)) :=
      Submodule.finiteDimensional_of_le hle
    have hmono : Module.finrank ℂ (LinearMap.range ((H : Ell2 →ₗ[ℂ] Ell2).domRestrict L')) ≤
        hankelRank H := by
      rw [hankelRank_def]
      exact Submodule.finrank_mono hrange_le
    have hr_dim : hankelRank H ≤ r := by
      rw [hankelRank_def]
      let : DecidableEq Ell2 := Classical.decEq _
      let : Fintype (Set.range v) := Fintype.ofFinite _
      have hcard_le : (Set.range v).toFinset.card ≤ r := by
        simpa [Set.toFinset_range] using (Finset.card_image_le (f := v) (s := Finset.univ))
      exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card (Set.range v)).trans hcard_le)
    omega
  rw [negEigenCount_def]
  exact le_csSup hbdd ⟨L, hfinL, hdimL, hneg_form⟩

private lemma negEigenCount_neg_eq_posEigenCount (H : Ell2 →L[ℂ] Ell2) :
    negEigenCount (-H) = posEigenCount H := by
  rw [negEigenCount_def, posEigenCount_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, neg_apply, inner_neg_right, Complex.neg_re, neg_lt_zero]

/-- For a finite-rank selfadjoint operator with orthonormal spectral decomposition
$H x = \sum_{i=0}^{r-1} \lambda_i \langle v_i, x \rangle v_i$, $\kappa_-(H)$ equals the number
of strictly negative eigenvalues counted with multiplicity. -/
theorem negEigenCount_eq_card_neg_eigenvalues {H : Ell2 →L[ℂ] Ell2}
    {r : ℕ} {v : Fin r → Ell2} {lam : Fin r → ℝ}
    (horth : Orthonormal ℂ v)
    (hdecomp : ∀ x : Ell2, H x = ∑ i : Fin r, ((lam i : ℂ) * ⟪v i, x⟫_ℂ) • v i) :
    negEigenCount H = (Finset.univ.filter fun i : Fin r ↦ lam i < 0).card := by
  refine le_antisymm ?_ (card_neg_eigenvalues_le_negEigenCount horth hdecomp)
  let Sneg : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ lam i < 0
  rw [negEigenCount_def]
  refine csSup_le ⟨0, ⊥, inferInstance, finrank_bot ℂ Ell2, fun x hx hx0 ↦ ?_⟩ ?_
  · exact absurd ((Submodule.mem_bot ℂ).mp hx) hx0
  · rintro d ⟨L, hfinL, rfl, hneg⟩
    let Φ : L →ₗ[ℂ] (Sneg → ℂ) :=
      { toFun := fun x i ↦ ⟪v i.1, (x : Ell2)⟫_ℂ
        map_add' := fun x y ↦ by ext i; exact inner_add_right _ _ _
        map_smul' := fun c x ↦ by ext i; exact inner_smul_right _ _ _ }
    have hinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hx0' : (x : Ell2) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      have hlt : (⟪(x : Ell2), H (x : Ell2)⟫_ℂ).re < 0 := hneg x x.2 hx0'
      have hSneg0 : ∀ i ∈ Sneg, ⟪v i, (x : Ell2)⟫_ℂ = 0 := fun i hi ↦
        congr_fun hx ⟨i, hi⟩
      have hinner : ⟪(x : Ell2), H (x : Ell2)⟫_ℂ =
          ∑ i : Fin r, (lam i : ℂ) * ((‖⟪v i, (x : Ell2)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hdecomp (x : Ell2), inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right]
        have hconj : ⟪(x : Ell2), v i⟫_ℂ * ⟪v i, (x : Ell2)⟫_ℂ =
            ((‖⟪v i, (x : Ell2)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [← inner_conj_symm, Complex.conj_mul', Complex.ofReal_pow]
        calc ((lam i : ℂ) * ⟪v i, (x : Ell2)⟫_ℂ) * ⟪(x : Ell2), v i⟫_ℂ
          _ = (lam i : ℂ) * (⟪(x : Ell2), v i⟫_ℂ * ⟪v i, (x : Ell2)⟫_ℂ) := by ring
          _ = (lam i : ℂ) * ((‖⟪v i, (x : Ell2)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
      have hre : (⟪(x : Ell2), H (x : Ell2)⟫_ℂ).re =
          ∑ i : Fin r, lam i * ‖⟪v i, (x : Ell2)⟫_ℂ‖ ^ 2 := by
        rw [hinner]
        simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      have hnonneg : 0 ≤ ∑ i : Fin r, lam i * ‖⟪v i, (x : Ell2)⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        by_cases hi : i ∈ Sneg
        · simp [hSneg0 i hi]
        · have hlam_ge : 0 ≤ lam i := not_lt.mp fun hlt_i ↦ hi (Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hlt_i⟩)
          exact mul_nonneg hlam_ge (sq_nonneg _)
      linarith
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi, Fintype.card_coe] using hle

/-- For a finite-rank selfadjoint operator with orthonormal spectral decomposition
$H x = \sum_{i=0}^{r-1} \lambda_i \langle v_i, x \rangle v_i$, $\kappa_+(H)$ equals the number
of strictly positive eigenvalues counted with multiplicity. -/
theorem posEigenCount_eq_card_pos_eigenvalues {H : Ell2 →L[ℂ] Ell2}
    {r : ℕ} {v : Fin r → Ell2} {lam : Fin r → ℝ}
    (horth : Orthonormal ℂ v)
    (hdecomp : ∀ x : Ell2, H x = ∑ i : Fin r, ((lam i : ℂ) * ⟪v i, x⟫_ℂ) • v i) :
    posEigenCount H = (Finset.univ.filter fun i : Fin r ↦ 0 < lam i).card := by
  rw [← negEigenCount_neg_eq_posEigenCount]
  have hdecomp_neg : ∀ x : Ell2, (-H) x =
      ∑ i : Fin r, (((-lam i : ℝ) : ℂ) * ⟪v i, x⟫_ℂ) • v i := by
    intro x
    rw [neg_apply, hdecomp x, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rw [← neg_smul]
    congr 1
    ring
  rw [negEigenCount_eq_card_neg_eigenvalues horth hdecomp_neg]
  congr 1
  ext i
  simp

private lemma sum_abs_eigenvalues_le {H : Ell2 →L[ℂ] Ell2} {F : ℂ → ℂ}
    (hH : IsHankelOperator H) (hsa : IsSelfAdjoint H)
    (hfin : FiniteDimensional ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)))
    (hF_cont : ContinuousOn F (closedBall 0 1))
    (hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H w)
    {r : ℕ} {v : Fin r → Ell2} {lam : Fin r → ℝ}
    (hr : r = hankelRank H) (horth : Orthonormal ℂ v)
    (hdecomp : ∀ x : Ell2, H x = ∑ i : Fin r, ((lam i : ℂ) * ⟪v i, x⟫_ℂ) • v i) :
    ∑ i : Fin r, |lam i| ≤
      (min (hankelRank H) (min (2 * negEigenCount H + 1) (2 * posEigenCount H + 1)) : ℝ) *
        circleMaxNorm F := by
  set M := circleMaxNorm F
  have hM0 : 0 ≤ M := circleMaxNorm_nonneg
  have hHop : ‖H‖ ≤ M := hankel_opNorm_le hH hF_cont hF_eq
  have hlam_le_M : ∀ i : Fin r, |lam i| ≤ M := by
    intro i
    have hvi_norm : ‖v i‖ = 1 := horth.1 i
    have hHvi : H (v i) = (lam i : ℂ) • v i := by
      rw [hdecomp (v i), Finset.sum_eq_single i]
      · rw [inner_self_eq_norm_sq_to_K, hvi_norm]
        norm_num
      · intro j _ hji
        rw [horth.2 hji, mul_zero, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h1 : |lam i| ≤ ‖H‖ := by
      have hnorm := H.le_opNorm (v i)
      rw [hHvi, norm_smul, Complex.norm_real, Real.norm_eq_abs, hvi_norm] at hnorm
      simpa using hnorm
    exact h1.trans hHop
  have h_rank : ∑ i : Fin r, |lam i| ≤ (hankelRank H : ℝ) * M := by
    calc ∑ i : Fin r, |lam i|
      _ ≤ ∑ _ : Fin r, M := Finset.sum_le_sum fun i _ ↦ hlam_le_M i
      _ = (r : ℝ) * M := by simp
      _ = (hankelRank H : ℝ) * M := by rw [hr]
  have htr_eq : ∑ i : Fin r, lam i = ((F 1 + F (-1)) / 2).re := by
    have h1 := (hankel_diag_tsum_eq_sum_eigenvalues hH horth hdecomp).2
    rw [hankel_trace_eq hH hsa hfin hF_cont hF_eq] at h1
    have hre := congrArg Complex.re h1
    simpa [Complex.re_sum] using hre.symm
  have htr_abs : |∑ i : Fin r, lam i| ≤ M := by
    rw [htr_eq]
    have hF1 : ‖F 1‖ ≤ M := norm_le_circleMaxNorm hF_cont (by simp)
    have hFm1 : ‖F (-1)‖ ≤ M := norm_le_circleMaxNorm hF_cont (by simp)
    calc |((F 1 + F (-1)) / 2).re|
      _ ≤ ‖(F 1 + F (-1)) / 2‖ := Complex.abs_re_le_norm _
      _ = ‖F 1 + F (-1)‖ / 2 := by rw [norm_div]; norm_num
      _ ≤ (‖F 1‖ + ‖F (-1)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (M + M) / 2 := by linarith
      _ = M := by ring
  have h_neg : ∑ i : Fin r, |lam i| ≤ (2 * (negEigenCount H : ℝ) + 1) * M := by
    let Sneg := Finset.univ.filter fun i : Fin r ↦ lam i < 0
    have hsplit : ∑ i : Fin r, |lam i| =
        (∑ i : Fin r, lam i) + 2 * ∑ i ∈ Sneg, |lam i| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ lam i < 0),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ lam i < 0)]
      have h1 : ∑ i ∈ Sneg, |lam i| = -(∑ i ∈ Sneg, lam i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact abs_of_neg (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬lam i < 0), |lam i| =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬lam i < 0), lam i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact abs_of_nonneg (not_lt.mp (Finset.mem_filter.mp hi).2)
      dsimp only [Sneg] at h1 h2 ⊢
      linarith
    have hSneg_le : ∑ i ∈ Sneg, |lam i| ≤ (negEigenCount H : ℝ) * M := by
      calc ∑ i ∈ Sneg, |lam i|
        _ ≤ ∑ _ ∈ Sneg, M := Finset.sum_le_sum fun i _ ↦ hlam_le_M i
        _ = (Sneg.card : ℝ) * M := by simp
        _ ≤ (negEigenCount H : ℝ) * M := by
            gcongr
            exact_mod_cast card_neg_eigenvalues_le_negEigenCount horth hdecomp
    have htr_le : ∑ i : Fin r, lam i ≤ M := (le_abs_self _).trans htr_abs
    linarith
  have h_pos : ∑ i : Fin r, |lam i| ≤ (2 * (posEigenCount H : ℝ) + 1) * M := by
    let Spos := Finset.univ.filter fun i : Fin r ↦ 0 < lam i
    have hsplit : ∑ i : Fin r, |lam i| =
        -(∑ i : Fin r, lam i) + 2 * ∑ i ∈ Spos, |lam i| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ 0 < lam i),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ 0 < lam i)]
      have h1 : ∑ i ∈ Spos, |lam i| = ∑ i ∈ Spos, lam i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact abs_of_pos (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬0 < lam i), |lam i| =
          -(∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬0 < lam i), lam i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hi).2)
      dsimp only [Spos] at h1 h2 ⊢
      linarith
    have hSpos_card : Spos.card ≤ posEigenCount H := by
      rw [← negEigenCount_neg_eq_posEigenCount]
      have hdecomp_neg : ∀ x : Ell2, (-H) x =
          ∑ i : Fin r, (((-lam i : ℝ) : ℂ) * ⟪v i, x⟫_ℂ) • v i := by
        intro x
        rw [neg_apply, hdecomp x, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast
        rw [← neg_smul]
        congr 1
        ring
      have hcard := card_neg_eigenvalues_le_negEigenCount horth hdecomp_neg
      have hfilter_eq : (Finset.univ.filter fun i : Fin r ↦ -lam i < 0) = Spos := by
        ext i; simp [Spos]
      rwa [hfilter_eq] at hcard
    have hSpos_le : ∑ i ∈ Spos, |lam i| ≤ (posEigenCount H : ℝ) * M := by
      calc ∑ i ∈ Spos, |lam i|
        _ ≤ ∑ _ ∈ Spos, M := Finset.sum_le_sum fun i _ ↦ hlam_le_M i
        _ = (Spos.card : ℝ) * M := by simp
        _ ≤ (posEigenCount H : ℝ) * M := by gcongr
    have htr_ge : -(∑ i : Fin r, lam i) ≤ M := (neg_le_abs _).trans htr_abs
    linarith
  rw [min_mul_of_nonneg _ _ hM0, min_mul_of_nonneg _ _ hM0]
  exact le_min h_rank (le_min h_neg h_pos)

/-- Rank- and inertia-sensitive coefficient estimate:
for a finite-rank selfadjoint Hankel operator $H = [b_{i+j}]_{i,j \ge 0}$ on
$\ell^2(\mathbb{N}_0)$ whose generating function $F(w) = \sum_{m \ge 0} b_m w^m$ extends
continuously to $\overline{\mathbb{D}}$, for every $k \ge 0$,
$$
(k+1)|b_k| \le \min\{\mathrm{rank}(H), 2\kappa_-(H)+1, 2\kappa_+(H)+1\}
\max_{|w|=1} |F(w)|.
$$ -/
theorem hankel_effective_coeff_bound {H : Ell2 →L[ℂ] Ell2} {F : ℂ → ℂ}
    (hH : IsHankelOperator H) (hsa : IsSelfAdjoint H)
    (hfin : FiniteDimensional ℂ (LinearMap.range (H : Ell2 →ₗ[ℂ] Ell2)))
    (hF_cont : ContinuousOn F (closedBall 0 1))
    (hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H w) (k : ℕ) :
    ((k + 1 : ℝ)) * ‖hankelSeq H k‖ ≤
      (min (hankelRank H) (min (2 * negEigenCount H + 1) (2 * posEigenCount H + 1)) : ℝ) *
        circleMaxNorm F := by
  have hseq := (isHankelOperator_iff_hankelSeq H).mp hH
  obtain ⟨r, v, lam, hr, horth, _, hdecomp⟩ := exists_spectral_decomp hfin hsa
  have hsum_bk : ((k + 1 : ℂ)) * hankelSeq H k =
      ∑ i : Fin r, (lam i : ℂ) *
        ∑ j ∈ Finset.range (k + 1), ⟪stdBasis (k - j), v i⟫_ℂ * ⟪v i, stdBasis j⟫_ℂ := by
    have hdiag : ((k + 1 : ℂ)) * hankelSeq H k =
        ∑ j ∈ Finset.range (k + 1), ⟪stdBasis (k - j), H (stdBasis j)⟫_ℂ := by
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ⟪stdBasis (k - j), H (stdBasis j)⟫_ℂ = hankelSeq H k := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hseq (k - j) j, Nat.sub_add_cancel hjk]
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hdiag]
    simp_rw [hdecomp, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hinner_le_one : ∀ i : Fin r,
      ‖∑ j ∈ Finset.range (k + 1), ⟪stdBasis (k - j), v i⟫_ℂ * ⟪v i, stdBasis j⟫_ℂ‖ ≤ 1 := by
    intro i
    have htri : ‖∑ j ∈ Finset.range (k + 1), ⟪stdBasis (k - j), v i⟫_ℂ * ⟪v i, stdBasis j⟫_ℂ‖ ≤
        ∑ j ∈ Finset.range (k + 1), ‖⟪stdBasis (k - j), v i⟫_ℂ‖ * ‖⟪v i, stdBasis j⟫_ℂ‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun j ↦ ‖⟪stdBasis (k - j), v i⟫_ℂ‖) (fun j ↦ ‖⟪v i, stdBasis j⟫_ℂ‖)
    have hsum1 : ∑ j ∈ Finset.range (k + 1), ‖⟪stdBasis (k - j), v i⟫_ℂ‖ ^ 2 ≤ 1 := by
      have hinj : Set.InjOn (fun j : ℕ ↦ k - j) (Finset.range (k + 1)) := by
        intro a ha b hb hab
        have ha' : a < k + 1 := Finset.mem_range.mp ha
        have hb' : b < k + 1 := Finset.mem_range.mp hb
        dsimp only at hab
        omega
      have himg : ∑ j ∈ Finset.range (k + 1), ‖⟪stdBasis (k - j), v i⟫_ℂ‖ ^ 2 =
          ∑ m ∈ (Finset.range (k + 1)).image (fun j : ℕ ↦ k - j), ‖⟪stdBasis m, v i⟫_ℂ‖ ^ 2 :=
        (Finset.sum_image (f := fun m : ℕ ↦ ‖⟪stdBasis m, v i⟫_ℂ‖ ^ 2) hinj).symm
      rw [himg]
      have hbessel := orthonormal_stdBasis.sum_inner_products_le
        (s := (Finset.range (k + 1)).image (fun j ↦ k - j)) (x := v i)
      rwa [horth.1 i, one_pow] at hbessel
    have hsum2 : ∑ j ∈ Finset.range (k + 1), ‖⟪v i, stdBasis j⟫_ℂ‖ ^ 2 ≤ 1 := by
      have hbessel := orthonormal_stdBasis.sum_inner_products_le
        (s := Finset.range (k + 1)) (x := v i)
      rw [horth.1 i, one_pow] at hbessel
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hbessel
      rw [norm_inner_symm]
    have hsq_le : (∑ j ∈ Finset.range (k + 1),
        ‖⟪stdBasis (k - j), v i⟫_ℂ‖ * ‖⟪v i, stdBasis j⟫_ℂ‖) ^ 2 ≤ 1 ^ 2 := by
      calc (∑ j ∈ Finset.range (k + 1),
              ‖⟪stdBasis (k - j), v i⟫_ℂ‖ * ‖⟪v i, stdBasis j⟫_ℂ‖) ^ 2
        _ ≤ (∑ j ∈ Finset.range (k + 1), ‖⟪stdBasis (k - j), v i⟫_ℂ‖ ^ 2) *
              (∑ j ∈ Finset.range (k + 1), ‖⟪v i, stdBasis j⟫_ℂ‖ ^ 2) := hcs
        _ ≤ 1 * 1 := mul_le_mul hsum1 hsum2
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
        _ = 1 ^ 2 := by norm_num
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1),
        ‖⟪stdBasis (k - j), v i⟫_ℂ‖ * ‖⟪v i, stdBasis j⟫_ℂ‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact htri.trans (by nlinarith)
  have hnorm_lhs : ((k + 1 : ℝ)) * ‖hankelSeq H k‖ = ‖((k + 1 : ℂ)) * hankelSeq H k‖ := by
    rw [norm_mul]
    congr 1
    have hc : ((k + 1 : ℝ) : ℂ) = (k + 1 : ℂ) := by simp
    rw [← hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm_lhs, hsum_bk]
  calc ‖∑ i : Fin r, (lam i : ℂ) *
          ∑ j ∈ Finset.range (k + 1), ⟪stdBasis (k - j), v i⟫_ℂ * ⟪v i, stdBasis j⟫_ℂ‖
    _ ≤ ∑ i : Fin r, ‖(lam i : ℂ) *
          ∑ j ∈ Finset.range (k + 1), ⟪stdBasis (k - j), v i⟫_ℂ * ⟪v i, stdBasis j⟫_ℂ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin r, |lam i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hinner_le_one i)
    _ ≤ (min (hankelRank H) (min (2 * negEigenCount H + 1) (2 * posEigenCount H + 1)) : ℝ) *
          circleMaxNorm F :=
        sum_abs_eigenvalues_le hH hsa hfin hF_cont hF_eq hr horth hdecomp

/-- Unconditional non-degenerate rank-$1$ witness for `hankel_effective_coeff_bound`: the rank-$1$
orthogonal projection $H_0 x = \langle e_0, x \rangle e_0$ is a selfadjoint Hankel operator with
generating function $F(w) = 1$, $\mathrm{rank}(H_0) = 1$, $\kappa_+(H_0) = 1$, $\kappa_-(H_0) = 0$,
$\max_{|w|=1} |F(w)| = 1$, and $|b_0| = 1$, achieving equality at $k = 0$. -/
theorem hankel_effective_nonvacuity_witness :
    ∃ (H₀ : Ell2 →L[ℂ] Ell2) (F : ℂ → ℂ),
      IsHankelOperator H₀ ∧
      IsSelfAdjoint H₀ ∧
      FiniteDimensional ℂ (LinearMap.range (H₀ : Ell2 →ₗ[ℂ] Ell2)) ∧
      hankelRank H₀ = 1 ∧
      posEigenCount H₀ = 1 ∧
      negEigenCount H₀ = 0 ∧
      ContinuousOn F (closedBall 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H₀ w) ∧
      circleMaxNorm F = 1 ∧
      ‖hankelSeq H₀ 0‖ = 1 ∧
      ((0 + 1 : ℝ)) * ‖hankelSeq H₀ 0‖ ≤
        (min (hankelRank H₀) (min (2 * negEigenCount H₀ + 1) (2 * posEigenCount H₀ + 1)) : ℝ) *
          circleMaxNorm F := by
  let H₀ : Ell2 →L[ℂ] Ell2 := (innerSL ℂ (stdBasis 0)).smulRight (stdBasis 0)
  let F : ℂ → ℂ := fun _ ↦ (1 : ℂ)
  have hH₀_apply : ∀ x : Ell2, H₀ x = ⟪stdBasis 0, x⟫_ℂ • stdBasis 0 := fun _ ↦ rfl
  have hinner0 : ⟪stdBasis 0, stdBasis 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_stdBasis]
    norm_num
  have hbasis_inner : ∀ i j : ℕ, ⟪stdBasis i, H₀ (stdBasis j)⟫_ℂ =
      if i + j = 0 then (1 : ℂ) else 0 := by
    intro i j
    rw [hH₀_apply, inner_smul_right]
    have hi : ⟪stdBasis i, stdBasis 0⟫_ℂ = if i = 0 then (1 : ℂ) else 0 := by
      simpa using orthonormal_iff_ite.mp orthonormal_stdBasis i 0
    have hj : ⟪stdBasis 0, stdBasis j⟫_ℂ = if 0 = j then (1 : ℂ) else 0 := by
      simpa using orthonormal_iff_ite.mp orthonormal_stdBasis 0 j
    rw [hi, hj]
    by_cases hij : i + j = 0
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      simp [hi0, hj0]
    · rcases (by omega : i ≠ 0 ∨ j ≠ 0) with hi0 | hj0
      · simp [hi0]
      · simp [Ne.symm hj0, hj0]
  have hH₀ : IsHankelOperator H₀ :=
    ⟨fun m ↦ if m = 0 then (1 : ℂ) else 0, hbasis_inner⟩
  have hseq₀ : ∀ m : ℕ, hankelSeq H₀ m = if m = 0 then (1 : ℂ) else 0 := by
    intro m
    simpa [hankelSeq_def] using hbasis_inner m 0
  have hsa₀ : IsSelfAdjoint H₀ := by
    rw [isSelfAdjoint_iff_hankelSeq_real hH₀]
    intro m
    rw [hseq₀ m]
    split_ifs <;> simp
  have hrange₀ : LinearMap.range (H₀ : Ell2 →ₗ[ℂ] Ell2) = Submodule.span ℂ {stdBasis 0} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨⟪stdBasis 0, x⟫_ℂ, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨stdBasis 0, ?_⟩
      change H₀ (stdBasis 0) = stdBasis 0
      rw [hH₀_apply, hinner0, one_smul]
  have hne0 : stdBasis 0 ≠ (0 : Ell2) := by
    intro h0
    have hn := norm_stdBasis 0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hfin₀ : FiniteDimensional ℂ (LinearMap.range (H₀ : Ell2 →ₗ[ℂ] Ell2)) := by
    rw [hrange₀]
    infer_instance
  have hrank₀ : hankelRank H₀ = 1 := by
    rw [hankelRank_def, hrange₀, finrank_span_singleton hne0]
  let v : Fin 1 → Ell2 := fun _ ↦ stdBasis 0
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    simp [v]
  have hdecomp : ∀ x : Ell2, H₀ x = ∑ i : Fin 1, ((lam i : ℂ) * ⟪v i, x⟫_ℂ) • v i := by
    intro x
    simp [hH₀_apply, v, lam]
  have hpos₀ : posEigenCount H₀ = 1 := by
    rw [posEigenCount_eq_card_pos_eigenvalues horth hdecomp]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ 0 < lam i) = Finset.univ := by
      ext i
      simp [lam]
    rw [hfilt, Finset.card_fin]
  have hneg₀ : negEigenCount H₀ = 0 := by
    rw [negEigenCount_eq_card_neg_eigenvalues horth hdecomp]
    have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ lam i < 0) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, lam]
      norm_num
    rw [hfilt, Finset.card_empty]
  have hF_cont : ContinuousOn F (closedBall 0 1) := continuousOn_const
  have hF_eq : ∀ w ∈ ball (0 : ℂ) 1, F w = hankelGenFun H₀ w := by
    intro w _
    rw [hankelGenFun_def]
    have hterm : (fun m : ℕ ↦ hankelSeq H₀ m * w ^ m) =
        fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0 := by
      ext m
      rw [hseq₀ m]
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [hterm, tsum_ite_eq]
  have hcircle₀ : circleMaxNorm F = 1 := by
    rw [circleMaxNorm_def]
    have himg : ((fun w : ℂ ↦ ‖F w‖) '' sphere (0 : ℂ) 1) = {1} := by
      ext x
      simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff, F,
        norm_one]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨1, norm_one, rfl⟩
    rw [himg, csSup_singleton]
  have hb0_norm : ‖hankelSeq H₀ 0‖ = 1 := by
    rw [hseq₀ 0]
    simp
  refine ⟨H₀, F, hH₀, hsa₀, hfin₀, hrank₀, hpos₀, hneg₀, hF_cont, hF_eq, hcircle₀, hb0_norm, ?_⟩
  simpa using hankel_effective_coeff_bound hH₀ hsa₀ hfin₀ hF_cont hF_eq 0

end Papers.arxiv_2608_29823
