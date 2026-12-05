module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2602_18248.KernelAdmissibility

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multivariate Taylor Separability, Subcube Partitioning, and Rank Padding (`arXiv:2602.18248v1`)

Multivariate Taylor remainder bounds for asymptotically smooth convolution kernels, separable
factorizations of Taylor polynomials, uniform subcube coverings for arbitrary admissibility
constants `η > 0`, exact rank-padding perturbations in `Matrix (Fin K) (Fin K) ℝ`, Frobenius norm
product bounds, and integral-decomposition helpers supporting polylogarithmic-rank approximation of
Galerkin convolution blocks for *Neural-HSS: Hierarchical Semi-Separable Neural PDE Solver*
(`arXiv:2602.18248v1`), verified under standard Lean axioms.

## Main declarations

- **Multivariate Taylor separability**: `abs_taylor_remainder_le`, `taylorLeftFactor`,
  `taylorRightFactor`, `continuous_taylorLeftFactor`, `continuous_taylorRightFactor`, and
  `taylor_sum_eq_sum_factors`.
- **Subcube coverings and integral decomposition**: `subCube`, `measurableSet_subCube`,
  `disjoint_subCube`, `norm_sub_le_of_mem_subCube`, `exists_mem_subCube`,
  `setIntegral_subCube_sum`, `norm_sub_ge_of_mem_closure`, `convMatrix_eq_setIntegral_closure`,
  and `integrableOn_outer_kernel_integral`.
- **Matrix rank padding and Frobenius bounds**: `exists_matrix_rank_eq_of_rank_le`, `rank_sum_le`,
  and `frobenius_norm_le_of_mul_bound`.
-/

public section

namespace Papers.arxiv_2602_18248

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Pointwise Topology Nat

/-! ### 1. Multivariate Taylor Remainder and Separable Factorization -/

section TaylorSeparability

private lemma euclidean_eq_sum_single {D : ℕ} (h : EuclideanSpace ℝ (Fin D)) :
    h = ∑ ℓ : Fin D, (h ℓ) • EuclideanSpace.single ℓ (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma abs_iteratedFDeriv_const_le {D : ℕ} {k : EuclideanSpace ℝ (Fin D) → ℝ}
    {C₀ C₁ μ : ℝ} (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    (n : ℕ) {z : EuclideanSpace ℝ (Fin D)} (hz : z ≠ 0) (h : EuclideanSpace ℝ (Fin D)) :
    |iteratedFDeriv ℝ n k z (fun _ ↦ h)| ≤
      C₀ * (n ! : ℝ) * ‖z‖ ^ (-μ) * ((D : ℝ) * C₁ * ‖h‖ / ‖z‖) ^ n := by
  rw [isAsymptoticallySmoothOn_iff] at hk
  rcases hk with ⟨_, _, _, _, hderiv⟩
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hexp : iteratedFDeriv ℝ n k z (fun _ ↦ h) =
      ∑ ι : Fin n → Fin D, (∏ j : Fin n, h (ι j)) *
        iteratedFDeriv ℝ n k z (fun j ↦ EuclideanSpace.single (ι j) (1 : ℝ)) := by
    conv_lhs => rw [show (fun _ : Fin n ↦ h) =
      fun _ ↦ ∑ ℓ ∈ Finset.univ, (h ℓ) • EuclideanSpace.single ℓ (1 : ℝ) from
        funext fun _ ↦ euclidean_eq_sum_single h]
    rw [ContinuousMultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun ι _ ↦ by
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ι : Fin n → Fin D,
      |(∏ j : Fin n, h (ι j)) *
          iteratedFDeriv ℝ n k z (fun j ↦ EuclideanSpace.single (ι j) (1 : ℝ))| ≤
        ‖h‖ ^ n * (C₀ * C₁ ^ n * (n ! : ℝ) * ‖z‖ ^ (-μ - (n : ℝ))) := fun ι ↦ by
    rw [abs_mul, Finset.abs_prod]
    have hp : ∏ j : Fin n, |h (ι j)| ≤ ‖h‖ ^ n := by
      calc
        ∏ j : Fin n, |h (ι j)| ≤ ∏ _ : Fin n, ‖h‖ := by
          gcongr with j
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h (ι j)
        _ = ‖h‖ ^ n := by simp
    exact mul_le_mul hp (hderiv n ι z trivial hz) (abs_nonneg _) (pow_nonneg (norm_nonneg h) n)
  calc
    ∑ ι : Fin n → Fin D,
        |(∏ j : Fin n, h (ι j)) *
          iteratedFDeriv ℝ n k z (fun j ↦ EuclideanSpace.single (ι j) (1 : ℝ))|
      ≤ ∑ _ : Fin n → Fin D, ‖h‖ ^ n * (C₀ * C₁ ^ n * (n ! : ℝ) * ‖z‖ ^ (-μ - (n : ℝ))) :=
        Finset.sum_le_sum fun ι _ ↦ hterm ι
    _ = (D : ℝ) ^ n * (‖h‖ ^ n * (C₀ * C₁ ^ n * (n ! : ℝ) * ‖z‖ ^ (-μ - (n : ℝ)))) := by simp
    _ = C₀ * (n ! : ℝ) * ‖z‖ ^ (-μ) * ((D : ℝ) * C₁ * ‖h‖ / ‖z‖) ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add hzp, Real.rpow_neg hzp.le (y := (n : ℝ)),
          Real.rpow_natCast, div_pow, mul_pow, mul_pow, div_eq_mul_inv]
        ring

private lemma iteratedDeriv_comp_line {D : ℕ} {k : EuclideanSpace ℝ (Fin D) → ℝ}
    (hk : ∀ z, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) k z) (z₀ h : EuclideanSpace ℝ (Fin D)) :
    ∀ (n : ℕ) {t : ℝ}, z₀ + t • h ≠ 0 →
      iteratedDeriv n (fun s : ℝ ↦ k (z₀ + s • h)) t =
        iteratedFDeriv ℝ n k (z₀ + t • h) (fun _ ↦ h)
  | 0, _, _ => by simp
  | n + 1, t, hzt => by
    have hline_cont : Continuous (fun s : ℝ ↦ z₀ + s • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev : iteratedDeriv n (fun s : ℝ ↦ k (z₀ + s • h)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ iteratedFDeriv ℝ n k (z₀ + s • h) (fun _ ↦ h) := by
      filter_upwards [hline_cont.continuousAt.eventually_ne hzt] with s hs
      exact iteratedDeriv_comp_line hk z₀ h n hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n k) (z₀ + t • h) :=
      (hk (z₀ + t • h) hzt).differentiableAt_iteratedFDeriv
        (by norm_cast; exact ENat.natCast_lt_top n)
    let ev : (EuclideanSpace ℝ (Fin D) [×n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin D)) ℝ (fun _ ↦ h)
    have hF : DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ n k y (fun _ ↦ h)) (z₀ + t • h) :=
      ev.differentiableAt.comp (z₀ + t • h) hd
    have hline_deriv : HasDerivAt (fun s : ℝ ↦ z₀ + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add z₀
    have hcomp_deriv : deriv (fun s ↦ iteratedFDeriv ℝ n k (z₀ + s • h) (fun _ ↦ h)) t =
        fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n k y (fun _ ↦ h)) (z₀ + t • h) h := by
      simpa [Function.comp_def] using (hF.hasFDerivAt.comp_hasDerivAt t hline_deriv).deriv
    rw [hcomp_deriv]
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun _ ↦ h)).symm

/-- Geometric remainder bound for the order-`m` multivariate Taylor expansion of an asymptotically
smooth kernel `k` around a point `z₀` separated from the origin by `d₀ > 0`. -/
theorem abs_taylor_remainder_le {D : ℕ} {k : EuclideanSpace ℝ (Fin D) → ℝ}
    {C₀ C₁ μ d₀ : ℝ} (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    (hd₀ : 0 < d₀) {z₀ h : EuclideanSpace ℝ (Fin D)} (hz₀ : d₀ ≤ ‖z₀‖)
    (hh1 : ‖h‖ ≤ d₀ / 2) (hh2 : (D : ℝ) * C₁ * ‖h‖ ≤ d₀ / 4)
    {m : ℕ} (hm : 1 ≤ m) :
    |k (z₀ + h) - ∑ n ∈ Finset.range m, ((n ! : ℝ)⁻¹) *
        iteratedFDeriv ℝ n k z₀ (fun _ ↦ h)| ≤
      C₀ * 2 ^ μ * d₀ ^ (-μ) * (1 / 2 : ℝ) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hk₀ := hk
  rw [isAsymptoticallySmoothOn_iff] at hk
  have hC₀ : 0 < C₀ := hk.1
  have hμ : 0 ≤ μ := hk.2.2.1
  have hksmooth : ∀ z, z ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) k z := fun z hz ↦ hk.2.2.2.1 z trivial hz
  let g : ℝ → ℝ := fun s ↦ k (z₀ + s • h)
  have hseg_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, d₀ / 2 ≤ ‖z₀ + s • h‖ := fun s hs ↦ by
    rw [Set.mem_Icc] at hs
    have hsh : ‖s • h‖ ≤ d₀ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_mul hs.2 hh1 (norm_nonneg h) zero_le_one).trans_eq (one_mul _)
    have htri : ‖z₀‖ ≤ ‖z₀ + s • h‖ + ‖s • h‖ := by
      simpa using norm_sub_le (z₀ + s • h) (s • h)
    linarith
  have hseg_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, z₀ + s • h ≠ 0 := fun s hs h0 ↦ by
    have := hseg_norm s hs; rw [h0, norm_zero] at this; linarith
  have hg_cd_at : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) g s := fun s hs ↦
    (hksmooth _ (hseg_ne s hs)).comp s
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hg_cd : ContDiffOn ℝ ((m' + 1 : ℕ) : ℕ∞) g (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun s hs ↦ (hg_cd_at s hs).contDiffWithinAt.of_le (by norm_cast; exact le_top)
  obtain ⟨t', ht', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (x₀ := 0) (x := 1) (n := m') zero_ne_one hg_cd
  rw [Set.uIoo_of_lt zero_lt_one] at ht'
  have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 :=
    Set.mem_Icc.mpr ⟨(Set.mem_Ioo.mp ht').1.le, (Set.mem_Ioo.mp ht').2.le⟩
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have htaylor_eval : taylorWithinEval g m' (Set.uIcc 0 1) 0 1 =
      ∑ n ∈ Finset.range (m' + 1), ((n ! : ℝ)⁻¹) * iteratedFDeriv ℝ n k z₀ (fun _ ↦ h) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h0_cd : ContDiffAt ℝ n g 0 :=
      (hg_cd_at 0 (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)).of_le (by norm_cast; exact le_top)
    rw [sub_zero, one_pow, mul_one, smul_eq_mul, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu h0_cd Set.left_mem_uIcc,
      ← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_comp_line hksmooth z₀ h n
        (by simpa using hseg_ne 0 (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩))]
    simp
  have hg1 : g 1 = k (z₀ + h) := by simp [g]
  rw [hg1, htaylor_eval, sub_zero, one_pow, mul_one,
    iteratedDeriv_comp_line hksmooth z₀ h (m' + 1) (hseg_ne t' ht'_Icc)] at hrem
  rw [hrem, abs_div, Nat.abs_cast]
  have hzt_pos : 0 < ‖z₀ + t' • h‖ := lt_of_lt_of_le (half_pos hd₀) (hseg_norm t' ht'_Icc)
  have hbound := abs_iteratedFDeriv_const_le hk₀ (m' + 1) (hseg_ne t' ht'_Icc) h
  have hrpow_le : ‖z₀ + t' • h‖ ^ (-μ) ≤ 2 ^ μ * d₀ ^ (-μ) := by
    calc
      ‖z₀ + t' • h‖ ^ (-μ) ≤ (d₀ / 2) ^ (-μ) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hd₀) (hseg_norm t' ht'_Icc) (neg_nonpos.mpr hμ)
      _ = 2 ^ μ * d₀ ^ (-μ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hd₀.le (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
  have hrat_le : (D : ℝ) * C₁ * ‖h‖ / ‖z₀ + t' • h‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ hzt_pos]; linarith [hseg_norm t' ht'_Icc]
  have hC₁ : 0 < C₁ := hk.2.1
  have hrat_nonneg : 0 ≤ (D : ℝ) * C₁ * ‖h‖ / ‖z₀ + t' • h‖ := by positivity
  calc
    |iteratedFDeriv ℝ (m' + 1) k (z₀ + t' • h) (fun _ ↦ h)| / ((m' + 1)! : ℝ)
      ≤ (C₀ * ((m' + 1)! : ℝ) * ‖z₀ + t' • h‖ ^ (-μ) *
          ((D : ℝ) * C₁ * ‖h‖ / ‖z₀ + t' • h‖) ^ (m' + 1)) / ((m' + 1)! : ℝ) :=
        div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)
    _ = C₀ * ‖z₀ + t' • h‖ ^ (-μ) * ((D : ℝ) * C₁ * ‖h‖ / ‖z₀ + t' • h‖) ^ (m' + 1) := by
        have hfac : (((m' + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfac]
    _ ≤ C₀ * (2 ^ μ * d₀ ^ (-μ)) * (1 / 2 : ℝ) ^ (m' + 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC₀.le)
          (pow_le_pow_left₀ hrat_nonneg hrat_le _) (pow_nonneg hrat_nonneg _) (by positivity)
    _ = C₀ * 2 ^ μ * d₀ ^ (-μ) * (1 / 2 : ℝ) ^ (m' + 1) := by ring

private noncomputable def optionVec {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) :
    Option (Fin D) → EuclideanSpace ℝ (Fin D)
  | none => u
  | some ℓ => EuclideanSpace.single ℓ (1 : ℝ)

private noncomputable def optionCoeff {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    Option (Fin D) → ℝ
  | none => 1
  | some ℓ => -v ℓ

private def optionDeg {D n : ℕ} (γ : Fin n → Option (Fin D)) (ℓ : Fin D) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ γ j = some ℓ).card

private def optionDegVec {D n m : ℕ} (hnm : n < m) (γ : Fin n → Option (Fin D)) :
    Fin D → Fin m :=
  fun ℓ ↦ ⟨optionDeg γ ℓ,
    lt_of_le_of_lt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hnm⟩

/-- Left (`x`-dependent) factor indexed by a multi-index `β : Fin D → Fin m` in the separable
expansion of the order-`m` multivariate Taylor polynomial of `k` at `z₀`. -/
noncomputable def taylorLeftFactor {D : ℕ} (k : EuclideanSpace ℝ (Fin D) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin D)) (m : ℕ) (x_q : EuclideanSpace ℝ (Fin D))
    (β : Fin D → Fin m) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ n : Fin m, ((n.1 ! : ℝ)⁻¹) * ∑ γ : Fin n.1 → Option (Fin D),
    if optionDegVec n.2 γ = β then
      iteratedFDeriv ℝ n.1 k z₀ (fun j ↦ optionVec (x - x_q) (γ j))
    else 0

/-- Definitional expansion of `taylorLeftFactor`. -/
theorem taylorLeftFactor_def {D : ℕ} (k : EuclideanSpace ℝ (Fin D) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin D)) (m : ℕ) (x_q : EuclideanSpace ℝ (Fin D))
    (β : Fin D → Fin m) (x : EuclideanSpace ℝ (Fin D)) :
    taylorLeftFactor k z₀ m x_q β x =
      ∑ n : Fin m, ((n.1 ! : ℝ)⁻¹) * ∑ γ : Fin n.1 → Option (Fin D),
        if (∀ ℓ : Fin D,
            (Finset.univ.filter fun j : Fin n.1 ↦ γ j = some ℓ).card = (β ℓ : ℕ)) then
          iteratedFDeriv ℝ n.1 k z₀
            (fun j ↦ (γ j).elim (x - x_q) (fun ℓ ↦ EuclideanSpace.single ℓ (1 : ℝ)))
        else 0 := by
  classical
  dsimp only [taylorLeftFactor]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ (Finset.sum_congr rfl fun γ _ ↦ ?_)
  have hiff : optionDegVec n.2 γ = β ↔
      ∀ ℓ : Fin D, (Finset.univ.filter fun j : Fin n.1 ↦ γ j = some ℓ).card = (β ℓ : ℕ) := by
    simp only [funext_iff, Fin.ext_iff, optionDegVec, optionDeg]
  have hvec : (fun j : Fin n.1 ↦ optionVec (x - x_q) (γ j)) =
      fun j ↦ (γ j).elim (x - x_q) (fun ℓ ↦ EuclideanSpace.single ℓ (1 : ℝ)) := by
    funext j; cases γ j <;> rfl
  rw [hvec]
  by_cases h : optionDegVec n.2 γ = β
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp h) hn]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
      ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp) h]

/-- Right (`y`-dependent) monomial factor indexed by `β : Fin D → Fin m` in the separable
expansion of the order-`m` multivariate Taylor polynomial around `y_p`. -/
noncomputable def taylorRightFactor {D : ℕ} (m : ℕ) (y_p : EuclideanSpace ℝ (Fin D))
    (β : Fin D → Fin m) (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∏ ℓ : Fin D, (-(y ℓ - y_p ℓ)) ^ (β ℓ : ℕ)

/-- Definitional expansion of `taylorRightFactor`. -/
theorem taylorRightFactor_def {D : ℕ} (m : ℕ) (y_p : EuclideanSpace ℝ (Fin D))
    (β : Fin D → Fin m) (y : EuclideanSpace ℝ (Fin D)) :
    taylorRightFactor m y_p β y = ∏ ℓ : Fin D, (-(y ℓ - y_p ℓ)) ^ (β ℓ : ℕ) := by
  rfl

/-- Continuity of a finite sum of continuous real-valued functions. -/
theorem continuous_sum_aux {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_aux {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Each left separable Taylor factor `taylorLeftFactor k z₀ m x_q β` is continuous in `x`. -/
theorem continuous_taylorLeftFactor {D : ℕ} (k : EuclideanSpace ℝ (Fin D) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin D)) (m : ℕ) (x_q : EuclideanSpace ℝ (Fin D))
    (β : Fin D → Fin m) : Continuous (taylorLeftFactor k z₀ m x_q β) := by
  refine continuous_sum_aux _ _ fun n _ ↦ continuous_const.mul (continuous_sum_aux _ _ fun γ _ ↦ ?_)
  by_cases hγ : optionDegVec n.2 γ = β
  · simp only [hγ, ↓reduceIte]
    refine (iteratedFDeriv ℝ n.1 k z₀).cont.comp (continuous_pi fun j ↦ ?_)
    cases γ j with
    | none => dsimp [optionVec]; exact continuous_id.sub continuous_const
    | some _ => dsimp [optionVec]; exact continuous_const
  · simp only [hγ, ↓reduceIte]; exact continuous_const

/-- Each right separable Taylor factor `taylorRightFactor m y_p β` is continuous in `y`. -/
theorem continuous_taylorRightFactor {D : ℕ} (m : ℕ) (y_p : EuclideanSpace ℝ (Fin D))
    (β : Fin D → Fin m) : Continuous (taylorRightFactor m y_p β) := by
  refine continuous_prod_aux _ _ fun ℓ _ ↦ ?_
  exact (((EuclideanSpace.proj (𝕜 := ℝ) ℓ).continuous.sub continuous_const).neg).pow (β ℓ : ℕ)

private lemma prod_optionCoeff_eq {D n : ℕ} (v : EuclideanSpace ℝ (Fin D))
    (γ : Fin n → Option (Fin D)) :
    (∏ j : Fin n, optionCoeff v (γ j)) = ∏ ℓ : Fin D, (-v ℓ) ^ optionDeg γ ℓ := by
  have hfactor : ∀ j : Fin n,
      optionCoeff v (γ j) = ∏ ℓ : Fin D, if γ j = some ℓ then -v ℓ else 1 := fun j ↦ by
    cases h : γ j with
    | none => simp [optionCoeff]
    | some ℓ₀ => simp [optionCoeff, Option.some.injEq, Finset.prod_ite_eq]
  simp_rw [hfactor]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, optionDeg]

/-- Separable rank-`m ^ D` decomposition of the order-`m` multivariate Taylor polynomial of
`k` at `z₀` evaluated at `(x - x_q) - (y - y_p)`. -/
theorem taylor_sum_eq_sum_factors {D : ℕ} (k : EuclideanSpace ℝ (Fin D) → ℝ)
    (z₀ x_q y_p x y : EuclideanSpace ℝ (Fin D)) (m : ℕ) :
    (∑ n ∈ Finset.range m, ((n ! : ℝ)⁻¹) *
        iteratedFDeriv ℝ n k z₀ (fun _ ↦ (x - x_q) - (y - y_p))) =
      ∑ β : Fin D → Fin m,
        taylorLeftFactor k z₀ m x_q β x * taylorRightFactor m y_p β y := by
  let u := x - x_q
  let v := y - y_p
  have huv : u - v = ∑ o : Option (Fin D), optionCoeff v o • optionVec u o := by
    rw [Fintype.sum_option, optionCoeff, optionVec, one_smul, sub_eq_add_neg]
    congr 1
    conv_lhs => rw [euclidean_eq_sum_single v, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (neg_smul (v ℓ) _).symm
  rw [(Fin.sum_univ_eq_sum_range (fun n ↦ ((n ! : ℝ)⁻¹) *
    iteratedFDeriv ℝ n k z₀ (fun _ ↦ u - v)) m).symm]
  have hstep : ∀ n : Fin m,
      ((n.1 ! : ℝ)⁻¹) * iteratedFDeriv ℝ n.1 k z₀ (fun _ ↦ u - v) =
        ∑ β : Fin D → Fin m,
          (((n.1 ! : ℝ)⁻¹) * ∑ γ : Fin n.1 → Option (Fin D),
            if optionDegVec n.2 γ = β then
              iteratedFDeriv ℝ n.1 k z₀ (fun j ↦ optionVec u (γ j))
            else 0) * taylorRightFactor m y_p β y := fun n ↦ by
    have hexp : iteratedFDeriv ℝ n.1 k z₀ (fun _ ↦ u - v) =
        ∑ γ : Fin n.1 → Option (Fin D),
          (∏ j : Fin n.1, optionCoeff v (γ j)) *
            iteratedFDeriv ℝ n.1 k z₀ (fun j ↦ optionVec u (γ j)) := by
      conv_lhs => rw [show (fun _ : Fin n.1 ↦ u - v) =
        fun _ ↦ ∑ o ∈ Finset.univ, optionCoeff v o • optionVec u o from funext fun _ ↦ huv]
      rw [ContinuousMultilinearMap.map_sum_finset]
      simp only [Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    rw [hexp]
    have hgroup : (∑ γ : Fin n.1 → Option (Fin D),
          (∏ j : Fin n.1, optionCoeff v (γ j)) *
            iteratedFDeriv ℝ n.1 k z₀ (fun j ↦ optionVec u (γ j))) =
        ∑ β : Fin D → Fin m,
          (∑ γ : Fin n.1 → Option (Fin D),
            if optionDegVec n.2 γ = β then
              iteratedFDeriv ℝ n.1 k z₀ (fun j ↦ optionVec u (γ j))
            else 0) * taylorRightFactor m y_p β y := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (optionDegVec n.2 γ)]
      simp only [Finset.mem_univ, ↓reduceIte, prod_optionCoeff_eq, taylorRightFactor, v]
      exact mul_comm _ _
    rw [hgroup, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.sum_mul]; rfl

/-! ### 2. Uniform Subcube Partitioning -/

private def subInterval (a w : ℝ) {M : ℕ} (k : Fin M) : Set ℝ :=
  if k.1 + 1 < M then Set.Ico (a + (k.1 : ℝ) * w) (a + ((k.1 + 1 : ℕ) : ℝ) * w)
  else Set.Icc (a + (k.1 : ℝ) * w) (a + ((k.1 + 1 : ℕ) : ℝ) * w)

private lemma measurableSet_subInterval (a w : ℝ) {M : ℕ} (k : Fin M) :
    MeasurableSet (subInterval a w k) := by
  unfold subInterval; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

private lemma subInterval_subset_Icc (a w : ℝ) {M : ℕ} (k : Fin M) :
    subInterval a w k ⊆ Set.Icc (a + (k.1 : ℝ) * w) (a + ((k.1 + 1 : ℕ) : ℝ) * w) := by
  unfold subInterval; split_ifs <;> [exact Set.Ico_subset_Icc_self; exact Set.Subset.rfl]

private lemma disjoint_subInterval (a : ℝ) {w : ℝ} (hw : 0 ≤ w) {M : ℕ}
    {k₁ k₂ : Fin M} (hne : k₁ ≠ k₂) :
    Disjoint (subInterval a w k₁) (subInterval a w k₂) := by
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm))).symm
  rw [Set.disjoint_left]
  intro s hs1 hs2
  have hk1_lt : k₁.1 + 1 < M := lt_of_le_of_lt hlt k₂.2
  have hs1' : s ∈ Set.Ico (a + (k₁.1 : ℝ) * w) (a + ((k₁.1 + 1 : ℕ) : ℝ) * w) := by
    simpa [subInterval, hk1_lt] using hs1
  have hs2' := Set.mem_Icc.mp (subInterval_subset_Icc a w k₂ hs2)
  rw [Set.mem_Ico] at hs1'
  have hle_mul : ((k₁.1 + 1 : ℕ) : ℝ) * w ≤ (k₂.1 : ℝ) * w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hw
  linarith

private lemma exists_mem_subInterval (a : ℝ) {w : ℝ} (hw : 0 < w) {M : ℕ} (hM : 1 ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc a (a + (M : ℝ) * w)) :
    ∃ k : Fin M, s ∈ subInterval a w k := by
  rw [Set.mem_Icc] at hs
  let q : ℕ := ⌊(s - a) / w⌋₊
  have hq_nonneg : 0 ≤ (s - a) / w := div_nonneg (sub_nonneg.mpr hs.1) hw.le
  let idx : ℕ := min (M - 1) q
  have hidx_lt : idx < M := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hM zero_lt_one)
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  by_cases hlt : q < M - 1
  · have hidx : idx = q := min_eq_right_of_lt hlt
    have hk_lt : idx + 1 < M := by omega
    change s ∈ if idx + 1 < M then
      Set.Ico (a + (idx : ℝ) * w) (a + ((idx + 1 : ℕ) : ℝ) * w) else _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_lt h, hidx, Set.mem_Ico]
    have h1 : (q : ℝ) * w ≤ s - a := (le_div_iff₀ hw).mp (Nat.floor_le hq_nonneg)
    have h2 : s - a < ((q + 1 : ℕ) : ℝ) * w := by
      have := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((s - a) / w))
      push_cast; exact this
    exact ⟨by linarith, by linarith⟩
  · have hge : M - 1 ≤ q := not_lt.mp hlt
    have hidx : idx = M - 1 := min_eq_left hge
    have hk_nlt : ¬ (idx + 1 < M) := by omega
    have hk_eq : idx + 1 = M := by omega
    change s ∈ if idx + 1 < M then _ else
      Set.Icc (a + (idx : ℝ) * w) (a + ((idx + 1 : ℕ) : ℝ) * w)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_nlt, hk_eq, hidx, Set.mem_Icc]
    have h1 : ((M - 1 : ℕ) : ℝ) * w ≤ s - a := by
      have hle : ((M - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
      exact (le_div_iff₀ hw).mp (hle.trans (Nat.floor_le hq_nonneg))
    exact ⟨by linarith, hs.2⟩

/-- Axis-aligned subcube indexed by `p : Fin D → Fin M` in the uniform `M`-per-axis partition of
the hypercube centered at `c` of half-side-length `Δ`. -/
noncomputable def subCube {D M : ℕ} (c : EuclideanSpace ℝ (Fin D)) (Δ : ℝ)
    (p : Fin D → Fin M) : Set (EuclideanSpace ℝ (Fin D)) :=
  ⋂ ℓ : Fin D, (EuclideanSpace.proj (𝕜 := ℝ) ℓ) ⁻¹' subInterval (c ℓ - Δ) (2 * Δ / (M : ℝ)) (p ℓ)

/-- Definitional expansion of `subCube`. -/
theorem subCube_def {D M : ℕ} (c : EuclideanSpace ℝ (Fin D)) (Δ : ℝ)
    (p : Fin D → Fin M) :
    subCube c Δ p =
      ⋂ ℓ : Fin D, (EuclideanSpace.proj (𝕜 := ℝ) ℓ) ⁻¹'
        (if (p ℓ).1 + 1 < M then
          Set.Ico (c ℓ - Δ + ((p ℓ).1 : ℝ) * (2 * Δ / (M : ℝ)))
            (c ℓ - Δ + (((p ℓ).1 + 1 : ℕ) : ℝ) * (2 * Δ / (M : ℝ)))
        else
          Set.Icc (c ℓ - Δ + ((p ℓ).1 : ℝ) * (2 * Δ / (M : ℝ)))
            (c ℓ - Δ + (((p ℓ).1 + 1 : ℕ) : ℝ) * (2 * Δ / (M : ℝ)))) := by
  rfl

/-- Every uniform subcube `subCube c Δ p` is measurable. -/
theorem measurableSet_subCube {D M : ℕ} (c : EuclideanSpace ℝ (Fin D)) (Δ : ℝ)
    (p : Fin D → Fin M) : MeasurableSet (subCube c Δ p) :=
  MeasurableSet.iInter fun ℓ ↦
    (measurableSet_subInterval _ _ _).preimage
      (EuclideanSpace.proj (𝕜 := ℝ) ℓ).continuous.measurable

/-- Distinct subcubes `subCube c Δ p₁` and `subCube c Δ p₂` are disjoint for `Δ ≥ 0`. -/
theorem disjoint_subCube {D M : ℕ} (c : EuclideanSpace ℝ (Fin D)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {p₁ p₂ : Fin D → Fin M} (hne : p₁ ≠ p₂) :
    Disjoint (subCube c Δ p₁) (subCube c Δ p₂) := by
  obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp hne
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hw : 0 ≤ 2 * Δ / (M : ℝ) := by positivity
  exact Set.disjoint_left.mp (disjoint_subInterval (c ℓ - Δ) hw hℓ)
    (Set.mem_iInter.mp hz1 ℓ) (Set.mem_iInter.mp hz2 ℓ)

/-- Euclidean diameter bound on a single subcube `subCube c Δ p`. -/
theorem norm_sub_le_of_mem_subCube {D M : ℕ} (c : EuclideanSpace ℝ (Fin D))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {p : Fin D → Fin M} {z₁ z₂ : EuclideanSpace ℝ (Fin D)}
    (hz₁ : z₁ ∈ subCube c Δ p) (hz₂ : z₂ ∈ subCube c Δ p) :
    ‖z₁ - z₂‖ ≤ √(D : ℝ) * (2 * Δ / (M : ℝ)) := by
  have hw : 0 ≤ 2 * Δ / (M : ℝ) := by positivity
  have hcoord : ∀ ℓ : Fin D, ‖(z₁ - z₂) ℓ‖ ^ 2 ≤ (2 * Δ / (M : ℝ)) ^ 2 := fun ℓ ↦ by
    have h1 : z₁ ℓ ∈ Set.Icc (c ℓ - Δ + ((p ℓ).1 : ℝ) * (2 * Δ / (M : ℝ)))
        (c ℓ - Δ + (((p ℓ).1 + 1 : ℕ) : ℝ) * (2 * Δ / (M : ℝ))) :=
      subInterval_subset_Icc _ _ _ (Set.mem_iInter.mp hz₁ ℓ)
    have h2 : z₂ ℓ ∈ Set.Icc (c ℓ - Δ + ((p ℓ).1 : ℝ) * (2 * Δ / (M : ℝ)))
        (c ℓ - Δ + (((p ℓ).1 + 1 : ℕ) : ℝ) * (2 * Δ / (M : ℝ))) :=
      subInterval_subset_Icc _ _ _ (Set.mem_iInter.mp hz₂ ℓ)
    rw [Set.mem_Icc] at h1 h2
    have habs : |z₁ ℓ - z₂ ℓ| ≤ 2 * Δ / (M : ℝ) := by
      rw [abs_sub_le_iff]; push_cast at h1 h2; exact ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [EuclideanSpace.norm_eq]
  calc
    √(∑ ℓ : Fin D, ‖(z₁ - z₂) ℓ‖ ^ 2)
      ≤ √(∑ _ : Fin D, (2 * Δ / (M : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun ℓ _ ↦ hcoord ℓ)
    _ = √(D : ℝ) * (2 * Δ / (M : ℝ)) := by
        simp [Finset.sum_const, Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq hw]

/-- Every point within Euclidean distance `Δ` of `c` belongs to at least one subcube
`subCube c Δ p` whenever `1 ≤ M` and `0 < Δ`. -/
theorem exists_mem_subCube {D M : ℕ} (hM : 1 ≤ M) (c : EuclideanSpace ℝ (Fin D))
    {Δ : ℝ} (hΔ : 0 < Δ) {z : EuclideanSpace ℝ (Fin D)} (hz : dist z c ≤ Δ) :
    ∃ p : Fin D → Fin M, z ∈ subCube c Δ p := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw : 0 < 2 * Δ / (M : ℝ) := div_pos (by linarith) (by positivity)
  have hcoord : ∀ ℓ : Fin D,
      ∃ k : Fin M, z ℓ ∈ subInterval (c ℓ - Δ) (2 * Δ / (M : ℝ)) k := fun ℓ ↦ by
    have habs : |z ℓ - c ℓ| ≤ Δ := by
      have hp : ‖(z - c) ℓ‖ ≤ ‖z - c‖ := PiLp.norm_apply_le (z - c) ℓ
      rw [Real.norm_eq_abs] at hp
      exact hp.trans (by simpa [dist_eq_norm] using hz)
    rw [abs_sub_le_iff] at habs
    refine exists_mem_subInterval (c ℓ - Δ) hw hM (Set.mem_Icc.mpr ⟨by linarith, ?_⟩)
    have hmul : (M : ℝ) * (2 * Δ / (M : ℝ)) = 2 * Δ := mul_div_cancel₀ _ hM_ne
    linarith
  choose p hp using hcoord
  exact ⟨p, Set.mem_iInter.mpr hp⟩

/-! ### 3. Matrix Rank Padding, Frobenius Product Bounds, and Integral Helpers -/

/-- Any `K × K` real matrix `B₀` of rank at most `r ≤ K` can be perturbed within arbitrary
Frobenius tolerance `δ > 0` to a matrix `B` of exact rank `r`. -/
theorem exists_matrix_rank_eq_of_rank_le {K : ℕ} (B₀ : Matrix (Fin K) (Fin K) ℝ)
    {r : ℕ} (hr₀ : B₀.rank ≤ r) (hrK : r ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin K) (Fin K) ℝ, B.rank = r ∧ ‖B₀ - B‖ ≤ δ := by
  classical
  obtain ⟨V, U, e, hV, hU, hNF⟩ := Matrix.exists_rank_normal_form B₀
  let a := B₀.rank
  let b := Fintype.card (Fin K) - a
  let s := r - a
  have hs_le : s ≤ b := by simp only [b, Fintype.card_fin]; omega
  let w₀ : Fin a ⊕ Fin b → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let w₁ : Fin a ⊕ Fin b → ℝ := Sum.elim (fun _ ↦ 0) (fun j ↦ if j.1 < s then 1 else 0)
  have hfb : (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) ℝ) 0 0
      (0 : Matrix (Fin b) (Fin b) ℝ)) = Matrix.diagonal w₀ := by
    ext (i | i) (j | j) <;> simp [w₀, Matrix.diagonal_apply, Matrix.one_apply]
  let E : Matrix (Fin K) (Fin K) ℝ := (Matrix.diagonal w₁).submatrix e e
  let V_inv : Matrix (Fin K) (Fin K) ℝ := ↑(hV.unit⁻¹)
  let U_inv : Matrix (Fin K) (Fin K) ℝ := ↑(hU.unit⁻¹)
  let P : Matrix (Fin K) (Fin K) ℝ := V_inv * E * U_inv
  let c : ℝ := δ / (‖P‖ + 1)
  have hc_pos : 0 < c := div_pos hδ (by positivity)
  let B : Matrix (Fin K) (Fin K) ℝ := B₀ + c • P
  refine ⟨B, ?_, ?_⟩
  · have hVP : V * P * U = E := by
      have hV1 : V * V_inv = 1 := by rw [← hV.unit_spec]; exact Units.mul_inv hV.unit
      have hU1 : U_inv * U = 1 := by rw [← hU.unit_spec]; exact Units.inv_mul hU.unit
      calc V * (V_inv * E * U_inv) * U = (V * V_inv) * E * (U_inv * U) := by
            simp only [Matrix.mul_assoc]
        _ = E := by rw [hV1, hU1, Matrix.one_mul, Matrix.mul_one]
    have hVBU : V * B * U = (Matrix.diagonal (w₀ + c • w₁)).submatrix e e := by
      calc V * (B₀ + c • P) * U = V * B₀ * U + c • (V * P * U) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = (Matrix.diagonal w₀).submatrix e e + c • (Matrix.diagonal w₁).submatrix e e := by
            rw [hNF, hfb, hVP]
        _ = (Matrix.diagonal (w₀ + c • w₁)).submatrix e e := by
            ext i j; by_cases h : i = j <;> simp [h]
    have hrank_eq : (V * B * U).rank = B.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det U (V * B) ((Matrix.isUnit_iff_isUnit_det U).mp hU),
        Matrix.rank_mul_eq_right_of_isUnit_det V B ((Matrix.isUnit_iff_isUnit_det V).mp hV)]
    rw [← hrank_eq, hVBU, Matrix.rank_submatrix, Matrix.rank_diagonal]
    let eqv : {i : Fin a ⊕ Fin b // (w₀ + c • w₁) i ≠ 0} ≃ Fin a ⊕ Fin s :=
      { toFun := fun
          | ⟨Sum.inl i, _⟩ => Sum.inl i
          | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j.1, by by_contra hns; apply hj; simp [w₀, w₁, hns]⟩
        invFun := fun
          | Sum.inl i => ⟨Sum.inl i, by simp [w₀, w₁]⟩
          | Sum.inr k => ⟨Sum.inr ⟨k.1, k.2.trans_le hs_le⟩, by simp [w₀, w₁, k.2, hc_pos.ne']⟩
        left_inv := by rintro ⟨i | j, _⟩ <;> rfl
        right_inv := by rintro (i | k) <;> rfl }
    rw [Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [show B₀ - B = -(c • P) by simp [B], norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc_pos]
    have hpos1 : 0 < ‖P‖ + 1 := by positivity
    calc δ / (‖P‖ + 1) * ‖P‖ = δ * (‖P‖ / (‖P‖ + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hpos1).mpr (le_add_of_nonneg_right zero_le_one)) hδ.le
      _ = δ := mul_one δ

/-- Subadditivity of matrix rank over finite sums. -/
theorem rank_sum_le {ι : Type*} {K : ℕ} (s : Finset ι) (F : ι → Matrix (Fin K) (Fin K) ℝ) :
    (∑ idx ∈ s, F idx).rank ≤ ∑ idx ∈ s, (F idx).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Dimension-independent Frobenius norm bound for a matrix supported on `τ' × τ` whose entries
satisfy a separable bound `‖E i j‖ ≤ R * a i * b j` with `∑ i ∈ τ', a i ^ 2 ≤ B` and
`∑ j ∈ τ, b j ^ 2 ≤ B`. -/
theorem frobenius_norm_le_of_mul_bound {K : ℕ} (E : Matrix (Fin K) (Fin K) ℝ)
    {τ τ' : Finset (Fin K)} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) {a b : Fin K → ℝ}
    (ha : ∑ i ∈ τ', a i ^ 2 ≤ B) (hb : ∑ j ∈ τ, b j ^ 2 ≤ B)
    (hE_in : ∀ i ∈ τ', ∀ j ∈ τ, ‖E i j‖ ≤ R * a i * b j)
    (hE_out : ∀ i j : Fin K, ¬(i ∈ τ' ∧ j ∈ τ) → E i j = 0) : ‖E‖ ≤ B * R := by
  rw [Matrix.frobenius_norm_def]
  have hsum_eq : ∑ i : Fin K, ∑ j : Fin K, ‖E i j‖ ^ 2 = ∑ i ∈ τ', ∑ j ∈ τ, ‖E i j‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ τ') (fun i _ hi ↦
      Finset.sum_eq_zero fun j _ ↦ by rw [hE_out i j fun h ↦ hi h.1, norm_zero, sq, mul_zero])]
    refine Finset.sum_congr rfl fun i hi ↦ (Finset.sum_subset (Finset.subset_univ τ) fun j _ hj ↦ by
      rw [hE_out i j fun h ↦ hj h.2, norm_zero, sq, mul_zero]).symm
  have hsum : ∑ i : Fin K, ∑ j : Fin K, ‖E i j‖ ^ (2 : ℝ) ≤ (B * R) ^ (2 : ℝ) := by
    simp only [Real.rpow_two]; rw [hsum_eq]
    have hb0 : 0 ≤ ∑ j ∈ τ, b j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ i ∈ τ', ∑ j ∈ τ, ‖E i j‖ ^ 2
        ≤ ∑ i ∈ τ', ∑ j ∈ τ, (R * a i * b j) ^ 2 := Finset.sum_le_sum fun i hi ↦
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _) (hE_in i hi j hj) 2
      _ = R ^ 2 * (∑ i ∈ τ', a i ^ 2) * (∑ j ∈ τ, b j ^ 2) := by
          simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ R ^ 2 * B * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg R)) hb hb0 (by positivity)
      _ = (B * R) ^ 2 := by ring
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [← Real.rpow_mul (mul_nonneg hB hR), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Distance between points in the closures of `X` and `Y` is bounded below by `setMinDist X Y`. -/
theorem norm_sub_ge_of_mem_closure {D : ℕ} {X Y : Set (EuclideanSpace ℝ (Fin D))}
    {x y : EuclideanSpace ℝ (Fin D)} (hx : x ∈ closure X) (hy : y ∈ closure Y) :
    setMinDist X Y ≤ ‖x - y‖ := by
  have hsub : X ×ˢ Y ⊆ {p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) |
      setMinDist X Y ≤ dist p.1 p.2} := fun p hp ↦ by
    have hlb : BddBelow (Set.image2 (dist : EuclideanSpace ℝ (Fin D) →
        EuclideanSpace ℝ (Fin D) → ℝ) X Y) := ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩
    rw [setMinDist_def]; exact csInf_le hlb (Set.mem_image2.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩)
  have hmem : (x, y) ∈ closure (X ×ˢ Y) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  simpa [dist_eq_norm] using
    closure_minimal hsub (isClosed_le continuous_const continuous_dist) hmem

/-- Restricts the double integral defining `convMatrix D K Ω k ψ i j` to the closures of the
supporting subdomains `Ω_τ'` and `Ω_τ`. -/
theorem convMatrix_eq_setIntegral_closure {D K : ℕ}
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ}
    {ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ} {τ τ' : Finset (Fin K)}
    (hsupp_τ : ∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0)
    (hsupp_τ' : ∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0) {i j : Fin K} (hi : i ∈ τ') (hj : j ∈ τ) :
    convMatrix D K Ω k ψ i j =
      ∫ x in closure Ω_τ', ∫ y in closure Ω_τ, k (x - y) * ψ i x * ψ j y := by
  have hnull : NullMeasurableSet Ω volume := hΩ.isClosed.measurableSet.nullMeasurableSet
  rw [convMatrix_apply, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hnull
    (closure_minimal hΩ_τ' hΩ.isClosed) (Filter.Eventually.of_forall fun x hx ↦ by
      simp [hsupp_τ' i hi x hx.1 fun hm ↦ hx.2 (subset_closure hm)])]
  refine setIntegral_congr_fun isClosed_closure.measurableSet fun x _ ↦
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hnull (closure_minimal hΩ_τ hΩ.isClosed)
      (Filter.Eventually.of_forall fun y hy ↦ by
        simp [hsupp_τ j hj y hy.1 fun hm ↦ hy.2 (subset_closure hm)])

/-- Integrability of the outer `x`-integrand `x ↦ ∫ y in A, k (x - y) * f x * g y` on a compact
subdomain `K_τ'` separated from `K_τ ⊇ A` by `d₀ > 0`. -/
theorem integrableOn_outer_kernel_integral {D : ℕ}
    {K_τ' K_τ A : Set (EuclideanSpace ℝ (Fin D))} (hK_τ'_comp : IsCompact K_τ')
    (hK_τ_comp : IsCompact K_τ) (hA_meas : MeasurableSet A) (hA_sub : A ⊆ K_τ)
    {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ d₀ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ) (hd₀ : 0 < d₀)
    (hsep : ∀ x ∈ K_τ', ∀ y ∈ K_τ, d₀ ≤ ‖x - y‖) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IntegrableOn f K_τ' volume) (hg : IntegrableOn g A volume) :
    IntegrableOn (fun x ↦ ∫ y in A, k (x - y) * f x * g y) K_τ' volume := by
  have hk0 := hk
  rcases (isAsymptoticallySmoothOn_iff D Set.univ k C₀ C₁ μ).mp hk with ⟨hC₀, _, hμ, hksmooth, _⟩
  have hG_cont : ContinuousOn (fun x ↦ ∫ y in A, k (x - y) * g y) K_τ' := fun x₀ hx₀ ↦ by
    refine continuousWithinAt_of_dominated (bound := fun y ↦ C₀ * d₀ ^ (-μ) * ‖g y‖) ?_ ?_
      (hg.norm.const_mul (C₀ * d₀ ^ (-μ))) ?_
    · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      have hkx : ContinuousOn (fun y ↦ k (x - y)) K_τ := fun y hy ↦
        (hksmooth (x - y) trivial (norm_pos_iff.mp (hd₀.trans_le (hsep x hx y hy)))).continuousAt
          |>.comp_continuousWithinAt (continuous_const.sub continuous_id).continuousWithinAt
      exact (IntegrableOn.continuousOn_mul_of_subset hkx hg hK_τ_comp hA_meas
        hA_sub).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      filter_upwards [ae_restrict_mem hA_meas] with y hy
      have hdist := hsep x hx y (hA_sub hy)
      have hkb := (abs_apply_le_of_isAsymptoticallySmoothOn hk0
        (norm_pos_iff.mp (hd₀.trans_le hdist))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd₀ hdist (neg_nonpos.mpr hμ))
          hC₀.le)
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hkb (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hA_meas] with y hy
      have hne := norm_pos_iff.mp (hd₀.trans_le (hsep x₀ hx₀ y (hA_sub hy)))
      have hk_at : ContinuousAt (fun x ↦ k (x - y)) x₀ :=
        ((hksmooth (x₀ - y) trivial hne).comp x₀
          (contDiffAt_id.sub contDiffAt_const)).continuousAt
      exact (hk_at.mul continuousAt_const).continuousWithinAt
  refine (IntegrableOn.continuousOn_mul hG_cont hf hK_τ'_comp).congr_fun
    (fun x _ ↦ ?_) hK_τ'_comp.isClosed.measurableSet
  dsimp only [Pi.mul_apply]; rw [mul_comm, ← integral_const_mul]
  exact setIntegral_congr_fun hA_meas fun y _ ↦ by ring

/-- Integrability of a finite sum of integrable real-valued functions on a set `A`. -/
theorem integrableOn_finset_sum_aux {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {A : Set X} {f : ι → X → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A ν) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Linearity of the set integral over finite sums of integrable real-valued functions. -/
theorem setIntegral_sum_aux {X ι : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {A : Set X} {f : ι → X → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A ν) :
    (∫ x in A, ∑ i ∈ s, f i x ∂ν) = ∑ i ∈ s, ∫ x in A, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
/-- Splits a set integral over a measurable set `S` contained in the closed ball of radius `Δ`
around `c` into the finite sum of integrals over its intersections with `subCube c Δ p`. -/
theorem setIntegral_subCube_sum {D M : ℕ} (hM : 1 ≤ M) (c : EuclideanSpace ℝ (Fin D))
    {Δ : ℝ} (hΔ : 0 < Δ) {S : Set (EuclideanSpace ℝ (Fin D))} (hS_meas : MeasurableSet S)
    (hS : ∀ z ∈ S, dist z c ≤ Δ) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IntegrableOn f S volume) :
    (∫ z in S, f z) = ∑ p : Fin D → Fin M, ∫ z in S ∩ subCube c Δ p, f z := by
  have hunion : (⋃ p ∈ (Finset.univ : Finset (Fin D → Fin M)), S ∩ subCube c Δ p) = S := by
    ext z; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, exists_true_left]
    exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦
      let ⟨p, hp⟩ := exists_mem_subCube hM c hΔ (hS z hz); ⟨p, hz, hp⟩⟩
  have hdisj : ((Finset.univ : Finset (Fin D → Fin M)) : Set (Fin D → Fin M)).Pairwise
      (Function.onFun Disjoint fun p ↦ S ∩ subCube c Δ p) := fun _ _ _ _ hne ↦
    (disjoint_subCube c hΔ.le hne).mono Set.inter_subset_right Set.inter_subset_right
  conv_lhs => rw [← hunion]
  exact integral_biUnion_finset Finset.univ (fun p _ ↦ hS_meas.inter (measurableSet_subCube c Δ p))
    hdisj (fun p _ ↦ hf.mono_set Set.inter_subset_left)
end TaylorSeparability
end Papers.arxiv_2602_18248
