module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Mahmud, Rebekah Herrman,
   "Moment-Structured Block Encodings of Periodic Finite-Difference Operators", arXiv:2607.11596
   (v1), https://arxiv.org/abs/2607.11596v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11596.FourierDiagonalization
public import Papers.arxiv_2607_11596.BlockEncoding

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Applications to Symmetric, Laplacian, Biharmonic, and Advection-Diffusion Stencils

Formalization of Section 6.3 (2nd-order vs. 4th-order 1D Laplacian comparison, Eqs. (45)–(48))
and Section 7 (`sec:applications`, Eqs. `eq:sym-parity`–`eq:adv-diff-succ`, Remark 7.1,
`lem:adv-pure`, and `lem:adv-diff`) of Mahmud and Herrman (`arXiv:2607.11596v1`):

- **Symmetric even-order stencils** (`subsec:app-symmetric`, Eq. `eq:sym-parity`):
  `IsSymmetricStencil`, vanishing of odd-order discrete moments, evenness of the moment order $m$,
  and real-valuedness of the Fourier symbol for real symmetric stencils.
- **1D 2nd-order and 4th-order Laplacian comparison** (`subsec:app-symmetric` & Section 6.3,
  Eqs. `eq:lap-stencil`–`eq:lap-safeband` and Eqs. (45)–(48)): `laplacian1DSecondOrder`,
  `laplacian1DFourthOrder`, exact moments, moment polynomials, ellipticity constants
  $\kappa_2^{(2)} = 1/4$ and $\kappa_2^{(4)} = 3/16$, certified floor ratio $9/16$, Fourier
  symbols, zero sets on $[-\pi, \pi]$, optimal subnormalization $\lambda = 1$, single-mode
  post-selection probabilities, Sturm–Schillo wavenumber constants $C_1 = \pi^4$ and
  $C_3 = 81\pi^4$, and safe-band floor $\delta^4 / 64$.
- **$d$-dimensional normalized Laplacian** (`subsec:app-symmetric`, $d \ge 1$): `laplacianND`,
  isotropic moment polynomial $P_2(\xi) = \|\xi\|_2^2 / (4d)$ ($\kappa_2 = 1 / (4d)$), Fourier
  symbol, zero set $\{0\}$, and optimal subnormalization $\lambda = 1$.
- **1D normalized biharmonic stencil** (`subsec:app-symmetric`, $m = 4$,
  Eqs. `eq:biharm-stencil`–`eq:biharm-optimal`): `biharmonic1D`, moment order $m = 4$,
  $P_4(\xi) = \xi_0^4 / 16$ ($\kappa_4 = 1/16$), Fourier symbol $\frac{1}{4}(\cos\theta - 1)^2$,
  and optimal subnormalization $\lambda = 1$.
- **Asymmetric advection-diffusion stencils** (`subsec:app-advection`,
  Eqs. `eq:adv-stencil`–`eq:adv-diff-succ`, Remark 7.1, `lem:adv-pure`, `lem:adv-diff`):
  `advectionDiffusion1D`, spatial reflection `reflectStencil`, moment order $m = 1$,
  subnormalization $\lambda = \mu_2 + \max(\mu_1, \mu_2)$, complex Fourier symbol, zero-set
  dichotomy $Z = \{0, \pi\}$ ($b = 0$) vs. $Z = \{0\}$ ($b > 0$), Jordan's inequality, global
  symbol lower bounds (`lem:adv-pure` and `lem:adv-diff`) with sharp attainment, and the 2D
  directional non-ellipticity example `advection2DDirectional`.
-/

@[expose] public section

namespace Papers.arxiv_2607_11596

open Finset

section SymmetricStencils

/-- Reflection symmetry $c_{-t} = c_t$ for a $d$-dimensional shift stencil
(`subsec:app-symmetric`). -/
def IsSymmetricStencil {d : ℕ} (S : ShiftStencil d) : Prop :=
  ∀ t : Fin d → ℤ, S.coeff (-t) = S.coeff t

/-- **Eq. (`eq:sym-parity`)**: every odd-order discrete moment $\mu_\alpha$ ($|\alpha|$ odd) of a
reflection-symmetric shift stencil vanishes. -/
theorem discreteMoment_eq_zero_of_isSymmetric_odd {d : ℕ} {S : ShiftStencil d}
    (hsym : IsSymmetricStencil S) {α : MultiIndex d} (hodd : Odd (MultiIndex.degree α)) :
    discreteMoment S α = 0 := by
  classical
  let Tsym : Finset (Fin d → ℤ) := S.offsets ∪ S.offsets.image Neg.neg
  have hsum_Tsym :
      discreteMoment S α =
        ∑ t ∈ Tsym, S.coeff t * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α := by
    rw [discreteMoment_def]
    refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
    simp [S.coeff_of_notMem t ht]
  have hneg_mem : ∀ t ∈ Tsym, -t ∈ Tsym := by
    intro t ht
    rw [Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with ht0 | ⟨s, hs, rfl⟩
    · exact Or.inr ⟨t, ht0, rfl⟩
    · rw [neg_neg]; exact Or.inl hs
  have hreidx :
      (∑ t ∈ Tsym, S.coeff t * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α) =
        ∑ t ∈ Tsym, S.coeff (-t) * MultiIndex.monomial (fun i ↦ ((-t) i : ℂ)) α :=
    (Finset.sum_nbij' (fun t ↦ -t) (fun t ↦ -t) hneg_mem hneg_mem
      (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) (fun _ _ ↦ rfl)).symm
  have hneg_eq :
      (∑ t ∈ Tsym, S.coeff (-t) * MultiIndex.monomial (fun i ↦ ((-t) i : ℂ)) α) =
        -discreteMoment S α := by
    rw [hsum_Tsym, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfun : (fun i : Fin d ↦ ((-t) i : ℂ)) = (-1 : ℂ) • (fun i : Fin d ↦ (t i : ℂ)) := by
      ext i; simp
    rw [hsym t, hfun, MultiIndex.monomial_smul, hodd.neg_one_pow]
    ring
  have hself : discreteMoment S α = -discreteMoment S α := hsum_Tsym.trans (hreidx.trans hneg_eq)
  have h2 : (2 : ℂ) * discreteMoment S α = 0 := by linear_combination hself
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every reflection-symmetric stencil with moment order $m$ has even moment order $m$. -/
theorem even_momentOrder_of_isSymmetric {d m : ℕ} {S : ShiftStencil d}
    (hsym : IsSymmetricStencil S) (hm : HasMomentOrder S m) :
    Even m := by
  rcases hm with ⟨_, α, hdeg, hne⟩
  rw [← hdeg]
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  exact hne (discreteMoment_eq_zero_of_isSymmetric_odd hsym hnot)

/-- Every real reflection-symmetric stencil has a real-valued Fourier symbol
($\mathrm{Im}\,\widehat{H}(\theta) = 0$ for all $\theta \in \mathbb{R}^d$). -/
theorem fourierSymbol_im_eq_zero_of_isSymmetric {d : ℕ} {S : ShiftStencil d}
    (hsym : IsSymmetricStencil S) (hreal : ∀ t ∈ S.offsets, (S.coeff t).im = 0)
    (θ : Fin d → ℝ) :
    (fourierSymbol S θ).im = 0 := by
  classical
  let Tsym : Finset (Fin d → ℤ) := S.offsets ∪ S.offsets.image Neg.neg
  have hsum_Tsym :
      fourierSymbol S θ =
        ∑ t ∈ Tsym, S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) := by
    rw [fourierSymbol_def]
    refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
    simp [S.coeff_of_notMem t ht]
  have hneg_mem : ∀ t ∈ Tsym, -t ∈ Tsym := by
    intro t ht
    rw [Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with ht0 | ⟨s, hs, rfl⟩
    · exact Or.inr ⟨t, ht0, rfl⟩
    · rw [neg_neg]; exact Or.inl hs
  have hreidx :
      (∑ t ∈ Tsym, S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ))) =
        ∑ t ∈ Tsym,
          S.coeff (-t) * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * ((-t) i : ℂ)) :=
    (Finset.sum_nbij' (fun t ↦ -t) (fun t ↦ -t) hneg_mem hneg_mem
      (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) (fun _ _ ↦ rfl)).symm
  have hconj : starRingEnd ℂ (fourierSymbol S θ) = fourierSymbol S θ := by
    rw [fourierSymbol_def, map_sum]
    have hconj_Tsym :
        (∑ t ∈ S.offsets,
          starRingEnd ℂ
            (S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)))) =
          ∑ t ∈ Tsym,
            starRingEnd ℂ
              (S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ))) := by
      refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
      simp [S.coeff_of_notMem t ht]
    rw [hconj_Tsym, ← fourierSymbol_def, hsum_Tsym, hreidx]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc_real : starRingEnd ℂ (S.coeff t) = S.coeff t := by
      by_cases ht0 : t ∈ S.offsets
      · exact Complex.conj_eq_iff_im.mpr (hreal t ht0)
      · simp [S.coeff_of_notMem t ht0]
    rw [map_mul, hc_real, hsym t, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal,
      map_intCast, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

end SymmetricStencils

section Helpers1D

private lemma isSymmetricStencil_of_1d (S : ShiftStencil 1)
    (h : ∀ x : ℤ, S.coeff ![-x] = S.coeff ![x]) :
    IsSymmetricStencil S := by
  intro t
  have ht : t = ![t 0] := by ext i; fin_cases i; rfl
  have hneg : -(![t 0] : Fin 1 → ℤ) = ![-(t 0)] := by ext i; fin_cases i; rfl
  rw [ht, hneg]; exact h (t 0)

private lemma cos_eq_one_sub_two_sin_sq_half (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h2 := Real.cos_two_mul (x / 2)
  have hsin2 := Real.sin_sq_add_cos_sq (x / 2)
  have harg : 2 * (x / 2) = x := by ring
  rw [harg] at h2; linarith

private lemma exp_I_add_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos]; dsimp only [Complex.cos]
  simp only [neg_mul, mul_comm (x : ℂ) Complex.I]; ring

private lemma exp_I_sub_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.ofReal_sin]; dsimp only [Complex.sin]
  simp only [neg_mul, mul_comm (x : ℂ) Complex.I, div_mul_eq_mul_div, mul_assoc, Complex.I_mul_I]
  ring

private lemma exp_I_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma exp_neg_I_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  have harg : -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

private lemma exp_two_pi_I : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
  convert Complex.exp_int_mul_two_pi_mul_I 1 using 2; simp

private lemma symbolSupNorm_eq_one_of_pi_aligned (S : ShiftStencil 1)
    (hsub : subnormalization S = 1) (φ : ℝ)
    (halign : ∀ t ∈ S.offsets,
      S.coeff t * Complex.exp (-Complex.I * ((Real.pi : ℂ) * (t 0 : ℂ))) =
        (‖S.coeff t‖ : ℂ) * Complex.exp (Complex.I * φ)) :
    symbolSupNorm S = 1 := by
  rw [← hsub]
  refine symbolSupNorm_eq_subnormalization_of_commonPhase S
    ⟨fun _ ↦ Real.pi, φ, fun _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, fun t ht ↦ ?_⟩
  simpa only [Fin.sum_univ_one] using halign t ht

private lemma piAntidiag_fin1 (m : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 1)) m = {![m]} := by
  ext α
  simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_univ, implies_true, and_true,
    Finset.mem_singleton]
  exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by subst h; rfl⟩

end Helpers1D

section Laplacian1DComparison

/-- Offset set $\{-1, 0, 1\} \subset \mathbb{Z}^1$ of the 1D three-point stencil. -/
def laplacian1DSecondOrderOffsets : Finset (Fin 1 → ℤ) :=
  {![(-1 : ℤ)], ![0], ![1]}

private lemma sum_offsets_three {M : Type*} [AddCommMonoid M] (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DSecondOrderOffsets) (f : (Fin 1 → ℤ) → M) :
    ∑ t ∈ S.offsets, f t = f ![(-1 : ℤ)] + f ![0] + f ![1] := by
  rw [hS, laplacian1DSecondOrderOffsets, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Normalized 1D second-order Laplacian stencil on $\{-1, 0, 1\}$ with coefficients
$c_{-1} = 1/4$, $c_0 = -1/2$, and $c_1 = 1/4$ (`eq:lap-stencil`). -/
noncomputable def laplacian1DSecondOrder : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DSecondOrderOffsets fun t ↦
    if t 0 = 0 then (-1 / 2 : ℂ) else (1 / 4 : ℂ)

private lemma laplacian1DSecondOrder_coeffs :
    laplacian1DSecondOrder.coeff ![(-1 : ℤ)] = 1 / 4 ∧
    laplacian1DSecondOrder.coeff ![0] = -1 / 2 ∧
    laplacian1DSecondOrder.coeff ![1] = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [laplacian1DSecondOrder, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

/-- The 1D second-order Laplacian stencil is reflection-symmetric. -/
theorem isSymmetricStencil_laplacian1DSecondOrder :
    IsSymmetricStencil laplacian1DSecondOrder := by
  refine isSymmetricStencil_of_1d laplacian1DSecondOrder fun x ↦ ?_
  rcases eq_or_ne x (-1) with rfl | hxm1; · simp [laplacian1DSecondOrder_coeffs]
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne x 1 with rfl | hx1; · simp [laplacian1DSecondOrder_coeffs]
  have hnot1 : (![x] : Fin 1 → ℤ) ∉ laplacian1DSecondOrderOffsets := by
    simp [laplacian1DSecondOrderOffsets, funext_iff, hxm1, hx0, hx1]
  have hnot2 : (![-x] : Fin 1 → ℤ) ∉ laplacian1DSecondOrderOffsets := by
    simp only [laplacian1DSecondOrderOffsets, Finset.mem_insert, Finset.mem_singleton, funext_iff,
      Fin.forall_fin_one, Matrix.cons_val_zero, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  rw [laplacian1DSecondOrder, ShiftStencil.ofFinset_coeff_of_notMem _ _ hnot2,
    ShiftStencil.ofFinset_coeff_of_notMem _ _ hnot1]

/-- The 1D second-order Laplacian stencil has subnormalization $\lambda = 1$. -/
theorem subnormalization_laplacian1DSecondOrder :
    subnormalization laplacian1DSecondOrder = 1 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [subnormalization_def, sum_offsets_three _ rfl, hm1, h0, hp1]; norm_num

/-- Zeroth discrete moment of `laplacian1DSecondOrder`: $\mu_0 = 0$. -/
theorem discreteMoment_laplacian1DSecondOrder_zero :
    discreteMoment laplacian1DSecondOrder 0 = 0 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [MultiIndex.monomial_zero_right, mul_one]; norm_num

/-- First discrete moment of `laplacian1DSecondOrder`: $\mu_1 = 0$. -/
theorem discreteMoment_laplacian1DSecondOrder_one :
    discreteMoment laplacian1DSecondOrder ![1] = 0 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]; simp [MultiIndex.monomial_def]

/-- Second discrete moment of `laplacian1DSecondOrder`: $\mu_2 = 1/2$ (`eq:lap-mu2`). -/
theorem discreteMoment_laplacian1DSecondOrder_two :
    discreteMoment laplacian1DSecondOrder ![2] = 1 / 2 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp [MultiIndex.monomial_def]; norm_num

/-- The 1D second-order Laplacian stencil has moment order $m = 2$. -/
theorem hasMomentOrder_laplacian1DSecondOrder :
    HasMomentOrder laplacian1DSecondOrder 2 := by
  refine ⟨fun α hα ↦ ?_, ![2], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 2 := by simpa [MultiIndex.degree_def] using hα
    rcases (by omega : α 0 = 0 ∨ α 0 = 1) with h0 | h1
    · have hα0 : α = 0 := by ext i; fin_cases i; exact h0
      rw [hα0]; exact discreteMoment_laplacian1DSecondOrder_zero
    · have hα1 : α = ![1] := by ext i; fin_cases i; exact h1
      rw [hα1]; exact discreteMoment_laplacian1DSecondOrder_one
  · rw [discreteMoment_laplacian1DSecondOrder_two]; norm_num

/-- Homogeneous moment polynomial of `laplacian1DSecondOrder`: $P_2(\xi) = \frac{1}{4}\xi_0^2$. -/
theorem momentPoly_laplacian1DSecondOrder (ξ : Fin 1 → ℝ) :
    momentPoly laplacian1DSecondOrder 2 ξ = ((1 / 4 * ξ 0 ^ 2 : ℝ) : ℂ) := by
  rw [momentPoly_def, piAntidiag_fin1, Finset.sum_singleton,
    discreteMoment_laplacian1DSecondOrder_two]
  have hfac : MultiIndex.factorial (![2] : MultiIndex 1) = 2 := by simp [MultiIndex.factorial_def]
  rw [hfac, MultiIndex.monomial_def, Fin.prod_univ_one]; push_cast; ring

/-- Ellipticity constant $\kappa_2^{(2)} = 1/4$ of `laplacian1DSecondOrder` on the unit sphere
(`eq:lap-kappa`, Eq. (47)). -/
theorem norm_momentPoly_laplacian1DSecondOrder_of_unit {ξ : Fin 1 → ℝ} (hξ : ξ 0 ^ 2 = 1) :
    ‖momentPoly laplacian1DSecondOrder 2 ξ‖ = 1 / 4 := by
  rw [momentPoly_laplacian1DSecondOrder, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  norm_num

/-- Fourier symbol of `laplacian1DSecondOrder`:
$\widehat{H}(\theta) = \frac{1}{2}(\cos\theta_0 - 1)$ (`eq:lap-symbol`). -/
theorem fourierSymbol_laplacian1DSecondOrder (θ : Fin 1 → ℝ) :
    fourierSymbol laplacian1DSecondOrder θ = ((1 / 2 * (Real.cos (θ 0) - 1) : ℝ) : ℂ) := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  rw [fourierSymbol_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_neg, mul_one, mul_zero, Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  linear_combination (1 / 4 : ℂ) * exp_I_add_exp_neg_I (θ 0)

/-- Trigonometric half-angle form of the 1D second-order Laplacian symbol:
$\widehat{H}_2(\theta) = -\sin^2(\theta_0 / 2)$ (Eq. (46)). -/
theorem fourierSymbol_laplacian1DSecondOrder_eq_neg_sin_sq (θ : Fin 1 → ℝ) :
    fourierSymbol laplacian1DSecondOrder θ = ((- (Real.sin (θ 0 / 2)) ^ 2 : ℝ) : ℂ) := by
  rw [fourierSymbol_laplacian1DSecondOrder, cos_eq_one_sub_two_sin_sq_half]; congr 1; ring

/-- Zero set of `laplacian1DSecondOrder` in $[-\pi, \pi]$ is $\{0\}$. -/
theorem fourierSymbol_laplacian1DSecondOrder_eq_zero_iff {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol laplacian1DSecondOrder θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_laplacian1DSecondOrder_eq_neg_sin_sq, Complex.ofReal_eq_zero, neg_eq_zero,
    sq_eq_zero_iff, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])]
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

private lemma exp_neg_I_mul_pi :
    Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
  rw [show -(Complex.I * (Real.pi : ℂ)) = -Complex.I * (Real.pi : ℂ) by ring, exp_neg_I_pi]

/-- Optimal subnormalization of `laplacian1DSecondOrder`:
$\|\widehat{H}\|_\infty = \lambda = 1$ via common phase $\varphi = \pi$ at $\theta^\star = (\pi)$
(`eq:lap-norm`, `eq:lap-optimal`). -/
theorem symbolSupNorm_laplacian1DSecondOrder :
    symbolSupNorm laplacian1DSecondOrder = 1 := by
  rcases laplacian1DSecondOrder_coeffs with ⟨hm1, h0, hp1⟩
  refine symbolSupNorm_eq_one_of_pi_aligned laplacian1DSecondOrder
    subnormalization_laplacian1DSecondOrder Real.pi fun t ht ↦ ?_
  change t ∈ laplacian1DSecondOrderOffsets at ht
  rw [laplacian1DSecondOrderOffsets, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · rw [hm1]; simp only [Matrix.cons_val_zero, Int.cast_neg, Int.cast_one]
    have harg : -Complex.I * ((Real.pi : ℂ) * -1) = Real.pi * Complex.I := by ring
    norm_num [harg, Complex.exp_pi_mul_I, exp_I_pi]
  · rw [h0]; norm_num [exp_I_pi]
  · rw [hp1]; norm_num [exp_neg_I_mul_pi, exp_I_pi]

/-- Closed-form single-mode post-selection probability for `laplacian1DSecondOrder`
(`eq:lap-psucc-mode`):
$p_{\mathrm{succ}}(\ket{\chi_{\theta_k}}) = \frac{1}{4}(1 - \cos\theta_k)^2$. -/
theorem postSelectProb_laplacian1DSecondOrder_fourierBasisVec (N : ℕ) [NeZero N]
    (k : Fin 1 → ZMod N) :
    postSelectProb (ancillaQubits laplacian1DSecondOrder) 1 N
      (shiftLCUUnitary 1 N laplacian1DSecondOrder
        (by rw [subnormalization_laplacian1DSecondOrder]; exact zero_lt_one))
      (fourierBasisVec 1 N k) =
      (1 / 4) * (1 - Real.cos (brillouinFreq N k 0)) ^ 2 := by
  rw [postSelectProb_shiftLCU_eq_norm_sq, subnormalization_laplacian1DSecondOrder, one_pow, div_one,
    stencilCLM_fourierBasisVec, norm_smul, norm_fourierBasisVec, mul_one,
    fourierSymbol_laplacian1DSecondOrder, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Sturm–Schillo wavenumber constant $C_k = (2\pi k)^4 / 16$ (`eq:lap-Ck`). -/
noncomputable def sturmSchilloConstant (k : ℕ) : ℝ :=
  (2 * Real.pi * (k : ℝ)) ^ 4 / 16

/-- $C_1 = \pi^4$ for the fundamental mode $k = 1$ (`eq:lap-Ck`). -/
theorem sturmSchilloConstant_one : sturmSchilloConstant 1 = Real.pi ^ 4 := by
  rw [sturmSchilloConstant]; push_cast; ring

/-- $C_3 = 81\pi^4$ for the third harmonic $k = 3$ (`eq:lap-Ck`). -/
theorem sturmSchilloConstant_three : sturmSchilloConstant 3 = 81 * Real.pi ^ 4 := by
  rw [sturmSchilloConstant]; push_cast; ring

/-- Frequency-scaling ratio $C_3 / C_1 = 81$ (`eq:lap-frequency-ratio`). -/
theorem sturmSchilloConstant_three_div_one :
    sturmSchilloConstant 3 / sturmSchilloConstant 1 = 81 := by
  rw [sturmSchilloConstant_three, sturmSchilloConstant_one]
  field_simp [pow_ne_zero 4 Real.pi_ne_zero]

/-- Safe-band success-probability floor $\kappa_2^2 \delta^4 / (4\lambda^2) = \delta^4 / 64$ for
`laplacian1DSecondOrder` (`eq:lap-safeband`). -/
theorem laplacian1DSecondOrder_safeBand_floor (δ : ℝ) :
    ((1 / 4 : ℝ) ^ 2 * δ ^ 4) / (4 * (subnormalization laplacian1DSecondOrder) ^ 2) =
      δ ^ 4 / 64 := by
  rw [subnormalization_laplacian1DSecondOrder]; ring

/-- Offset set $\{-2, -1, 0, 1, 2\} \subset \mathbb{Z}^1$ of the five-point 1D stencils. -/
def laplacian1DFourthOrderOffsets : Finset (Fin 1 → ℤ) :=
  {![(-2 : ℤ)], ![(-1 : ℤ)], ![0], ![1], ![2]}

private lemma sum_offsets_five {M : Type*} [AddCommMonoid M] (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets) (f : (Fin 1 → ℤ) → M) :
    ∑ t ∈ S.offsets, f t =
      f ![(-2 : ℤ)] + f ![(-1 : ℤ)] + f ![0] + f ![1] + f ![2] := by
  rw [hS, laplacian1DFourthOrderOffsets, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma notMem_fivePoint {y : ℤ} (h1 : y ≠ -2) (h2 : y ≠ -1) (h3 : y ≠ 0)
    (h4 : y ≠ 1) (h5 : y ≠ 2) :
    (![y] : Fin 1 → ℤ) ∉ laplacian1DFourthOrderOffsets := by
  simp [laplacian1DFourthOrderOffsets, funext_iff, h1, h2, h3, h4, h5]

private lemma isSymmetricStencil_fivePoint (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets)
    (hm2 : S.coeff ![(-2 : ℤ)] = S.coeff ![2])
    (hm1 : S.coeff ![(-1 : ℤ)] = S.coeff ![1]) :
    IsSymmetricStencil S := by
  refine isSymmetricStencil_of_1d S fun x ↦ ?_
  rcases eq_or_ne x (-2) with rfl | hxm2; · exact hm2.symm
  rcases eq_or_ne x (-1) with rfl | hxm1; · exact hm1.symm
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne x 1 with rfl | hx1; · exact hm1
  rcases eq_or_ne x 2 with rfl | hx2; · exact hm2
  have h1 := notMem_fivePoint hxm2 hxm1 hx0 hx1 hx2
  have h2 : (![-x] : Fin 1 → ℤ) ∉ laplacian1DFourthOrderOffsets :=
    notMem_fivePoint (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hS] at h1 h2
  rw [S.coeff_of_notMem _ h2, S.coeff_of_notMem _ h1]

/-- Normalized 1D fourth-order Laplacian stencil on $\{-2, -1, 0, 1, 2\}$ with coefficients
$\frac{1}{64}(-1, 16, -30, 16, -1)$ (Eq. (45)). -/
noncomputable def laplacian1DFourthOrder : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DFourthOrderOffsets fun t ↦
    if t 0 = 0 then (-30 / 64 : ℂ)
    else if |t 0| = 1 then (16 / 64 : ℂ)
    else (-1 / 64 : ℂ)

private lemma laplacian1DFourthOrder_coeffs :
    laplacian1DFourthOrder.coeff ![(-2 : ℤ)] = -1 / 64 ∧
    laplacian1DFourthOrder.coeff ![(-1 : ℤ)] = 16 / 64 ∧
    laplacian1DFourthOrder.coeff ![0] = -30 / 64 ∧
    laplacian1DFourthOrder.coeff ![1] = 16 / 64 ∧
    laplacian1DFourthOrder.coeff ![2] = -1 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [laplacian1DFourthOrder, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

/-- The 1D fourth-order Laplacian stencil is reflection-symmetric. -/
theorem isSymmetricStencil_laplacian1DFourthOrder :
    IsSymmetricStencil laplacian1DFourthOrder := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, _, hp1, hp2⟩
  exact isSymmetricStencil_fivePoint laplacian1DFourthOrder rfl (hm2.trans hp2.symm)
    (hm1.trans hp1.symm)

/-- The 1D fourth-order Laplacian stencil has subnormalization $\lambda = 1$. -/
theorem subnormalization_laplacian1DFourthOrder :
    subnormalization laplacian1DFourthOrder = 1 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [subnormalization_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

private lemma discreteMoment_fivePoint (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets) (k : ℕ) :
    discreteMoment S ![k] =
      S.coeff ![(-2 : ℤ)] * (-2 : ℂ) ^ k + S.coeff ![(-1 : ℤ)] * (-1 : ℂ) ^ k +
        S.coeff ![0] * (0 : ℂ) ^ k + S.coeff ![1] * (1 : ℂ) ^ k +
        S.coeff ![2] * (2 : ℂ) ^ k := by
  rw [discreteMoment_def, sum_offsets_five S hS]; simp [MultiIndex.monomial_def]

/-- Zeroth discrete moment of `laplacian1DFourthOrder`: $\mu_0 = 0$. -/
theorem discreteMoment_laplacian1DFourthOrder_zero :
    discreteMoment laplacian1DFourthOrder 0 = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [MultiIndex.monomial_zero_right, mul_one]; norm_num

/-- First discrete moment of `laplacian1DFourthOrder`: $\mu_1 = 0$. -/
theorem discreteMoment_laplacian1DFourthOrder_one :
    discreteMoment laplacian1DFourthOrder ![1] = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Second discrete moment of `laplacian1DFourthOrder`: $\mu_2 = 3/8$. -/
theorem discreteMoment_laplacian1DFourthOrder_two :
    discreteMoment laplacian1DFourthOrder ![2] = 3 / 8 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Third discrete moment of `laplacian1DFourthOrder`: $\mu_3 = 0$. -/
theorem discreteMoment_laplacian1DFourthOrder_three :
    discreteMoment laplacian1DFourthOrder ![3] = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Fourth discrete moment of `laplacian1DFourthOrder`: $\mu_4 = 0$, eliminating the leading
$O(h^2)$ truncation error (Section 6.3). -/
theorem discreteMoment_laplacian1DFourthOrder_four :
    discreteMoment laplacian1DFourthOrder ![4] = 0 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- The 1D fourth-order Laplacian stencil has moment order $m = 2$. -/
theorem hasMomentOrder_laplacian1DFourthOrder :
    HasMomentOrder laplacian1DFourthOrder 2 := by
  refine ⟨fun α hα ↦ ?_, ![2], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 2 := by simpa [MultiIndex.degree_def] using hα
    rcases (by omega : α 0 = 0 ∨ α 0 = 1) with h0 | h1
    · rw [show α = 0 by ext i; fin_cases i; exact h0]
      exact discreteMoment_laplacian1DFourthOrder_zero
    · rw [show α = ![1] by ext i; fin_cases i; exact h1]
      exact discreteMoment_laplacian1DFourthOrder_one
  · rw [discreteMoment_laplacian1DFourthOrder_two]; norm_num

/-- Homogeneous moment polynomial of `laplacian1DFourthOrder`: $P_2(\xi) = \frac{3}{16}\xi_0^2$. -/
theorem momentPoly_laplacian1DFourthOrder (ξ : Fin 1 → ℝ) :
    momentPoly laplacian1DFourthOrder 2 ξ = ((3 / 16 * ξ 0 ^ 2 : ℝ) : ℂ) := by
  rw [momentPoly_def, piAntidiag_fin1, Finset.sum_singleton,
    discreteMoment_laplacian1DFourthOrder_two]
  have hfac : MultiIndex.factorial (![2] : MultiIndex 1) = 2 := by simp [MultiIndex.factorial_def]
  rw [hfac, MultiIndex.monomial_def, Fin.prod_univ_one]; push_cast; ring

/-- Ellipticity constant $\kappa_2^{(4)} = 3/16$ of `laplacian1DFourthOrder` on the unit sphere
(Eq. (47)). -/
theorem norm_momentPoly_laplacian1DFourthOrder_of_unit {ξ : Fin 1 → ℝ} (hξ : ξ 0 ^ 2 = 1) :
    ‖momentPoly laplacian1DFourthOrder 2 ξ‖ = 3 / 16 := by
  rw [momentPoly_laplacian1DFourthOrder, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  norm_num

/-- Certified safe-band floor ratio $(\kappa_2^{(4)} / \kappa_2^{(2)})^2 = 9/16$ comparing the
fourth-order and second-order normalized 1D Laplacian stencils (Eq. (48)). -/
theorem laplacian1DFourthOrder_vs_secondOrder_floor_ratio :
    ((3 / 16 : ℝ) / (1 / 4 : ℝ)) ^ 2 = 9 / 16 := by
  norm_num

/-- Fourier symbol of `laplacian1DFourthOrder` (Eq. (46)):
$\widehat{H}_4(\theta) = -\frac{1}{4}\sin^2(\theta_0/2)\bigl(3 + \sin^2(\theta_0/2)\bigr)$. -/
theorem fourierSymbol_laplacian1DFourthOrder (θ : Fin 1 → ℝ) :
    fourierSymbol laplacian1DFourthOrder θ =
      ((- (1 / 4) * (Real.sin (θ 0 / 2)) ^ 2 * (3 + (Real.sin (θ 0 / 2)) ^ 2) : ℝ) : ℂ) := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [fourierSymbol_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero, mul_neg, mul_one, mul_zero, Complex.exp_zero]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  have he2 : (θ 0 : ℂ) * 2 = ((2 * θ 0 : ℝ) : ℂ) := by push_cast; ring
  rw [he2]
  have htrig :
      (-1 / 32 : ℂ) * (Real.cos (2 * θ 0) : ℂ) + (1 / 2 : ℂ) * (Real.cos (θ 0) : ℂ) - 15 / 32 =
        ((- (1 / 4) * (Real.sin (θ 0 / 2)) ^ 2 * (3 + (Real.sin (θ 0 / 2)) ^ 2) : ℝ) : ℂ) := by
    rw [Real.cos_two_mul (θ 0), cos_eq_one_sub_two_sin_sq_half (θ 0)]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  linear_combination (-1 / 64 : ℂ) * exp_I_add_exp_neg_I (2 * θ 0) +
    (16 / 64 : ℂ) * exp_I_add_exp_neg_I (θ 0) + htrig

/-- Zero set of `laplacian1DFourthOrder` in $[-\pi, \pi]$ is $\{0\}$. -/
theorem fourierSymbol_laplacian1DFourthOrder_eq_zero_iff {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol laplacian1DFourthOrder θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_laplacian1DFourthOrder, Complex.ofReal_eq_zero]
  have hpos : (0 : ℝ) < 3 + Real.sin (θ 0 / 2) ^ 2 := by positivity
  have hprod :
      -(1 / 4 : ℝ) * Real.sin (θ 0 / 2) ^ 2 * (3 + Real.sin (θ 0 / 2) ^ 2) = 0 ↔
        Real.sin (θ 0 / 2) = 0 := by
    refine ⟨fun h ↦ sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin (θ 0 / 2))]),
      fun h ↦ by simp [h]⟩
  rw [hprod, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
    (by linarith [hθ.2, Real.pi_pos])]
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

private lemma exp_I_pi_mul_two :
    Complex.exp (Complex.I * ((Real.pi : ℂ) * 2)) = 1 := by
  rw [show Complex.I * ((Real.pi : ℂ) * 2) = 2 * Real.pi * Complex.I by ring, exp_two_pi_I]

private lemma exp_neg_I_pi_mul_two' :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) * 2))) = 1 := by
  rw [show -(Complex.I * ((Real.pi : ℂ) * 2)) = -(2 * Real.pi * Complex.I) by ring,
    Complex.exp_neg, exp_two_pi_I, inv_one]

private lemma exp_I_mul_pi :
    Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

/-- Optimal subnormalization of `laplacian1DFourthOrder`:
$\|\widehat{H}_4\|_\infty = \lambda = 1$ via common phase $\varphi = \pi$ at $\theta^\star = (\pi)$
(Section 6.3). -/
theorem symbolSupNorm_laplacian1DFourthOrder :
    symbolSupNorm laplacian1DFourthOrder = 1 := by
  rcases laplacian1DFourthOrder_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  refine symbolSupNorm_eq_one_of_pi_aligned laplacian1DFourthOrder
    subnormalization_laplacian1DFourthOrder Real.pi fun t ht ↦ ?_
  change t ∈ laplacian1DFourthOrderOffsets at ht
  rw [laplacian1DFourthOrderOffsets, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [hm2]; norm_num [exp_I_pi_mul_two, exp_I_pi]
  · rw [hm1]; norm_num [exp_I_mul_pi, exp_I_pi]
  · rw [h0]; norm_num [exp_I_pi]
  · rw [hp1]; norm_num [exp_neg_I_mul_pi, exp_I_pi]
  · rw [hp2]; norm_num [exp_neg_I_pi_mul_two', exp_I_pi]

end Laplacian1DComparison

section MultiDimLaplacian

/-- Offset set $\{0\} \cup \{\pm e_i : i \in \mathrm{Fin}\, d\} \subset \mathbb{Z}^d$ of the
$d$-dimensional normalized Laplacian stencil. -/
def laplacianNDOffsets (d : ℕ) : Finset (Fin d → ℤ) :=
  insert 0 ((Finset.univ.image fun i : Fin d ↦ (Pi.single i (1 : ℤ) : Fin d → ℤ)) ∪
    (Finset.univ.image fun i : Fin d ↦ (Pi.single i (-1 : ℤ) : Fin d → ℤ)))

/-- Normalized $d$-dimensional Laplacian stencil ($d \ge 1$) with $c_0 = -1/2$ and
$c_{\pm e_i} = \frac{1}{4d}$ (`subsec:app-symmetric`). -/
noncomputable def laplacianND (d : ℕ) : ShiftStencil d :=
  ShiftStencil.ofFinset (laplacianNDOffsets d) fun t ↦
    (if t = 0 then (-(1 / 2 : ℝ) : ℂ) else 0) +
      ∑ i : Fin d,
        ((if t = Pi.single i (1 : ℤ) then ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) else 0) +
         (if t = Pi.single i (-1 : ℤ) then ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) else 0))

private lemma single_one_ne_zero {d : ℕ} (i : Fin d) :
    (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ 0 := by
  intro h; have hi := congrFun h i; simp at hi

private lemma single_neg_one_ne_zero {d : ℕ} (i : Fin d) :
    (Pi.single i (-1 : ℤ) : Fin d → ℤ) ≠ 0 := by
  intro h; have hi := congrFun h i; simp at hi

private lemma single_one_ne_single_neg_one {d : ℕ} (i j : Fin d) :
    (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ Pi.single j (-1 : ℤ) := by
  intro h
  have hi := congrFun h i
  by_cases hij : i = j
  · subst hij; simp at hi
  · simp [hij] at hi

private lemma single_const_injective {d : ℕ} {α : Type*} [Zero α] {c : α} (hc : c ≠ 0) :
    Function.Injective (fun i : Fin d ↦ (Pi.single i c : Fin d → α)) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  simp [hij, hc] at hi

private lemma sum_laplacianNDOffsets {d : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin d → ℤ) → M) :
    ∑ t ∈ (laplacianND d).offsets, f t =
      f 0 + (∑ i : Fin d, f (Pi.single i (1 : ℤ))) +
        (∑ i : Fin d, f (Pi.single i (-1 : ℤ))) := by
  change ∑ t ∈ laplacianNDOffsets d, f t = _
  rw [laplacianNDOffsets, Finset.sum_insert, Finset.sum_union,
    Finset.sum_image (fun _ _ _ _ h ↦ single_const_injective (by norm_num : (1 : ℤ) ≠ 0) h),
    Finset.sum_image (fun _ _ _ _ h ↦ single_const_injective (by norm_num : (-1 : ℤ) ≠ 0) h),
    add_assoc]
  · refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    rcases Finset.mem_image.mp ht1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨j, _, h⟩
    exact single_one_ne_single_neg_one i j h.symm
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨fun ⟨i, hi⟩ ↦ single_one_ne_zero i hi, fun ⟨i, hi⟩ ↦ single_neg_one_ne_zero i hi⟩

private lemma laplacianND_coeff_zero (d : ℕ) :
    (laplacianND d).coeff 0 = (-(1 / 2 : ℝ) : ℂ) := by
  have hmem : (0 : Fin d → ℤ) ∈ laplacianNDOffsets d := Finset.mem_insert_self 0 _
  rw [laplacianND, ShiftStencil.ofFinset_coeff_of_mem _ _ hmem]
  have h1 : ∀ i : Fin d, (0 : Fin d → ℤ) ≠ Pi.single i (1 : ℤ) :=
    fun i ↦ Ne.symm (single_one_ne_zero i)
  have h2 : ∀ i : Fin d, (0 : Fin d → ℤ) ≠ Pi.single i (-1 : ℤ) :=
    fun i ↦ Ne.symm (single_neg_one_ne_zero i)
  simp [h1, h2]

private lemma laplacianND_coeff_single_one {d : ℕ} (i : Fin d) :
    (laplacianND d).coeff (Pi.single i (1 : ℤ)) = ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) := by
  have hmem : (Pi.single i (1 : ℤ) : Fin d → ℤ) ∈ laplacianNDOffsets d :=
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [laplacianND, ShiftStencil.ofFinset_coeff_of_mem _ _ hmem]
  simp only [single_one_ne_zero i, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [single_one_ne_single_neg_one i i]
  · intro j _ hji
    have h1 : (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ Pi.single j (1 : ℤ) :=
      fun h ↦ hji (single_const_injective (by norm_num : (1 : ℤ) ≠ 0) h).symm
    simp [h1, single_one_ne_single_neg_one i j]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma laplacianND_coeff_single_neg_one {d : ℕ} (i : Fin d) :
    (laplacianND d).coeff (Pi.single i (-1 : ℤ)) = ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) := by
  have hmem : (Pi.single i (-1 : ℤ) : Fin d → ℤ) ∈ laplacianNDOffsets d :=
    Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [laplacianND, ShiftStencil.ofFinset_coeff_of_mem _ _ hmem]
  simp only [single_neg_one_ne_zero i, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [Ne.symm (single_one_ne_single_neg_one i i)]
  · intro j _ hji
    have h1 : (Pi.single i (-1 : ℤ) : Fin d → ℤ) ≠ Pi.single j (-1 : ℤ) :=
      fun h ↦ hji (single_const_injective (by norm_num : (-1 : ℤ) ≠ 0) h).symm
    simp [h1, Ne.symm (single_one_ne_single_neg_one j i)]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- The $d$-dimensional normalized Laplacian stencil is reflection-symmetric. -/
theorem isSymmetricStencil_laplacianND (d : ℕ) :
    IsSymmetricStencil (laplacianND d) := by
  intro t
  by_cases ht : t ∈ laplacianNDOffsets d
  · simp only [laplacianNDOffsets, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at ht
    rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · have hneg : -(Pi.single i (1 : ℤ) : Fin d → ℤ) = Pi.single i (-1 : ℤ) := by
        ext j; by_cases hij : j = i <;> simp [hij]
      rw [hneg, laplacianND_coeff_single_neg_one, laplacianND_coeff_single_one]
    · have hneg : -(Pi.single i (-1 : ℤ) : Fin d → ℤ) = Pi.single i (1 : ℤ) := by
        ext j; by_cases hij : j = i <;> simp [hij]
      rw [hneg, laplacianND_coeff_single_one, laplacianND_coeff_single_neg_one]
  · have hneg_not : -t ∉ laplacianNDOffsets d := by
      intro hmem; apply ht
      simp only [laplacianNDOffsets, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hmem ⊢
      rcases hmem with h0 | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl (neg_eq_zero.mp h0)
      · refine Or.inr (Or.inr ⟨i, ?_⟩)
        ext j; have hj := congrFun hi j; by_cases hij : j = i <;> simp [hij] at hj ⊢ <;> omega
      · refine Or.inr (Or.inl ⟨i, ?_⟩)
        ext j; have hj := congrFun hi j; by_cases hij : j = i <;> simp [hij] at hj ⊢ <;> omega
    rw [(laplacianND d).coeff_of_notMem (-t) hneg_not, (laplacianND d).coeff_of_notMem t ht]

/-- For $d \ge 1$, the $d$-dimensional normalized Laplacian stencil has subnormalization
$\lambda = 1$. -/
theorem subnormalization_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    subnormalization (laplacianND d) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [subnormalization_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by positivity)]
  field_simp [hd_ne]; ring

/-- Zeroth discrete moment of `laplacianND d` ($d \ge 1$): $\mu_0 = 0$. -/
theorem discreteMoment_laplacianND_zero {d : ℕ} (hd : 1 ≤ d) :
    discreteMoment (laplacianND d) 0 = 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteMoment_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, MultiIndex.monomial_zero_right, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp [hd0]; ring

/-- Second-order coordinate moment $\mu_{2 e_i} = \frac{1}{2d}$ of `laplacianND d` ($d \ge 1$). -/
theorem discreteMoment_laplacianND_two_single {d : ℕ} (i : Fin d) :
    discreteMoment (laplacianND d) (Pi.single i 2) = ((1 / (2 * (d : ℝ)) : ℝ) : ℂ) := by
  rw [discreteMoment_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, MultiIndex.monomial_single, Pi.zero_apply, Int.cast_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  have hsum_sign : ∀ s : ℤ, s ^ 2 = 1 →
      (∑ j : Fin d, ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) *
          ((Pi.single j s : Fin d → ℤ) i : ℂ) ^ 2) = ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) := by
    intro s hs
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, ← Int.cast_pow, hs, Int.cast_one, mul_one]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [hsum_sign 1 rfl, hsum_sign (-1) rfl]; push_cast; ring

/-- Every mixed second-order moment $\mu_\alpha$ ($|\alpha| = 2$, $\alpha \neq 2 e_i$) of
`laplacianND d` vanishes. -/
theorem discreteMoment_laplacianND_of_ne_two_single {d : ℕ} {α : MultiIndex d}
    (hα : MultiIndex.degree α = 2) (hne : ∀ i : Fin d, α ≠ Pi.single i 2) :
    discreteMoment (laplacianND d) α = 0 := by
  have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  have hex_other : ∀ i : Fin d, ∃ j : Fin d, j ≠ i ∧ α j ≠ 0 := by
    intro i; by_contra! hall; apply hne i; ext k
    by_cases hki : k = i
    · subst hki
      have hdeg : α k = 2 := by
        rw [← hα, MultiIndex.degree_def, Finset.sum_eq_single k]
        · intro j _ hjk; exact hall j hjk
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      simp [hdeg]
    · simp [hki, hall k hki]
  have hmon_zero : ∀ {v : Fin d → ℤ}, (∃ j : Fin d, v j = 0 ∧ α j ≠ 0) →
      MultiIndex.monomial (fun k ↦ (v k : ℂ)) α = 0 := by
    rintro v ⟨j, hvj, hαj⟩; rw [MultiIndex.monomial_def]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hvj, zero_pow hαj])
  rw [discreteMoment_def, sum_laplacianNDOffsets]
  have h0 : MultiIndex.monomial (fun k ↦ ((0 : Fin d → ℤ) k : ℂ)) α = 0 :=
    hmon_zero (let ⟨k, hk⟩ := Function.ne_iff.mp hα0; ⟨k, rfl, hk⟩)
  have hsign : ∀ (s : ℤ) (i : Fin d),
      MultiIndex.monomial (fun k ↦ ((Pi.single i s : Fin d → ℤ) k : ℂ)) α = 0 := fun s i ↦
    hmon_zero (let ⟨j, hji, hj⟩ := hex_other i; ⟨j, Pi.single_eq_of_ne hji _, hj⟩)
  simp only [h0, hsign 1, hsign (-1), mul_zero, Finset.sum_const_zero, add_zero]

/-- For $d \ge 1$, the $d$-dimensional normalized Laplacian stencil has moment order $m = 2$. -/
theorem hasMomentOrder_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    HasMomentOrder (laplacianND d) 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨fun α hα ↦ ?_, Pi.single i₀ 2, by simp, ?_⟩
  · rcases (by omega : MultiIndex.degree α = 0 ∨ MultiIndex.degree α = 1) with h0 | h1
    · rw [MultiIndex.eq_zero_of_degree_eq_zero h0]; exact discreteMoment_laplacianND_zero hd
    · exact discreteMoment_eq_zero_of_isSymmetric_odd (isSymmetricStencil_laplacianND d)
        (by rw [h1]; exact odd_one)
  · rw [discreteMoment_laplacianND_two_single i₀]
    exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Isotropic second-order moment polynomial of `laplacianND d` ($d \ge 1$):
$P_2(\xi) = \frac{1}{4d} \sum_{i=0}^{d-1} \xi_i^2 = \frac{\|\xi\|_2^2}{4d}$, with ellipticity
constant $\kappa_2 = \frac{1}{4d}$ (`subsec:app-symmetric`). -/
theorem momentPoly_laplacianND {d : ℕ} (ξ : Fin d → ℝ) :
    momentPoly (laplacianND d) 2 ξ =
      ((1 / (4 * (d : ℝ)) * ∑ i : Fin d, ξ i ^ 2 : ℝ) : ℂ) := by
  rw [momentPoly_def]
  let S2 : Finset (MultiIndex d) :=
    Finset.univ.image fun i : Fin d ↦ (Pi.single i 2 : MultiIndex d)
  have hsub : S2 ⊆ Finset.piAntidiag Finset.univ 2 := by
    intro α hα; rcases Finset.mem_image.mp hα with ⟨i, _, rfl⟩
    rw [Finset.mem_piAntidiag]; exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ single_const_injective (by norm_num : (2 : ℕ) ≠ 0) h)]
    have hterm : ∀ i : Fin d,
        (discreteMoment (laplacianND d) (Pi.single i 2) /
            (MultiIndex.factorial (Pi.single i 2 : MultiIndex d) : ℂ)) *
          MultiIndex.monomial (fun j ↦ (ξ j : ℂ)) (Pi.single i 2) =
          ((1 / (4 * (d : ℝ)) * ξ i ^ 2 : ℝ) : ℂ) := by
      intro i; rw [discreteMoment_laplacianND_two_single i, MultiIndex.factorial_single,
        MultiIndex.monomial_single]; push_cast; ring
    simp_rw [hterm, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
  · intro α hα hnot; rw [Finset.mem_piAntidiag] at hα
    have hne : ∀ i : Fin d, α ≠ Pi.single i 2 := fun i hi ↦
      hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
    simp [discreteMoment_laplacianND_of_ne_two_single hα.1 hne]

/-- Fourier symbol of `laplacianND d` ($d \ge 1$):
$\widehat{H}(\theta) = \frac{1}{2d} \sum_{i=0}^{d-1} (\cos\theta_i - 1)$
(`subsec:app-symmetric`). -/
theorem fourierSymbol_laplacianND {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ) :
    fourierSymbol (laplacianND d) θ =
      ((1 / (2 * (d : ℝ)) * ∑ i : Fin d, (Real.cos (θ i) - 1) : ℝ) : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fourierSymbol_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, Pi.zero_apply, Int.cast_zero, mul_zero,
    Finset.sum_const_zero, Complex.exp_zero, mul_one]
  have hdot : ∀ (i : Fin d) (s : ℤ),
      (∑ j : Fin d, (θ j : ℂ) * ((Pi.single i s : Fin d → ℤ) j : ℂ)) =
        (θ i : ℂ) * (s : ℂ) := by
    intro i s; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  simp_rw [hdot, Int.cast_neg, mul_neg, neg_mul, neg_neg]
  simp only [Int.cast_one, mul_one]
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ i : Fin d,
        (((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ i : ℂ))) +
          ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)))) =
        ∑ i : Fin d, ((1 / (2 * (d : ℝ)) * Real.cos (θ i) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, ← neg_mul]
    linear_combination ((1 / (4 * (d : ℂ))) * exp_I_add_exp_neg_I (θ i))
  rw [hcombine]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sub]
  have hhalf : -(1 / 2 : ℂ) = ∑ _x : Fin d, -(1 / (2 * (d : ℂ))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0]
  rw [hhalf, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Zero set of `laplacianND d` ($d \ge 1$) in $[-\pi, \pi]^d$ is $\{0\}$. -/
theorem fourierSymbol_laplacianND_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {θ : Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol (laplacianND d) θ = 0 ↔ θ = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [fourierSymbol_laplacianND hd, Complex.ofReal_eq_zero, mul_eq_zero,
    or_iff_right (by positivity : (1 / (2 * (d : ℝ))) ≠ 0)]
  have hneg_sum :
      (∑ i : Fin d, (Real.cos (θ i) - 1)) = 0 ↔ ∑ i : Fin d, (1 - Real.cos (θ i)) = 0 := by
    have hneg : (∑ i : Fin d, (1 - Real.cos (θ i))) = -∑ i : Fin d, (Real.cos (θ i) - 1) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg, neg_eq_zero]
  rw [hneg_sum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (Real.cos_le_one (θ i)))]
  constructor
  · intro hall; ext i
    have hi : Real.cos (θ i) = 1 := by linarith [hall i (Finset.mem_univ i)]
    have hcos_half := cos_eq_one_sub_two_sin_sq_half (θ i)
    have hsin0 : Real.sin (θ i / 2) = 0 := by nlinarith [sq_nonneg (Real.sin (θ i / 2))]
    have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [(hθ i).1, Real.pi_pos]) (by linarith [(hθ i).2, Real.pi_pos])).mp hsin0
    simp only [Pi.zero_apply]; linarith
  · rintro rfl i _; simp only [Pi.zero_apply, Real.cos_zero, sub_self]

/-- Optimal subnormalization of `laplacianND d` ($d \ge 1$):
$\|\widehat{H}\|_\infty = \lambda = 1$ via common phase $\varphi = \pi$ at
$\theta^\star = (\pi, \dots, \pi)$. -/
theorem symbolSupNorm_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    symbolSupNorm (laplacianND d) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖((1 / (4 * (d : ℝ)) : ℝ) : ℂ)‖ = 1 / (4 * (d : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : ∀ (i : Fin d) (s : ℤ),
      (∑ j : Fin d, (Real.pi : ℂ) * ((Pi.single i s : Fin d → ℤ) j : ℂ)) =
        (Real.pi : ℂ) * (s : ℂ) := by
    intro i s; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [← subnormalization_laplacianND hd]
  refine symbolSupNorm_eq_subnormalization_of_commonPhase (laplacianND d)
    ⟨fun _ ↦ Real.pi, Real.pi, fun _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, fun t ht ↦ ?_⟩
  change t ∈ laplacianNDOffsets d at ht
  simp only [laplacianNDOffsets, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at ht
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [laplacianND_coeff_zero]; norm_num [exp_I_pi]
  · rw [laplacianND_coeff_single_one i, hnorm, hsum]; simp [exp_neg_I_mul_pi, exp_I_pi]
  · rw [laplacianND_coeff_single_neg_one i, hnorm, hsum]
    have harg : -Complex.I * ((Real.pi : ℂ) * (-1 : ℤ)) = Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I, exp_I_pi]

end MultiDimLaplacian

section Biharmonic1D

/-- Normalized 1D biharmonic stencil ($m = 4$) on $\{-2, -1, 0, 1, 2\}$ with coefficients
$c_{\pm 2} = 1/16$, $c_{\pm 1} = -4/16$, and $c_0 = 6/16$ (`eq:biharm-stencil`). -/
noncomputable def biharmonic1D : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DFourthOrderOffsets fun t ↦
    if t 0 = 0 then (6 / 16 : ℂ)
    else if |t 0| = 1 then (-4 / 16 : ℂ)
    else (1 / 16 : ℂ)

private lemma biharmonic1D_coeffs :
    biharmonic1D.coeff ![(-2 : ℤ)] = 1 / 16 ∧
    biharmonic1D.coeff ![(-1 : ℤ)] = -4 / 16 ∧
    biharmonic1D.coeff ![0] = 6 / 16 ∧
    biharmonic1D.coeff ![1] = -4 / 16 ∧
    biharmonic1D.coeff ![2] = 1 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [biharmonic1D, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

/-- The 1D biharmonic stencil is reflection-symmetric. -/
theorem isSymmetricStencil_biharmonic1D :
    IsSymmetricStencil biharmonic1D := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, _, hp1, hp2⟩
  exact isSymmetricStencil_fivePoint biharmonic1D rfl (hm2.trans hp2.symm) (hm1.trans hp1.symm)

/-- The 1D biharmonic stencil has subnormalization $\lambda = 1$. -/
theorem subnormalization_biharmonic1D :
    subnormalization biharmonic1D = 1 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [subnormalization_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Zeroth discrete moment of `biharmonic1D`: $\mu_0 = 0$. -/
theorem discreteMoment_biharmonic1D_zero :
    discreteMoment biharmonic1D 0 = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [MultiIndex.monomial_zero_right, mul_one]; norm_num

/-- First discrete moment of `biharmonic1D`: $\mu_1 = 0$. -/
theorem discreteMoment_biharmonic1D_one :
    discreteMoment biharmonic1D ![1] = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Second discrete moment of `biharmonic1D`: $\mu_2 = 0$. -/
theorem discreteMoment_biharmonic1D_two :
    discreteMoment biharmonic1D ![2] = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Third discrete moment of `biharmonic1D`: $\mu_3 = 0$. -/
theorem discreteMoment_biharmonic1D_three :
    discreteMoment biharmonic1D ![3] = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Fourth discrete moment of `biharmonic1D`: $\mu_4 = 3/2$ (`subsec:app-symmetric`). -/
theorem discreteMoment_biharmonic1D_four :
    discreteMoment biharmonic1D ![4] = 3 / 2 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- The 1D biharmonic stencil has moment order $m = 4$. -/
theorem hasMomentOrder_biharmonic1D :
    HasMomentOrder biharmonic1D 4 := by
  refine ⟨fun α hα ↦ ?_, ![4], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 4 := by simpa [MultiIndex.degree_def] using hα
    rcases (by omega : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3) with h0 | h1 | h2 | h3
    · rw [show α = 0 by ext i; fin_cases i; exact h0]; exact discreteMoment_biharmonic1D_zero
    · rw [show α = ![1] by ext i; fin_cases i; exact h1]; exact discreteMoment_biharmonic1D_one
    · rw [show α = ![2] by ext i; fin_cases i; exact h2]; exact discreteMoment_biharmonic1D_two
    · rw [show α = ![3] by ext i; fin_cases i; exact h3]; exact discreteMoment_biharmonic1D_three
  · rw [discreteMoment_biharmonic1D_four]; norm_num

/-- Homogeneous moment polynomial of `biharmonic1D`: $P_4(\xi) = \frac{1}{16}\xi_0^4$
($\kappa_4 = 1/16$, `subsec:app-symmetric`). -/
theorem momentPoly_biharmonic1D (ξ : Fin 1 → ℝ) :
    momentPoly biharmonic1D 4 ξ = ((1 / 16 * ξ 0 ^ 4 : ℝ) : ℂ) := by
  rw [momentPoly_def, piAntidiag_fin1, Finset.sum_singleton, discreteMoment_biharmonic1D_four]
  have hfac : MultiIndex.factorial (![4] : MultiIndex 1) = 24 := by
    rw [MultiIndex.factorial_def, Fin.prod_univ_one]; decide
  rw [hfac, MultiIndex.monomial_def, Fin.prod_univ_one]; push_cast; ring

/-- Fourier symbol of `biharmonic1D`:
$\widehat{H}(\theta) = \frac{1}{4}(\cos\theta_0 - 1)^2$ (`eq:biharm-symbol`). -/
theorem fourierSymbol_biharmonic1D (θ : Fin 1 → ℝ) :
    fourierSymbol biharmonic1D θ = ((1 / 4 * (Real.cos (θ 0) - 1) ^ 2 : ℝ) : ℂ) := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [fourierSymbol_def, sum_offsets_five _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero, mul_neg, mul_one, mul_zero, Complex.exp_zero]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  have he2 : (θ 0 : ℂ) * 2 = ((2 * θ 0 : ℝ) : ℂ) := by push_cast; ring
  rw [he2]
  have htrig :
      (1 / 8 : ℂ) * (Real.cos (2 * θ 0) : ℂ) - (1 / 2 : ℂ) * (Real.cos (θ 0) : ℂ) + 3 / 8 =
        ((1 / 4 * (Real.cos (θ 0) - 1) ^ 2 : ℝ) : ℂ) := by
    rw [Real.cos_two_mul (θ 0)]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  linear_combination (1 / 16 : ℂ) * exp_I_add_exp_neg_I (2 * θ 0) -
    (4 / 16 : ℂ) * exp_I_add_exp_neg_I (θ 0) + htrig

/-- Zero set of `biharmonic1D` in $[-\pi, \pi]$ is $\{0\}$. -/
theorem fourierSymbol_biharmonic1D_eq_zero_iff {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol biharmonic1D θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_biharmonic1D, Complex.ofReal_eq_zero]
  have hsq : 1 / 4 * (Real.cos (θ 0) - 1) ^ 2 = 0 ↔ Real.sin (θ 0 / 2) = 0 := by
    rw [cos_eq_one_sub_two_sin_sq_half (θ 0)]
    refine ⟨fun h ↦ sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin (θ 0 / 2))]),
      fun h ↦ by simp [h]⟩
  rw [hsq, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
    (by linarith [hθ.2, Real.pi_pos])]
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

/-- Optimal subnormalization of `biharmonic1D`:
$\|\widehat{H}\|_\infty = \lambda = 1$ via common phase $\varphi = 0$ at $\theta^\star = (\pi)$
(`eq:biharm-optimal`). -/
theorem symbolSupNorm_biharmonic1D :
    symbolSupNorm biharmonic1D = 1 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  refine symbolSupNorm_eq_one_of_pi_aligned biharmonic1D
    subnormalization_biharmonic1D 0 fun t ht ↦ ?_
  change t ∈ laplacian1DFourthOrderOffsets at ht
  rw [laplacian1DFourthOrderOffsets, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [hm2]; norm_num [exp_I_pi_mul_two]
  · rw [hm1]; norm_num [exp_I_mul_pi]
  · rw [h0]; norm_num
  · rw [hp1]; norm_num [exp_neg_I_mul_pi]
  · rw [hp2]; norm_num [exp_neg_I_pi_mul_two']

/-- Closed-form single-mode post-selection probability for `biharmonic1D` (`eq:biharm-psucc`):
$p_{\mathrm{succ}}(\ket{\chi_{\theta_k}}) = \frac{1}{16}(\cos\theta_k - 1)^4$. -/
theorem postSelectProb_biharmonic1D_fourierBasisVec (N : ℕ) [NeZero N]
    (k : Fin 1 → ZMod N) :
    postSelectProb (ancillaQubits biharmonic1D) 1 N
      (shiftLCUUnitary 1 N biharmonic1D
        (by rw [subnormalization_biharmonic1D]; exact zero_lt_one))
      (fourierBasisVec 1 N k) =
      (1 / 16) * (Real.cos (brillouinFreq N k 0) - 1) ^ 4 := by
  rw [postSelectProb_shiftLCU_eq_norm_sq, subnormalization_biharmonic1D, one_pow, div_one,
    stencilCLM_fourierBasisVec, norm_smul, norm_fourierBasisVec, mul_one,
    fourierSymbol_biharmonic1D, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

end Biharmonic1D

section AdvectionDiffusion

/-- Spatial reflection $\tilde{S}$ of a shift stencil $S$, with offset set $-T$ and coefficients
$\tilde{c}_t := c_{-t}$ (**Remark 7.1**). -/
def reflectStencil {d : ℕ} (S : ShiftStencil d) : ShiftStencil d where
  offsets := S.offsets.image Neg.neg
  coeff t := S.coeff (-t)
  coeff_of_notMem t ht := by
    apply S.coeff_of_notMem; intro hmem
    exact ht (Finset.mem_image.mpr ⟨-t, hmem, neg_neg t⟩)

private lemma sum_reflectStencil_offsets {d : ℕ} {M : Type*} [AddCommMonoid M]
    (S : ShiftStencil d) (f : (Fin d → ℤ) → M) :
    ∑ t ∈ (reflectStencil S).offsets, f t = ∑ t ∈ S.offsets, f (-t) :=
  Finset.sum_nbij' (fun t ↦ -t) (fun t ↦ -t)
    (fun t ht ↦ by rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩; rwa [neg_neg])
    (fun t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) (fun t _ ↦ congrArg f (neg_neg t).symm)

/-- **Remark 7.1**: spatial reflection transforms discrete moments by
$\mu_\alpha(\tilde{S}) = (-1)^{|\alpha|} \mu_\alpha(S)$. -/
theorem discreteMoment_reflectStencil {d : ℕ} (S : ShiftStencil d) (α : MultiIndex d) :
    discreteMoment (reflectStencil S) α = (-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α := by
  rw [discreteMoment_def, discreteMoment_def, sum_reflectStencil_offsets, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hc : (reflectStencil S).coeff (-t) = S.coeff t := by simp [reflectStencil]
  have hfun : (fun i : Fin d ↦ ((t i : ℂ))) = (-1 : ℂ) • (fun i : Fin d ↦ ((-t) i : ℂ)) := by
    ext i; simp
  rw [hc, hfun, MultiIndex.monomial_smul]
  have hsq : (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree α = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination -(S.coeff t * MultiIndex.monomial (fun i : Fin d ↦ ((-t) i : ℂ)) α) * hsq

/-- **Remark 7.1**: spatial reflection preserves the $\ell^1$ subnormalization
$\lambda(\tilde{S}) = \lambda(S)$. -/
theorem subnormalization_reflectStencil {d : ℕ} (S : ShiftStencil d) :
    subnormalization (reflectStencil S) = subnormalization S := by
  rw [subnormalization_def, subnormalization_def, sum_reflectStencil_offsets]
  simp only [reflectStencil, neg_neg]

/-- **Remark 7.1**: spatial reflection negates the frequency argument of the Fourier symbol:
$\widehat{H}_{\tilde{S}}(\theta) = \widehat{H}_S(-\theta)$. -/
theorem fourierSymbol_reflectStencil {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) :
    fourierSymbol (reflectStencil S) θ = fourierSymbol S (-θ) := by
  rw [fourierSymbol_def, fourierSymbol_def, sum_reflectStencil_offsets]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [reflectStencil, neg_neg]; congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

/-- **Remark 7.1**: $|\widehat{H}_{\tilde{S}}(\theta)| = |\widehat{H}_S(-\theta)|$. -/
theorem norm_fourierSymbol_reflectStencil {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) :
    ‖fourierSymbol (reflectStencil S) θ‖ = ‖fourierSymbol S (-θ)‖ :=
  congrArg norm (fourierSymbol_reflectStencil S θ)

/-- **Remark 7.1** (real stencils): for any stencil with real coefficients, spatial reflection
leaves the symbol magnitude $|\widehat{H}(\theta)|$ invariant. -/
theorem norm_fourierSymbol_reflectStencil_of_real {d : ℕ} (S : ShiftStencil d)
    (hreal : ∀ t ∈ S.offsets, (S.coeff t).im = 0) (θ : Fin d → ℝ) :
    ‖fourierSymbol (reflectStencil S) θ‖ = ‖fourierSymbol S θ‖ := by
  rw [fourierSymbol_reflectStencil]
  have hconj : fourierSymbol S (-θ) = starRingEnd ℂ (fourierSymbol S θ) := by
    rw [fourierSymbol_def, fourierSymbol_def, map_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [map_mul, Complex.conj_eq_iff_im.mpr (hreal t ht), ← Complex.exp_conj]; congr 2
    simp only [map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal,
      map_intCast, Pi.neg_apply, Complex.ofReal_neg]
    have hsum : (∑ x : Fin d, -(θ x : ℂ) * (t x : ℂ)) =
        -∑ x : Fin d, (θ x : ℂ) * (t x : ℂ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  rw [hconj]; change ‖star (fourierSymbol S θ)‖ = ‖fourierSymbol S θ‖; rw [norm_star]

/-- 1D central-difference advection-diffusion stencil on $\{-1, 0, 1\}$ discretizing
$a \partial_x + b \partial_x^2$ (at unit step $h = 1$) with $c_{+1} = a/2 + b$, $c_0 = -2b$, and
$c_{-1} = -a/2 + b$ (`eq:adv-stencil`). -/
noncomputable def advectionDiffusion1D (a b : ℝ) : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DSecondOrderOffsets fun t ↦
    if t 0 = 1 then (((a / 2 + b : ℝ) : ℂ))
    else if t 0 = 0 then (((-2 * b : ℝ) : ℂ))
    else (((-a / 2 + b : ℝ) : ℂ))

private lemma advectionDiffusion1D_coeffs (a b : ℝ) :
    (advectionDiffusion1D a b).coeff ![(-1 : ℤ)] = (((-a / 2 + b : ℝ) : ℂ)) ∧
    (advectionDiffusion1D a b).coeff ![0] = (((-2 * b : ℝ) : ℂ)) ∧
    (advectionDiffusion1D a b).coeff ![1] = (((a / 2 + b : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [advectionDiffusion1D, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

/-- Zeroth discrete moment of `advectionDiffusion1D a b`: $\mu_0 = 0$. -/
theorem discreteMoment_advectionDiffusion1D_zero (a b : ℝ) :
    discreteMoment (advectionDiffusion1D a b) 0 = 0 := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [MultiIndex.monomial_zero_right, mul_one]; push_cast; ring

/-- First discrete moment of `advectionDiffusion1D a b`: $\mu_1 = a$. -/
theorem discreteMoment_advectionDiffusion1D_one (a b : ℝ) :
    discreteMoment (advectionDiffusion1D a b) ![1] = (a : ℂ) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp [MultiIndex.monomial_def]; ring

/-- Second discrete moment of `advectionDiffusion1D a b`: $\mu_2 = 2b$. -/
theorem discreteMoment_advectionDiffusion1D_two (a b : ℝ) :
    discreteMoment (advectionDiffusion1D a b) ![2] = ((2 * b : ℝ) : ℂ) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [discreteMoment_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp [MultiIndex.monomial_def]; ring

/-- Whenever $a \neq 0$, `advectionDiffusion1D a b` has moment order $m = 1$. -/
theorem hasMomentOrder_advectionDiffusion1D {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasMomentOrder (advectionDiffusion1D a b) 1 := by
  refine ⟨fun α hα ↦ ?_, ![1], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 1 := by simpa [MultiIndex.degree_def] using hα
    have h0 : α 0 = 0 := by omega
    rw [show α = 0 by ext i; fin_cases i; exact h0]
    exact discreteMoment_advectionDiffusion1D_zero a b
  · rw [discreteMoment_advectionDiffusion1D_one]; exact Complex.ofReal_ne_zero.mpr ha

/-- **Eq. (`eq:adv-lambda`)**: for $a \ge 0$ and $b \ge 0$, the subnormalization of
`advectionDiffusion1D a b` is $\lambda = 2b + \max(a, 2b) = \mu_2 + \max(\mu_1, \mu_2)$. -/
theorem subnormalization_advectionDiffusion1D {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    subnormalization (advectionDiffusion1D a b) = 2 * b + max a (2 * b) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [subnormalization_def, sum_offsets_three _ rfl, hm1, h0, hp1,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith : -2 * b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ a / 2 + b)]
  rcases le_total a (2 * b) with hle | hge
  · rw [abs_of_nonneg (by linarith), max_eq_right hle]; ring
  · rw [abs_of_nonpos (by linarith), max_eq_left hge]; ring

/-- **Eq. (`eq:adv-symbol`)**: Fourier symbol of `advectionDiffusion1D a b`:
$\widehat{H}(\theta) = 2b(\cos\theta_0 - 1) - i a \sin\theta_0$. -/
theorem fourierSymbol_advectionDiffusion1D (a b : ℝ) (θ : Fin 1 → ℝ) :
    fourierSymbol (advectionDiffusion1D a b) θ =
      ((2 * b * (Real.cos (θ 0) - 1) : ℝ) : ℂ) - Complex.I * ((a * Real.sin (θ 0) : ℝ) : ℂ) := by
  rcases advectionDiffusion1D_coeffs a b with ⟨hm1, h0, hp1⟩
  rw [fourierSymbol_def, sum_offsets_three _ rfl, hm1, h0, hp1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_neg, mul_one, mul_zero, Complex.exp_zero, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg,
    Complex.ofReal_mul]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  linear_combination (b : ℂ) * exp_I_add_exp_neg_I (θ 0) -
    ((a : ℂ) / 2) * exp_I_sub_exp_neg_I (θ 0)

/-- **Eq. (`eq:adv-zeroset`) (pure advection, $b = 0$)**: for $a > 0$, the zero set of
`advectionDiffusion1D a 0` in $[-\pi, \pi]$ is $\{-\pi, 0, \pi\}$. -/
theorem zeroSet_advectionPure {a : ℝ} (ha : 0 < a) {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol (advectionDiffusion1D a 0) θ = 0 ↔
      θ 0 = 0 ∨ θ 0 = -Real.pi ∨ θ 0 = Real.pi := by
  rw [fourierSymbol_advectionDiffusion1D]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_sub, neg_eq_zero, mul_eq_zero,
    Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero, ha.ne', Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk_int : -1 ≤ k ∧ k ≤ 1 :=
      ⟨by exact_mod_cast (by nlinarith [hθ.1, Real.pi_pos] : -(1 : ℝ) ≤ k),
       by exact_mod_cast (by nlinarith [hθ.2, Real.pi_pos] : (k : ℝ) ≤ 1)⟩
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
    · right; left; push_cast at hk; linarith
    · left; push_cast at hk; linarith
    · right; right; push_cast at hk; linarith
  · rintro (h | h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩

/-- **Eq. (`eq:adv-zeroset`) (advection-diffusion, $b > 0$)**: adding diffusion eliminates the
Brillouin-edge zeros, leaving $Z = \{0\}$ in $[-\pi, \pi]$. -/
theorem zeroSet_advectionDiffusion {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol (advectionDiffusion1D a b) θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_advectionDiffusion1D, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.zero_re,
    Complex.sub_im, Complex.zero_im, zero_sub, neg_eq_zero, mul_eq_zero]
  refine ⟨fun ⟨hre, _⟩ ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hcos1 : Real.cos (θ 0) = 1 := by
    rcases hre with (h2 | hb0) | hcos <;> [norm_num at h2; linarith; linarith]
  have hcos_half := cos_eq_one_sub_two_sin_sq_half (θ 0)
  have hsin0 : Real.sin (θ 0 / 2) = 0 := by nlinarith [sq_nonneg (Real.sin (θ 0 / 2))]
  have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).mp hsin0
  linarith

/-- **Jordan's inequality**: $\frac{2}{\pi} x \le \sin x$ for all $x \in [0, \pi/2]$. -/
theorem two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have hpi_pos := Real.pi_pos
  have hhalf_pos : 0 < Real.pi / 2 := half_pos hpi_pos
  let w : ℝ := x / (Real.pi / 2)
  have hconv := strictConcaveOn_sin_Icc.concaveOn.2
    ⟨le_rfl, hpi_pos.le⟩ ⟨hhalf_pos.le, half_le_self hpi_pos.le⟩
    (sub_nonneg.mpr ((div_le_one hhalf_pos).mpr hxpi)) (div_nonneg hx0 hhalf_pos.le)
    (sub_add_cancel 1 w)
  have hcomb : (1 - w) • (0 : ℝ) + w • (Real.pi / 2) = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, w]; exact div_mul_cancel₀ x hhalf_pos.ne'
  rw [hcomb, Real.sin_zero, Real.sin_pi_div_two] at hconv
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
  rwa [show x / (Real.pi / 2) = (2 / Real.pi) * x by field_simp [hpi_pos.ne']] at hconv

private lemma sin_abs_eq_abs_sin {y : ℝ} (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.sin |y| = |Real.sin y| := by
  rcases le_total 0 y with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hy.2)]
  · rw [abs_of_nonpos hnonpos, Real.sin_neg]
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hnonpos) (by linarith [hy.1])
    rw [Real.sin_neg] at h; rw [abs_of_nonpos (by linarith)]

/-- **Lemma 7.2 (`lem:adv-pure`, Pure Advection)**: for $b = 0$ and $a > 0$,
$|\widehat{H}(\theta)| \ge \frac{2a}{\pi} \min(|\theta_0|, \pi - |\theta_0|)$ for every
$\theta_0 \in [-\pi, \pi]$. -/
theorem norm_fourierSymbol_advectionPure_ge {a : ℝ} (ha : 0 < a) {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    (2 * a / Real.pi) * min |θ 0| (Real.pi - |θ 0|) ≤
      ‖fourierSymbol (advectionDiffusion1D a 0) θ‖ := by
  rw [fourierSymbol_advectionDiffusion1D]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_sub, norm_neg, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  set d : ℝ := min |θ 0| (Real.pi - |θ 0|)
  have hd0 : 0 ≤ d := le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr hθ))
  have hdpi : d ≤ Real.pi / 2 := by
    by_cases hle : |θ 0| ≤ Real.pi / 2
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (by linarith)
  have hsin_eq : Real.sin d = |Real.sin (θ 0)| := by
    dsimp [d]; by_cases hle : |θ 0| ≤ Real.pi / 2
    · rw [min_eq_left (by linarith), sin_abs_eq_abs_sin hθ]
    · rw [min_eq_right (by linarith), Real.sin_pi_sub, sin_abs_eq_abs_sin hθ]
  have hjordan := two_div_pi_mul_le_sin hd0 hdpi
  rw [hsin_eq] at hjordan
  calc
    2 * a / Real.pi * d = a * ((2 / Real.pi) * d) := by ring
    _ ≤ a * |Real.sin (θ 0)| := mul_le_mul_of_nonneg_left hjordan ha.le

/-- Sharpness of **Lemma 7.2** at $\theta_0 = \pi / 2$: $|\widehat{H}(\pi / 2)| = |a|$. -/
theorem norm_fourierSymbol_advectionPure_at_pi_div_two (a : ℝ) :
    ‖fourierSymbol (advectionDiffusion1D a 0) (fun _ ↦ Real.pi / 2)‖ = |a| := by
  rw [fourierSymbol_advectionDiffusion1D]; simp [Real.sin_pi_div_two]

/-- Sharpness of **Lemma 7.2** at $\theta_0 = -\pi / 2$: $|\widehat{H}(-\pi / 2)| = |a|$. -/
theorem norm_fourierSymbol_advectionPure_at_neg_pi_div_two (a : ℝ) :
    ‖fourierSymbol (advectionDiffusion1D a 0) (fun _ ↦ -Real.pi / 2)‖ = |a| := by
  have harg : (-Real.pi / 2 : ℝ) = -(Real.pi / 2) := by ring
  rw [fourierSymbol_advectionDiffusion1D]; simp [harg, Real.sin_neg, Real.sin_pi_div_two]

/-- **Eq. (`eq:adv-pure-succ`)**: safe-band success-probability prefactor for pure advection
($a > 0$, $b = 0$, $\lambda = a$): $(2a/\pi)^2 \delta^2 / \lambda^2 = (4/\pi^2) \delta^2$. -/
theorem advectionPure_safeBand_prefactor {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    ((2 * a / Real.pi) ^ 2 * δ ^ 2) / (subnormalization (advectionDiffusion1D a 0)) ^ 2 =
      (4 / Real.pi ^ 2) * δ ^ 2 := by
  rw [subnormalization_advectionDiffusion1D ha.le le_rfl]
  simp only [mul_zero, zero_add, max_eq_left ha.le]
  have ha0 := ha.ne'; field_simp [ha0]; ring

/-- **Lemma 7.3 (`lem:adv-diff`, Advection-Diffusion)**: for $a > 0$ and $b > 0$,
$|\widehat{H}(\theta)| \ge \frac{2}{\pi} \min(a, 2b) |\theta_0|$ for every
$\theta_0 \in [-\pi, \pi]$. -/
theorem norm_fourierSymbol_advectionDiffusion_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {θ : Fin 1 → ℝ} (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    (2 / Real.pi) * min a (2 * b) * |θ 0| ≤
      ‖fourierSymbol (advectionDiffusion1D a b) θ‖ := by
  have hpi_pos := Real.pi_pos
  have hmin_nonneg : 0 ≤ min a (2 * b) := le_min ha.le (by positivity)
  have hnorm_sq :
      ‖fourierSymbol (advectionDiffusion1D a b) θ‖ ^ 2 =
        (2 * b * (Real.cos (θ 0) - 1)) ^ 2 + (a * Real.sin (θ 0)) ^ 2 := by
    rw [fourierSymbol_advectionDiffusion1D, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul, zero_sub]
    ring
  set u : ℝ := 1 - Real.cos (θ 0)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Real.cos_le_one (θ 0))
  have hu2 : u ≤ 2 := by linarith [Real.neg_one_le_cos (θ 0)]
  have hsin_sq : Real.sin (θ 0) ^ 2 = u * (2 - u) := by
    have hsc := Real.sin_sq_add_cos_sq (θ 0)
    have hcos_eq : Real.cos (θ 0) = 1 - u := by dsimp [u]; ring
    rw [hcos_eq] at hsc; linarith
  have hquad :
      (2 * b * (Real.cos (θ 0) - 1)) ^ 2 + (a * Real.sin (θ 0)) ^ 2 =
        u * (((2 * b) ^ 2 - a ^ 2) * u + 2 * a ^ 2) := by
    have hcos_sub : Real.cos (θ 0) - 1 = -u := by dsimp [u]; ring
    rw [mul_pow a (Real.sin (θ 0)) 2, hsin_sq, hcos_sub]; ring
  have hlin_ge : 2 * (min a (2 * b)) ^ 2 ≤ ((2 * b) ^ 2 - a ^ 2) * u + 2 * a ^ 2 := by
    rcases le_total a (2 * b) with hle | hge
    · rw [min_eq_left hle]; have : 0 ≤ (2 * b) ^ 2 - a ^ 2 := by nlinarith
      nlinarith
    · rw [min_eq_right hge]; have : (2 * b) ^ 2 - a ^ 2 ≤ 0 := by nlinarith
      nlinarith
  have hu_sin : 2 * u = 4 * Real.sin (θ 0 / 2) ^ 2 := by
    have hcos_half := cos_eq_one_sub_two_sin_sq_half (θ 0); dsimp [u]; linarith
  have hjordan := two_div_pi_mul_le_sin
    (by positivity : 0 ≤ |θ 0| / 2) (by linarith [abs_le.mpr hθ] : |θ 0| / 2 ≤ Real.pi / 2)
  have hsin_half_abs : Real.sin (|θ 0| / 2) = |Real.sin (θ 0 / 2)| := by
    rw [show |θ 0| / 2 = |θ 0 / 2| by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
    exact sin_abs_eq_abs_sin ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [hsin_half_abs] at hjordan
  have hsq_half : ((2 / Real.pi) * |θ 0|) ^ 2 ≤ 4 * Real.sin (θ 0 / 2) ^ 2 := by
    have hmul2 : (2 / Real.pi) * |θ 0| ≤ 2 * |Real.sin (θ 0 / 2)| := by linarith
    have hnonneg_lhs : 0 ≤ (2 / Real.pi) * |θ 0| := by positivity
    nlinarith [sq_abs (Real.sin (θ 0 / 2))]
  have hbound_sq :
      ((2 / Real.pi) * min a (2 * b) * |θ 0|) ^ 2 ≤
        ‖fourierSymbol (advectionDiffusion1D a b) θ‖ ^ 2 := by
    rw [hnorm_sq, hquad]
    calc
      ((2 / Real.pi) * min a (2 * b) * |θ 0|) ^ 2
        = ((2 / Real.pi) * |θ 0|) ^ 2 * (min a (2 * b)) ^ 2 := by ring
      _ ≤ (4 * Real.sin (θ 0 / 2) ^ 2) * (min a (2 * b)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_half (sq_nonneg _)
      _ = u * (2 * (min a (2 * b)) ^ 2) := by linear_combination -(min a (2 * b)) ^ 2 * hu_sin
      _ ≤ u * (((2 * b) ^ 2 - a ^ 2) * u + 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left hlin_ge hu0
  have hnonneg_rhs : 0 ≤ ‖fourierSymbol (advectionDiffusion1D a b) θ‖ := norm_nonneg _
  have hnonneg_lhs : 0 ≤ (2 / Real.pi) * min a (2 * b) * |θ 0| := by positivity
  nlinarith

/-- Sharpness of **Lemma 7.3** at $\theta_0 = \pi$ when $\mu_1 > \mu_2$ ($a > 2b$):
$|\widehat{H}(\pi)| = 4b = 2\mu_2$. -/
theorem norm_fourierSymbol_advectionDiffusion_at_pi {a b : ℝ} (hb : 0 ≤ b) :
    ‖fourierSymbol (advectionDiffusion1D a b) (fun _ ↦ Real.pi)‖ = 4 * b := by
  rw [fourierSymbol_advectionDiffusion1D]
  simp only [Real.cos_pi, Real.sin_pi, mul_zero, Complex.ofReal_zero, sub_zero, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_nonpos (by linarith)]; ring

/-- **Eq. (`eq:adv-diff-succ`)**: safe-band success-probability prefactor for advection-diffusion
($a > 0$, $b > 0$, $\lambda = 2b + \max(a, 2b) = \mu_2 + \max(\mu_1, \mu_2)$):
$\frac{(2/\pi \cdot \min(a, 2b))^2 \delta^2}{\lambda^2} =
 \frac{4}{\pi^2} \frac{\min(a, 2b)^2}{(2b + \max(a, 2b))^2} \delta^2$. -/
theorem advectionDiffusion_safeBand_prefactor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (δ : ℝ) :
    (((2 / Real.pi) * min a (2 * b)) ^ 2 * δ ^ 2) /
      (subnormalization (advectionDiffusion1D a b)) ^ 2 =
      (4 / Real.pi ^ 2) * (min a (2 * b) ^ 2 / (2 * b + max a (2 * b)) ^ 2) * δ ^ 2 := by
  rw [subnormalization_advectionDiffusion1D ha.le hb.le]; ring

/-- Two-dimensional directional pure-advection stencil discretizing
$a \partial_{x_0} + 0 \partial_{x_1}$ on $\{(1, 0), (-1, 0)\}$ with $c_{(1, 0)} = a / 2$ and
$c_{(-1, 0)} = -a / 2$ (Section 7.2). -/
noncomputable def advection2DDirectional (a : ℝ) : ShiftStencil 2 :=
  ShiftStencil.ofFinset {![(1 : ℤ), 0], ![(-1 : ℤ), 0]} fun t ↦
    if t 0 = 1 then ((a / 2 : ℝ) : ℂ) else ((-a / 2 : ℝ) : ℂ)

private lemma advection2DDirectional_coeffs (a : ℝ) :
    (advection2DDirectional a).coeff ![(1 : ℤ), 0] = ((a / 2 : ℝ) : ℂ) ∧
    (advection2DDirectional a).coeff ![(-1 : ℤ), 0] = ((-a / 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩ <;>
    (rw [advection2DDirectional, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

private lemma sum_advection2DOffsets {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ℤ) → M) :
    ∑ t ∈ ({![(1 : ℤ), 0], ![(-1 : ℤ), 0]} : Finset (Fin 2 → ℤ)), f t =
      f ![(1 : ℤ), 0] + f ![(-1 : ℤ), 0] := by
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma discreteMoment_advection2DDirectional_one_zero (a : ℝ) :
    discreteMoment (advection2DDirectional a) ![1, 0] = (a : ℂ) := by
  rcases advection2DDirectional_coeffs a with ⟨hp1, hm1⟩
  rw [discreteMoment_def]; change ∑ t ∈ {![(1 : ℤ), 0], ![(-1 : ℤ), 0]}, _ = _
  rw [sum_advection2DOffsets, hp1, hm1]
  simp [MultiIndex.monomial_def, Fin.prod_univ_two]; ring

/-- When $a \neq 0$, `advection2DDirectional a` has moment order $m = 1$. -/
theorem hasMomentOrder_advection2DDirectional {a : ℝ} (ha : a ≠ 0) :
    HasMomentOrder (advection2DDirectional a) 1 := by
  rcases advection2DDirectional_coeffs a with ⟨hp1, hm1⟩
  refine ⟨fun α hα ↦ ?_, ![1, 0], by simp [MultiIndex.degree_def, Fin.sum_univ_two], ?_⟩
  · have hdeg : α 0 + α 1 < 1 := by simpa [MultiIndex.degree_def, Fin.sum_univ_two] using hα
    rw [show α = 0 by ext i; fin_cases i <;> simp <;> omega, discreteMoment_zero]
    change ∑ t ∈ {![(1 : ℤ), 0], ![(-1 : ℤ), 0]}, _ = _
    rw [sum_advection2DOffsets, hp1, hm1]; push_cast; ring
  · rw [discreteMoment_advection2DDirectional_one_zero]; exact Complex.ofReal_ne_zero.mpr ha

/-- First-order moment polynomial of `advection2DDirectional a`: $P_1(\xi) = a \xi_0$
(Section 7.2). -/
theorem momentPoly_advection2DDirectional (a : ℝ) (ξ : Fin 2 → ℝ) :
    momentPoly (advection2DDirectional a) 1 ξ = ((a * ξ 0 : ℝ) : ℂ) := by
  rcases advection2DDirectional_coeffs a with ⟨hp1, hm1⟩
  rw [momentPoly_def]
  have hanti : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 1 = {![1, 0], ![0, 1]} := by
    ext α
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_two, Finset.mem_univ, implies_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
    by_cases h0 : α 0 = 1
    · left; ext i; fin_cases i <;> simp [h0]; omega
    · right; ext i; fin_cases i <;> simp <;> omega
  have hμ01 : discreteMoment (advection2DDirectional a) ![0, 1] = 0 := by
    rw [discreteMoment_def]; change ∑ t ∈ {![(1 : ℤ), 0], ![(-1 : ℤ), 0]}, _ = _
    rw [sum_advection2DOffsets, hp1, hm1]; simp [MultiIndex.monomial_def, Fin.prod_univ_two]
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_singleton,
    discreteMoment_advection2DDirectional_one_zero, hμ01,
    show MultiIndex.factorial (![1, 0] : MultiIndex 2) = 1 by simp [MultiIndex.factorial_def],
    MultiIndex.monomial_def, Fin.prod_univ_two]
  simp
/-- Non-ellipticity of `advection2DDirectional a` in $d = 2$ (Section 7.2): the moment polynomial
$P_1(\xi) = a \xi_0$ vanishes at the unit vector $\xi = (0, 1)$, so $\kappa_1 = 0$. -/
theorem momentPoly_advection2DDirectional_vanishes_on_unit_circle (a : ℝ) :
    momentPoly (advection2DDirectional a) 1 ![0, 1] = 0 ∧
      (![0, 1] : Fin 2 → ℝ) 0 ^ 2 + (![0, 1] : Fin 2 → ℝ) 1 ^ 2 = 1 := by
  rw [momentPoly_advection2DDirectional]; simp
end AdvectionDiffusion
end Papers.arxiv_2607_11596
