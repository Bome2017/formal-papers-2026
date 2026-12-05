module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2607_18995.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Toeplitz Chain Spectrum, Parity Zero Mode, and Continuum Scaling

Exact spectral theory, parity dichotomy, and continuum-limit scaling for the uniform
skew-symmetric tridiagonal chain $\mathsf{L}_N(\gamma)$ in Part 3 of `arXiv:2607.18995v1`, proved
under standard Lean axioms:

1. **Exact Toeplitz eigensystem**: eigenvalues $\lambda_j = 2i\gamma\cos((j+1)\pi/(N+1))$,
   standing-wave eigenvectors $v_{j,k} = i^k \sin((j+1)(k+1)\pi/(N+1))$, spectral injectivity for
   $\gamma \neq 0$, and characteristic polynomial factorization over $\mathbb{C}$.
2. **Odd-$N$ zero mode and universal axial leakage**: vanishing central mode for $N = 2m + 1$,
   explicit real null vector `oddChainNullVec`, unit normalization, and permanent nonzero
   projection onto volumetric axial forcing $\mathbf{f}_0$ across all odd chain lengths.
3. **Even-$N$ positive spectrum and continuum scaling**: non-vanishing eigenvalues and determinant
   for $N = 2m$ ($\gamma \neq 0$), slowest frequency $\omega_{\mathrm{slow}} =
   2\gamma\sin(\pi/(4m+2)) = 2\gamma\cos(m\pi/(2m+1))$, $\gamma\pi/N$ softening, and linear
   containment-period scaling $T_{\mathrm{slow}}/(2m) \to 2/\gamma$.

## Main declarations

* `Papers.«arxiv-2607.18995».toeplitzEigval`, `Papers.«arxiv-2607.18995».toeplitzEigvec`,
  `Papers.«arxiv-2607.18995».mulVec_uniformSkewChain_toeplitzEigvec`,
  `Papers.«arxiv-2607.18995».charpoly_uniformSkewChain`
* `Papers.«arxiv-2607.18995».oddChainNullVec`, `Papers.«arxiv-2607.18995».oddChainUnitNullVec`,
  `Papers.«arxiv-2607.18995».dotProduct_oddChainNullVec_axialForcing`
* `Papers.«arxiv-2607.18995».evenMinFreq`, `Papers.«arxiv-2607.18995».evenSlowPeriod`,
  `Papers.«arxiv-2607.18995».tendsto_two_mul_mul_evenMinFreq`,
  `Papers.«arxiv-2607.18995».tendsto_evenSlowPeriod_div_two_mul`

## Source correspondence

* `Paper3_Upscaling.tex` (`arXiv:2607.18995v1`): `\label{sec:sim2}`, `\label{sec:sim3}`,
  `\label{eq:spectral_scaling_limit}`, `\label{sec:spectral_scaling}`,
  `\label{eq:toeplitz_spectrum}`.
* `Paper3_Upscaling_Supplement.tex` (`arXiv:2607.18995v1`): `\label{sec:S1}`.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix Polynomial

/-! ### 1. Exact Toeplitz Eigenvalues and Eigenvectors -/

/-- Complex Toeplitz eigenvalue $\lambda_j = 2i\gamma \cos((j+1)\pi/(N+1))$ of
$\mathsf{L}_N(\gamma)$. -/
noncomputable def toeplitzEigval (N : ℕ) (γ : ℝ) (j : Fin N) : ℂ :=
  2 * Complex.I * (γ : ℂ) * Complex.cos (((j : ℕ) + 1 : ℂ) * Real.pi / (N + 1 : ℂ))

theorem toeplitzEigval_def (N : ℕ) (γ : ℝ) : toeplitzEigval N γ = fun j : Fin N ↦
    2 * Complex.I * (γ : ℂ) * Complex.cos (((j : ℕ) + 1 : ℂ) * Real.pi / (N + 1 : ℂ)) := by rfl

@[simp]
theorem toeplitzEigval_apply (N : ℕ) (γ : ℝ) (j : Fin N) : toeplitzEigval N γ j =
    2 * Complex.I * (γ : ℂ) * Complex.cos (((j : ℕ) + 1 : ℂ) * Real.pi / (N + 1 : ℂ)) := by rfl

/-- Standing-wave complex eigenvector $v_{j,k} = i^k \sin((j+1)(k+1)\pi/(N+1))$ of
$\mathsf{L}_N(\gamma)$. -/
noncomputable def toeplitzEigvec (N : ℕ) (j k : Fin N) : ℂ :=
  Complex.I ^ (k : ℕ) *
    Complex.ofReal (Real.sin (((j : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ)))

theorem toeplitzEigvec_def (N : ℕ) (j : Fin N) : toeplitzEigvec N j = fun k : Fin N ↦
    Complex.I ^ (k : ℕ) * Complex.ofReal
      (Real.sin (((j : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ))) := by rfl

@[simp]
theorem toeplitzEigvec_apply (N : ℕ) (j k : Fin N) : toeplitzEigvec N j k =
    Complex.I ^ (k : ℕ) * Complex.ofReal
      (Real.sin (((j : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ))) := by rfl

private lemma toeplitz_angle_Ioo (N : ℕ) (j : Fin N) :
    (((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ)) ∈ Set.Ioo 0 Real.pi := by
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have hj : ((j : ℕ) + 1 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right j.2 1
  nlinarith [Real.pi_pos]

private lemma toeplitz_angle_Icc (N : ℕ) (j : Fin N) :
    (((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ)) ∈ Set.Icc 0 Real.pi :=
  Set.Ioo_subset_Icc_self (toeplitz_angle_Ioo N j)

/-- Representation of `toeplitzEigval` via the real cosine of $(j+1)\pi/(N+1)$. -/
theorem toeplitzEigval_eq_ofReal_cos (N : ℕ) (γ : ℝ) (j : Fin N) : toeplitzEigval N γ j =
    2 * Complex.I * (γ : ℂ) *
      Complex.ofReal (Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ))) := by
  rw [toeplitzEigval_apply, Complex.ofReal_cos]; congr 2; push_cast; rfl

/-- Modulus of a Toeplitz eigenvalue: $\|\lambda_j\| = 2|\gamma|\,|\cos((j+1)\pi/(N+1))|$. -/
theorem norm_toeplitzEigval (N : ℕ) (γ : ℝ) (j : Fin N) : ‖toeplitzEigval N γ j‖ =
    2 * |γ| * |Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ))| := by
  rw [toeplitzEigval_eq_ofReal_cos, norm_mul, norm_mul, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]

/-- Conjugate-pair reflection symmetry under mode reversal: $\lambda_{N-1-j} = -\lambda_j$. -/
theorem toeplitzEigval_rev (N : ℕ) (γ : ℝ) (j : Fin N) :
    toeplitzEigval N γ j.rev = -toeplitzEigval N γ j := by
  rw [toeplitzEigval_eq_ofReal_cos, toeplitzEigval_eq_ofReal_cos]
  have hnat : (j.rev : ℕ) + 1 = N - (j : ℕ) := by rw [Fin.val_rev]; omega
  have hcast : ((j.rev : ℕ) + 1 : ℝ) = (N : ℝ) - (j : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hnat, Nat.cast_sub j.2.le]
  have hrev : (((j.rev : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ)) =
      Real.pi - (((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ)) := by
    have hpos : (N + 1 : ℝ) ≠ 0 := by positivity
    rw [hcast]; field_simp; ring
  rw [hrev, Real.cos_pi_sub, Complex.ofReal_neg]; ring

/-- Every standing-wave mode vector `toeplitzEigvec N j` is nonzero. -/
theorem toeplitzEigvec_ne_zero (N : ℕ) (j : Fin N) : toeplitzEigvec N j ≠ 0 := fun h ↦ by
  have h0 := congr_fun h ⟨0, Nat.zero_lt_of_lt j.2⟩
  simp only [toeplitzEigvec_apply, pow_zero, Nat.cast_zero, zero_add, mul_one, one_mul,
    Pi.zero_apply, Complex.ofReal_eq_zero] at h0
  have hIoo := toeplitz_angle_Ioo N j
  exact (Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2).ne' h0

private lemma mulVec_uniformSkewChain_map_apply {R : Type*} [CommRing R] (N : ℕ) (γ : ℝ)
    (f : ℝ →+* R) (v : Fin N → R) (k : Fin N) :
    (((uniformSkewChain N γ).map f) *ᵥ v) k =
      (if hk : (k : ℕ) + 1 < N then f γ * v ⟨(k : ℕ) + 1, hk⟩ else 0) +
        (if hk0 : 0 < (k : ℕ) then f (-γ) * v ⟨(k : ℕ) - 1, by omega⟩ else 0) := by
  classical
  rw [mulVec, dotProduct]
  have hterm : ∀ l : Fin N, ((uniformSkewChain N γ).map f) k l * v l =
      (if (k : ℕ) + 1 = (l : ℕ) then f γ * v l else 0) +
        (if (k : ℕ) = (l : ℕ) + 1 then f (-γ) * v l else 0) := fun l ↦ by
    rw [Matrix.map_apply, uniformSkewChain_apply]; split_ifs <;> simp_all; omega
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hk
    · refine (Finset.sum_eq_single ⟨(k : ℕ) + 1, hk⟩ (fun l _ hl ↦ ?_) (by simp)).trans (by simp)
      simp only [ite_eq_right_iff]; exact fun hkl ↦ absurd (Fin.ext hkl.symm) hl
    · exact Finset.sum_eq_zero fun l _ ↦ by simp only [ite_eq_right_iff]; omega
  · split_ifs with hk0
    · refine (Finset.sum_eq_single ⟨(k : ℕ) - 1, by omega⟩ (fun l _ hl ↦ ?_) (by simp)).trans ?_
      · simp only [ite_eq_right_iff]; exact fun _ ↦ absurd (Fin.ext (by dsimp; omega)) hl
      · have hk1 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
        simp [← hk1]
    · exact Finset.sum_eq_zero fun l _ ↦ by simp only [ite_eq_right_iff]; omega

/-- Exact eigenvector equation $\mathsf{L}_N(\gamma)\,\mathbf{v}_j = \lambda_j \mathbf{v}_j$ for
the uniform skew-symmetric Toeplitz chain. -/
theorem mulVec_uniformSkewChain_toeplitzEigvec (N : ℕ) (γ : ℝ) (j : Fin N) :
    ((uniformSkewChain N γ).map (algebraMap ℝ ℂ)) *ᵥ toeplitzEigvec N j =
      toeplitzEigval N γ j • toeplitzEigvec N j := by
  ext k
  rw [mulVec_uniformSkewChain_map_apply, Pi.smul_apply, smul_eq_mul,
    toeplitzEigval_eq_ofReal_cos, toeplitzEigvec_apply]
  set θ : ℝ := ((j : ℕ) + 1 : ℝ) * Real.pi / (N + 1 : ℝ)
  have halg : ∀ x : ℝ, algebraMap ℝ ℂ x = (x : ℂ) := fun _ ↦ rfl
  have h_arg : ∀ m : ℝ, ((j : ℕ) + 1 : ℝ) * m * Real.pi / (N + 1 : ℝ) = m * θ := fun m ↦ by
    dsimp [θ]; ring
  have h_right : (if hk : (k : ℕ) + 1 < N then
        (algebraMap ℝ ℂ γ) * toeplitzEigvec N j ⟨(k : ℕ) + 1, hk⟩ else 0) =
      (γ : ℂ) * Complex.I * Complex.I ^ (k : ℕ) *
        Complex.ofReal (Real.sin ((((k : ℕ) : ℝ) + 2) * θ)) := by
    split_ifs with hk
    · have hc : (((⟨(k : ℕ) + 1, hk⟩ : Fin N) : ℕ) + 1 : ℝ) = ((k : ℕ) : ℝ) + 2 := by
        push_cast; ring
      rw [toeplitzEigvec_apply, halg, hc, h_arg, pow_succ]; ring
    · have hkN : ((k : ℕ) : ℝ) + 2 = (N + 1 : ℝ) := by
        exact_mod_cast (show (k : ℕ) + 2 = N + 1 by omega)
      have hmul : (((k : ℕ) : ℝ) + 2) * θ = (((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [θ]; rw [hkN, mul_div_cancel₀ _ (by positivity)]; push_cast; ring
      rw [hmul, Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]
  have h_left : (if hk0 : 0 < (k : ℕ) then
        (algebraMap ℝ ℂ (-γ)) * toeplitzEigvec N j ⟨(k : ℕ) - 1, by omega⟩ else 0) =
      (γ : ℂ) * Complex.I * Complex.I ^ (k : ℕ) * Complex.ofReal (Real.sin ((k : ℝ) * θ)) := by
    split_ifs with hk0
    · have hc : (((⟨(k : ℕ) - 1, by omega⟩ : Fin N) : ℕ) + 1 : ℝ) = (k : ℝ) := by
        exact_mod_cast (show (k : ℕ) - 1 + 1 = (k : ℕ) by omega)
      have hpow : Complex.I ^ (k : ℕ) = Complex.I ^ ((k : ℕ) - 1) * Complex.I := by
        conv_lhs => rw [show (k : ℕ) = (k : ℕ) - 1 + 1 by omega, pow_succ]
      rw [toeplitzEigvec_apply, halg, Complex.ofReal_neg, hc, h_arg, hpow]
      linear_combination -(γ : ℂ) * Complex.I ^ ((k : ℕ) - 1) *
        Complex.ofReal (Real.sin ((k : ℝ) * θ)) * Complex.I_sq
    · simp [show (k : ℕ) = 0 by omega]
  have htrig : Real.sin ((((k : ℕ) : ℝ) + 2) * θ) + Real.sin ((k : ℝ) * θ) =
      2 * Real.sin ((((k : ℕ) : ℝ) + 1) * θ) * Real.cos θ := by
    rw [Real.sin_add_sin]
    rw [show ((((k : ℕ) : ℝ) + 2) * θ + (k : ℝ) * θ) / 2 = (((k : ℕ) : ℝ) + 1) * θ by ring,
      show ((((k : ℕ) : ℝ) + 2) * θ - (k : ℝ) * θ) / 2 = θ by ring]
  rw [h_right, h_left, h_arg, ← mul_add, ← Complex.ofReal_add, htrig]; push_cast; ring

/-- For nonzero coupling $\gamma \neq 0$, the $N$ Toeplitz eigenvalues are pairwise distinct. -/
theorem toeplitzEigval_injective {N : ℕ} {γ : ℝ} (hγ : γ ≠ 0) :
    Function.Injective (toeplitzEigval N γ) := by
  intro j₁ j₂ h
  rw [toeplitzEigval_eq_ofReal_cos, toeplitzEigval_eq_ofReal_cos] at h
  have hfactor : (2 * Complex.I * (γ : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, hγ]
  have hcos := Complex.ofReal_injective (mul_left_cancel₀ hfactor h)
  have hang := Real.strictAntiOn_cos.injOn
    (toeplitz_angle_Icc N j₁) (toeplitz_angle_Icc N j₂) hcos
  have hmul := mul_right_cancel₀ Real.pi_ne_zero
    ((div_left_inj₀ (by positivity : (N + 1 : ℝ) ≠ 0)).mp hang)
  exact Fin.ext (by exact_mod_cast add_right_cancel hmul)

private lemma isRoot_charpoly_toeplitzEigval (N : ℕ) (γ : ℝ) (j : Fin N) :
    ((uniformSkewChain N γ).map (algebraMap ℝ ℂ)).charpoly.eval (toeplitzEigval N γ j) = 0 := by
  rw [Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨toeplitzEigvec N j, toeplitzEigvec_ne_zero N j, ?_⟩
  rw [sub_mulVec, mulVec_uniformSkewChain_toeplitzEigvec]; ext k; simp [Matrix.scalar_apply]

/-- Complete characteristic polynomial factorization of the complexified uniform Toeplitz chain
$\mathsf{L}_N(\gamma)$ over its $N$ Toeplitz eigenvalues. -/
theorem charpoly_uniformSkewChain (N : ℕ) (γ : ℝ) :
    ((uniformSkewChain N γ).map (algebraMap ℝ ℂ)).charpoly =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (toeplitzEigval N γ j)) := by
  by_cases hγ : γ = 0
  · subst hγ
    have hzero : (uniformSkewChain N 0).map (algebraMap ℝ ℂ) = 0 := by
      ext i j; simp [uniformSkewChain_apply]
    rw [hzero, Matrix.charpoly_zero]; simp
  · set M := (uniformSkewChain N γ).map (algebraMap ℝ ℂ)
    set S : Finset ℂ := Finset.univ.image (toeplitzEigval N γ)
    have hinj := toeplitzEigval_injective (N := N) hγ
    have hcard : S.card = N := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hdeg : M.charpoly.natDegree = N := by simp [M]
    have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
    have hroots : M.charpoly.roots = S.val := by
      refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_ (by omega) hmonic.ne_zero
      rintro x hx; rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
      exact isRoot_charpoly_toeplitzEigval N γ j
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hroots]; exact hcard.trans hdeg.symm)
    rw [← hprod, hroots, ← Finset.prod_eq_multiset_prod,
      Finset.prod_image (fun _ _ _ _ hxy ↦ hinj hxy)]

/-- Complex spectrum characterization: $\mu$ is a characteristic root of $\mathsf{L}_N(\gamma)$
if and only if $\mu$ belongs to the range of `toeplitzEigval N γ`. -/
theorem isRoot_charpoly_uniformSkewChain_iff (N : ℕ) (γ : ℝ) (μ : ℂ) :
    ((uniformSkewChain N γ).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      μ ∈ Set.range (toeplitzEigval N γ) := by
  rw [Polynomial.IsRoot.def, charpoly_uniformSkewChain, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩

/-! ### 2. Odd-$N$ Structural Zero Mode and Universal Axial Leakage -/

/-- For every odd chain dimension $N = 2m + 1$, the central Toeplitz eigenvalue vanishes. -/
theorem toeplitzEigval_odd_mid (m : ℕ) (γ : ℝ) :
    toeplitzEigval (2 * m + 1) γ ⟨m, by omega⟩ = 0 := by
  rw [toeplitzEigval_eq_ofReal_cos]
  have hang : ((((⟨m, by omega⟩ : Fin (2 * m + 1)) : ℕ) + 1 : ℝ) * Real.pi /
      ((2 * m + 1 : ℕ) + 1 : ℝ)) = Real.pi / 2 := by
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hang, Real.cos_pi_div_two]; simp

/-- Explicit real null-mode vector of the odd-length skew-symmetric chain
$\mathsf{L}_{2m+1}(\gamma)$, supported with unit entries on even-indexed channels. -/
def oddChainNullVec (m : ℕ) : Fin (2 * m + 1) → ℝ :=
  fun k ↦ if Even (k : ℕ) then 1 else 0

theorem oddChainNullVec_def (m : ℕ) :
    oddChainNullVec m = fun k : Fin (2 * m + 1) ↦ if Even (k : ℕ) then 1 else 0 := by rfl

@[simp]
theorem oddChainNullVec_apply (m : ℕ) (k : Fin (2 * m + 1)) :
    oddChainNullVec m k = if Even (k : ℕ) then 1 else 0 := by rfl

/-- Unit-normalized real null-mode vector $(m + 1)^{-1/2}\mathbf{v}_0$ of
$\mathsf{L}_{2m+1}(\gamma)$. -/
noncomputable def oddChainUnitNullVec (m : ℕ) : Fin (2 * m + 1) → ℝ :=
  (Real.sqrt ((m : ℝ) + 1))⁻¹ • oddChainNullVec m

theorem oddChainUnitNullVec_def (m : ℕ) :
    oddChainUnitNullVec m = (Real.sqrt ((m : ℝ) + 1))⁻¹ • oddChainNullVec m := by rfl

@[simp]
theorem oddChainUnitNullVec_apply (m : ℕ) (k : Fin (2 * m + 1)) :
    oddChainUnitNullVec m k = (Real.sqrt ((m : ℝ) + 1))⁻¹ * oddChainNullVec m k := by rfl

/-- At the central mode $j = m$ of an odd chain $N = 2m + 1$, the complex standing-wave
eigenvector `toeplitzEigvec` coincides with the real null vector `oddChainNullVec m`. -/
theorem toeplitzEigvec_odd_mid (m : ℕ) (k : Fin (2 * m + 1)) :
    toeplitzEigvec (2 * m + 1) ⟨m, by omega⟩ k = (oddChainNullVec m k : ℂ) := by
  rw [toeplitzEigvec_apply, oddChainNullVec_apply]
  have hang : ((((⟨m, by omega⟩ : Fin (2 * m + 1)) : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * Real.pi /
      ((2 * m + 1 : ℕ) + 1 : ℝ)) = ((k : ℕ) + 1 : ℝ) * (Real.pi / 2) := by
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hang]
  by_cases hke : Even (k : ℕ)
  · simp only [hke, ↓reduceIte, Complex.ofReal_one]
    rcases hke with ⟨r, hr⟩
    have hkr : (k : ℕ) = 2 * r := by omega
    have hsin : Real.sin (((k : ℕ) + 1 : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ r := by
      rw [hkr, show ((2 * r : ℕ) + 1 : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi + Real.pi / 2 by
        push_cast; ring, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    rw [hsin, hkr, pow_mul, Complex.I_sq]
    push_cast; rw [← mul_pow]; norm_num
  · rcases Nat.not_even_iff_odd.mp hke with ⟨r, hr⟩
    have hsin : Real.sin (((k : ℕ) + 1 : ℝ) * (Real.pi / 2)) = 0 := by
      rw [hr, show ((2 * r + 1 : ℕ) + 1 : ℝ) * (Real.pi / 2) = ((r + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_nat_mul_pi]
    simp only [hke, ↓reduceIte, hsin, Complex.ofReal_zero, mul_zero]

/-- The odd-chain null vector `oddChainNullVec m` is nonzero for every $m \in \mathbb{N}$. -/
theorem oddChainNullVec_ne_zero (m : ℕ) : oddChainNullVec m ≠ 0 := fun h ↦ by
  simpa using congr_fun h ⟨0, by omega⟩

/-- Exact kernel identity $\mathsf{L}_{2m+1}(\gamma)\,\mathbf{v}_0 = \mathbf{0}$ for every odd
chain length $2m + 1$. -/
theorem mulVec_uniformSkewChain_oddChainNullVec (m : ℕ) (γ : ℝ) :
    uniformSkewChain (2 * m + 1) γ *ᵥ oddChainNullVec m = 0 := by
  have heig := mulVec_uniformSkewChain_toeplitzEigvec (2 * m + 1) γ ⟨m, by omega⟩
  rw [toeplitzEigval_odd_mid, zero_smul] at heig
  have halg : ∀ x : ℝ, algebraMap ℝ ℂ x = (x : ℂ) := fun _ ↦ rfl
  ext k
  have hk := congr_fun heig k
  simp only [mulVec, dotProduct, Matrix.map_apply, halg, toeplitzEigvec_odd_mid,
    Pi.zero_apply] at hk ⊢
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero]
  exact hk

/-- Every odd-dimensional uniform skew-symmetric chain has determinant identically zero. -/
theorem det_uniformSkewChain_odd (m : ℕ) (γ : ℝ) :
    (uniformSkewChain (2 * m + 1) γ).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨oddChainNullVec m, oddChainNullVec_ne_zero m, mulVec_uniformSkewChain_oddChainNullVec m γ⟩

/-- Squared Euclidean norm of `oddChainNullVec m`: $\mathbf{v}_0 \cdot \mathbf{v}_0 = m + 1$. -/
theorem dotProduct_oddChainNullVec_self (m : ℕ) :
    dotProduct (oddChainNullVec m) (oddChainNullVec m) = (m : ℝ) + 1 := by
  induction m with
  | zero => simp [dotProduct]
  | succ m ih =>
    simp only [dotProduct, oddChainNullVec_apply] at ih ⊢
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.not_even_iff_odd.mpr ⟨m, rfl⟩,
      show Even ((2 * m + 1) + 1) from ⟨m + 1, by omega⟩, ↓reduceIte, mul_zero, mul_one, add_zero,
      Nat.cast_add, Nat.cast_one]

/-- Unit Euclidean norm of the normalized null-mode vector `oddChainUnitNullVec m`. -/
theorem dotProduct_oddChainUnitNullVec_self (m : ℕ) :
    dotProduct (oddChainUnitNullVec m) (oddChainUnitNullVec m) = 1 := by
  rw [oddChainUnitNullVec_def, smul_dotProduct, dotProduct_smul, dotProduct_oddChainNullVec_self,
    smul_eq_mul, smul_eq_mul]
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsq := Real.mul_self_sqrt hpos.le
  field_simp [Real.sqrt_ne_zero'.mpr hpos]; linarith

/-- Projection of axial boundary forcing $\mathbf{f}_0$ onto `oddChainNullVec m` equals $f_0$. -/
theorem dotProduct_oddChainNullVec_axialForcing (m : ℕ) (f₀ : ℝ) :
    dotProduct (oddChainNullVec m) (axialForcing (2 * m + 1) f₀) = f₀ := by
  rw [dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro i _ hi; simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · simp

/-- Projection of axial boundary forcing onto the unit null vector equals $f_0 / \sqrt{m + 1}$. -/
theorem dotProduct_oddChainUnitNullVec_axialForcing (m : ℕ) (f₀ : ℝ) :
    dotProduct (oddChainUnitNullVec m) (axialForcing (2 * m + 1) f₀) =
      f₀ / Real.sqrt ((m : ℝ) + 1) := by
  rw [oddChainUnitNullVec_def, smul_dotProduct, dotProduct_oddChainNullVec_axialForcing,
    smul_eq_mul, div_eq_inv_mul]

/-- Permanent secular leakage: for every odd chain length $2m + 1$ and $f_0 \neq 0$, the unit
null-mode projection of $\mathbf{f}_0$ is strictly nonzero. -/
theorem dotProduct_oddChainUnitNullVec_axialForcing_ne_zero (m : ℕ) {f₀ : ℝ} (hf₀ : f₀ ≠ 0) :
    dotProduct (oddChainUnitNullVec m) (axialForcing (2 * m + 1) f₀) ≠ 0 := by
  rw [dotProduct_oddChainUnitNullVec_axialForcing]
  exact div_ne_zero hf₀ (Real.sqrt_ne_zero'.mpr (by positivity))

/-- State-independent secular drift rate along `oddChainNullVec m` for any state $\mathbf{q}$. -/
theorem dotProduct_oddChainNullVec_forced_velocity (m : ℕ) (γ f₀ : ℝ)
    (q : Fin (2 * m + 1) → ℝ) :
    dotProduct (oddChainNullVec m)
        (uniformSkewChain (2 * m + 1) γ *ᵥ q + axialForcing (2 * m + 1) f₀) = f₀ := by
  rw [dotProduct_add, dotProduct_oddChainNullVec_axialForcing]
  have hskew : dotProduct (oddChainNullVec m) (uniformSkewChain (2 * m + 1) γ *ᵥ q) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_uniformSkewChain, neg_mulVec,
      mulVec_uniformSkewChain_oddChainNullVec, neg_zero, zero_dotProduct]
  linarith

/-- Nonexistence of any stationary equilibrium state for odd chains under nonzero axial load. -/
theorem not_exists_equilibrium_odd_of_ne_zero (m : ℕ) (γ : ℝ) {f₀ : ℝ} (hf₀ : f₀ ≠ 0) :
    ¬∃ q : Fin (2 * m + 1) → ℝ,
      uniformSkewChain (2 * m + 1) γ *ᵥ q + axialForcing (2 * m + 1) f₀ = 0 := by
  rintro ⟨q, hq⟩
  have h := dotProduct_oddChainNullVec_forced_velocity m γ f₀ q
  rw [hq, dotProduct_zero] at h
  exact hf₀ h.symm

/-! ### 3. Even-$N$ Strictly Positive Spectrum and Continuum Scaling -/

/-- Every Toeplitz eigenvalue of an even chain $N = 2m$ is nonzero when $\gamma \neq 0$. -/
theorem toeplitzEigval_even_ne_zero {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0) (j : Fin (2 * m)) :
    toeplitzEigval (2 * m) γ j ≠ 0 := by
  rw [toeplitzEigval_eq_ofReal_cos]
  intro h
  have hfactor : (2 * Complex.I * (γ : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, hγ]
  have hcos : Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi / ((2 * m : ℕ) + 1 : ℝ)) =
      Real.cos (Real.pi / 2) := by
    rw [Real.cos_pi_div_two]
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfactor)
  have hang := Real.strictAntiOn_cos.injOn (toeplitz_angle_Icc (2 * m) j)
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
  have h1 := (div_eq_div_iff (by positivity : (((2 * m : ℕ) + 1 : ℝ)) ≠ 0) two_ne_zero).mp hang
  have hmul : 2 * ((j : ℕ) + 1 : ℝ) = ((2 * m : ℕ) + 1 : ℝ) :=
    mul_right_cancel₀ Real.pi_ne_zero (by linear_combination h1)
  have hnat : 2 * ((j : ℕ) + 1) = 2 * m + 1 := by exact_mod_cast hmul
  omega

/-- Every even-dimensional uniform skew-symmetric chain with $\gamma \neq 0$ is nonsingular. -/
theorem det_uniformSkewChain_even_ne_zero {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0) :
    (uniformSkewChain (2 * m) γ).det ≠ 0 := by
  intro hdet
  have hdetC : ((uniformSkewChain (2 * m) γ).map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
  have hroot : ((uniformSkewChain (2 * m) γ).map (algebraMap ℝ ℂ)).charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg,
      Fintype.card_fin, pow_mul, neg_one_sq, one_pow, one_mul, hdetC]
  rcases (isRoot_charpoly_uniformSkewChain_iff (2 * m) γ 0).mp hroot with ⟨j, hj⟩
  exact toeplitzEigval_even_ne_zero hγ j hj

/-- Minimum positive eigenfrequency $\omega_{\mathrm{slow}} = 2\gamma \sin(\pi/(4m + 2))$ of the
even-length Toeplitz chain $N = 2m$. -/
noncomputable def evenMinFreq (γ : ℝ) (m : ℕ) : ℝ :=
  2 * γ * Real.sin (Real.pi / (4 * (m : ℝ) + 2))

theorem evenMinFreq_def (γ : ℝ) :
    evenMinFreq γ = fun m : ℕ ↦ 2 * γ * Real.sin (Real.pi / (4 * (m : ℝ) + 2)) := by rfl

@[simp]
theorem evenMinFreq_apply (γ : ℝ) (m : ℕ) :
    evenMinFreq γ m = 2 * γ * Real.sin (Real.pi / (4 * (m : ℝ) + 2)) := by rfl

/-- Cosine form $\omega_{\mathrm{slow}} = 2\gamma \cos(m\pi/(2m + 1))$ of `evenMinFreq`. -/
theorem evenMinFreq_eq_two_mul_cos (γ : ℝ) (m : ℕ) :
    evenMinFreq γ m = 2 * γ * Real.cos ((m : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) := by
  rw [evenMinFreq_apply, ← Real.cos_pi_div_two_sub]
  congr 2
  have h1 : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
  have h2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Strict positivity of `evenMinFreq γ m` for $\gamma > 0$ at every finite $m$. -/
theorem evenMinFreq_pos {γ : ℝ} (hγ : 0 < γ) (m : ℕ) : 0 < evenMinFreq γ m := by
  rw [evenMinFreq_apply]
  have hsin : 0 < Real.sin (Real.pi / (4 * (m : ℝ) + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))
  positivity

/-- Monotonic decay of `evenMinFreq γ` with $m$ for $\gamma > 0$. -/
theorem strictAnti_evenMinFreq {γ : ℝ} (hγ : 0 < γ) : StrictAnti (evenMinFreq γ) := by
  intro m₁ m₂ hm
  rw [evenMinFreq_apply, evenMinFreq_apply]
  have hmR : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  have hlt : Real.pi / (4 * (m₂ : ℝ) + 2) < Real.pi / (4 * (m₁ : ℝ) + 2) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (4 * (m₂ : ℝ) + 2) by positivity])
    ((div_le_div_iff₀ (by positivity) two_pos).mpr (by nlinarith [Real.pi_pos])) hlt
  nlinarith

/-- Exact attainment of `evenMinFreq γ m` at the central mode $j = m - 1$ for $\gamma \ge 0$ and
$m \ge 1$. -/
theorem evenMinFreq_eq_norm_toeplitzEigval {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (hm : 1 ≤ m) :
    evenMinFreq γ m = ‖toeplitzEigval (2 * m) γ ⟨m - 1, by omega⟩‖ := by
  rw [evenMinFreq_eq_two_mul_cos, norm_toeplitzEigval, abs_of_nonneg hγ]
  have hm1 : ((m - 1 : ℕ) + 1 : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  have harg : ((((⟨m - 1, by omega⟩ : Fin (2 * m)) : ℕ) + 1 : ℝ) * Real.pi /
      ((2 * m : ℕ) + 1 : ℝ)) = (m : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by push_cast [hm1]; rfl
  have hnonneg : (0 : ℝ) ≤ (m : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by positivity
  rw [harg, abs_of_nonneg]
  exact Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], (div_le_div_iff₀ (by positivity) two_pos).mpr
      (by nlinarith [Real.pi_pos])⟩

/-- Global lower bound: for $\gamma \ge 0$, `evenMinFreq γ m` bounds every eigenvalue modulus of
$\mathsf{L}_{2m}(\gamma)$ from below. -/
theorem evenMinFreq_le_norm_toeplitzEigval {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (j : Fin (2 * m)) :
    evenMinFreq γ m ≤ ‖toeplitzEigval (2 * m) γ j‖ := by
  rw [evenMinFreq_eq_two_mul_cos, norm_toeplitzEigval, abs_of_nonneg hγ]
  set k : ℕ := if (j : ℕ) + 1 ≤ m then (j : ℕ) + 1 else 2 * m - (j : ℕ)
  have hk_le : k ≤ m := by dsimp [k]; split_ifs <;> omega
  set θ₀ : ℝ := (m : ℝ) * Real.pi / (2 * (m : ℝ) + 1)
  set θ' : ℝ := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)
  have hθ'_le : θ' ≤ θ₀ := div_le_div_of_nonneg_right
    (by have hkR : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk_le; nlinarith [Real.pi_pos])
    (by positivity)
  have hθ₀_Icc : θ₀ ∈ Set.Icc 0 Real.pi := ⟨by dsimp [θ₀]; positivity,
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  have hθ'_Icc : θ' ∈ Set.Icc 0 Real.pi := ⟨by dsimp [θ']; positivity, hθ'_le.trans hθ₀_Icc.2⟩
  have habs : |Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi / ((2 * m : ℕ) + 1 : ℝ))| =
      |Real.cos θ'| := by
    have hden : (((2 * m : ℕ) + 1 : ℝ)) = 2 * (m : ℝ) + 1 := by push_cast; ring
    dsimp [θ', k]; split_ifs with hj
    · rw [hden]; push_cast; rfl
    · have hsub : Real.pi - (((j : ℕ) + 1 : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) =
          ((2 * m - (j : ℕ) : ℕ) : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by
        rw [Nat.cast_sub j.2.le, Nat.cast_mul, Nat.cast_ofNat]
        have hp : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
      rw [hden, ← hsub, Real.cos_pi_sub, abs_neg]
  suffices Real.cos θ₀ ≤ |Real.cos (((j : ℕ) + 1 : ℝ) * Real.pi / ((2 * m : ℕ) + 1 : ℝ))| by
    nlinarith
  rw [habs]
  exact (Real.strictAntiOn_cos.antitoneOn hθ'_Icc hθ₀_Icc hθ'_le).trans (le_abs_self _)

/-- Continuum-limit scaling $(2m + 1)\,\omega_{\mathrm{slow}} \to \gamma\pi$ as $m \to \infty$. -/
theorem tendsto_two_mul_add_one_mul_evenMinFreq (γ : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * evenMinFreq γ m)
      Filter.atTop (nhds (γ * Real.pi)) := by
  set u : ℕ → ℝ := fun m ↦ Real.pi / (4 * (m : ℝ) + 2)
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_natCast_atTop_atTop)
      tendsto_const_nhds)
  have hu_ne : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, Filter.Eventually.of_forall fun m ↦
      Set.mem_compl_singleton_iff.mpr (by dsimp [u]; positivity)⟩
  have hprod := (tendsto_const_nhds (x := γ * Real.pi)).mul
    (Real.tendsto_sin_div_nhdsNE_zero.comp hu_ne)
  rw [mul_one] at hprod
  refine hprod.congr fun m ↦ ?_
  dsimp [Function.comp_def, u, evenMinFreq]
  have hpos : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Continuum-limit scaling $2m\,\omega_{\mathrm{slow}} \to \gamma\pi$ as $m \to \infty$
($N\,|\lambda_{\min}^{\mathrm{even}}| \to \gamma\pi$). -/
theorem tendsto_two_mul_mul_evenMinFreq (γ : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) * evenMinFreq γ m)
      Filter.atTop (nhds (γ * Real.pi)) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / (2 * (m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop) tendsto_const_nhds)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  rw [sub_zero] at hsub
  have hratio : Filter.Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) / (2 * (m : ℝ) + 1))
      Filter.atTop (nhds 1) := hsub.congr fun m ↦ by
    have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have hmul := hratio.mul (tendsto_two_mul_add_one_mul_evenMinFreq γ)
  rw [one_mul] at hmul
  exact hmul.congr fun m ↦ by
    have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp

/-- Slow harmonic containment period $T_{\mathrm{slow}} = 2\pi / \omega_{\mathrm{slow}}$ of the
even-length Stable Layer $N = 2m$. -/
noncomputable def evenSlowPeriod (γ : ℝ) (m : ℕ) : ℝ :=
  2 * Real.pi / evenMinFreq γ m

theorem evenSlowPeriod_def (γ : ℝ) :
    evenSlowPeriod γ = fun m : ℕ ↦ 2 * Real.pi / evenMinFreq γ m := by rfl

@[simp]
theorem evenSlowPeriod_apply (γ : ℝ) (m : ℕ) :
    evenSlowPeriod γ m = 2 * Real.pi / evenMinFreq γ m := by rfl

/-- Critical slowing down: for $\gamma \neq 0$, $T_{\mathrm{slow}} / (2m) \to 2 / \gamma$ as
$m \to \infty$ ($T_{\mathrm{slow}} \propto N$). -/
theorem tendsto_evenSlowPeriod_div_two_mul {γ : ℝ} (hγ : γ ≠ 0) :
    Filter.Tendsto (fun m : ℕ ↦ evenSlowPeriod γ m / (2 * (m : ℝ)))
      Filter.atTop (nhds (2 / γ)) := by
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (2 * Real.pi) / ((2 * (m : ℝ)) * evenMinFreq γ m))
      Filter.atTop (nhds ((2 * Real.pi) / (γ * Real.pi))) :=
    tendsto_const_nhds.div (tendsto_two_mul_mul_evenMinFreq γ) (mul_ne_zero hγ Real.pi_ne_zero)
  rw [mul_div_mul_right 2 γ Real.pi_ne_zero] at hlim
  exact hlim.congr fun m ↦ by rw [evenSlowPeriod_apply, div_div, mul_comm (evenMinFreq γ m)]

/-- Conservative entropy-production invariance in $\mathsf{D} + \mathsf{L}_N(\gamma)$: the uniform
Toeplitz block contributes zero quadratic entropy production. -/
theorem entropyProd_add_uniformSkewChain (N : ℕ) (D : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ)
    (q : Fin N → ℝ) :
    entropyProd (D + uniformSkewChain N γ) q = entropyProd D q := by
  rw [entropyProd_apply, entropyProd_apply, add_mulVec, dotProduct_add,
    dotProduct_mulVec_self_eq_zero_of_skew (transpose_uniformSkewChain N γ), add_zero]

end Papers.arxiv_2607_18995
