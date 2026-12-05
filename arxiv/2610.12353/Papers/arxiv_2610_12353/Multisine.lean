module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Parham Oveissi and Ankit Goel, "Asymptotically Vanishing Excitation Without Loss of Parameter
Convergence", arXiv:2610.12353 (v1), https://arxiv.org/abs/2610.12353. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_12353.RLS

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Persistent Excitation by Deterministic Multisine Inputs

This module formalizes Section II.B and Appendix A.1 of Oveissi and Goel,
*Asymptotically Vanishing Excitation Without Loss of Parameter Convergence* (`arXiv:2610.12353`):
the canonical multisine basis sequence
$s_k = (\sin(\omega_1 k), \cos(\omega_1 k), \ldots, \sin(\omega_n k), \cos(\omega_n k))^\top$
for distinct frequencies $\omega_1, \ldots, \omega_n \in (0, \pi)$, its persistent excitation
(Lemma `\label{lem:sinusoidal_PE}`), and the full-rank congruence theorem for linear steady-state
regressor mappings $\phi_k = H s_k$ (Proposition `\label{prop:multisine_rank}`).

## Main declarations

* `Papers.«arxiv-2610.12353».sinusoidBasis`: canonical $2n$-dimensional trigonometric basis vector
  $s_k$ evaluated at frequencies $\omega_1, \ldots, \omega_n$.
* `Papers.«arxiv-2610.12353».sinusoidBasis_eq_zero_of_sum_range_eq_zero`: Vandermonde nonsingularity
  proof that any linear combination of $s_k$ vanishing on $2n$ consecutive samples
  $k = 0, \ldots, 2n - 1$ has identically zero coefficients.
* `Papers.«arxiv-2610.12353».sinusoidBasis_base_gram_posDef`: strict positive definiteness of the
  base Gram matrix $\sum_{r=0}^{2n-1} s_r s_r^\top$.
* `Papers.«arxiv-2610.12353».sinusoidBasis_isPersistentlyExciting`: persistent excitation of
  $\{s_k\}$ (**Lemma `\label{lem:sinusoidal_PE}`**).
* `Papers.«arxiv-2610.12353».isPersistentlyExciting_of_rank_eq`,
  `Papers.«arxiv-2610.12353».multisine_regressor_isPersistentlyExciting`: if $\phi_k = H s_k$ with
  $H \in \mathbb{R}^{2n \times 2n}$ of rank $2n$, then $\{\phi_k\}$ is persistently exciting
  (**Proposition `\label{prop:multisine_rank}`**).

## Source correspondence

Corresponds to `2026_09_13_main.tex`:
* Equation `\label{eq:s_k_def}` and Lemma `\label{lem:sinusoidal_PE}`:
  `Papers.«arxiv-2610.12353».sinusoidBasis`,
  `Papers.«arxiv-2610.12353».sinusoidBasis_isPersistentlyExciting`.
* Equation `\label{eq:regressor_sinusoidal_mapping}`, Proposition `\label{prop:multisine_rank}`,
  and Appendix `\label{proof:multisine_rank}`:
  `Papers.«arxiv-2610.12353».isPersistentlyExciting_of_rank_eq`,
  `Papers.«arxiv-2610.12353».multisine_regressor_isPersistentlyExciting`.
-/

@[expose] public section

namespace Papers.arxiv_2610_12353

open Filter Finset Matrix
open scoped MatrixOrder

/-! ### Trigonometric Multisine Basis Sequence -/

section MultisineBasis

/-- Canonical $2n$-dimensional multisine basis vector $s_k \in \mathbb{R}^{2n}$, indexed by
`Fin n × Fin 2` where `(j, 0)` is $\sin(\omega_j k)$ and `(j, 1)` is $\cos(\omega_j k)$. -/
noncomputable def sinusoidBasis {n : ℕ} (ω : Fin n → ℝ) (k : ℕ) : Fin n × Fin 2 → ℝ
  | (j, ⟨0, _⟩) => Real.sin (ω j * k)
  | (j, ⟨1, _⟩) => Real.cos (ω j * k)

/-- Definitional expansion of `Papers.«arxiv-2610.12353».sinusoidBasis` at sine coordinate
`(j, 0)`. -/
@[simp, grind =]
theorem sinusoidBasis_zero {n : ℕ} (ω : Fin n → ℝ) (k : ℕ) (j : Fin n) :
    sinusoidBasis ω k (j, 0) = Real.sin (ω j * k) := rfl

/-- Definitional expansion of `Papers.«arxiv-2610.12353».sinusoidBasis` at cosine coordinate
`(j, 1)`. -/
@[simp, grind =]
theorem sinusoidBasis_one {n : ℕ} (ω : Fin n → ℝ) (k : ℕ) (j : Fin n) :
    sinusoidBasis ω k (j, 1) = Real.cos (ω j * k) := rfl

/-- Orthogonal block rotation matrix $R(\omega, m)$ advancing `sinusoidBasis ω` by $m$ steps:
$s_{m + r} = R(\omega, m) s_r$. -/
noncomputable def sinusoidShiftMatrix {n : ℕ} (ω : Fin n → ℝ) (m : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p.1 ≠ q.1 then 0
    else match p.2, q.2 with
      | ⟨0, _⟩, ⟨0, _⟩ => Real.cos (ω p.1 * m)
      | ⟨0, _⟩, ⟨1, _⟩ => Real.sin (ω p.1 * m)
      | ⟨1, _⟩, ⟨0, _⟩ => -Real.sin (ω p.1 * m)
      | ⟨1, _⟩, ⟨1, _⟩ => Real.cos (ω p.1 * m)

/-- Addition law for `sinusoidBasis`: $s_{m + r} = R(\omega, m) s_r$. -/
theorem sinusoidBasis_add {n : ℕ} (ω : Fin n → ℝ) (m r : ℕ) :
    sinusoidBasis ω (m + r) = sinusoidShiftMatrix ω m *ᵥ sinusoidBasis ω r := by
  ext ⟨j, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ j' : Fin n,
      (∑ b' : Fin 2, sinusoidShiftMatrix ω m (j, b) (j', b') * sinusoidBasis ω r (j', b')) =
      if j = j' then
        (match b with
          | ⟨0, _⟩ => Real.cos (ω j * m) * Real.sin (ω j * r) +
              Real.sin (ω j * m) * Real.cos (ω j * r)
          | ⟨1, _⟩ => (-Real.sin (ω j * m)) * Real.sin (ω j * r) +
              Real.cos (ω j * m) * Real.cos (ω j * r))
      else 0 := by
    intro j'
    rw [Fin.sum_univ_two]
    by_cases hjj : j = j'
    · subst hjj
      fin_cases b <;> simp [sinusoidShiftMatrix, sinusoidBasis]
    · fin_cases b <;> simp [sinusoidShiftMatrix, hjj]
  simp_rw [hrow, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [ite_true]
  fin_cases b
  · simp only [sinusoidBasis, Nat.cast_add, mul_add]
    rw [Real.sin_add]
    ring
  · simp only [sinusoidBasis, Nat.cast_add, mul_add]
    rw [Real.cos_add]
    ring

/-- The shift matrix `sinusoidShiftMatrix ω m` is orthogonal: $R(\omega, m)^\top R(\omega, m) = 1$.
-/
theorem sinusoidShiftMatrix_transpose_mul_self {n : ℕ} (ω : Fin n → ℝ) (m : ℕ) :
    (sinusoidShiftMatrix ω m)ᵀ * sinusoidShiftMatrix ω m = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    have hdiag : ∀ k : Fin n,
        (∑ c : Fin 2, (sinusoidShiftMatrix ω m)ᵀ (i, a) (k, c) *
          sinusoidShiftMatrix ω m (k, c) (i, b)) =
        if k = i then
          ∑ c : Fin 2, sinusoidShiftMatrix ω m (i, c) (i, a) *
            sinusoidShiftMatrix ω m (i, c) (i, b)
        else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [Matrix.transpose_apply]
      · rw [Fin.sum_univ_two]
        fin_cases a <;> fin_cases b <;> simp [sinusoidShiftMatrix, hki]
    simp_rw [hdiag, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [ite_true, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b
    · simp only [sinusoidShiftMatrix, Matrix.of_apply, ne_eq, not_true_eq_false, ↓reduceIte,
        Matrix.one_apply_eq]
      nlinarith [Real.sin_sq_add_cos_sq (ω i * m)]
    · simp only [sinusoidShiftMatrix, Matrix.of_apply, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [Matrix.one_apply_ne (fun h ↦ by cases h)]
      ring
    · simp only [sinusoidShiftMatrix, Matrix.of_apply, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [Matrix.one_apply_ne (fun h ↦ by cases h)]
      ring
    · simp only [sinusoidShiftMatrix, Matrix.of_apply, ne_eq, not_true_eq_false, ↓reduceIte,
        Matrix.one_apply_eq]
      nlinarith [Real.sin_sq_add_cos_sq (ω i * m)]
  · have hzero : ∀ k : Fin n,
        (∑ c : Fin 2, (sinusoidShiftMatrix ω m)ᵀ (i, a) (k, c) *
          sinusoidShiftMatrix ω m (k, c) (j, b)) = 0 := by
      intro k
      rw [Fin.sum_univ_two]
      by_cases hki : k = i
      · subst hki; fin_cases a <;> fin_cases b <;> simp [sinusoidShiftMatrix, hij]
      · fin_cases a <;> fin_cases b <;> simp [sinusoidShiftMatrix, hki]
    simp_rw [hzero, Finset.sum_const_zero]
    rw [Matrix.one_apply_ne (by intro h; exact hij (congrArg Prod.fst h))]

/-- The shift matrix `sinusoidShiftMatrix ω m` has $R(\omega, m) R(\omega, m)^\top = 1$. -/
theorem sinusoidShiftMatrix_mul_transpose_self {n : ℕ} (ω : Fin n → ℝ) (m : ℕ) :
    sinusoidShiftMatrix ω m * (sinusoidShiftMatrix ω m)ᵀ = 1 :=
  mul_eq_one_comm.mpr (sinusoidShiftMatrix_transpose_mul_self ω m)

private lemma circle_exp_pos_neg_injective {n : ℕ} {ω : Fin n → ℝ}
    (hω_mem : ∀ j, ω j ∈ Set.Ioo 0 Real.pi) (hω_inj : Function.Injective ω) :
    Function.Injective (fun p : Fin n × Fin 2 ↦
      if p.2 = 0 then (Circle.exp (ω p.1) : ℂ) else (Circle.exp (-ω p.1) : ℂ)) := by
  have hmem_Ico : ∀ j, ω j ∈ Set.Ioc (-Real.pi) Real.pi := fun j ↦
    ⟨by linarith [(hω_mem j).1, Real.pi_pos], (hω_mem j).2.le⟩
  have hneg_Ico : ∀ j, -ω j ∈ Set.Ioc (-Real.pi) Real.pi := fun j ↦
    ⟨by linarith [(hω_mem j).2], by linarith [(hω_mem j).1, Real.pi_pos]⟩
  have hinj := Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi)
    (by linarith [Real.pi_pos])
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
  have hce : (Circle.exp (if b₁ = 0 then ω j₁ else -ω j₁) : ℂ) =
      (Circle.exp (if b₂ = 0 then ω j₂ else -ω j₂) : ℂ) := by
    fin_cases b₁ <;> fin_cases b₂ <;> simpa using heq
  have hcirc : Circle.exp (if b₁ = 0 then ω j₁ else -ω j₁) =
      Circle.exp (if b₂ = 0 then ω j₂ else -ω j₂) := Subtype.ext hce
  have hm₁ : (if b₁ = 0 then ω j₁ else -ω j₁) ∈ Set.Ioc (-Real.pi) Real.pi := by
    fin_cases b₁
    · exact hmem_Ico j₁
    · exact hneg_Ico j₁
  have hm₂ : (if b₂ = 0 then ω j₂ else -ω j₂) ∈ Set.Ioc (-Real.pi) Real.pi := by
    fin_cases b₂
    · exact hmem_Ico j₂
    · exact hneg_Ico j₂
  have heq_ang := hinj hm₁ hm₂ hcirc
  fin_cases b₁ <;> fin_cases b₂
  · have hω : ω j₁ = ω j₂ := by simpa using heq_ang
    exact Prod.ext (hω_inj hω) rfl
  · have hω : ω j₁ = -ω j₂ := by simpa using heq_ang
    exfalso
    linarith [(hω_mem j₁).1, (hω_mem j₂).1]
  · have hω : -ω j₁ = ω j₂ := by simpa using heq_ang
    exfalso
    linarith [(hω_mem j₁).1, (hω_mem j₂).1]
  · have hω : -ω j₁ = -ω j₂ := by simpa using heq_ang
    exact Prod.ext (hω_inj (neg_inj.mp hω)) rfl

/-- If $c \cdot s_r = 0$ for $r = 0, \ldots, 2n - 1$ with distinct frequencies
$\omega_1, \ldots, \omega_n \in (0, \pi)$, then $c = 0$. -/
theorem sinusoidBasis_eq_zero_of_sum_range_eq_zero {n : ℕ} {ω : Fin n → ℝ}
    (hω_mem : ∀ j, ω j ∈ Set.Ioo 0 Real.pi) (hω_inj : Function.Injective ω)
    {c : Fin n × Fin 2 → ℝ}
    (hc : ∀ r : ℕ, r < 2 * n → c ⬝ᵥ sinusoidBasis ω r = 0) :
    c = 0 := by
  let e : Fin (2 * n) ≃ Fin n × Fin 2 :=
    (finCongr (mul_comm 2 n)).trans finProdFinEquiv.symm
  let z : Fin (2 * n) → ℂ := fun i ↦
    let p := e i
    if p.2 = 0 then (Circle.exp (ω p.1) : ℂ) else (Circle.exp (-ω p.1) : ℂ)
  have hz_inj : Function.Injective z :=
    (circle_exp_pos_neg_injective hω_mem hω_inj).comp e.injective
  let w : Fin (2 * n) → ℂ := fun i ↦
    let p := e i
    if p.2 = 0 then (c (p.1, 1) : ℂ) / 2 - Complex.I * (c (p.1, 0) : ℂ) / 2
    else (c (p.1, 1) : ℂ) / 2 + Complex.I * (c (p.1, 0) : ℂ) / 2
  have hw_sum : ∀ r : Fin (2 * n), (∑ i : Fin (2 * n), w i * z i ^ (r : ℕ)) = 0 := by
    intro r
    have hcr : ((c ⬝ᵥ sinusoidBasis ω r : ℝ) : ℂ) = 0 := by exact_mod_cast hc r.1 r.2
    rw [← hcr, dotProduct, Fintype.sum_prod_type]
    push_cast
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hpow_pos : (Circle.exp (ω j) : ℂ) ^ (r : ℕ) =
        (Real.cos (ω j * r) : ℂ) + (Real.sin (ω j * r) : ℂ) * Complex.I := by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul]
      have harg : (r : ℂ) * (↑(ω j) * Complex.I) = ↑(ω j * r) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp
    have hpow_neg : (Circle.exp (-ω j) : ℂ) ^ (r : ℕ) =
        (Real.cos (ω j * r) : ℂ) - (Real.sin (ω j * r) : ℂ) * Complex.I := by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul]
      have harg : (r : ℂ) * (↑(-ω j) * Complex.I) = ↑(-(ω j * r)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
      ring
    have hw0 : w (e.symm (j, 0)) = (c (j, 1) : ℂ) / 2 - Complex.I * (c (j, 0) : ℂ) / 2 := by
      simp [w]
    have hw1 : w (e.symm (j, 1)) = (c (j, 1) : ℂ) / 2 + Complex.I * (c (j, 0) : ℂ) / 2 := by
      simp [w]
    have hz0 : z (e.symm (j, 0)) = (Circle.exp (ω j) : ℂ) := by simp [z]
    have hz1 : z (e.symm (j, 1)) = (Circle.exp (-ω j) : ℂ) := by simp [z]
    rw [hw0, hw1, hz0, hz1, hpow_pos, hpow_neg, sinusoidBasis_zero, sinusoidBasis_one]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((c (j, 1) : ℂ) / 2 - Complex.I * (c (j, 0) : ℂ) / 2) *
          ((Real.cos (ω j * r) : ℂ) + (Real.sin (ω j * r) : ℂ) * Complex.I) +
        ((c (j, 1) : ℂ) / 2 + Complex.I * (c (j, 0) : ℂ) / 2) *
          ((Real.cos (ω j * r) : ℂ) - (Real.sin (ω j * r) : ℂ) * Complex.I)
        = (c (j, 1) : ℂ) * (Real.cos (ω j * r) : ℂ) -
            (c (j, 0) : ℂ) * (Real.sin (ω j * r) : ℂ) * Complex.I ^ 2 := by ring
      _ = (c (j, 0) : ℂ) * (Real.sin (ω j * r) : ℂ) +
            (c (j, 1) : ℂ) * (Real.cos (ω j * r) : ℂ) := by rw [hI2]; ring
  have hw0 : w = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz_inj hw_sum
  ext ⟨j, b⟩
  have h0 := congrFun hw0 (e.symm (j, 0))
  simp only [w, e.apply_symm_apply, ↓reduceIte, Pi.zero_apply] at h0
  have hre : ((c (j, 1) : ℂ) / 2 - Complex.I * (c (j, 0) : ℂ) / 2).re = 0 := by rw [h0]; rfl
  have him : ((c (j, 1) : ℂ) / 2 - Complex.I * (c (j, 0) : ℂ) / 2).im = 0 := by rw [h0]; rfl
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_div,
    sub_zero, Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im, one_mul,
    zero_sub, neg_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hre him
  fin_cases b
  · simpa using him
  · simpa using hre

/-- The base window Gram matrix $G_0 = \sum_{r=0}^{2n-1} s_r s_r^\top$ is positive definite for
distinct frequencies $\omega_1, \ldots, \omega_n \in (0, \pi)$. -/
theorem sinusoidBasis_base_gram_posDef {n : ℕ} {ω : Fin n → ℝ}
    (hω_mem : ∀ j, ω j ∈ Set.Ioo 0 Real.pi) (hω_inj : Function.Injective ω) :
    (∑ r ∈ Finset.range (2 * n),
      Matrix.vecMulVec (sinusoidBasis ω r) (sinusoidBasis ω r)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (show (Matrix.vecMulVec (sinusoidBasis ω r) (sinusoidBasis ω r)).PosSemidef by
      simpa only [star_trivial] using
        Matrix.posSemidef_vecMulVec_self_star (sinusoidBasis ω r)).isHermitian.eq
  · have hsum_eq : x ⬝ᵥ (∑ r ∈ Finset.range (2 * n),
        Matrix.vecMulVec (sinusoidBasis ω r) (sinusoidBasis ω r)) *ᵥ x =
        ∑ r ∈ Finset.range (2 * n), (x ⬝ᵥ sinusoidBasis ω r) ^ 2 := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, dotProduct_vecMulVec_mulVec]
    rw [star_trivial, hsum_eq]
    have hnn : ∀ r ∈ Finset.range (2 * n), 0 ≤ (x ⬝ᵥ sinusoidBasis ω r) ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne (Finset.sum_nonneg hnn) ?_
    intro hzero
    have hzero' : ∑ r ∈ Finset.range (2 * n), (x ⬝ᵥ sinusoidBasis ω r) ^ 2 = 0 := hzero.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hzero'
    have hc0 : ∀ r : ℕ, r < 2 * n → x ⬝ᵥ sinusoidBasis ω r = 0 := fun r hr ↦
      sq_eq_zero_iff.mp (hzero' r (Finset.mem_range.mpr hr))
    exact hx (sinusoidBasis_eq_zero_of_sum_range_eq_zero hω_mem hω_inj hc0)

private lemma vecMulVec_mulVec_left_right {p q : Type*} [Fintype q]
    (A : Matrix p q ℝ) (v : q → ℝ) :
    Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) = A * Matrix.vecMulVec v v * Aᵀ := by
  ext i j
  simp only [Matrix.vecMulVec, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Shift-congruence of the Gram window:
$\sum_{i=k}^{k+N-1} s_i s_i^\top = R(\omega, k) \left(\sum_{r=0}^{N-1} s_r s_r^\top\right)
R(\omega, k)^\top$. -/
theorem sum_Ico_vecMulVec_sinusoidBasis {n : ℕ} (ω : Fin n → ℝ) (k N : ℕ) :
    ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (sinusoidBasis ω i) (sinusoidBasis ω i) =
      sinusoidShiftMatrix ω k *
        (∑ r ∈ Finset.range N, Matrix.vecMulVec (sinusoidBasis ω r) (sinusoidBasis ω r)) *
        (sinusoidShiftMatrix ω k)ᵀ := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sinusoidBasis_add, vecMulVec_mulVec_left_right]

/-- **Lemma `\label{lem:sinusoidal_PE}`**: for $n \ge 1$ and distinct frequencies
$\omega_1, \ldots, \omega_n \in (0, \pi)$, the canonical multisine basis sequence $\{s_k\}$ is
persistently exciting (with window $N = 2n$ and $\alpha_s = \lambda_{\min}(G_0) > 0$). -/
theorem sinusoidBasis_isPersistentlyExciting {n : ℕ} (hn : 0 < n) {ω : Fin n → ℝ}
    (hω_mem : ∀ j, ω j ∈ Set.Ioo 0 Real.pi) (hω_inj : Function.Injective ω) :
    IsPersistentlyExciting (sinusoidBasis ω) := by
  have : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
  let G₀ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
    ∑ r ∈ Finset.range (2 * n), Matrix.vecMulVec (sinusoidBasis ω r) (sinusoidBasis ω r)
  have hG₀ : G₀.PosDef := sinusoidBasis_base_gram_posDef hω_mem hω_inj
  refine ⟨2 * n, hG₀.isHermitian.minEigenvalue, by omega, hG₀.minEigenvalue_pos, fun k ↦ ?_⟩
  rw [sum_Ico_vecMulVec_sinusoidBasis ω k (2 * n)]
  have hG₀_low : hG₀.isHermitian.minEigenvalue • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) ≤
      G₀ := minEigenvalue_smul_one_le hG₀.isHermitian
  have hdiff : (G₀ - hG₀.isHermitian.minEigenvalue •
      (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)).PosSemidef := Matrix.le_iff.mp hG₀_low
  have hconj := hdiff.mul_mul_conjTranspose_same (sinusoidShiftMatrix ω k)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    sinusoidShiftMatrix_mul_transpose_self] at hconj
  exact Matrix.le_iff.mpr hconj

end MultisineBasis

/-! ### Full-Rank Steady-State Regressor Mapping (Proposition `\label{prop:multisine_rank}`) -/

section RankCongruence

/-- **General full-rank congruence theorem for persistent excitation**: if a sequence
$\{s_k\}$ in $\mathbb{R}^m$ is persistently exciting and $\phi_k = H s_k$ where
$H \in \mathbb{R}^{m \times m}$ has full rank $|m|$, then $\{\phi_k\}$ is persistently
exciting. -/
theorem isPersistentlyExciting_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {s : ℕ → m → ℝ} (hs : IsPersistentlyExciting s) {H : Matrix m m ℝ}
    (hH : H.rank = Fintype.card m) :
    IsPersistentlyExciting (fun k ↦ H *ᵥ s k) := by
  obtain ⟨N, αs, hN, hαs, hs_pe⟩ := hs
  have hmul_inj : Function.Injective H.mulVec := by
    change Function.Injective H.mulVecLin
    rw [← LinearMap.ker_eq_bot]
    have hker : Module.finrank ℝ (LinearMap.ker H.mulVecLin) = 0 := by
      have hdim := H.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card] at hdim
      change H.rank + Module.finrank ℝ (LinearMap.ker H.mulVecLin) = Fintype.card m at hdim
      omega
    exact Submodule.finrank_eq_zero.mp hker
  have hunitH : IsUnit H := Matrix.mulVec_injective_iff_isUnit.mp hmul_inj
  have hHHt_pd : (H * Hᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.posSemidef_self_mul_conjTranspose H).isHermitian, fun x hx ↦ ?_⟩
    have hmul_ne : Hᵀ *ᵥ x ≠ 0 := by
      intro h0
      have hunitHt : IsUnit Hᵀ := by
        simpa only [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] using hunitH
      have hdetHt : IsUnit (Hᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunitHt
      have hx0 : x = 0 := by
        calc x = ((Hᵀ)⁻¹ * Hᵀ) *ᵥ x := by
              rw [Matrix.nonsing_inv_mul _ hdetHt, Matrix.one_mulVec]
          _ = (Hᵀ)⁻¹ *ᵥ (Hᵀ *ᵥ x) := (Matrix.mulVec_mulVec x (Hᵀ)⁻¹ Hᵀ).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hx hx0
    have hq : star x ⬝ᵥ (H * Hᵀ) *ᵥ x = (Hᵀ *ᵥ x) ⬝ᵥ (Hᵀ *ᵥ x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hq]
    have hsum : 0 < ∑ i : m, (Hᵀ *ᵥ x) i ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ?_
      have hex : ∃ i, (Hᵀ *ᵥ x) i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hmul_ne (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa only [dotProduct, sq] using hsum
  let α := αs * hHHt_pd.isHermitian.minEigenvalue
  have hα : 0 < α := mul_pos hαs hHHt_pd.minEigenvalue_pos
  refine ⟨N, α, hN, hα, fun k ↦ ?_⟩
  have hwin : ∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (H *ᵥ s i) (H *ᵥ s i) =
      H * (∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (s i) (s i)) * Hᵀ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact vecMulVec_mulVec_left_right H (s i)
  rw [hwin]
  have hdiff : ((∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (s i) (s i)) -
      αs • (1 : Matrix m m ℝ)).PosSemidef := Matrix.le_iff.mp (hs_pe k)
  have hcong := hdiff.mul_mul_conjTranspose_same H
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hcong
  have h1 : αs • (H * Hᵀ) ≤
      H * (∑ i ∈ Finset.Ico k (k + N), Matrix.vecMulVec (s i) (s i)) * Hᵀ :=
    Matrix.le_iff.mpr hcong
  have h2 : α • (1 : Matrix m m ℝ) ≤ αs • (H * Hᵀ) := by
    have hlow := minEigenvalue_smul_one_le hHHt_pd.isHermitian
    rw [Matrix.le_iff] at hlow ⊢
    simpa only [α, smul_sub, smul_smul] using hlow.smul hαs.le
  exact h2.trans h1

/-- **Proposition `\label{prop:multisine_rank}`**: consider the steady-state regressor
$\phi_k = H s_k \in \mathbb{R}^{2n}$ driven by a multisine input with $n \ge 1$ distinct
frequencies $\omega_1, \ldots, \omega_n \in (0, \pi)$ and matrix
$H \in \mathbb{R}^{2n \times 2n}$. If $\mathrm{rank}(H) = 2n$, then $\{\phi_k\}$ is
persistently exciting. -/
theorem multisine_regressor_isPersistentlyExciting {n : ℕ} (hn : 0 < n) {ω : Fin n → ℝ}
    (hω_mem : ∀ j, ω j ∈ Set.Ioo 0 Real.pi) (hω_inj : Function.Injective ω)
    {H : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hH : H.rank = Fintype.card (Fin n × Fin 2)) :
    IsPersistentlyExciting (fun k ↦ H *ᵥ sinusoidBasis ω k) :=
  have : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
  isPersistentlyExciting_of_rank_eq (sinusoidBasis_isPersistentlyExciting hn hω_mem hω_inj) hH

end RankCongruence

end Papers.arxiv_2610_12353
