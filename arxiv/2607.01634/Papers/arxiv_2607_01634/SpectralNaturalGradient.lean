/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo, "Fourier-Diagonalized Natural
   Gradients and Sobolev Mirror Descent", arXiv:2607.01634, https://arxiv.org/abs/2607.01634.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NaturalGradient.CirculantSpectral
public import PaperLib.Optimization.NaturalGradient.SobolevMirror
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 3: Spectral Natural Gradient (SNG) Algorithm

Formalization of Section 3 and Algorithm 1 ("Spectral Natural Gradient (SNG)") of Jeongbin Jo,
*Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent* (`arXiv:2607.01634`), on
periodic $N$-point grids $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N → ℝ` and `EuclideanSpace ℝ (ZMod N)`):

1. **Algorithm 1 (`sngStep`, `sngTrajectory`)**: given primal gradient $g_t = \nabla J(u_t)$,
   computes $\widehat{g}_t(k) = \mathcal{F}[g_t](k)$, scalar division
   $\widehat{d}_t(k) = \widehat{g}_t(k) / (\lambda(k) + \varepsilon)$, and parameter update
   $u_{t+1} = u_t - \alpha \, \mathrm{Re}(\mathcal{F}^{-1}[\widehat{d}_t])$.
2. **Reality preservation**: whenever $\lambda(-k) = \lambda(k)$, the inverse DFT
   $\mathcal{F}^{-1}[\widehat{d}_t]$ has zero imaginary part at every grid point.
3. **Exactness for shift-invariant Fisher / Hessian operators**: for both symmetric circulant
   operators $F = C_f$ and normal factorizations $F = C_x^\top C_x$, SNG coincides identically with
   the regularized dense linear solve $u_{t+1} = u_t - \alpha (F + \varepsilon I_N)^{-1} g_t$ across
   the entire trajectory $t \in \mathbb{N}$.
4. **Exactness for discrete Sobolev mirror descent**: for the discrete Sobolev symbol
   $\lambda(k) = (1 + |2\pi k_{\min}/L|^2)^s$ and $\varepsilon = 0$, SNG coincides identically with
   two-step discrete $H^s(\mathbb{Z}/N\mathbb{Z})$ Sobolev mirror descent and minimizes the
   discrete Sobolev Bregman proximal objective.

## Main declarations

- `Papers.arxiv_2607_01634.sngSpectrum`, `Papers.arxiv_2607_01634.sngDirection`,
  `Papers.arxiv_2607_01634.sngStep`, `Papers.arxiv_2607_01634.sngTrajectory`:
  Algorithm 1 update rule and trajectory on `ZMod N → ℝ`.
- `Papers.arxiv_2607_01634.sngDirection_im_eq_zero`: reality of the inverse DFT step under even
  spectral symbol `lam (-k) = lam k`.
- `Papers.arxiv_2607_01634.sngStep_circulant_eq`,
  `Papers.arxiv_2607_01634.sngTrajectory_circulant_eq`,
  `Papers.arxiv_2607_01634.sngStep_normalCirculant_eq`,
  `Papers.arxiv_2607_01634.sngTrajectory_normalCirculant_eq`:
  exact single-step and $t$-step trajectory equivalence between SNG and dense circulant / normal
  natural gradient descent.
- `Papers.arxiv_2607_01634.discreteSobolevSymbol`,
  `Papers.arxiv_2607_01634.discreteBesselOp`,
  `Papers.arxiv_2607_01634.sngStep_sobolev_eq_mirrorStep`,
  `Papers.arxiv_2607_01634.sngTrajectory_sobolev_eq_mirrorTrajectory`:
  exact single-step and $t$-step equivalence between SNG and discrete Sobolev mirror descent.
-/

@[expose] public section

noncomputable section

open Complex Matrix ZMod
open scoped BigOperators ComplexOrder InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2607_01634

section AlgorithmSNG

variable {N : ℕ} [NeZero N]

/-- Step 3 of Algorithm 1 (SNG): frequency-domain scalar division
`d̂(k) = ĝ(k) / (lam k + ε)`. -/
def sngSpectrum (lam : ZMod N → ℝ) (ε : ℝ) (g : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  𝓕 (fun j : ZMod N ↦ (g j : ℂ)) k / ((lam k + ε : ℝ) : ℂ)

/-- Definitional unfolding of `sngSpectrum`. -/
theorem sngSpectrum_def (lam : ZMod N → ℝ) (ε : ℝ) (g : ZMod N → ℝ) (k : ZMod N) :
    sngSpectrum lam ε g k = 𝓕 (fun j : ZMod N ↦ (g j : ℂ)) k / ((lam k + ε : ℝ) : ℂ) :=
  rfl

/-- Real-space SNG preconditioned gradient direction `d = Re (𝓕⁻ (ĝ / (lam + ε)))`. -/
def sngDirection (lam : ZMod N → ℝ) (ε : ℝ) (g : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  (𝓕⁻ (sngSpectrum lam ε g) j).re

/-- Definitional unfolding of `sngDirection`. -/
theorem sngDirection_def (lam : ZMod N → ℝ) (ε : ℝ) (g : ZMod N → ℝ) (j : ZMod N) :
    sngDirection lam ε g j = (𝓕⁻ (sngSpectrum lam ε g) j).re :=
  rfl

/-- Single iteration of Algorithm 1 (Spectral Natural Gradient):
`u_{t+1} = u_t - α • sngDirection lam ε g_t`. -/
def sngStep (lam : ZMod N → ℝ) (ε α : ℝ) (u g : ZMod N → ℝ) : ZMod N → ℝ :=
  u - α • sngDirection lam ε g

/-- Definitional unfolding of `sngStep`. -/
theorem sngStep_def (lam : ZMod N → ℝ) (ε α : ℝ) (u g : ZMod N → ℝ) :
    sngStep lam ε α u g = u - α • sngDirection lam ε g :=
  rfl

/-- Pointwise evaluation of `sngStep`. -/
@[simp]
theorem sngStep_apply (lam : ZMod N → ℝ) (ε α : ℝ) (u g : ZMod N → ℝ) (j : ZMod N) :
    sngStep lam ε α u g j = u j - α * sngDirection lam ε g j :=
  rfl

/-- Recursive $t$-step trajectory of Algorithm 1 (SNG) driven by `gradJ`. -/
def sngTrajectory (lam : ZMod N → ℝ) (ε α : ℝ)
    (gradJ : (ZMod N → ℝ) → (ZMod N → ℝ)) (u₀ : ZMod N → ℝ) : ℕ → (ZMod N → ℝ)
  | 0 => u₀
  | t + 1 =>
      let uₜ := sngTrajectory lam ε α gradJ u₀ t
      sngStep lam ε α uₜ (gradJ uₜ)

@[simp]
theorem sngTrajectory_zero (lam : ZMod N → ℝ) (ε α : ℝ)
    (gradJ : (ZMod N → ℝ) → (ZMod N → ℝ)) (u₀ : ZMod N → ℝ) :
    sngTrajectory lam ε α gradJ u₀ 0 = u₀ :=
  rfl

@[simp]
theorem sngTrajectory_succ (lam : ZMod N → ℝ) (ε α : ℝ)
    (gradJ : (ZMod N → ℝ) → (ZMod N → ℝ)) (u₀ : ZMod N → ℝ) (t : ℕ) :
    sngTrajectory lam ε α gradJ u₀ (t + 1) =
      sngStep lam ε α (sngTrajectory lam ε α gradJ u₀ t)
        (gradJ (sngTrajectory lam ε α gradJ u₀ t)) :=
  rfl

/-- Hermitian symmetry of `sngSpectrum` whenever `lam (-k) = lam k`. -/
theorem sngSpectrum_neg {lam : ZMod N → ℝ} (hEven : ∀ k : ZMod N, lam (-k) = lam k)
    (ε : ℝ) (g : ZMod N → ℝ) (k : ZMod N) :
    sngSpectrum lam ε g (-k) = star (sngSpectrum lam ε g k) := by
  simp only [sngSpectrum_def, hEven k, dft_ofReal_neg, map_div₀, ← starRingEnd_apply,
    Complex.conj_ofReal]

/-- Reality of the inverse DFT in Algorithm 1: whenever `lam (-k) = lam k`, the imaginary part of
`𝓕⁻ (sngSpectrum lam ε g) j` vanishes identically at every grid point `j : ZMod N`. -/
theorem sngDirection_im_eq_zero {lam : ZMod N → ℝ} (hEven : ∀ k : ZMod N, lam (-k) = lam k)
    (ε : ℝ) (g : ZMod N → ℝ) (j : ZMod N) :
    (𝓕⁻ (sngSpectrum lam ε g) j).im = 0 :=
  invDFT_im_eq_zero_of_conjSymm (sngSpectrum_neg hEven ε g) j

/-- Exact complex equality `((sngDirection lam ε g j : ℝ) : ℂ) = 𝓕⁻ (sngSpectrum lam ε g) j`
when `lam (-k) = lam k`. -/
theorem coe_sngDirection_eq_invDFT {lam : ZMod N → ℝ} (hEven : ∀ k : ZMod N, lam (-k) = lam k)
    (ε : ℝ) (g : ZMod N → ℝ) :
    (fun j : ZMod N ↦ (sngDirection lam ε g j : ℂ)) = 𝓕⁻ (sngSpectrum lam ε g) := by
  ext j
  exact Complex.ext rfl (sngDirection_im_eq_zero hEven ε g j).symm

end AlgorithmSNG

section CirculantFisherEquivalence

variable {N : ℕ} [NeZero N]

/-- For an even real kernel `f : ZMod N → ℝ` (`f (-j) = f j`), the DFT `𝓕 fℂ k` is purely real
and even in `k`. -/
theorem dft_ofReal_im_eq_zero_of_even {f : ZMod N → ℝ} (hf : ∀ j : ZMod N, f (-j) = f j)
    (k : ZMod N) :
    (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).im = 0 ∧
      (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) (-k)).re = (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re := by
  have hconj : star (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k) = 𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k := by
    calc
      star (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k)
          = 𝓕 (fun j : ZMod N ↦ (f j : ℂ)) (-k) := (dft_ofReal_neg f k).symm
      _ = 𝓕 (fun j : ZMod N ↦ (f (-j) : ℂ)) (-k) := by simp_rw [hf]
      _ = 𝓕 (fun j : ZMod N ↦ (f j : ℂ)) (-(-k)) :=
            congrFun (dft_comp_neg (fun j : ZMod N ↦ (f j : ℂ))) (-k)
      _ = 𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k := by rw [neg_neg]
  have him := congrArg Complex.im hconj
  rw [← starRingEnd_apply] at him
  change -(𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).im = (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).im at him
  have him0 : (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).im = 0 := by linarith
  have hneg : 𝓕 (fun j : ZMod N ↦ (f j : ℂ)) (-k) = star (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k) :=
    dft_ofReal_neg f k
  have hre : (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) (-k)).re =
      (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re := by
    rw [hneg, ← starRingEnd_apply]
    rfl
  exact ⟨him0, hre⟩

omit [NeZero N] in
private theorem ofReal_map_circulant_add (f : ZMod N → ℝ) (ε : ℝ) :
    (Matrix.circulant f + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)).map Complex.ofReal =
      Matrix.circulant (fun j : ZMod N ↦ (f j : ℂ) + if j = 0 then (ε : ℂ) else 0) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.circulant_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Complex.ofReal_add]
  by_cases h : i = j
  · subst h
    simp
  · have hsub : i - j ≠ 0 := sub_ne_zero.mpr h
    simp [h, hsub]

/-- Positive definiteness of a regularized symmetric circulant operator
`Matrix.circulant f + ε • 1` (`f (-j) = f j`) whenever `0 < Re (𝓕 f k) + ε` for all `k`. -/
theorem posDef_circulant_add_of_even {f : ZMod N → ℝ} (hf : ∀ j : ZMod N, f (-j) = f j)
    {ε : ℝ} (hε : ∀ k : ZMod N, (0 : ℝ) < (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε) :
    (Matrix.circulant f + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)).PosDef := by
  set Fℝ : Matrix (ZMod N) (ZMod N) ℝ :=
    Matrix.circulant f + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)
  set cℂ : ZMod N → ℂ := fun j : ZMod N ↦ (f j : ℂ) + if j = 0 then (ε : ℂ) else 0
  have hc_dft : ∀ k : ZMod N, 𝓕 cℂ k =
      (((𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε : ℝ) : ℂ) := by
    intro k
    have hsplit : cℂ = (fun j : ZMod N ↦ (f j : ℂ)) +
        (fun j : ZMod N ↦ if j = 0 then (ε : ℂ) else 0) :=
      funext fun j ↦ rfl
    rw [hsplit, LinearEquiv.map_add, Pi.add_apply]
    have h0 : 𝓕 (fun j : ZMod N ↦ if j = 0 then (ε : ℂ) else 0) k = (ε : ℂ) := by
      simp [dft_apply]
    have hf_re : 𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k =
        ((𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re : ℂ) :=
      Complex.ext rfl (dft_ofReal_im_eq_zero_of_even hf k).1
    conv_lhs => rw [h0, hf_re, ← Complex.ofReal_add]
  have hHerm : Fℝ.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Fℝ, Matrix.transpose_apply, Matrix.add_apply, Matrix.circulant_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, mul_zero, add_zero]
      rw [← hf (i - j), neg_sub]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  let vC : ZMod N → ℂ := fun j ↦ (v j : ℂ)
  have hvC : vC ≠ 0 := fun h0 ↦ hv (funext fun j ↦ Complex.ofReal_eq_zero.mp (congrFun h0 j))
  have hv_dft : 𝓕 vC ≠ 0 := fun h0 ↦ hvC (dft.injective (h0.trans (map_zero 𝓕).symm))
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ZMod N, 𝓕 vC k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_dft (funext h)
  have hF_map : Fℝ.map Complex.ofReal = Matrix.circulant cℂ := ofReal_map_circulant_add f ε
  have hquadC : star vC ⬝ᵥ (Matrix.circulant cℂ).mulVec vC =
      (((N : ℝ)⁻¹ * ∑ k : ZMod N,
        ((𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε) * ‖𝓕 vC k‖ ^ 2 : ℝ) : ℂ) := by
    have hparseval := sum_inner_dft_eq vC ((Matrix.circulant cℂ).mulVec vC)
    simp only [dotProduct, inner] at hparseval ⊢
    have hsum_dft : ∑ k : ZMod N, 𝓕 ((Matrix.circulant cℂ).mulVec vC) k * star (𝓕 vC k) =
        ∑ k : ZMod N,
          (((𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε : ℝ) : ℂ) *
            ((‖𝓕 vC k‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dft_circulant_mulVec_apply, hc_dft k, ← starRingEnd_apply, mul_assoc, Complex.mul_conj']
      push_cast
      ring
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hdiv : ∑ i : ZMod N, (Matrix.circulant cℂ).mulVec vC i * star (vC i) =
        ((N : ℝ)⁻¹ : ℂ) * ∑ k : ZMod N,
          (((𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε : ℝ) : ℂ) *
            ((‖𝓕 vC k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hsum_dft, hparseval]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    have hcomm : ∑ i : ZMod N, star vC i * (Matrix.circulant cℂ).mulVec vC i =
        ∑ i : ZMod N, (Matrix.circulant cℂ).mulVec vC i * star (vC i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm, hdiv]
    push_cast
    rfl
  have hdot : star vC ⬝ᵥ (Matrix.circulant cℂ).mulVec vC = ((star v ⬝ᵥ Fℝ.mulVec v : ℝ) : ℂ) := by
    rw [← hF_map]
    simp [dotProduct, Matrix.mulVec, vC]
  rw [hdot, Complex.ofReal_inj] at hquadC
  rw [hquadC]
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hterm : 0 < ((𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k₀).re + ε) * ‖𝓕 vC k₀‖ ^ 2 :=
    mul_pos (hε k₀) (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
  have hsum : 0 < ∑ k : ZMod N, ((𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε) * ‖𝓕 vC k‖ ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (hε k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, hterm⟩
  exact mul_pos hNpos hsum

private theorem isUnit_det_of_posDef {A : Matrix (ZMod N) (ZMod N) ℝ} (hA : A.PosDef) :
    IsUnit A.det := by
  obtain ⟨U, rfl⟩ := hA.isUnit
  exact ⟨⟨(U : Matrix (ZMod N) (ZMod N) ℝ).det, (↑U⁻¹ : Matrix (ZMod N) (ZMod N) ℝ).det,
    by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one],
    by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]⟩, rfl⟩

/-- Exact equivalence between Algorithm 1 (`sngStep`) and dense linear-algebra natural gradient
descent `u - α • (Matrix.circulant f + ε • 1)⁻¹.mulVec g` for any symmetric shift-invariant
Fisher/Hessian matrix `F = Matrix.circulant f` (`f (-j) = f j`) with DFT symbol
`lam k = Re (𝓕 f k)`. -/
theorem sngStep_circulant_eq {f : ZMod N → ℝ} (hf : ∀ j : ZMod N, f (-j) = f j) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε)
    (α : ℝ) (u g : ZMod N → ℝ) :
    let lam : ZMod N → ℝ := fun k ↦ (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re
    sngStep lam ε α u g =
      u - α • (Matrix.circulant f + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec g := by
  intro lam
  suffices hdir : sngDirection lam ε g =
      (Matrix.circulant f + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec g by
    rw [sngStep_def, hdir]
  have hEven : ∀ k : ZMod N, lam (-k) = lam k :=
    fun k ↦ (dft_ofReal_im_eq_zero_of_even hf k).2
  set Fℝ : Matrix (ZMod N) (ZMod N) ℝ :=
    Matrix.circulant f + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)
  set cℂ : ZMod N → ℂ := fun j : ZMod N ↦ (f j : ℂ) + if j = 0 then (ε : ℂ) else 0
  have hc_dft : ∀ k : ZMod N, 𝓕 cℂ k = ((lam k + ε : ℝ) : ℂ) := by
    intro k
    have hsplit : cℂ = (fun j : ZMod N ↦ (f j : ℂ)) +
        (fun j : ZMod N ↦ if j = 0 then (ε : ℂ) else 0) := funext fun j ↦ rfl
    rw [hsplit, LinearEquiv.map_add, Pi.add_apply]
    have h0 : 𝓕 (fun j : ZMod N ↦ if j = 0 then (ε : ℂ) else 0) k = (ε : ℂ) := by
      simp [dft_apply]
    have hf_re : 𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k = (lam k : ℂ) :=
      Complex.ext rfl (dft_ofReal_im_eq_zero_of_even hf k).1
    rw [h0, hf_re, ← Complex.ofReal_add]
  have hc_ne : ∀ k : ZMod N, 𝓕 cℂ k ≠ 0 := fun k ↦ by
    rw [hc_dft k]
    exact_mod_cast (hε k).ne'
  set d := sngDirection lam ε g
  have hdC : (fun j : ZMod N ↦ (d j : ℂ)) = 𝓕⁻ (sngSpectrum lam ε g) :=
    coe_sngDirection_eq_invDFT hEven ε g
  have hspecC : (Matrix.circulant cℂ).mulVec (𝓕⁻ (sngSpectrum lam ε g)) =
      fun j : ZMod N ↦ (g j : ℂ) := by
    rw [circulant_mulVec_eq_iff_dft hc_ne]
    intro k
    rw [dft.apply_symm_apply, hc_dft k, sngSpectrum_def]
  have hspecℝ : Fℝ.mulVec d = g := by
    ext i
    have hi := congrArg Complex.re (congrFun hspecC i)
    rw [← hdC, ← ofReal_map_circulant_add f ε] at hi
    simpa [Fℝ, Matrix.mulVec, dotProduct] using hi
  have hdetℝ : IsUnit Fℝ.det := isUnit_det_of_posDef (posDef_circulant_add_of_even hf hε)
  calc
    d = (Fℝ⁻¹ * Fℝ).mulVec d := by rw [Matrix.nonsing_inv_mul _ hdetℝ, Matrix.one_mulVec]
    _ = Fℝ⁻¹.mulVec (Fℝ.mulVec d) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = Fℝ⁻¹.mulVec g := by rw [hspecℝ]

/-- Full $t$-step trajectory equivalence between Algorithm 1 (`sngTrajectory`) and exact dense
natural gradient descent for any symmetric shift-invariant Fisher/Hessian operator
`F = Matrix.circulant f`. -/
theorem sngTrajectory_circulant_eq {f : ZMod N → ℝ} (hf : ∀ j : ZMod N, f (-j) = f j) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re + ε)
    (α : ℝ) (gradJ : (ZMod N → ℝ) → (ZMod N → ℝ)) (u₀ : ZMod N → ℝ) :
    let lam : ZMod N → ℝ := fun k ↦ (𝓕 (fun j : ZMod N ↦ (f j : ℂ)) k).re
    let denseNGD : ℕ → (ZMod N → ℝ) := Nat.rec u₀ fun _ uₜ ↦
      uₜ - α • (Matrix.circulant f + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec (gradJ uₜ)
    ∀ t : ℕ, sngTrajectory lam ε α gradJ u₀ t = denseNGD t := by
  intro lam denseNGD t
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [sngTrajectory_succ, ih]
      exact sngStep_circulant_eq hf hε α (denseNGD t) (gradJ (denseNGD t))

/-- Exact single-step equivalence between Algorithm 1 (`sngStep`) with normal symbol
`lam k = ‖𝓕 x k‖²` and dense normal-equation solve
`u - α • ((Matrix.circulant x)ᵀ * Matrix.circulant x + ε • 1)⁻¹.mulVec g`. -/
theorem sngStep_normalCirculant_eq (x : ZMod N → ℝ) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 (fun j : ZMod N ↦ (x j : ℂ)) k‖ ^ 2 + ε)
    (α : ℝ) (u g : ZMod N → ℝ) :
    let lam : ZMod N → ℝ := fun k ↦ ‖𝓕 (fun j : ZMod N ↦ (x j : ℂ)) k‖ ^ 2
    sngStep lam ε α u g =
      u - α • ((Matrix.circulant x)ᵀ * Matrix.circulant x +
        ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec g := by
  intro lam
  rw [sngStep_def, realInv_normalCirculant_add_mulVec_eq_re_invDFT x hε g]
  rfl

/-- Full $t$-step trajectory equivalence between Algorithm 1 (`sngTrajectory`) with normal symbol
`lam k = ‖𝓕 x k‖²` and dense normal-equation natural gradient descent. -/
theorem sngTrajectory_normalCirculant_eq (x : ZMod N → ℝ) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 (fun j : ZMod N ↦ (x j : ℂ)) k‖ ^ 2 + ε)
    (α : ℝ) (gradJ : (ZMod N → ℝ) → (ZMod N → ℝ)) (u₀ : ZMod N → ℝ) :
    let lam : ZMod N → ℝ := fun k ↦ ‖𝓕 (fun j : ZMod N ↦ (x j : ℂ)) k‖ ^ 2
    let denseNGD : ℕ → (ZMod N → ℝ) := Nat.rec u₀ fun _ uₜ ↦
      uₜ - α • ((Matrix.circulant x)ᵀ * Matrix.circulant x +
        ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec (gradJ uₜ)
    ∀ t : ℕ, sngTrajectory lam ε α gradJ u₀ t = denseNGD t := by
  intro lam denseNGD t
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [sngTrajectory_succ, ih]
      exact sngStep_normalCirculant_eq x hε α (denseNGD t) (gradJ (denseNGD t))

end CirculantFisherEquivalence

section DiscreteSobolevMirror

variable (N : ℕ) [NeZero N]

/-- Squared centered angular wavenumber `|ω_k|² = (2π k_min / L)²` on `ZMod N`. -/
def discreteFreqSq (L : ℝ) (k : ZMod N) : ℝ :=
  (2 * Real.pi * (k.valMinAbs : ℝ) / L) ^ 2

omit [NeZero N] in
/-- Even reflection symmetry `discreteFreqSq N L (-k) = discreteFreqSq N L k` on `ZMod N`
(valid for every `N`, including the Nyquist frequency `k = N / 2` when `N` is even). -/
@[simp]
theorem discreteFreqSq_neg (L : ℝ) (k : ZMod N) :
    discreteFreqSq N L (-k) = discreteFreqSq N L k := by
  have hsq : ((-k).valMinAbs : ℝ) ^ 2 = (k.valMinAbs : ℝ) ^ 2 := by
    have hz : (-k).valMinAbs ^ 2 = k.valMinAbs ^ 2 := by
      rw [← Int.natAbs_sq (-k).valMinAbs, ← Int.natAbs_sq k.valMinAbs, natAbs_valMinAbs_neg]
    exact_mod_cast hz
  simp only [discreteFreqSq]
  rw [show (2 * Real.pi * ((-k).valMinAbs : ℝ) / L) ^ 2 =
      (2 * Real.pi / L) ^ 2 * ((-k).valMinAbs : ℝ) ^ 2 by ring,
    show (2 * Real.pi * (k.valMinAbs : ℝ) / L) ^ 2 =
      (2 * Real.pi / L) ^ 2 * (k.valMinAbs : ℝ) ^ 2 by ring, hsq]

/-- Discrete Sobolev Fourier symbol `lam_s(k) = (1 + |ω_k|²)^s` on `ZMod N`. -/
def discreteSobolevSymbol (L s : ℝ) (k : ZMod N) : ℝ :=
  (1 + discreteFreqSq N L k) ^ s

omit [NeZero N] in
/-- Definitional unfolding of `discreteSobolevSymbol`. -/
theorem discreteSobolevSymbol_def (L s : ℝ) (k : ZMod N) :
    discreteSobolevSymbol N L s k = (1 + discreteFreqSq N L k) ^ s :=
  rfl

omit [NeZero N] in
/-- Even reflection symmetry `discreteSobolevSymbol N L s (-k) = discreteSobolevSymbol N L s k`. -/
@[simp]
theorem discreteSobolevSymbol_neg (L s : ℝ) (k : ZMod N) :
    discreteSobolevSymbol N L s (-k) = discreteSobolevSymbol N L s k := by
  simp [discreteSobolevSymbol_def]

omit [NeZero N] in
/-- Strict positivity `0 < discreteSobolevSymbol N L s k` for all `k : ZMod N` and `s : ℝ`. -/
theorem discreteSobolevSymbol_pos (L s : ℝ) (k : ZMod N) :
    0 < discreteSobolevSymbol N L s k :=
  Real.rpow_pos_of_pos (by unfold discreteFreqSq; positivity) s

/-- Discrete Bessel potential operator `(I - Δ_N)^r` on `ZMod N → ℝ`, multiplying each DFT mode by
`(1 + |ω_k|²)^r`. -/
def discreteBesselOp (L r : ℝ) (u : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  (𝓕⁻ (fun k : ZMod N ↦
    (discreteSobolevSymbol N L r k : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) j).re

/-- Reality of the discrete Bessel Fourier spectrum: imaginary part of the inverse DFT vanishes. -/
theorem discreteBesselOp_im_eq_zero (L r : ℝ) (u : ZMod N → ℝ) (j : ZMod N) :
    (𝓕⁻ (fun k : ZMod N ↦
      (discreteSobolevSymbol N L r k : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) j).im = 0 := by
  refine invDFT_im_eq_zero_of_conjSymm (fun k ↦ ?_) j
  rw [discreteSobolevSymbol_neg, dft_ofReal_neg]
  simp only [← starRingEnd_apply, map_mul, Complex.conj_ofReal]

/-- Complex DFT of `discreteBesselOp N L r u`:
`𝓕 (discreteBesselOp N L r u) k = (1 + |ω_k|²)^r * 𝓕 u k`. -/
@[simp]
theorem dft_discreteBesselOp (L r : ℝ) (u : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (fun j : ZMod N ↦ (discreteBesselOp N L r u j : ℂ)) k =
      (discreteSobolevSymbol N L r k : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k := by
  have hcoe : (fun j : ZMod N ↦ (discreteBesselOp N L r u j : ℂ)) =
      𝓕⁻ (fun m : ZMod N ↦
        (discreteSobolevSymbol N L r m : ℂ) * 𝓕 (fun n : ZMod N ↦ (u n : ℂ)) m) := by
    ext j
    exact Complex.ext rfl (discreteBesselOp_im_eq_zero N L r u j).symm
  rw [hcoe, dft.apply_symm_apply]

/-- Group law `(I - Δ_N)^{r₂} ((I - Δ_N)^{r₁} u) = (I - Δ_N)^{r₁ + r₂} u` on `ZMod N → ℝ`. -/
theorem discreteBesselOp_comp (L r₁ r₂ : ℝ) (u : ZMod N → ℝ) :
    discreteBesselOp N L r₂ (discreteBesselOp N L r₁ u) = discreteBesselOp N L (r₁ + r₂) u := by
  ext j
  rw [discreteBesselOp]
  have hinner : (fun k : ZMod N ↦
      (discreteSobolevSymbol N L r₂ k : ℂ) *
        𝓕 (fun m : ZMod N ↦ (discreteBesselOp N L r₁ u m : ℂ)) k) =
      fun k : ZMod N ↦
        (discreteSobolevSymbol N L (r₁ + r₂) k : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k := by
    ext k
    rw [dft_discreteBesselOp]
    have hpos : (0 : ℝ) < 1 + discreteFreqSq N L k := by unfold discreteFreqSq; positivity
    rw [← mul_assoc, ← Complex.ofReal_mul, discreteSobolevSymbol_def, discreteSobolevSymbol_def,
      discreteSobolevSymbol_def, ← Real.rpow_add hpos, add_comm r₂ r₁]
  rw [hinner]
  rfl

/-- Identity law `(I - Δ_N)^0 u = u` on `ZMod N → ℝ`. -/
@[simp]
theorem discreteBesselOp_zero (L : ℝ) (u : ZMod N → ℝ) :
    discreteBesselOp N L 0 u = u := by
  ext j
  have hsym : (fun k : ZMod N ↦
      (discreteSobolevSymbol N L 0 k : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) =
      𝓕 (fun m : ZMod N ↦ (u m : ℂ)) := by
    ext k
    simp [discreteSobolevSymbol_def]
  rw [discreteBesselOp, hsym, dft.symm_apply_apply]
  rfl

/-- Inverse law `(I - Δ_N)^{-s} ((I - Δ_N)^s u) = u` on `ZMod N → ℝ`. -/
@[simp]
theorem discreteBesselOp_inv_left (L s : ℝ) (u : ZMod N → ℝ) :
    discreteBesselOp N L (-s) (discreteBesselOp N L s u) = u := by
  rw [discreteBesselOp_comp, add_neg_cancel, discreteBesselOp_zero]

/-- Inverse law `(I - Δ_N)^s ((I - Δ_N)^{-s} v) = v` on `ZMod N → ℝ`. -/
@[simp]
theorem discreteBesselOp_inv_right (L s : ℝ) (v : ZMod N → ℝ) :
    discreteBesselOp N L s (discreteBesselOp N L (-s) v) = v := by
  rw [discreteBesselOp_comp, neg_add_cancel, discreteBesselOp_zero]

/-- Additivity of `discreteBesselOp N L r`. -/
theorem discreteBesselOp_add (L r : ℝ) (u v : ZMod N → ℝ) :
    discreteBesselOp N L r (u + v) = discreteBesselOp N L r u + discreteBesselOp N L r v := by
  ext j
  have hspec : (fun k : ZMod N ↦
      (discreteSobolevSymbol N L r k : ℂ) * 𝓕 (fun m : ZMod N ↦ ((u + v) m : ℂ)) k) =
      (fun k : ZMod N ↦
        (discreteSobolevSymbol N L r k : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) +
      (fun k : ZMod N ↦
        (discreteSobolevSymbol N L r k : ℂ) * 𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k) := by
    ext k
    have hadd : (fun m : ZMod N ↦ ((u + v) m : ℂ)) =
        (fun m : ZMod N ↦ (u m : ℂ)) + (fun m : ZMod N ↦ (v m : ℂ)) :=
      funext fun m ↦ Complex.ofReal_add (u m) (v m)
    rw [hadd, LinearEquiv.map_add, Pi.add_apply, mul_add]
    rfl
  rw [discreteBesselOp, hspec, LinearEquiv.map_add, Pi.add_apply, Complex.add_re]
  rfl

/-- Real scalar homogeneity of `discreteBesselOp N L r`. -/
theorem discreteBesselOp_smul (L r c : ℝ) (u : ZMod N → ℝ) :
    discreteBesselOp N L r (c • u) = c • discreteBesselOp N L r u := by
  ext j
  have hsm : (fun m : ZMod N ↦ ((c * u m : ℝ) : ℂ)) = (c : ℂ) • (fun m ↦ (u m : ℂ)) :=
    funext fun m ↦ Complex.ofReal_mul c (u m)
  simp only [discreteBesselOp, Pi.smul_apply, smul_eq_mul, hsm, LinearEquiv.map_smul]
  have hmul : (fun k : ZMod N ↦
      (discreteSobolevSymbol N L r k : ℂ) * ((c : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k)) =
      (c : ℂ) • (fun k : ZMod N ↦
        (discreteSobolevSymbol N L r k : ℂ) * 𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmul, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

/-- Continuous linear equivalence `(I - Δ_N)^s : EuclideanSpace ℝ (ZMod N) ≃L[ℝ]
EuclideanSpace ℝ (ZMod N)` implementing the discrete Sobolev mirror map. -/
def discreteBesselCLE (L s : ℝ) :
    EuclideanSpace ℝ (ZMod N) ≃L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 (discreteBesselOp N L s u.ofLp)
      invFun := fun v ↦ WithLp.toLp 2 (discreteBesselOp N L (-s) v.ofLp)
      map_add' := fun u v ↦ by
        ext j
        exact congrFun (discreteBesselOp_add N L s u.ofLp v.ofLp) j
      map_smul' := fun c u ↦ by
        ext j
        exact congrFun (discreteBesselOp_smul N L s c u.ofLp) j
      left_inv := fun u ↦ by
        ext j
        exact congrFun (discreteBesselOp_inv_left N L s u.ofLp) j
      right_inv := fun v ↦ by
        ext j
        exact congrFun (discreteBesselOp_inv_right N L s v.ofLp) j }

@[simp]
theorem discreteBesselCLE_apply (L s : ℝ) (u : EuclideanSpace ℝ (ZMod N)) :
    discreteBesselCLE N L s u = WithLp.toLp 2 (discreteBesselOp N L s u.ofLp) :=
  rfl

@[simp]
theorem discreteBesselCLE_symm_apply (L s : ℝ) (v : EuclideanSpace ℝ (ZMod N)) :
    (discreteBesselCLE N L s).symm v = WithLp.toLp 2 (discreteBesselOp N L (-s) v.ofLp) :=
  rfl

/-- Discrete Parseval inner-product identity:
`⟪u, discreteBesselCLE N L s v⟫_ℝ =
(N : ℝ)⁻¹ * ∑ k : ZMod N, (1 + |ω_k|²)^s * (star û_k * v̂_k).re`. -/
theorem inner_discreteBesselCLE_eq_dft (L s : ℝ) (u v : EuclideanSpace ℝ (ZMod N)) :
    ⟪u, discreteBesselCLE N L s v⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ k : ZMod N,
        discreteSobolevSymbol N L s k *
          (star (𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) *
            𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k).re := by
  let uC : ZMod N → ℂ := fun m ↦ (u m : ℂ)
  let BvC : ZMod N → ℂ := fun m ↦ (discreteBesselOp N L s v.ofLp m : ℂ)
  have hp := congrArg Complex.re (sum_inner_dft_eq uC BvC)
  have hL : (∑ k : ZMod N, ⟪𝓕 uC k, 𝓕 BvC k⟫_ℂ).re =
      ∑ k : ZMod N, discreteSobolevSymbol N L s k *
        (star (𝓕 uC k) * 𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hBv : 𝓕 BvC k =
        (discreteSobolevSymbol N L s k : ℂ) * 𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k :=
      dft_discreteBesselOp N L s v.ofLp k
    simp only [RCLike.inner_apply, starRingEnd_apply]
    rw [hBv]
    have hcalc : (discreteSobolevSymbol N L s k : ℂ) *
          𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k * star (𝓕 uC k) =
        (discreteSobolevSymbol N L s k : ℂ) *
          (star (𝓕 uC k) * 𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k) := by
      ring
    rw [hcalc, Complex.re_ofReal_mul]
  have hR : ((N : ℂ) * ∑ j : ZMod N, ⟪uC j, BvC j⟫_ℂ).re =
      (N : ℝ) * ⟪u, discreteBesselCLE N L s v⟫_ℝ := by
    have hsum : ∑ j : ZMod N, ⟪uC j, BvC j⟫_ℂ =
        ((⟪u, discreteBesselCLE N L s v⟫_ℝ : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, discreteBesselCLE_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [uC, BvC]
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hL, hR] at hp
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    ⟪u, discreteBesselCLE N L s v⟫_ℝ
        = (N : ℝ)⁻¹ * ((N : ℝ) * ⟪u, discreteBesselCLE N L s v⟫_ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    _ = (N : ℝ)⁻¹ * ∑ k : ZMod N,
          discreteSobolevSymbol N L s k *
            (star (𝓕 uC k) * 𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k).re := by rw [hp]

/-- Symmetry of `discreteBesselCLE N L s` under the Euclidean inner product on
`EuclideanSpace ℝ (ZMod N)`. -/
theorem inner_discreteBesselCLE_symm (L s : ℝ) (u v : EuclideanSpace ℝ (ZMod N)) :
    ⟪u, discreteBesselCLE N L s v⟫_ℝ = ⟪v, discreteBesselCLE N L s u⟫_ℝ := by
  rw [inner_discreteBesselCLE_eq_dft, inner_discreteBesselCLE_eq_dft]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hconj : star (star (𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) *
      𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k) =
      star (𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k) *
        𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k := by
    rw [star_mul', star_star, mul_comm]
  rw [← hconj]
  rfl

/-- Nonnegativity of `⟪u, discreteBesselCLE N L s u⟫_ℝ`. -/
theorem inner_discreteBesselCLE_nonneg (L s : ℝ) (u : EuclideanSpace ℝ (ZMod N)) :
    0 ≤ ⟪u, discreteBesselCLE N L s u⟫_ℝ := by
  rw [inner_discreteBesselCLE_eq_dft]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (discreteSobolevSymbol_pos N L s k).le ?_)
  rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- Discrete Sobolev potential `Φ_s(u) = (1 / 2) ⟪u, (I - Δ_N)^s u⟫_ℝ` on
`EuclideanSpace ℝ (ZMod N)`. -/
def discreteSobolevPotential (L s : ℝ) (u : EuclideanSpace ℝ (ZMod N)) : ℝ :=
  Optimization.quadraticPairingPotential (innerSL ℝ) (discreteBesselCLE N L s) u

/-- Discrete Fourier energy formula `Φ_s(u) = (1 / (2 N)) ∑_k (1 + |ω_k|²)^s ‖û_k‖²`. -/
theorem discreteSobolevPotential_eq_dft_sum (L s : ℝ) (u : EuclideanSpace ℝ (ZMod N)) :
    discreteSobolevPotential N L s u =
      (1 / (2 * N : ℝ)) * ∑ k : ZMod N,
        discreteSobolevSymbol N L s k * ‖𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k‖ ^ 2 := by
  rw [discreteSobolevPotential, Optimization.quadraticPairingPotential_def, innerSL_apply_apply,
    inner_discreteBesselCLE_eq_dft]
  have hsum : (∑ k : ZMod N, discreteSobolevSymbol N L s k *
      (star (𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k) *
        𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k).re) =
      ∑ k : ZMod N, discreteSobolevSymbol N L s k *
        ‖𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsum]
  ring

/-- Single-step equivalence between Algorithm 1 (`sngStep`) with Sobolev symbol
`lam k = (1 + |ω_k|²)^s` (`ε = 0`) and two-step discrete Sobolev mirror descent:
`u_{t+1} = (I - Δ_N)^{-s} ((I - Δ_N)^s u_t - α g_t) = u_t - α (I - Δ_N)^{-s} g_t`,
alongside variational Bregman optimality on `EuclideanSpace ℝ (ZMod N)`. -/
theorem sngStep_sobolev_eq_mirrorStep (L s α : ℝ)
    (u g : EuclideanSpace ℝ (ZMod N)) :
    let B := innerSL ℝ (E := EuclideanSpace ℝ (ZMod N))
    let A := discreteBesselCLE N L s
    let Φ := discreteSobolevPotential N L s
    WithLp.toLp 2 (sngStep (discreteSobolevSymbol N L s) 0 α u.ofLp g.ofLp) =
        Optimization.mirrorDescentStep A A.symm α u g ∧
      Optimization.mirrorDescentStep A A.symm α u g = u - α • A.symm g ∧
      IsMinOn (fun z : EuclideanSpace ℝ (ZMod N) ↦
          α * B (z - u) g + Optimization.bregmanDiv B Φ A z u)
        Set.univ (Optimization.mirrorDescentStep A A.symm α u g) := by
  intro B A Φ
  have hsym : sngSpectrum (discreteSobolevSymbol N L s) 0 g.ofLp =
      fun k : ZMod N ↦
        (discreteSobolevSymbol N L (-s) k : ℂ) * 𝓕 (fun m : ZMod N ↦ (g.ofLp m : ℂ)) k := by
    ext k
    have hpos : (0 : ℝ) < 1 + discreteFreqSq N L k := by unfold discreteFreqSq; positivity
    rw [sngSpectrum_def, add_zero, discreteSobolevSymbol_def, discreteSobolevSymbol_def,
      Real.rpow_neg hpos.le, Complex.ofReal_inv, inv_mul_eq_div]
  have hdir : sngDirection (discreteSobolevSymbol N L s) 0 g.ofLp =
      discreteBesselOp N L (-s) g.ofLp := by
    ext j
    rw [sngDirection_def, discreteBesselOp, hsym]
  have hsng : WithLp.toLp 2 (sngStep (discreteSobolevSymbol N L s) 0 α u.ofLp g.ofLp) =
      u - α • A.symm g := by
    ext j
    simp only [sngStep_apply, hdir, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rfl
  have hmir := Optimization.mirrorDescentStep_quadraticPairing_eq A α u g
  have hmin := Optimization.isMinOn_bregmanProx_of_hasFDerivAt
    (Optimization.convexOn_quadraticPairingPotential (B := B) (A := A)
      (inner_discreteBesselCLE_symm N L s) (inner_discreteBesselCLE_nonneg N L s))
    (Optimization.hasFDerivAt_quadraticPairingPotential (B := B) (A := A)
      (inner_discreteBesselCLE_symm N L s))
    A.apply_symm_apply α u g
  exact ⟨hsng.trans hmir.symm, hmir, hmin⟩

/-- Full $t$-step trajectory equivalence between Algorithm 1 (`sngTrajectory`) with Sobolev symbol
`lam k = (1 + |ω_k|²)^s` (`ε = 0`) and discrete Sobolev mirror descent trajectory. -/
theorem sngTrajectory_sobolev_eq_mirrorTrajectory (L s α : ℝ)
    (gradJ : EuclideanSpace ℝ (ZMod N) → EuclideanSpace ℝ (ZMod N))
    (u₀ : EuclideanSpace ℝ (ZMod N)) (t : ℕ) :
    let A := discreteBesselCLE N L s
    let gradFun : (ZMod N → ℝ) → (ZMod N → ℝ) := fun v ↦ (gradJ (WithLp.toLp 2 v)).ofLp
    WithLp.toLp 2 (sngTrajectory (discreteSobolevSymbol N L s) 0 α gradFun u₀.ofLp t) =
      Optimization.mirrorDescentTrajectory A A.symm α gradJ u₀ t := by
  intro A gradFun
  induction t with
  | zero => rfl
  | succ t ih =>
      have ih' : sngTrajectory (discreteSobolevSymbol N L s) 0 α gradFun u₀.ofLp t =
          (Optimization.mirrorDescentTrajectory A A.symm α gradJ u₀ t).ofLp := by
        rw [← ih]
      have hstep := (sngStep_sobolev_eq_mirrorStep N L s α
        (Optimization.mirrorDescentTrajectory A A.symm α gradJ u₀ t)
        (gradJ (Optimization.mirrorDescentTrajectory A A.symm α gradJ u₀ t))).1
      rw [sngTrajectory_succ, ih']
      exact hstep

end DiscreteSobolevMirror

end Papers.arxiv_2607_01634
