module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aastha Kataria, Devansh Desai, Ashwini
   Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain, "A Quantum
   Algorithm for Random Number Generation", arXiv:2606.13034, https://arxiv.org/abs/2606.13034.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Qubit Quantum Markov Chain Mixing Circuit and Refutations of Theorems 2 and 3

This module formalizes the Quantum Fourier Transform $U_F$, the controlled-phase layer $CP$, the
Grover diffusion operator $D = 2\ket{s}\bra{s} - I$, and the qubit mixing circuit
$M_n = D \, U_F^\dagger \, CP \, U_F$ from Section 2 (`main.tex:397-788`) of Kataria et al.
(`arXiv:2606.13034`), and proves unconditional refutations (under standard Lean axioms) of:

* **Theorem 2 (`thm:qft-approx`, `main.tex:469-486`)**: `U_circuit = U_F^\dagger CP U_F` does NOT
  approximate `U_T = U_F^\dagger Λ U_F` to $O(1/n)$ in operator norm for any real eigenvalues
  $\mu_k \in \mathbb{R}$ (or their phases $e^{i\arg \mu_k} \in \{\pm 1\}$): for every $n \ge 2$,
  at mode $x = 3$ we have $\phi_3 = \pi/2$ ($e^{i\phi_3} = i$), forcing
  $\|U_{\mathrm{circuit}} - U_T\|_{\mathrm{op}} \ge \sqrt{2}$ (for $\lambda_k \in \{\pm 1\}$)
  and $\ge 1$ (for arbitrary real $\lambda_k$).
* **Theorem 3 (`thm:qubit-mixing`, `main.tex:730-740`)**: In the Fourier basis,
  $U_F M_n U_F^\dagger = \mathrm{diag}(1, -e^{i\phi_1}, \ldots, -e^{i\phi_{2^n-1}})$ is diagonal,
  so:
  1. $|\langle s | \psi_k \rangle|^2 = 2^{-n}$ is constant in $k$ (refuting the proof's claim
     $|\langle s | \psi_k \rangle|^2 = \sin^2((2k+1)\theta)$ at `main.tex:751`);
  2. $M_n^{2^n} = I$ is strictly periodic for every $n \ge 1$, returning to total variation
     distance $1 - 2^{-n}$ at every multiple of $2^n$;
  3. For $n = 3$ ($N = 8$, the paper's benchmark in Section 4.2),
     $\|Q_k - U\|_{\mathrm{TV}} \ge 1/8$ for **every** $k \in \mathbb{N}$, so no $k \in \mathbb{N}$
     satisfies $\|Q_k - U\|_{\mathrm{TV}} \le e^{-c}$ for any $c > \ln 8$ (e.g. $c = 3$).

## Main definitions

* `Papers.arxiv_2606_13034.uniformKet`: the uniform superposition state
  $\ket{u} = N^{-1/2}\sum_{x=0}^{N-1} \ket{x}$ in `EuclideanSpace ℂ (Fin N)`.
* `Papers.arxiv_2606_13034.qftMatrix`: the $N \times N$ QFT matrix
  $(U_F)_{k, j} = N^{-1/2} e^{2\pi i j k / N}$ (`eq:qft`, `eq:qudit-qft`).
* `Papers.arxiv_2606_13034.groverDiffusionMatrix`: the $N \times N$ Grover diffusion matrix
  $D_{x,y} = 2/N - \delta_{x,y}$ (`eq:diffusion`, `eq:diffusion-matrix`).
* `Papers.arxiv_2606_13034.matrixToCLM`: lift of an $N \times N$ complex matrix to a continuous
  linear operator on `EuclideanSpace ℂ (Fin N)` (giving the standard operator norm `‖·‖`).
* `Papers.arxiv_2606_13034.qubitPhaseAngle`, `cpMatrix`, `qubitCircuitMatrix`,
  `qubitMixingLayer`, `qubitState`, `qubitOutputPMF`.

## Main results

* `Papers.arxiv_2606_13034.qftMatrix_conjTranspose_mul_self`,
  `Papers.arxiv_2606_13034.qftMatrix_mul_groverDiffusion_mul_conjTranspose`.
* `Papers.arxiv_2606_13034.qft_circuit_approx_opNorm_ge_sqrt_two`,
  `Papers.arxiv_2606_13034.qft_circuit_approx_refuted`: unconditional refutation of Theorem 2.
* `Papers.arxiv_2606_13034.qubitState_uniform_overlap_sq`,
  `Papers.arxiv_2606_13034.qubitMixingLayer_pow_two_pow`,
  `Papers.arxiv_2606_13034.qubitOutputPMF_three_dist_ge_one_eighth`,
  `Papers.arxiv_2606_13034.qubit_mixing_time_refuted`: unconditional refutation of Theorem 3.
-/

public section

open scoped Matrix ComplexConjugate ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2606_13034

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF

/-! ### Uniform Superposition, Generalized QFT, and Grover Diffusion on `ℂ^N` -/

/-- The uniform superposition state `|u⟩ = (1 / √N) ∑ x, |x⟩` in `EuclideanSpace ℂ (Fin N)`
(`main.tex:691`, `main.tex:1015`). -/
noncomputable def uniformKet (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm fun _ => ((Real.sqrt N : ℝ) : ℂ)⁻¹

theorem uniformKet_ofLp (N : ℕ) (x : Fin N) :
    (uniformKet N).ofLp x = ((Real.sqrt N : ℝ) : ℂ)⁻¹ := by
  rfl

theorem norm_uniformKet {N : ℕ} (hN : 0 < N) : ‖uniformKet N‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ x : Fin N, ‖(uniformKet N).ofLp x‖ ^ 2 = 1 := by
    simp only [uniformKet_ofLp, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact mul_inv_cancel₀ hpos
  rw [hsq, Real.sqrt_one]

/-- The $N \times N$ Quantum Fourier Transform matrix over $\mathbb{Z}_N$:
$(U_F)_{k, j} = N^{-1/2} \exp(2\pi i j k / N)$ (`eq:qft`, `main.tex:456`, `eq:qudit-qft`,
`main.tex:952`). -/
noncomputable def qftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k j =>
    ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((j.1 * k.1 : ℕ) : ℂ) / (N : ℂ))

theorem qftMatrix_apply (N : ℕ) (k j : Fin N) :
    qftMatrix N k j =
      ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 * k.1 : ℕ) : ℂ) / (N : ℂ)) := by
  rfl

theorem qftMatrix_transpose (N : ℕ) : (qftMatrix N)ᵀ = qftMatrix N := by
  ext k j
  simp [qftMatrix_apply, Nat.mul_comm]

/-- Character orthogonality for roots of unity on `Fin N`. -/
private lemma sum_exp_two_pi_mul_div {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    ∑ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) /
          (N : ℂ)) =
      if a = b then (N : ℂ) else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right hab]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) /
      (N : ℂ))
    have hpow : ∀ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) /
          (N : ℂ)) = ζ ^ k.1 := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) / (N : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2pi
        have : 2 * Real.pi * Complex.I * ((((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
            2 * Real.pi * Complex.I * (m : ℂ) := by
          calc
            2 * Real.pi * Complex.I * ((((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) / (N : ℂ))
                = 2 * Real.pi * Complex.I * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) / (N : ℂ) := by
              ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
        exact this
      have hint_c : (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
        have := (div_eq_iff hN_ne).mp heq
        simpa [Int.cast_mul, Int.cast_natCast] using this
      have hint : (b.1 : ℤ) - (a.1 : ℤ) = m * (N : ℤ) := Int.cast_injective hint_c
      have hne0 : (b.1 : ℤ) - (a.1 : ℤ) ≠ 0 := by
        intro h0; exact hab (Fin.ext (by omega))
      have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, zero_mul] at hint; exact hne0 hint
      have ha_lt : (a.1 : ℤ) < N := Int.ofNat_lt.mpr a.2
      have hb_lt : (b.1 : ℤ) < N := Int.ofNat_lt.mpr b.2
      rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
      · have : m * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
        omega
      · have : (N : ℤ) ≤ m * (N : ℤ) := by nlinarith
        omega
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have heq : (N : ℂ) * (2 * Real.pi * Complex.I * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) /
          (N : ℂ)) = (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hgeom := mul_geom_sum ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Unitarity of the QFT matrix: `U_Fᴴ * U_F = 1` (`main.tex:958`). -/
theorem qftMatrix_conjTranspose_mul_self {N : ℕ} (hN : 0 < N) :
    (qftMatrix N)ᴴ * qftMatrix N = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin N,
      (qftMatrix N)ᴴ a k * qftMatrix N k b =
        (N : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) /
            (N : ℂ)) := by
    intro k
    rw [Matrix.conjTranspose_apply, qftMatrix_apply, qftMatrix_apply, RCLike.star_def, map_mul,
      map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (N : ℂ)) =
          -(2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (N : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hsq : (((Real.sqrt N : ℝ) : ℂ)⁻¹) * (((Real.sqrt N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
        Complex.ofReal_natCast]
    calc
      ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (N : ℂ))) *
          (((Real.sqrt N : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((b.1 * k.1 : ℕ) : ℂ) / (N : ℂ)))
          = (((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹) *
              (Complex.exp (-(2 * Real.pi * Complex.I * ((a.1 * k.1 : ℕ) : ℂ) / (N : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * ((b.1 * k.1 : ℕ) : ℂ) / (N : ℂ))) := by
        ring
      _ = (N : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) /
              (N : ℂ)) := by
        rw [hsq, ← Complex.exp_add]
        congr 2
        push_cast
        ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_mul_div hN]
  by_cases hab : a = b
  · simp [hab, inv_mul_cancel₀ hN_ne]
  · simp [hab]

/-- Unitarity of the QFT matrix: `U_F * U_Fᴴ = 1`. -/
theorem qftMatrix_mul_conjTranspose_self {N : ℕ} (hN : 0 < N) :
    qftMatrix N * (qftMatrix N)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp
    (qftMatrix_conjTranspose_mul_self hN)

/-- `U_F |0⟩ = |u⟩`. -/
theorem qftMatrix_mulVec_ket_zero {N : ℕ} (hN : 0 < N) :
    qftMatrix N *ᵥ (ket (⟨0, hN⟩ : Fin N)).ofLp = (uniformKet N).ofLp := by
  ext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · simp [qftMatrix_apply, ket_apply, uniformKet_ofLp]
  · intro j _ hne
    simp [ket_apply, hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- `U_Fᴴ |0⟩ = |u⟩`. -/
theorem qftMatrix_conjTranspose_mulVec_ket_zero {N : ℕ} (hN : 0 < N) :
    (qftMatrix N)ᴴ *ᵥ (ket (⟨0, hN⟩ : Fin N)).ofLp = (uniformKet N).ofLp := by
  ext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  · simp [qftMatrix_apply, ket_apply, uniformKet_ofLp, Matrix.conjTranspose_apply,
      RCLike.star_def, Complex.conj_ofReal]
  · intro j _ hne
    simp [ket_apply, hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- `U_F |u⟩ = |0⟩`. -/
theorem qftMatrix_mulVec_uniformKet {N : ℕ} (hN : 0 < N) :
    qftMatrix N *ᵥ (uniformKet N).ofLp = (ket (⟨0, hN⟩ : Fin N)).ofLp := by
  rw [← qftMatrix_conjTranspose_mulVec_ket_zero hN, Matrix.mulVec_mulVec,
    qftMatrix_mul_conjTranspose_self hN, Matrix.one_mulVec]

/-- `U_Fᴴ |u⟩ = |0⟩`. -/
theorem qftMatrix_conjTranspose_mulVec_uniformKet {N : ℕ} (hN : 0 < N) :
    (qftMatrix N)ᴴ *ᵥ (uniformKet N).ofLp = (ket (⟨0, hN⟩ : Fin N)).ofLp := by
  rw [← qftMatrix_mulVec_ket_zero hN, Matrix.mulVec_mulVec,
    qftMatrix_conjTranspose_mul_self hN, Matrix.one_mulVec]

/-- The Grover diffusion matrix `D_{xy} = 2 / N - δ_{xy}` (`eq:diffusion`, `eq:diffusion-matrix`,
`main.tex:688`, `main.tex:1020`). -/
noncomputable def groverDiffusionMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun x y => (2 : ℂ) / (N : ℂ) - (1 : Matrix (Fin N) (Fin N) ℂ) x y

theorem groverDiffusionMatrix_apply (N : ℕ) (x y : Fin N) :
    groverDiffusionMatrix N x y = (2 : ℂ) / (N : ℂ) - (1 : Matrix (Fin N) (Fin N) ℂ) x y := by
  rfl

/-- Outer-product identity `D = 2 |u⟩⟨u| - I_N` (`eq:diffusion`, `eq:qudit-diffusion`). -/
theorem groverDiffusionMatrix_eq_outer (N : ℕ) :
    groverDiffusionMatrix N =
      (2 : ℂ) • Matrix.vecMulVec (uniformKet N).ofLp (star (uniformKet N).ofLp) - 1 := by
  ext x y
  simp only [groverDiffusionMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, uniformKet_ofLp, RCLike.star_def, map_inv₀,
    Complex.conj_ofReal, smul_eq_mul]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
    Complex.ofReal_natCast, div_eq_mul_inv]

theorem groverDiffusionMatrix_conjTranspose (N : ℕ) :
    (groverDiffusionMatrix N)ᴴ = groverDiffusionMatrix N := by
  ext x y
  simp only [Matrix.conjTranspose_apply, groverDiffusionMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- Componentwise inversion-about-the-mean action (`main.tex:695`, `eq:diffusion-componentwise`):
`(D *ᵥ ψ) x = 2 * ((1 / N) ∑ y, ψ y) - ψ x`. -/
theorem groverDiffusionMatrix_mulVec (N : ℕ) (ψ : Fin N → ℂ) (x : Fin N) :
    (groverDiffusionMatrix N *ᵥ ψ) x = 2 * ((N : ℂ)⁻¹ * ∑ y : Fin N, ψ y) - ψ x := by
  rw [Matrix.mulVec, dotProduct]
  simp only [groverDiffusionMatrix_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]

/-- `D |u⟩ = |u⟩`: the uniform superposition is a fixed point of `D` (`main.tex:699`). -/
theorem groverDiffusionMatrix_mulVec_uniformKet {N : ℕ} (hN : 0 < N) :
    groverDiffusionMatrix N *ᵥ (uniformKet N).ofLp = (uniformKet N).ofLp := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext x
  rw [groverDiffusionMatrix_mulVec]
  simp only [uniformKet_ofLp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]
  ring

/-- `D` is involutive and unitary: `D * D = 1`. -/
theorem groverDiffusionMatrix_mul_self {N : ℕ} (hN : 0 < N) :
    groverDiffusionMatrix N * groverDiffusionMatrix N = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [groverDiffusionMatrix_apply, Matrix.one_apply]
  have hterm : ∀ z : Fin N,
      ((2 : ℂ) / N - if x = z then 1 else 0) * ((2 : ℂ) / N - if z = y then 1 else 0) =
        4 / ((N : ℂ) * N) - (if x = z then (2 : ℂ) / N else 0) -
          (if z = y then (2 : ℂ) / N else 0) +
          (if x = z then (if z = y then (1 : ℂ) else 0) else 0) := by
    intro z
    by_cases h1 : x = z
    · subst h1
      by_cases h2 : x = y <;> simp [h2] <;> ring
    · by_cases h2 : z = y
      · subst h2; simp [h1]; ring
      · simp [h1, h2]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have h4 : (N : ℂ) * (4 / ((N : ℂ) * N)) = 4 / N := by field_simp [hN_ne]
  rw [h4]
  by_cases hxy : x = y
  · subst hxy; simp; ring
  · simp [hxy]; ring

/-- Key structural identity: in the QFT basis, the Grover diffusion operator is diagonal with
entries `(1, -1, -1, ..., -1)`. -/
theorem qftMatrix_mul_groverDiffusion_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    qftMatrix N * groverDiffusionMatrix N * (qftMatrix N)ᴴ =
      Matrix.diagonal (fun x : Fin N => if x = ⟨0, hN⟩ then (1 : ℂ) else -1) := by
  rw [groverDiffusionMatrix_eq_outer, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    qftMatrix_mul_conjTranspose_self hN, Matrix.mul_smul, Matrix.smul_mul]
  have houter :
      qftMatrix N * Matrix.vecMulVec (uniformKet N).ofLp (star (uniformKet N).ofLp) *
          (qftMatrix N)ᴴ =
        Matrix.vecMulVec (ket (⟨0, hN⟩ : Fin N)).ofLp (star (ket (⟨0, hN⟩ : Fin N)).ofLp) := by
    ext x y
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hfactor :
        ∑ j : Fin N, (∑ k : Fin N, qftMatrix N x k * ((uniformKet N).ofLp k *
            star ((uniformKet N).ofLp j))) * (qftMatrix N)ᴴ j y =
          (qftMatrix N *ᵥ (uniformKet N).ofLp) x *
            star ((qftMatrix N *ᵥ (uniformKet N).ofLp) y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
        map_sum, map_mul]
      rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, qftMatrix_mulVec_uniformKet hN]
  rw [houter]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.one_apply, Matrix.diagonal_apply, ket_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = ⟨0, hN⟩
    · simp [hx]; ring
    · simp [hx]
  · by_cases hx : x = ⟨0, hN⟩
    · have hy : y ≠ ⟨0, hN⟩ := fun h => hxy (hx.trans h.symm)
      simp [hx, hy, Ne.symm hy]
    · simp [hxy, hx]

/-! ### Continuous Linear Operator Lift and Operator Norm Tools -/

/-- Lift an `N × N` complex matrix to a continuous linear map on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def matrixToCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ((EuclideanSpace.equiv (Fin N) ℂ).symm.toLinearMap.comp
    ((Matrix.toLin' M).comp (EuclideanSpace.equiv (Fin N) ℂ).toLinearMap)).toContinuousLinearMap

theorem matrixToCLM_apply_ofLp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    (matrixToCLM M ψ).ofLp = M *ᵥ ψ.ofLp := by
  rfl

theorem matrixToCLM_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixToCLM (A * B) = (matrixToCLM A).comp (matrixToCLM B) := by
  ext ψ x
  simp [matrixToCLM_apply_ofLp, Matrix.mulVec_mulVec]

theorem matrixToCLM_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixToCLM (A - B) = matrixToCLM A - matrixToCLM B := by
  ext ψ x
  simp [matrixToCLM_apply_ofLp, Matrix.sub_mulVec]

/-- A unitary matrix preserves the Euclidean inner product. -/
theorem inner_matrixToCLM_of_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (ψ φ : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (matrixToCLM U ψ) (matrixToCLM U φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, matrixToCLM_apply_ofLp]
  rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one, dotProduct_comm]

/-- A unitary matrix preserves the Euclidean norm. -/
theorem norm_matrixToCLM_of_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖matrixToCLM U ψ‖ = ‖ψ‖ := by
  have hsq : ‖matrixToCLM U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 : (‖matrixToCLM U ψ‖ ^ 2 : ℂ) = inner ℂ (matrixToCLM U ψ) (matrixToCLM U ψ) := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h2 : (‖ψ‖ ^ 2 : ℂ) = inner ℂ ψ ψ := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    exact_mod_cast (h1.trans ((inner_matrixToCLM_of_unitary hU ψ ψ).trans h2.symm))
  nlinarith [norm_nonneg (matrixToCLM U ψ), norm_nonneg ψ]

/-- Unitary conjugation preserves operator norm. -/
theorem norm_matrixToCLM_conj_unitary {N : ℕ} {U A : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    ‖matrixToCLM (Uᴴ * A * U)‖ = ‖matrixToCLM A‖ := by
  have hle : ∀ {V B : Matrix (Fin N) (Fin N) ℂ}, Vᴴ * V = 1 → V * Vᴴ = 1 →
      ‖matrixToCLM (Vᴴ * B * V)‖ ≤ ‖matrixToCLM B‖ := by
    intro V B hV1 hV2
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
    rw [matrixToCLM_mul, matrixToCLM_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hVdag : Vᴴᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hV2
    rw [norm_matrixToCLM_of_unitary hVdag]
    calc
      ‖matrixToCLM B (matrixToCLM V ψ)‖ ≤ ‖matrixToCLM B‖ * ‖matrixToCLM V ψ‖ :=
        (matrixToCLM B).le_opNorm _
      _ = ‖matrixToCLM B‖ * ‖ψ‖ := by rw [norm_matrixToCLM_of_unitary hV1]
  refine le_antisymm (hle hU1 hU2) ?_
  have hUdag1 : Uᴴᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU2
  have hUdag2 : Uᴴ * Uᴴᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU1
  have hback : A = Uᴴᴴ * (Uᴴ * A * U) * Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hback]
  exact hle hUdag1 hUdag2

/-- Every diagonal entry norm is bounded by the operator norm of a diagonal matrix. -/
theorem norm_le_opNorm_diagonal {N : ℕ} (d : Fin N → ℂ) (x : Fin N) :
    ‖d x‖ ≤ ‖matrixToCLM (Matrix.diagonal d)‖ := by
  have hket : ‖matrixToCLM (Matrix.diagonal d) (ket x)‖ = ‖d x‖ := by
    have heq : matrixToCLM (Matrix.diagonal d) (ket x) = d x • ket x := by
      ext y
      simp only [matrixToCLM_apply_ofLp, Matrix.mulVec_diagonal, ket_apply, PiLp.smul_apply,
        smul_eq_mul]
      by_cases hy : y = x <;> simp [hy]
    rw [heq, norm_smul, norm_ket, mul_one]
  have hle := (matrixToCLM (Matrix.diagonal d)).le_opNorm (ket x)
  rw [hket, norm_ket, mul_one] at hle
  exact hle

/-! ### Qubit Circuit Definitions and Refutation of Theorem 2 (`thm:qft-approx`) -/

/-- Phase angle `φ_x = ∑_{i < j} (2π / 2^{j - i + 1}) x_i x_j` for basis index `x : Fin (2^n)`
(`main.tex:479-481`). -/
noncomputable def qubitPhaseAngle (n : ℕ) (x : Fin (2 ^ n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.1 < j.1 then
      (2 * Real.pi / (2 : ℝ) ^ (j.1 - i.1 + 1)) *
        (if x.1.testBit i.1 then 1 else 0) * (if x.1.testBit j.1 then 1 else 0)
    else 0

theorem qubitPhaseAngle_apply (n : ℕ) (x : Fin (2 ^ n)) :
    qubitPhaseAngle n x =
      ∑ i : Fin n, ∑ j : Fin n,
        if i.1 < j.1 then
          (2 * Real.pi / (2 : ℝ) ^ (j.1 - i.1 + 1)) *
            (if x.1.testBit i.1 then 1 else 0) * (if x.1.testBit j.1 then 1 else 0)
        else 0 := by
  rfl

theorem qubitPhaseAngle_zero (n : ℕ) :
    qubitPhaseAngle n ⟨0, Nat.two_pow_pos n⟩ = 0 := by
  unfold qubitPhaseAngle
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp

/-- At `x = 3` (binary `...0011`, bits `0` and `1` set), `φ_3 = π / 2` for all `n ≥ 2`. -/
theorem qubitPhaseAngle_three {n : ℕ} (hn : 2 ≤ n) :
    qubitPhaseAngle n
        ⟨3, lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn)⟩ =
      Real.pi / 2 := by
  unfold qubitPhaseAngle
  have hbit : ∀ k : ℕ, (3 : ℕ).testBit k = (k = 0 ∨ k = 1) := by
    intro k
    match k with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : 3 / 2 ^ (k + 2) = 0 := Nat.div_eq_of_lt (by
        have h4 : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [hdiv]
  let i0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single j1]
    · simp only [i0, j1, hbit, true_or, or_true, ↓reduceIte]
      norm_num
      ring
    · intro j _ hj
      have hj1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
      by_cases hlt : i0.1 < j.1
      · have hj0 : j.1 ≠ 0 := by simp [i0] at hlt; omega
        simp [hlt, hbit, hj0, hj1]
      · simp [hlt]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    by_cases hlt : i.1 < j.1
    · by_cases hi1 : i.1 = 1
      · have hj0 : j.1 ≠ 0 := by omega
        have hj1 : j.1 ≠ 1 := by omega
        simp [hlt, hbit, hj0, hj1]
      · simp [hlt, hbit, hi0, hi1]
    · simp [hlt]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Controlled-phase diagonal unitary `CP = diag(e^{i φ_0}, ..., e^{i φ_{2^n - 1}})`
(`main.tex:477`). -/
noncomputable def cpMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun x => Complex.exp (Complex.I * (qubitPhaseAngle n x : ℂ))

/-- The one-step QFT-CP-iQFT circuit `U_circuit = U_Fᴴ * CP * U_F` (`main.tex:473`). -/
noncomputable def qubitCircuitMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (qftMatrix (2 ^ n))ᴴ * cpMatrix n * qftMatrix (2 ^ n)

/-- Ideal Fourier-diagonal target operator `U_T = U_Fᴴ * diag(lam) * U_F` (`main.tex:507`). -/
noncomputable def fourierTargetMatrix (n : ℕ) (lam : Fin (2 ^ n) → ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (qftMatrix (2 ^ n))ᴴ * Matrix.diagonal lam * qftMatrix (2 ^ n)

/-- **Refutation of Theorem 2 (`thm:qft-approx`, `main.tex:469-486`), unit-phase form**:
For every $n \ge 2$ and every diagonal phase matrix $\Lambda = \mathrm{diag}(\lambda_k)$ with
$\lambda_k \in \{1, -1\}$ (the exact phase $e^{i\arg(\mu_k)}$ of any nonzero real eigenvalues
$\mu_k = \frac{1}{n} + \frac{n-1}{n} r_k$, `main.tex:510,532`),
$\|U_{\mathrm{circuit}} - U_T\|_{\mathrm{op}} \ge \sqrt{2}$. -/
theorem qft_circuit_approx_opNorm_ge_sqrt_two {n : ℕ} (hn : 2 ≤ n) (lam : Fin (2 ^ n) → ℂ)
    (hlam : ∀ k, lam k = 1 ∨ lam k = -1) :
    Real.sqrt 2 ≤
      ‖matrixToCLM (qubitCircuitMatrix n) - matrixToCLM (fourierTargetMatrix n lam)‖ := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [← matrixToCLM_sub]
  have hdiff :
      qubitCircuitMatrix n - fourierTargetMatrix n lam =
        (qftMatrix (2 ^ n))ᴴ *
          Matrix.diagonal (fun x => Complex.exp (Complex.I * (qubitPhaseAngle n x : ℂ)) - lam x) *
          qftMatrix (2 ^ n) := by
    simp only [qubitCircuitMatrix, fourierTargetMatrix, cpMatrix, ← Matrix.sub_mul,
      ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hdiff, norm_matrixToCLM_conj_unitary (qftMatrix_conjTranspose_mul_self hN)
    (qftMatrix_mul_conjTranspose_self hN)]
  let x3 : Fin (2 ^ n) :=
    ⟨3, lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn)⟩
  have hle := norm_le_opNorm_diagonal
    (fun x => Complex.exp (Complex.I * (qubitPhaseAngle n x : ℂ)) - lam x) x3
  have hexp3 : Complex.exp (Complex.I * (qubitPhaseAngle n x3 : ℂ)) = Complex.I := by
    rw [qubitPhaseAngle_three hn]
    have hmul : Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_pi_div_two_mul_I]
  rw [hexp3] at hle
  have hnorm3 : ‖Complex.I - lam x3‖ = Real.sqrt 2 := by
    rcases hlam x3 with h1 | hm1
    · rw [h1, Complex.norm_def, Complex.normSq_apply]
      norm_num
    · rw [hm1, Complex.norm_def, Complex.normSq_apply]
      norm_num
  exact hnorm3 ▸ hle

/-- **Refutation of Theorem 2 (`thm:qft-approx`, `main.tex:469-486`), arbitrary real form**:
Even for ANY real diagonal entries $\mu_k \in \mathbb{R}$ (including $\mu_k = 0$ or unnormalized
real eigenvalues $\mu_k = \frac{1}{n} + \frac{n-1}{n} r_k$),
$\|U_{\mathrm{circuit}} - U_T\|_{\mathrm{op}} \ge 1$ for every $n \ge 2$. -/
theorem qft_circuit_approx_opNorm_ge_one_of_real {n : ℕ} (hn : 2 ≤ n) (μ : Fin (2 ^ n) → ℝ) :
    1 ≤ ‖matrixToCLM (qubitCircuitMatrix n) -
      matrixToCLM (fourierTargetMatrix n fun k => (μ k : ℂ))‖ := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [← matrixToCLM_sub]
  have hdiff :
      qubitCircuitMatrix n - fourierTargetMatrix n (fun k => (μ k : ℂ)) =
        (qftMatrix (2 ^ n))ᴴ *
          Matrix.diagonal
            (fun x => Complex.exp (Complex.I * (qubitPhaseAngle n x : ℂ)) - (μ x : ℂ)) *
          qftMatrix (2 ^ n) := by
    simp only [qubitCircuitMatrix, fourierTargetMatrix, cpMatrix, ← Matrix.sub_mul,
      ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hdiff, norm_matrixToCLM_conj_unitary (qftMatrix_conjTranspose_mul_self hN)
    (qftMatrix_mul_conjTranspose_self hN)]
  let x3 : Fin (2 ^ n) :=
    ⟨3, lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn)⟩
  have hle := norm_le_opNorm_diagonal
    (fun x => Complex.exp (Complex.I * (qubitPhaseAngle n x : ℂ)) - (μ x : ℂ)) x3
  have hexp3 : Complex.exp (Complex.I * (qubitPhaseAngle n x3 : ℂ)) = Complex.I := by
    rw [qubitPhaseAngle_three hn]
    have hmul : Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_pi_div_two_mul_I]
  rw [hexp3] at hle
  have h1le : (1 : ℝ) ≤ ‖Complex.I - (μ x3 : ℂ)‖ := by
    have him : |(Complex.I - (μ x3 : ℂ)).im| ≤ ‖Complex.I - (μ x3 : ℂ)‖ :=
      Complex.abs_im_le_norm _
    simpa using him
  exact h1le.trans hle

/-- **Disproof of Theorem 2 (`thm:qft-approx`, `main.tex:469-486`)**:
No constant $C \in \mathbb{R}$ satisfies $\|U_{\mathrm{circuit}} - U_T\|_{\mathrm{op}} \le C / n$
for all $n \ge 2$ and real Fourier eigenvalues (or phases). -/
theorem qft_circuit_approx_refuted :
    ¬ ∃ C : ℝ, ∀ (n : ℕ), 2 ≤ n → ∀ (μ : Fin (2 ^ n) → ℝ),
      ‖matrixToCLM (qubitCircuitMatrix n) -
        matrixToCLM (fourierTargetMatrix n fun k => (μ k : ℂ))‖ ≤ C / (n : ℝ) := by
  rintro ⟨C, hC⟩
  let n : ℕ := max 2 (Nat.ceil (max C 0) + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hbound := hC n hn2 (fun _ => 1)
  have h1 := qft_circuit_approx_opNorm_ge_one_of_real hn2 (fun _ => 1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hCn : C < (n : ℝ) := by
    have h1' : (Nat.ceil (max C 0) + 1 : ℕ) ≤ n := le_max_right _ _
    have h2' : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3' : C ≤ max C 0 := le_max_left _ _
    have h4' : ((Nat.ceil (max C 0) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1'
    push_cast at h4'
    linarith
  have hdiv : C / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hCn
  linarith

/-- Non-vacuity witness for the standing hypotheses of Theorem 2 (`n = 2`, unitary `U_F`, `CP`,
and valid real representation ratios `r_k ∈ [-1, 1]`). -/
theorem qft_circuit_standing_hyps_nonvacuity :
    (2 : ℕ) ≤ 2 ∧
      (qftMatrix (2 ^ 2))ᴴ * qftMatrix (2 ^ 2) = 1 ∧
      (cpMatrix 2)ᴴ * cpMatrix 2 = 1 ∧
      ∃ r : Fin (2 ^ 2) → ℝ, ∀ k, r k ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨le_rfl, qftMatrix_conjTranspose_mul_self (by norm_num), ?_,
    fun _ => 0, fun _ => by norm_num⟩
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cpMatrix, Matrix.diagonal_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (Complex.I * (qubitPhaseAngle 2 x : ℂ)) +
          Complex.I * (qubitPhaseAngle 2 x : ℂ) = 0 := by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    · simp [hxy]
  · intro z _ hz; simp [hz]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-! ### Qubit Mixing Circuit Dynamics and Refutation of Theorem 3 (`thm:qubit-mixing`) -/

/-- One complete QFT--CP--iQFT--Grover-diffusion layer `M_n = D * U_Fᴴ * CP * U_F`
(`main.tex:732`, `alg:qubit-qrng-1`). -/
noncomputable def qubitMixingLayer (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  groverDiffusionMatrix (2 ^ n) * qubitCircuitMatrix n

/-- Fourier eigenvalues of `qubitMixingLayer n`: `1` at mode `0`, and `-e^{i φ_x}` for `x ≠ 0`. -/
noncomputable def qubitFourierEig (n : ℕ) (x : Fin (2 ^ n)) : ℂ :=
  if x = ⟨0, Nat.two_pow_pos n⟩ then 1 else -Complex.exp (Complex.I * (qubitPhaseAngle n x : ℂ))

theorem qubitFourierEig_apply (n : ℕ) (x : Fin (2 ^ n)) :
    qubitFourierEig n x =
      if x = ⟨0, Nat.two_pow_pos n⟩ then 1
      else -Complex.exp (Complex.I * (qubitPhaseAngle n x : ℂ)) := by
  rfl

/-- Exact Fourier diagonalization: `U_F * M_n * U_Fᴴ = diag(1, -e^{i φ_1}, ..., -e^{i φ_{2^n-1}})`.
-/
theorem qubitMixingLayer_fourier_diag (n : ℕ) :
    qftMatrix (2 ^ n) * qubitMixingLayer n * (qftMatrix (2 ^ n))ᴴ =
      Matrix.diagonal (qubitFourierEig n) := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 :
      qftMatrix (2 ^ n) * qubitMixingLayer n * (qftMatrix (2 ^ n))ᴴ =
        (qftMatrix (2 ^ n) * groverDiffusionMatrix (2 ^ n) * (qftMatrix (2 ^ n))ᴴ) *
          cpMatrix n := by
    unfold qubitMixingLayer qubitCircuitMatrix
    calc
      qftMatrix (2 ^ n) *
            (groverDiffusionMatrix (2 ^ n) *
              ((qftMatrix (2 ^ n))ᴴ * cpMatrix n * qftMatrix (2 ^ n))) *
          (qftMatrix (2 ^ n))ᴴ
          = qftMatrix (2 ^ n) * groverDiffusionMatrix (2 ^ n) * (qftMatrix (2 ^ n))ᴴ *
              cpMatrix n * (qftMatrix (2 ^ n) * (qftMatrix (2 ^ n))ᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = qftMatrix (2 ^ n) * groverDiffusionMatrix (2 ^ n) * (qftMatrix (2 ^ n))ᴴ *
            cpMatrix n := by
        rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
  rw [h1, qftMatrix_mul_groverDiffusion_mul_conjTranspose hN, cpMatrix,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  by_cases hx : x = ⟨0, hN⟩
  · subst hx
    simp only [qubitFourierEig, ↓reduceIte, qubitPhaseAngle_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
  · simp only [qubitFourierEig, hx, ↓reduceIte]
    ring

theorem qubitMixingLayer_eq_conj_diag (n : ℕ) :
    qubitMixingLayer n =
      (qftMatrix (2 ^ n))ᴴ * Matrix.diagonal (qubitFourierEig n) * qftMatrix (2 ^ n) := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [← qubitMixingLayer_fourier_diag n]
  calc
    qubitMixingLayer n
        = ((qftMatrix (2 ^ n))ᴴ * qftMatrix (2 ^ n)) * qubitMixingLayer n *
            ((qftMatrix (2 ^ n))ᴴ * qftMatrix (2 ^ n)) := by
      rw [qftMatrix_conjTranspose_mul_self hN, Matrix.one_mul, Matrix.mul_one]
    _ = (qftMatrix (2 ^ n))ᴴ *
          (qftMatrix (2 ^ n) * qubitMixingLayer n * (qftMatrix (2 ^ n))ᴴ) *
          qftMatrix (2 ^ n) := by
      simp only [Matrix.mul_assoc]

theorem qubitMixingLayer_pow (n k : ℕ) :
    qubitMixingLayer n ^ k =
      (qftMatrix (2 ^ n))ᴴ * Matrix.diagonal (fun x => qubitFourierEig n x ^ k) *
        qftMatrix (2 ^ n) := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  induction k with
  | zero =>
    simp only [pow_zero]
    have hd : Matrix.diagonal (fun _ : Fin (2 ^ n) => (1 : ℂ)) = 1 := Matrix.diagonal_one
    rw [hd, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]
  | succ k ih =>
    rw [pow_succ, ih, qubitMixingLayer_eq_conj_diag n]
    calc
      (qftMatrix (2 ^ n))ᴴ * Matrix.diagonal (fun x => qubitFourierEig n x ^ k) *
            qftMatrix (2 ^ n) *
          ((qftMatrix (2 ^ n))ᴴ * Matrix.diagonal (qubitFourierEig n) * qftMatrix (2 ^ n))
          = (qftMatrix (2 ^ n))ᴴ * Matrix.diagonal (fun x => qubitFourierEig n x ^ k) *
              (qftMatrix (2 ^ n) * (qftMatrix (2 ^ n))ᴴ) *
              Matrix.diagonal (qubitFourierEig n) * qftMatrix (2 ^ n) := by
        simp only [Matrix.mul_assoc]
      _ = (qftMatrix (2 ^ n))ᴴ *
            (Matrix.diagonal (fun x => qubitFourierEig n x ^ k) *
              Matrix.diagonal (qubitFourierEig n)) *
            qftMatrix (2 ^ n) := by
        rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (qftMatrix (2 ^ n))ᴴ * Matrix.diagonal (fun x => qubitFourierEig n x ^ (k + 1)) *
            qftMatrix (2 ^ n) := by
        rw [Matrix.diagonal_mul_diagonal]
        simp only [pow_succ]

theorem qubitMixingLayer_unitary (n : ℕ) :
    (qubitMixingLayer n)ᴴ * qubitMixingLayer n = 1 := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [qubitMixingLayer_eq_conj_diag n]
  have hdiag :
      (Matrix.diagonal (qubitFourierEig n))ᴴ * Matrix.diagonal (qubitFourierEig n) = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Pi.star_apply, qubitFourierEig]
      by_cases hx : x = ⟨0, hN⟩
      · simp [hx]
      · simp only [hx, ↓reduceIte, star_neg, neg_mul_neg, RCLike.star_def, ← Complex.exp_conj]
        rw [← Complex.exp_add]
        have h0 : (starRingEnd ℂ) (Complex.I * (qubitPhaseAngle n x : ℂ)) +
            Complex.I * (qubitPhaseAngle n x : ℂ) = 0 := by
          simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [h0, Complex.exp_zero]
    · simp [hxy]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (qftMatrix (2 ^ n))ᴴ * (Matrix.diagonal (qubitFourierEig n))ᴴ *
          (qftMatrix (2 ^ n) * (qftMatrix (2 ^ n))ᴴ) *
          Matrix.diagonal (qubitFourierEig n) * qftMatrix (2 ^ n) := by
      simp only [Matrix.mul_assoc]
    _ = (qftMatrix (2 ^ n))ᴴ *
          ((Matrix.diagonal (qubitFourierEig n))ᴴ * Matrix.diagonal (qubitFourierEig n)) *
          qftMatrix (2 ^ n) := by
      rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hdiag, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]

/-- The pure quantum state `|ψ_k⟩ = M_n^k |0⟩^{⊗ n}` after `k` qubit mixing layers
(`main.tex:732`). -/
noncomputable def qubitState (n k : ℕ) : EuclideanSpace ℂ (Fin (2 ^ n)) :=
  matrixToCLM (qubitMixingLayer n ^ k) (ket ⟨0, Nat.two_pow_pos n⟩)

theorem norm_qubitState (n k : ℕ) : ‖qubitState n k‖ = 1 := by
  have hunit : (qubitMixingLayer n ^ k)ᴴ * qubitMixingLayer n ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.conjTranspose_mul]
      calc
        (qubitMixingLayer n)ᴴ * (qubitMixingLayer n ^ k)ᴴ *
            (qubitMixingLayer n ^ k * qubitMixingLayer n)
            = (qubitMixingLayer n)ᴴ * ((qubitMixingLayer n ^ k)ᴴ * qubitMixingLayer n ^ k) *
                qubitMixingLayer n := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih, Matrix.mul_one, qubitMixingLayer_unitary n]
  rw [qubitState, norm_matrixToCLM_of_unitary hunit, norm_ket]

/-- The measurement output distribution `Q_k(x) = |⟨x | ψ_k⟩|²` of the qubit algorithm
(`main.tex:386`, `main.tex:732`). -/
noncomputable def qubitOutputPMF (n k : ℕ) : PMF (Fin (2 ^ n)) :=
  Cslib.Quantum.measure (qubitState n k) (norm_qubitState n k)

theorem qubitOutputPMF_apply (n k : ℕ) (x : Fin (2 ^ n)) :
    qubitOutputPMF n k x = ENNReal.ofReal (‖(qubitState n k).ofLp x‖ ^ 2) := by
  rw [qubitOutputPMF, Cslib.Quantum.measure_apply]

/-- Explicit amplitude formula for `|ψ_k⟩ = M_n^k |0⟩^{⊗ n}` in the computational basis. -/
theorem qubitState_ofLp_eq (n k : ℕ) (y : Fin (2 ^ n)) :
    (qubitState n k).ofLp y =
      ((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ x : Fin (2 ^ n),
          Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
            qubitFourierEig n x ^ k := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [qubitState, matrixToCLM_apply_ofLp, qubitMixingLayer_pow,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qftMatrix_mulVec_ket_zero hN,
    Matrix.mulVec, dotProduct]
  simp only [Matrix.mulVec_diagonal, Matrix.conjTranspose_apply,
    qftMatrix_apply, uniformKet_ofLp, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  have hsq : (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hconj :
      (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((y.1 * x.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
        -2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Nat.mul_comm]
  rw [hconj]
  calc
    ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
        (qubitFourierEig n x ^ k * ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹)
        = (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
              qubitFourierEig n x ^ k) := by ring
    _ = ((2 ^ n : ℕ) : ℂ)⁻¹ *
          (Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
            qubitFourierEig n x ^ k) := by rw [hsq]

/-- **Exact uniform-overlap invariance** (refutes the Grover overlap claim
$|\langle s | \psi_k \rangle|^2 = \sin^2((2k+1)\theta)$ at `main.tex:751`):
Because $|s\rangle$ is a fixed point of the unitary layer $M_n$,
$|\langle s | \psi_k \rangle|^2 = 2^{-n}$ for **every** $n \ge 0$ and **every** $k \ge 0$. -/
theorem qubitState_uniform_overlap_sq (n k : ℕ) :
    ‖inner ℂ (uniformKet (2 ^ n)) (qubitState n k)‖ ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hunit : (qubitMixingLayer n ^ k)ᴴ * qubitMixingLayer n ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.conjTranspose_mul]
      calc
        (qubitMixingLayer n)ᴴ * (qubitMixingLayer n ^ k)ᴴ *
            (qubitMixingLayer n ^ k * qubitMixingLayer n)
            = (qubitMixingLayer n)ᴴ * ((qubitMixingLayer n ^ k)ᴴ * qubitMixingLayer n ^ k) *
                qubitMixingLayer n := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih, Matrix.mul_one, qubitMixingLayer_unitary n]
  have hfix : matrixToCLM (qubitMixingLayer n ^ k) (uniformKet (2 ^ n)) = uniformKet (2 ^ n) := by
    ext y
    rw [matrixToCLM_apply_ofLp, qubitMixingLayer_pow, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, qftMatrix_mulVec_uniformKet hN]
    have hdiag :
        Matrix.diagonal (fun x => qubitFourierEig n x ^ k) *ᵥ (ket (⟨0, hN⟩ : Fin (2 ^ n))).ofLp =
          (ket (⟨0, hN⟩ : Fin (2 ^ n))).ofLp := by
      ext x
      simp only [Matrix.mulVec_diagonal, ket_apply]
      by_cases hx : x = 0
      · subst hx; simp [qubitFourierEig]
      · simp [hx]
    rw [hdiag, qftMatrix_conjTranspose_mulVec_ket_zero hN]
  have hinner :
      inner ℂ (uniformKet (2 ^ n)) (qubitState n k) =
        inner ℂ (uniformKet (2 ^ n)) (ket (⟨0, hN⟩ : Fin (2 ^ n))) := by
    conv_lhs => rw [qubitState, ← hfix]
    exact inner_matrixToCLM_of_unitary hunit _ _
  rw [hinner]
  have heval :
      inner ℂ (uniformKet (2 ^ n)) (ket (⟨0, hN⟩ : Fin (2 ^ n))) =
        ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single ⟨0, hN⟩]
    · simp [uniformKet_ofLp, ket_apply, RCLike.star_def, Complex.conj_ofReal]
    · intro x _ hx
      have hx0 : x ≠ 0 := hx
      simp [ket_apply, hx0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [heval, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Exact periodicity of the qubit mixing layer**: $M_n^{2^n} = I$ for every $n \ge 1$. -/
theorem qubitMixingLayer_pow_two_pow {n : ℕ} (hn : 1 ≤ n) :
    qubitMixingLayer n ^ (2 ^ n) = 1 := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [qubitMixingLayer_pow]
  have heig : ∀ x : Fin (2 ^ n), qubitFourierEig n x ^ (2 ^ n) = 1 := by
    intro x
    unfold qubitFourierEig
    by_cases hx : x = ⟨0, hN⟩
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have heven : Even (2 ^ n) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [add_comm, pow_succ']
        exact even_two_mul (2 ^ m)
      rw [heven.neg_pow, ← Complex.exp_nat_mul]
      have hint : ∃ m : ℤ, ((2 ^ n : ℕ) : ℝ) * qubitPhaseAngle n x = (m : ℝ) * (2 * Real.pi) := by
        unfold qubitPhaseAngle
        rw [Finset.mul_sum]
        have hterm : ∀ i : Fin n, ∃ m : ℤ,
            ((2 ^ n : ℕ) : ℝ) * ∑ j : Fin n,
              (if i.1 < j.1 then
                (2 * Real.pi / (2 : ℝ) ^ (j.1 - i.1 + 1)) *
                  (if x.1.testBit i.1 then 1 else 0) * (if x.1.testBit j.1 then 1 else 0)
              else 0) = (m : ℝ) * (2 * Real.pi) := by
          intro i
          rw [Finset.mul_sum]
          have hj : ∀ j : Fin n, ∃ c : ℤ,
              ((2 ^ n : ℕ) : ℝ) *
                (if i.1 < j.1 then
                  (2 * Real.pi / (2 : ℝ) ^ (j.1 - i.1 + 1)) *
                    (if x.1.testBit i.1 then 1 else 0) * (if x.1.testBit j.1 then 1 else 0)
                else 0) = (c : ℝ) * (2 * Real.pi) := by
            intro j
            by_cases hlt : i.1 < j.1
            · have hle : j.1 - i.1 + 1 ≤ n := by omega
              let d := n - (j.1 - i.1 + 1)
              have hpow_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ d * (2 : ℝ) ^ (j.1 - i.1 + 1) := by
                rw [← pow_add]
                congr 1; omega
              by_cases hbi : x.1.testBit i.1 <;> by_cases hbj : x.1.testBit j.1
              · refine ⟨((2 ^ d : ℕ) : ℤ), ?_⟩
                simp only [hlt, hbi, hbj, ↓reduceIte, mul_one]
                push_cast
                rw [hpow_eq]
                have h2ne : (2 : ℝ) ^ (j.1 - i.1 + 1) ≠ 0 := by positivity
                field_simp [h2ne]
              · exact ⟨0, by simp [hlt, hbi, hbj]⟩
              · exact ⟨0, by simp [hlt, hbi, hbj]⟩
              · exact ⟨0, by simp [hlt, hbi, hbj]⟩
            · exact ⟨0, by simp [hlt]⟩
          choose c hc using hj
          refine ⟨∑ j : Fin n, c j, ?_⟩
          simp_rw [hc, ← Finset.sum_mul, Int.cast_sum]
        choose m hm using hterm
        refine ⟨∑ i : Fin n, m i, ?_⟩
        simp_rw [hm, ← Finset.sum_mul, Int.cast_sum]
      obtain ⟨m, hm⟩ := hint
      have hmul : ((2 ^ n : ℕ) : ℂ) * (Complex.I * (qubitPhaseAngle n x : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmc := congrArg (Complex.ofReal) hm
        push_cast at hmc ⊢
        linear_combination Complex.I * hmc
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I m
  simp_rw [heig]
  have hd : Matrix.diagonal (fun _ : Fin (2 ^ n) => (1 : ℂ)) = 1 := Matrix.diagonal_one
  rw [hd, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]

theorem qubitOutputPMF_periodic {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    qubitOutputPMF n (k + 2 ^ n) = qubitOutputPMF n k := by
  have hst : qubitState n (k + 2 ^ n) = qubitState n k := by
    simp only [qubitState, pow_add, qubitMixingLayer_pow_two_pow hn, mul_one]
  ext x
  simp only [qubitOutputPMF, Cslib.Quantum.measure_apply, hst]

theorem qubitOutputPMF_dist_mul_two_pow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    dist (qubitOutputPMF n (m * 2 ^ n)) (PMF.uniformOfFintype (Fin (2 ^ n))) =
      1 - ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hst : qubitState n (m * 2 ^ n) = ket ⟨0, hN⟩ := by
    rw [qubitState, pow_mul', qubitMixingLayer_pow_two_pow hn, one_pow]
    ext y; simp [matrixToCLM_apply_ofLp]
  have hpmf : qubitOutputPMF n (m * 2 ^ n) = PMF.pure ⟨0, hN⟩ := by
    ext y
    rw [qubitOutputPMF, Cslib.Quantum.measure_apply, hst, ket_apply, PMF.pure_apply]
    by_cases hy : y = 0
    · subst hy; simp
    · simp [hy]
  rw [hpmf, dist_eq_sum_filter_lt]
  have hfilt :
      Finset.univ.filter (fun x : Fin (2 ^ n) =>
        ((PMF.uniformOfFintype (Fin (2 ^ n))) x).toReal < (PMF.pure ⟨0, hN⟩ x).toReal) =
      {⟨0, hN⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin]
    by_cases hx : x = 0
    · subst hx
      have h0eq : (0 : Fin (2 ^ n)) = ⟨0, hN⟩ := rfl
      rw [← h0eq]
      simp only [↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        iff_true]
      rw [inv_lt_one_iff₀]
      right
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      exact_mod_cast (by omega : 1 < 2 ^ n)
    · simp [hx]
  rw [hfilt, Finset.sum_singleton]
  simp [PMF.pure_apply, PMF.uniformOfFintype_apply]

/-! ### Exact `n = 3` Lower Bound (`∀ k, 1/8 ≤ TV(Q_k, U)`) and Refutation of Theorem 3 -/

private lemma qubitPhaseAngle_three_vals (x : Fin 8) :
    qubitPhaseAngle 3 x =
      if x.1 = 3 ∨ x.1 = 6 then Real.pi / 2
      else if x.1 = 5 then Real.pi / 4
      else if x.1 = 7 then 5 * Real.pi / 4
      else 0 := by
  fin_cases x <;>
    simp [qubitPhaseAngle, Fin.sum_univ_three, Nat.testBit, Nat.shiftRight_eq_div_pow] <;>
    ring

private lemma dist_ge_of_single_le {N : ℕ} [NeZero N] (p : PMF (Fin N)) (y : Fin N) :
    ((N : ℝ)⁻¹ - (p y).toReal) ≤ dist p (PMF.uniformOfFintype (Fin N)) := by
  have hle := abs_toOuterMeasure_toReal_sub_le_dist p (PMF.uniformOfFintype (Fin N))
    ({y} : Set (Fin N))
  have hp : (p.toOuterMeasure ({y} : Set (Fin N))).toReal = (p y).toReal := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single y]
    · simp
    · intro a _ hne; simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hu : ((PMF.uniformOfFintype (Fin N)).toOuterMeasure ({y} : Set (Fin N))).toReal =
      (N : ℝ)⁻¹ := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single y]
    · simp [PMF.uniformOfFintype_apply]
    · intro a _ hne; simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hp, hu] at hle
  have hneg : (N : ℝ)⁻¹ - (p y).toReal = -((p y).toReal - (N : ℝ)⁻¹) := by ring
  rw [hneg]
  exact (neg_le_abs _).trans hle

private lemma dist_ge_of_pair_le {N : ℕ} [NeZero N] (p : PMF (Fin N)) {y₁ y₂ : Fin N}
    (hne : y₁ ≠ y₂) :
    (2 * (N : ℝ)⁻¹ - (p y₁).toReal - (p y₂).toReal) ≤ dist p (PMF.uniformOfFintype (Fin N)) := by
  have hle := abs_toOuterMeasure_toReal_sub_le_dist p (PMF.uniformOfFintype (Fin N))
    ({y₁, y₂} : Set (Fin N))
  have hp : (p.toOuterMeasure ({y₁, y₂} : Set (Fin N))).toReal = (p y₁).toReal + (p y₂).toReal := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_eq_add y₁ y₂ hne]
    · simp
    · intro a _ ha; simp [ha.1, ha.2]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hu : ((PMF.uniformOfFintype (Fin N)).toOuterMeasure ({y₁, y₂} : Set (Fin N))).toReal =
      2 * (N : ℝ)⁻¹ := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_eq_add y₁ y₂ hne]
    · simp [PMF.uniformOfFintype_apply]; ring
    · intro a _ ha; simp [ha.1, ha.2]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hp, hu] at hle
  have hneg : 2 * (N : ℝ)⁻¹ - (p y₁).toReal - (p y₂).toReal =
      -((p y₁).toReal + (p y₂).toReal - 2 * (N : ℝ)⁻¹) := by ring
  rw [hneg]
  exact (neg_le_abs _).trans hle

private lemma qubitState_three_apply_four_odd (k : ℕ) (hk : Odd k) :
    (qubitState 3 k).ofLp ⟨4, by norm_num⟩ = 0 := by
  rw [qubitState_ofLp_eq]
  have hpow8 : ((2 ^ 3 : ℕ) : ℂ) = ((8 : ℕ) : ℂ) := by norm_num
  rw [hpow8]
  have hsum_zero :
      ∑ x : Fin 8,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 4 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) *
          qubitFourierEig 3 x ^ k = 0 := by
    have hexp : ∀ x : Fin 8,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 4 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) =
          (-1 : ℂ) ^ x.1 := by
      intro x
      have harg : -2 * Real.pi * Complex.I * ((x.1 * 4 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) =
          (x.1 : ℂ) * (-(Real.pi * Complex.I)) := by
        push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    simp_rw [hexp]
    rw [Fin.sum_univ_eight]
    have he0 : qubitFourierEig 3 0 = 1 := by simp [qubitFourierEig]
    have he1 : qubitFourierEig 3 1 = -1 := by
      simp [qubitFourierEig, qubitPhaseAngle_three_vals]
    have he2 : qubitFourierEig 3 2 = -1 := by
      simp [qubitFourierEig, qubitPhaseAngle_three_vals]
    have he3 : qubitFourierEig 3 3 = -Complex.I := by
      simp only [qubitFourierEig, qubitPhaseAngle_three_vals,
        show (3 : Fin 8) ≠ ⟨0, by norm_num⟩ by decide,
        show (3 : Fin 8).1 = 3 by rfl, true_or, ↓reduceIte]
      have hmul : Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [hmul, Complex.exp_pi_div_two_mul_I]
    have he4 : qubitFourierEig 3 4 = -1 := by
      simp [qubitFourierEig, qubitPhaseAngle_three_vals]
    have he6 : qubitFourierEig 3 6 = -Complex.I := by
      simp only [qubitFourierEig, qubitPhaseAngle_three_vals,
        show (6 : Fin 8) ≠ ⟨0, by norm_num⟩ by decide,
        show (6 : Fin 8).1 = 6 by rfl, or_true, ↓reduceIte]
      have hmul : Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [hmul, Complex.exp_pi_div_two_mul_I]
    have he7 : qubitFourierEig 3 7 = -qubitFourierEig 3 5 := by
      simp only [qubitFourierEig, qubitPhaseAngle_three_vals,
        show (7 : Fin 8) ≠ ⟨0, by norm_num⟩ by decide,
        show (5 : Fin 8) ≠ ⟨0, by norm_num⟩ by decide,
        show (7 : Fin 8).1 = 7 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show ¬(7 = 3 ∨ 7 = 6) by decide, show (7 : ℕ) ≠ 5 by decide,
        show ¬(5 = 3 ∨ 5 = 6) by decide, ↓reduceIte]
      have hpi : Complex.I * (((5 * Real.pi / 4 : ℝ) : ℂ)) =
          Complex.I * (((Real.pi / 4 : ℝ) : ℂ)) + Real.pi * Complex.I := by
        push_cast; ring
      rw [hpi, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [he0, he1, he2, he3, he4, he6, he7]
    simp_rw [hk.neg_pow]
    norm_num
  change ((8 : ℕ) : ℂ)⁻¹ *
      (∑ x : Fin 8, Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 4 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) *
        qubitFourierEig 3 x ^ k) = 0
  rw [hsum_zero, mul_zero]

private lemma qubitState_three_apply_two_four :
    (qubitState 3 4).ofLp ⟨2, by norm_num⟩ = 0 := by
  rw [qubitState_ofLp_eq]
  have hpow8 : ((2 ^ 3 : ℕ) : ℂ) = ((8 : ℕ) : ℂ) := by norm_num
  rw [hpow8]
  have hsum_zero :
      ∑ x : Fin 8,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 2 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) *
          qubitFourierEig 3 x ^ 4 = 0 := by
    have hexp : ∀ x : Fin 8,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 2 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) =
          (-Complex.I) ^ x.1 := by
      intro x
      have harg : -2 * Real.pi * Complex.I * ((x.1 * 2 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) =
          (x.1 : ℂ) * (-(Real.pi / 2 * Complex.I)) := by
        push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp_rw [hexp]
    rw [Fin.sum_univ_eight]
    have hp4 : ∀ x : Fin 8, qubitFourierEig 3 x ^ 4 = if x.1 = 5 ∨ x.1 = 7 then -1 else 1 := by
      intro x
      unfold qubitFourierEig
      by_cases hx0 : x = ⟨0, by norm_num⟩
      · subst hx0; simp
      · have hev4 : Even (4 : ℕ) := ⟨2, rfl⟩
        rw [ite_eq_right hx0, hev4.neg_pow, ← Complex.exp_nat_mul, qubitPhaseAngle_three_vals]
        fin_cases x
        · exact (hx0 rfl).elim
        · norm_num
        · norm_num
        · simp only [true_or, ↓reduceIte]
          have : ((4 : ℕ) : ℂ) * (Complex.I * (((Real.pi / 2 : ℝ) : ℂ))) =
              2 * Real.pi * Complex.I := by push_cast; ring
          rw [this, Complex.exp_two_pi_mul_I]; norm_num
        · norm_num
        · simp only [show ¬(5 = 3 ∨ 5 = 6) by decide, ↓reduceIte]
          have : ((4 : ℕ) : ℂ) * (Complex.I * (((Real.pi / 4 : ℝ) : ℂ))) =
              Real.pi * Complex.I := by push_cast; ring
          rw [this, Complex.exp_pi_mul_I]; norm_num
        · simp only [or_true, ↓reduceIte]
          have : ((4 : ℕ) : ℂ) * (Complex.I * (((Real.pi / 2 : ℝ) : ℂ))) =
              2 * Real.pi * Complex.I := by push_cast; ring
          rw [this, Complex.exp_two_pi_mul_I]; norm_num
        · simp only [show ¬(7 = 3 ∨ 7 = 6) by decide,
            show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
          have : ((4 : ℕ) : ℂ) * (Complex.I * (((5 * Real.pi / 4 : ℝ) : ℂ))) =
              Real.pi * Complex.I + (2 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
          norm_num
    simp_rw [hp4]
    norm_num [Complex.I_sq]
    have h2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    have h3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_succ, h2]; ring
    have h4 : (-Complex.I) ^ 4 = 1 := by rw [pow_succ, h3]; simp [Complex.I_mul_I]
    have h5 : (-Complex.I) ^ 5 = -Complex.I := by rw [pow_succ, h4]; ring
    have h6 : (-Complex.I) ^ 6 = -1 := by rw [pow_succ, h5]; simp [Complex.I_mul_I]
    have h7 : (-Complex.I) ^ 7 = Complex.I := by rw [pow_succ, h6]; ring
    rw [h3, h4, h5, h6, h7]
    ring
  change ((8 : ℕ) : ℂ)⁻¹ *
      (∑ x : Fin 8, Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 2 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) *
        qubitFourierEig 3 x ^ 4) = 0
  rw [hsum_zero, mul_zero]

private lemma qubitEig3_sq (x : Fin 8) :
    qubitFourierEig 3 x ^ 2 =
      if x.1 = 3 ∨ x.1 = 6 then -1
      else if x.1 = 5 ∨ x.1 = 7 then Complex.I
      else 1 := by
  unfold qubitFourierEig
  by_cases hx0 : x = ⟨0, by norm_num⟩
  · subst hx0; simp
  · rw [ite_eq_right hx0, neg_sq, ← Complex.exp_nat_mul, qubitPhaseAngle_three_vals]
    fin_cases x
    · exact (hx0 rfl).elim
    · norm_num
    · norm_num
    · simp only [true_or, ↓reduceIte]
      have : ((2 : ℕ) : ℂ) * (Complex.I * (((Real.pi / 2 : ℝ) : ℂ))) = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    · norm_num
    · simp only [show ¬(5 = 3 ∨ 5 = 6) by decide, ↓reduceIte]
      have : ((2 : ℕ) : ℂ) * (Complex.I * (((Real.pi / 4 : ℝ) : ℂ))) =
          (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_pi_div_two_mul_I]
      simp
    · simp only [or_true, ↓reduceIte]
      have : ((2 : ℕ) : ℂ) * (Complex.I * (((Real.pi / 2 : ℝ) : ℂ))) = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    · simp only [show ¬(7 = 3 ∨ 7 = 6) by decide, show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
      have : ((2 : ℕ) : ℂ) * (Complex.I * (((5 * Real.pi / 4 : ℝ) : ℂ))) =
          (Real.pi / 2 : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I, mul_one]
      simp

private lemma qubitState_three_norm_sq_k2_y1_y5 :
    ‖(qubitState 3 2).ofLp ⟨1, by norm_num⟩‖ ^ 2 = 1 / 16 ∧
      ‖(qubitState 3 2).ofLp ⟨5, by norm_num⟩‖ ^ 2 = 1 / 16 := by
  let ω : ℂ := Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I)
  have hω2 : ω ^ 2 = -Complex.I := by
    rw [← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (-(Real.pi / 4 : ℂ) * Complex.I) =
        -((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hω4 : ω ^ 4 = -1 := by
    calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      _ = (-Complex.I) ^ 2 := by rw [hω2]
      _ = -1 := by simp [Complex.I_sq]
  have hpow8 : ((2 ^ 3 : ℕ) : ℂ) = ((8 : ℕ) : ℂ) := by norm_num
  have heval1 : (qubitState 3 2).ofLp ⟨1, by norm_num⟩ = -(1 / 4 : ℂ) * Complex.I := by
    rw [qubitState_ofLp_eq, hpow8]
    have hexp : ∀ x : Fin 8,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) = ω ^ x.1 := by
      intro x
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hexp, qubitEig3_sq]
    change ((8 : ℕ) : ℂ)⁻¹ *
        (∑ x : Fin 8, ω ^ x.1 *
          (if x.1 = 3 ∨ x.1 = 6 then -1 else if x.1 = 5 ∨ x.1 = 7 then Complex.I else 1)) = _
    rw [Fin.sum_univ_eight]
    have h3 : ω ^ 3 = -Complex.I * ω := by rw [pow_succ, hω2]
    have h5 : ω ^ 5 = -ω := by rw [pow_succ, hω4]; ring
    have h6 : ω ^ 6 = Complex.I := by
      calc ω ^ 6 = ω ^ 4 * ω ^ 2 := by ring
        _ = (-1) * (-Complex.I) := by rw [hω4, hω2]
        _ = Complex.I := by ring
    have h7 : ω ^ 7 = Complex.I * ω := by rw [pow_succ, h6]
    norm_num [Fin.val_ofNat, hω2, h3, hω4, h5, h6, h7]
    linear_combination (ω / 8) * Complex.I_sq
  have heval5 : (qubitState 3 2).ofLp ⟨5, by norm_num⟩ = -(1 / 4 : ℂ) * Complex.I := by
    rw [qubitState_ofLp_eq, hpow8]
    have hexp : ∀ x : Fin 8,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 5 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) =
          (ω ^ 5) ^ x.1 := by
      intro x
      rw [← pow_mul, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hexp, qubitEig3_sq]
    change ((8 : ℕ) : ℂ)⁻¹ *
        (∑ x : Fin 8, (ω ^ 5) ^ x.1 *
          (if x.1 = 3 ∨ x.1 = 6 then -1 else if x.1 = 5 ∨ x.1 = 7 then Complex.I else 1)) = _
    rw [Fin.sum_univ_eight]
    have h5 : ω ^ 5 = -ω := by rw [pow_succ, hω4]; ring
    have h3 : ω ^ 3 = -Complex.I * ω := by rw [pow_succ, hω2]
    have h6 : ω ^ 6 = Complex.I := by
      calc ω ^ 6 = ω ^ 4 * ω ^ 2 := by ring
        _ = (-1) * (-Complex.I) := by rw [hω4, hω2]
        _ = Complex.I := by ring
    have h7 : ω ^ 7 = Complex.I * ω := by rw [pow_succ, h6]
    have hp : (-ω) ^ 2 = ω ^ 2 := neg_sq ω
    have hp3 : (-ω) ^ 3 = -(ω ^ 3) := Odd.neg_pow ⟨1, rfl⟩ ω
    have hp4 : (-ω) ^ 4 = ω ^ 4 := Even.neg_pow ⟨2, rfl⟩ ω
    have hp5 : (-ω) ^ 5 = -(ω ^ 5) := Odd.neg_pow ⟨2, rfl⟩ ω
    have hp6 : (-ω) ^ 6 = ω ^ 6 := Even.neg_pow ⟨3, rfl⟩ ω
    have hp7 : (-ω) ^ 7 = -(ω ^ 7) := Odd.neg_pow ⟨3, rfl⟩ ω
    norm_num [Fin.val_ofNat, h5, hp, hp3, hp4, hp5, hp6, hp7, hω2, h3, hω4, h6, h7]
    linear_combination -(ω / 8) * Complex.I_sq
  constructor
  · rw [heval1]; norm_num
  · rw [heval5]; norm_num

private lemma qubitState_three_norm_sq_k6_y3_y7 :
    ‖(qubitState 3 6).ofLp ⟨3, by norm_num⟩‖ ^ 2 = 1 / 16 ∧
      ‖(qubitState 3 6).ofLp ⟨7, by norm_num⟩‖ ^ 2 = 1 / 16 := by
  have hconj_eig : ∀ x : Fin 8, qubitFourierEig 3 x ^ 6 = star (qubitFourierEig 3 x ^ 2) := by
    intro x
    have h6 : qubitFourierEig 3 x ^ 6 = (qubitFourierEig 3 x ^ 2) ^ 3 := by ring
    rw [h6, qubitEig3_sq]
    split_ifs <;> simp [pow_succ]
  have hpow8 : ((2 ^ 3 : ℕ) : ℂ) = ((8 : ℕ) : ℂ) := by norm_num
  have hsymm : ∀ (y y' : Fin 8), (y.1 + y'.1) % 8 = 0 →
      (qubitState 3 6).ofLp y = star ((qubitState 3 2).ofLp y') := by
    intro y y' hy
    rw [qubitState_ofLp_eq, qubitState_ofLp_eq, hpow8, RCLike.star_def, map_mul, map_inv₀,
      map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ← RCLike.star_def, hconj_eig, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    have hconj :
        (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((x.1 * y'.1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I * ((x.1 * y'.1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
    obtain ⟨q, hq⟩ : 8 ∣ (y.1 + y'.1) := Nat.dvd_of_mod_eq_zero hy
    have hdiff :
        -2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * ((x.1 * y'.1 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) +
            ((-(x.1 * q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hy_c : ((y.1 : ℂ) + (y'.1 : ℂ)) = 8 * (q : ℂ) := by exact_mod_cast hq
      push_cast
      linear_combination -(x.1 : ℂ) * (2 * Real.pi * Complex.I / 8) * hy_c
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h35 := hsymm ⟨3, by norm_num⟩ ⟨5, by norm_num⟩ (by decide)
  have h71 := hsymm ⟨7, by norm_num⟩ ⟨1, by norm_num⟩ (by decide)
  obtain ⟨h1, h5⟩ := qubitState_three_norm_sq_k2_y1_y5
  rw [h35, h71, norm_star, norm_star]
  exact ⟨h5, h1⟩

/-- **Exact uniform failure to mix at `n = 3` (`N = 8`)**:
For **every** iteration count $k \in \mathbb{N}$, the ideal 3-qubit mixing circuit satisfies
$\|Q_k - U\|_{\mathrm{TV}} \ge 1/8$. -/
theorem qubitOutputPMF_three_dist_ge_one_eighth (k : ℕ) :
    (1 / 8 : ℝ) ≤ dist (qubitOutputPMF 3 k) (PMF.uniformOfFintype (Fin 8)) := by
  have hred : qubitOutputPMF 3 k = qubitOutputPMF 3 (k % 8) := by
    have hdiv := (Nat.div_add_mod k 8).symm
    conv_lhs => rw [hdiv]
    induction (k / 8) with
    | zero => simp
    | succ q ih =>
      have : 8 * (q + 1) + k % 8 = (8 * q + k % 8) + 2 ^ 3 := by omega
      rw [this, qubitOutputPMF_periodic (by omega), ih]
  rw [hred]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by norm_num)
  set r := k % 8
  interval_cases r
  · have h0 := qubitOutputPMF_dist_mul_two_pow (n := 3) (by omega) 0
    simp only [zero_mul] at h0
    change (1 / 8 : ℝ) ≤ dist (qubitOutputPMF 3 0) (PMF.uniformOfFintype (Fin (2 ^ 3)))
    rw [h0]; norm_num
  · have h4 : (qubitOutputPMF 3 1 ⟨4, by norm_num⟩).toReal = 0 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, qubitState_three_apply_four_odd 1 ⟨0, rfl⟩]
      simp
    have hle := dist_ge_of_single_le (qubitOutputPMF 3 1) ⟨4, by norm_num⟩
    rw [h4] at hle; norm_num at hle ⊢; exact hle
  · obtain ⟨h1, h5⟩ := qubitState_three_norm_sq_k2_y1_y5
    have hp1 : (qubitOutputPMF 3 2 ⟨1, by norm_num⟩).toReal = 1 / 16 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, h1, ENNReal.toReal_ofReal (by norm_num)]
    have hp5 : (qubitOutputPMF 3 2 ⟨5, by norm_num⟩).toReal = 1 / 16 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, h5, ENNReal.toReal_ofReal (by norm_num)]
    have hle := dist_ge_of_pair_le (qubitOutputPMF 3 2)
      (show (⟨1, by norm_num⟩ : Fin 8) ≠ ⟨5, by norm_num⟩ by decide)
    rw [hp1, hp5] at hle; norm_num at hle ⊢; exact hle
  · have h4 : (qubitOutputPMF 3 3 ⟨4, by norm_num⟩).toReal = 0 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, qubitState_three_apply_four_odd 3 ⟨1, rfl⟩]
      simp
    have hle := dist_ge_of_single_le (qubitOutputPMF 3 3) ⟨4, by norm_num⟩
    rw [h4] at hle; norm_num at hle ⊢; exact hle
  · have h2 : (qubitOutputPMF 3 4 ⟨2, by norm_num⟩).toReal = 0 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, qubitState_three_apply_two_four]
      simp
    have hle := dist_ge_of_single_le (qubitOutputPMF 3 4) ⟨2, by norm_num⟩
    rw [h2] at hle; norm_num at hle ⊢; exact hle
  · have h4 : (qubitOutputPMF 3 5 ⟨4, by norm_num⟩).toReal = 0 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, qubitState_three_apply_four_odd 5 ⟨2, rfl⟩]
      simp
    have hle := dist_ge_of_single_le (qubitOutputPMF 3 5) ⟨4, by norm_num⟩
    rw [h4] at hle; norm_num at hle ⊢; exact hle
  · obtain ⟨h3, h7⟩ := qubitState_three_norm_sq_k6_y3_y7
    have hp3 : (qubitOutputPMF 3 6 ⟨3, by norm_num⟩).toReal = 1 / 16 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, h3, ENNReal.toReal_ofReal (by norm_num)]
    have hp7 : (qubitOutputPMF 3 6 ⟨7, by norm_num⟩).toReal = 1 / 16 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, h7, ENNReal.toReal_ofReal (by norm_num)]
    have hle := dist_ge_of_pair_le (qubitOutputPMF 3 6)
      (show (⟨3, by norm_num⟩ : Fin 8) ≠ ⟨7, by norm_num⟩ by decide)
    rw [hp3, hp7] at hle; norm_num at hle ⊢; exact hle
  · have h4 : (qubitOutputPMF 3 7 ⟨4, by norm_num⟩).toReal = 0 := by
      rw [qubitOutputPMF, Cslib.Quantum.measure_apply, qubitState_three_apply_four_odd 7 ⟨3, rfl⟩]
      simp
    have hle := dist_ge_of_single_le (qubitOutputPMF 3 7) ⟨4, by norm_num⟩
    rw [h4] at hle; norm_num at hle ⊢; exact hle

/-- **Disproof of Theorem 3 (`thm:qubit-mixing`, `main.tex:730-740`)**:
For `n = 3` and `c = 3 > 0`, NO iteration count `k : ℕ` achieves
`‖Q_k - U‖_TV ≤ exp (-c)`. Moreover, for EVERY `n ≥ 2` and every `c` with
`exp (-c) < 1 - 2^{-n}`, periodicity `M_n^{2^n} = I` prevents `‖Q_k - U‖_TV ≤ exp (-c)` from
holding for all `k ≥ k₀`. -/
theorem qubit_mixing_time_refuted :
    (∃ n : ℕ, 2 ≤ n ∧ ∃ c : ℝ, 0 < c ∧
      ∀ k : ℕ, Real.exp (-c) < dist (qubitOutputPMF n k) (PMF.uniformOfFintype (Fin (2 ^ n)))) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℝ, Real.exp (-c) < 1 - ((2 ^ n : ℕ) : ℝ)⁻¹ →
      ∀ k₀ : ℕ, ∃ k : ℕ, k₀ ≤ k ∧
        Real.exp (-c) < dist (qubitOutputPMF n k) (PMF.uniformOfFintype (Fin (2 ^ n)))) := by
  constructor
  · refine ⟨3, by omega, 3, by norm_num, fun k => ?_⟩
    have hexp : Real.exp (-3 : ℝ) < 1 / 8 := by
      rw [Real.exp_neg]
      have he3 : (8 : ℝ) < Real.exp 3 := by
        have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
      linarith
    exact lt_of_lt_of_le hexp (qubitOutputPMF_three_dist_ge_one_eighth k)
  · intro n hn c hc k₀
    refine ⟨k₀ * 2 ^ n, ?_, ?_⟩
    · exact Nat.le_mul_of_pos_right k₀ (Nat.two_pow_pos n)
    · rw [qubitOutputPMF_dist_mul_two_pow (by omega) k₀]
      exact hc

/-- Non-vacuity witness for the standing hypotheses of Theorem 3 (`n = 3`, unit norm state
`|ψ_0⟩ = |000⟩`, unitary mixing layer `M_3`). -/
theorem qubit_mixing_standing_hyps_nonvacuity :
    (2 : ℕ) ≤ 3 ∧ ‖qubitState 3 0‖ = 1 ∧ (qubitMixingLayer 3)ᴴ * qubitMixingLayer 3 = 1 :=
  ⟨by omega, norm_qubitState 3 0, qubitMixingLayer_unitary 3⟩

end Papers.arxiv_2606_13034
