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

public import Papers.arxiv_2606_13034.QubitCircuit
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Monoid

/-!
# Qudit Quantum Mixing Circuit and Refutation of Theorem 4

This module formalizes the generalized QFT + random diagonal phase evolution qudit mixing circuit
of Sections 3.1--3.3 (`main.tex:899-1278`) of Kataria et al. (`arXiv:2606.13034`), and proves
unconditional refutations under standard Lean axioms of **Theorem 4 (`thm:qudit-mixing`,
`main.tex:1227-1240`)**. The companion module `Papers.arxiv_2606_13034.QuditAlg3` formalizes
the deterministic local-QFT Algorithm 3 circuit (`alg:qudit-qrng-1`--`2`) and the refutations of
Proposition 1 (`prop:termination`, `main.tex:1316-1326`).

## Main definitions

* `Papers.arxiv_2606_13034.quditPhaseMatrix`, `quditMixingLayer`, `quditEvolution`:
  generalized QFT + diagonal phase + inverse QFT + Grover diffusion evolution on $\mathbb{C}^N$
  for arbitrary per-layer phases $\Phi : \mathbb{N} \to \mathrm{Fin}\,N \to \mathbb{R}$.
* `Papers.arxiv_2606_13034.quditState`, `quditOutputPMF`: state $|\psi_k\rangle$ and output
  distribution $Q_k$ after $k$ layers starting from $|0\rangle$.
* `Papers.arxiv_2606_13034.unifPhaseMeasure`, `quditPhaseMeasure`, `expectedQuditTV`:
  expectation $\mathbb{E}[\|Q_k - U\|_{\mathrm{TV}}]$ over i.i.d. uniform phases
  $\varphi_{\ell, x} \sim \mathrm{Uniform}(0, 2\pi\lambda]$ (`main.tex:1255-1260`).

## Main results

* `Papers.arxiv_2606_13034.quditState_uniform_overlap_sq`:
  $|\langle u | \psi_k \rangle|^2 = N^{-1}$ is constant in $k$ for all phase sequences $\Phi$
  (refuting $|\langle u | \psi_k \rangle|^2 = \sin^2((2k+1)\theta)$ at `main.tex:1251`).
* `Papers.arxiv_2606_13034.quditOutputPMF_zero_phase_even`: deterministic realization
  $\Phi = 0$ returns to $\|Q_{2j} - U\|_{\mathrm{TV}} = 1 - N^{-1}$ at every even step.
* `Papers.arxiv_2606_13034.qudit_expected_tv_ge_quarter_two`: for $d = 2, m = 1$ ($N = 2$),
  every $\lambda > 0$, and every $k \in \mathbb{N}$,
  $\mathbb{E}[\|Q_k - U\|_{\mathrm{TV}}] \ge 1/4$.
* `Papers.arxiv_2606_13034.qudit_expected_tv_ge_of_lambda_one`: for every $d \ge 2$, $m \ge 1$
  ($N = d^m$), $\lambda = 1$, and $k \ge 1$,
  $\mathbb{E}[\|Q_k - U\|_{\mathrm{TV}}] \ge (N - 1)/(2 N^2)$.
* `Papers.arxiv_2606_13034.qudit_mixing_time_expected_refuted`: unconditional disproof of
  Theorem 4 (`thm:qudit-mixing`, `main.tex:1227-1240`).
-/

public section

open scoped Matrix ComplexConjugate ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2606_13034

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF MeasureTheory

/-! ### Prose Qudit Mixing Circuit (Sections 3.1--3.3 and Theorem 4) -/

/-- Diagonal phase evolution operator `P(φ) = diag(e^{i φ_0}, ..., e^{i φ_{N-1}})`
(`eq:phase-operator`, `main.tex:983`). -/
noncomputable def quditPhaseMatrix (N : ℕ) (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun x => Complex.exp (Complex.I * (φ x : ℂ))

/-- One qudit mixing layer `D * Fᴴ * P(φ) * F` (`main.tex:1057`). -/
noncomputable def quditMixingLayer (N : ℕ) (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  groverDiffusionMatrix N * ((qftMatrix N)ᴴ * quditPhaseMatrix N φ * qftMatrix N)

/-- `k`-step qudit evolution `M(Φ_{k-1}) * ... * M(Φ_0)` for phase sequence `Φ`. -/
noncomputable def quditEvolution (N : ℕ) (Φ : ℕ → Fin N → ℝ) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | k + 1 => quditMixingLayer N (Φ k) * quditEvolution N Φ k

/-- Fourier eigenvalue after `k` qudit layers at mode `x`. -/
noncomputable def quditFourierEig {N : ℕ} (hN : 0 < N) (Φ : ℕ → Fin N → ℝ) (k : ℕ) (x : Fin N) :
    ℂ :=
  (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
    Complex.exp (Complex.I * ((∑ l ∈ Finset.range k, Φ l x : ℝ) : ℂ))

/-- Exact Fourier diagonalization of one qudit mixing layer. -/
theorem quditMixingLayer_eq_conj_diag {N : ℕ} (hN : 0 < N) (φ : Fin N → ℝ) :
    quditMixingLayer N φ =
      (qftMatrix N)ᴴ *
        Matrix.diagonal (fun x : Fin N =>
          (if x = ⟨0, hN⟩ then (1 : ℂ) else -1) * Complex.exp (Complex.I * (φ x : ℂ))) *
        qftMatrix N := by
  have h1 :
      qftMatrix N * quditMixingLayer N φ * (qftMatrix N)ᴴ =
        Matrix.diagonal (fun x : Fin N =>
          (if x = ⟨0, hN⟩ then (1 : ℂ) else -1) * Complex.exp (Complex.I * (φ x : ℂ))) := by
    let Dφ := Matrix.diagonal (fun x : Fin N => Complex.exp (Complex.I * (φ x : ℂ)))
    have hlayer : quditMixingLayer N φ =
        groverDiffusionMatrix N * ((qftMatrix N)ᴴ * Dφ * qftMatrix N) := rfl
    rw [hlayer]
    calc
      qftMatrix N * (groverDiffusionMatrix N * ((qftMatrix N)ᴴ * Dφ * qftMatrix N)) *
          (qftMatrix N)ᴴ
          = (qftMatrix N * groverDiffusionMatrix N * (qftMatrix N)ᴴ) * Dφ *
              (qftMatrix N * (qftMatrix N)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x : Fin N => if x = ⟨0, hN⟩ then (1 : ℂ) else -1) * Dφ := by
        rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one,
          qftMatrix_mul_groverDiffusion_mul_conjTranspose hN]
      _ = _ := Matrix.diagonal_mul_diagonal _ _
  rw [← h1]
  calc
    quditMixingLayer N φ
        = ((qftMatrix N)ᴴ * qftMatrix N) * quditMixingLayer N φ *
            ((qftMatrix N)ᴴ * qftMatrix N) := by
      rw [qftMatrix_conjTranspose_mul_self hN, Matrix.one_mul, Matrix.mul_one]
    _ = (qftMatrix N)ᴴ * (qftMatrix N * quditMixingLayer N φ * (qftMatrix N)ᴴ) * qftMatrix N := by
      simp only [Matrix.mul_assoc]

/-- Exact Fourier diagonalization of `k` qudit mixing layers for arbitrary phase sequence `Φ`. -/
theorem quditEvolution_eq_conj_diag {N : ℕ} (hN : 0 < N) (Φ : ℕ → Fin N → ℝ) (k : ℕ) :
    quditEvolution N Φ k =
      (qftMatrix N)ᴴ * Matrix.diagonal (quditFourierEig hN Φ k) * qftMatrix N := by
  induction k with
  | zero =>
    simp only [quditEvolution]
    have hd : Matrix.diagonal (quditFourierEig hN Φ 0) = 1 := by
      ext x y
      simp only [Matrix.diagonal_apply, Matrix.one_apply, quditFourierEig]
      by_cases hxy : x = y
      · subst hxy; by_cases hx : x = ⟨0, hN⟩ <;> simp [hx]
      · simp [hxy]
    rw [hd, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]
  | succ k ih =>
    rw [quditEvolution, quditMixingLayer_eq_conj_diag hN, ih]
    let d1 : Fin N → ℂ := fun x =>
      (if x = ⟨0, hN⟩ then (1 : ℂ) else -1) * Complex.exp (Complex.I * (Φ k x : ℂ))
    change (qftMatrix N)ᴴ * Matrix.diagonal d1 * qftMatrix N *
        ((qftMatrix N)ᴴ * Matrix.diagonal (quditFourierEig hN Φ k) * qftMatrix N) = _
    calc
      (qftMatrix N)ᴴ * Matrix.diagonal d1 * qftMatrix N *
          ((qftMatrix N)ᴴ * Matrix.diagonal (quditFourierEig hN Φ k) * qftMatrix N)
          = (qftMatrix N)ᴴ * Matrix.diagonal d1 * (qftMatrix N * (qftMatrix N)ᴴ) *
              Matrix.diagonal (quditFourierEig hN Φ k) * qftMatrix N := by
        simp only [Matrix.mul_assoc]
      _ = (qftMatrix N)ᴴ * (Matrix.diagonal d1 * Matrix.diagonal (quditFourierEig hN Φ k)) *
            qftMatrix N := by
        rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (qftMatrix N)ᴴ * Matrix.diagonal (quditFourierEig hN Φ (k + 1)) * qftMatrix N := by
        rw [Matrix.diagonal_mul_diagonal]
        refine congrArg (fun M => (qftMatrix N)ᴴ * Matrix.diagonal M * qftMatrix N) ?_
        ext x
        simp only [d1, quditFourierEig, Finset.sum_range_succ, Complex.ofReal_add, mul_add,
          Complex.exp_add]
        by_cases hx : x = ⟨0, hN⟩
        · simp only [hx, ↓reduceIte]; ring
        · simp only [hx, ↓reduceIte, pow_succ]; ring

theorem quditEvolution_unitary {N : ℕ} (hN : 0 < N) (Φ : ℕ → Fin N → ℝ) (k : ℕ) :
    (quditEvolution N Φ k)ᴴ * quditEvolution N Φ k = 1 := by
  rw [quditEvolution_eq_conj_diag hN]
  have hdiag :
      (Matrix.diagonal (quditFourierEig hN Φ k))ᴴ *
        Matrix.diagonal (quditFourierEig hN Φ k) = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Pi.star_apply, quditFourierEig, star_mul']
      have hexp :
          star (Complex.exp (Complex.I * ((∑ l ∈ Finset.range k, Φ l x : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((∑ l ∈ Finset.range k, Φ l x : ℝ) : ℂ)) = 1 := by
        rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 :
            (starRingEnd ℂ) (Complex.I * ((∑ l ∈ Finset.range k, Φ l x : ℝ) : ℂ)) +
              Complex.I * ((∑ l ∈ Finset.range k, Φ l x : ℝ) : ℂ) = 0 := by
          simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [h0, Complex.exp_zero]
      have hsign :
          star (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
            (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) = 1 := by
        by_cases hx : x = ⟨0, hN⟩
        · simp [hx]
        · simp only [hx, ↓reduceIte, star_pow, star_neg, star_one, ← mul_pow]
          norm_num
      calc
        _ = (star (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
              (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k)) *
            (star (Complex.exp (Complex.I * ((∑ l ∈ Finset.range k, Φ l x : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((∑ l ∈ Finset.range k, Φ l x : ℝ) : ℂ))) := by ring
        _ = 1 := by rw [hsign, hexp, mul_one]
    · simp [hxy]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (qftMatrix N)ᴴ * (Matrix.diagonal (quditFourierEig hN Φ k))ᴴ *
          (qftMatrix N * (qftMatrix N)ᴴ) *
          Matrix.diagonal (quditFourierEig hN Φ k) * qftMatrix N := by
      simp only [Matrix.mul_assoc]
    _ = (qftMatrix N)ᴴ *
          ((Matrix.diagonal (quditFourierEig hN Φ k))ᴴ * Matrix.diagonal (quditFourierEig hN Φ k)) *
          qftMatrix N := by
      rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hdiag, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]

/-- Pure state `|ψ_k⟩` of the qudit mixing circuit after `k` layers on `N = d^m` states. -/
noncomputable def quditState (d m : ℕ) [NeZero d] (Φ : ℕ → Fin (d ^ m) → ℝ) (k : ℕ) :
    EuclideanSpace ℂ (Fin (d ^ m)) :=
  have hN : 0 < d ^ m := Nat.pow_pos (NeZero.pos d)
  matrixToCLM (quditEvolution (d ^ m) Φ k) (ket ⟨0, hN⟩)

theorem norm_quditState (d m : ℕ) [NeZero d] (Φ : ℕ → Fin (d ^ m) → ℝ) (k : ℕ) :
    ‖quditState d m Φ k‖ = 1 := by
  have hN : 0 < d ^ m := Nat.pow_pos (NeZero.pos d)
  rw [quditState, norm_matrixToCLM_of_unitary (quditEvolution_unitary hN Φ k), norm_ket]

/-- Measurement distribution `Q_k(x) = |⟨x | ψ_k⟩|²` of the qudit circuit (`main.tex:1246`). -/
noncomputable def quditOutputPMF (d m : ℕ) [NeZero d] (Φ : ℕ → Fin (d ^ m) → ℝ) (k : ℕ) :
    PMF (Fin (d ^ m)) :=
  Cslib.Quantum.measure (quditState d m Φ k) (norm_quditState d m Φ k)

/-- Explicit computational-basis amplitude formula for `quditState`. -/
theorem quditState_ofLp_eq (d m : ℕ) [NeZero d] (Φ : ℕ → Fin (d ^ m) → ℝ) (k : ℕ)
    (y : Fin (d ^ m)) :
    (quditState d m Φ k).ofLp y =
      ((d ^ m : ℕ) : ℂ)⁻¹ *
        ∑ x : Fin (d ^ m),
          Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((d ^ m : ℕ) : ℂ)) *
            quditFourierEig (Nat.pow_pos (NeZero.pos d)) Φ k x := by
  have hN : 0 < d ^ m := Nat.pow_pos (NeZero.pos d)
  rw [quditState, matrixToCLM_apply_ofLp, quditEvolution_eq_conj_diag hN,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qftMatrix_mulVec_ket_zero hN,
    Matrix.mulVec, dotProduct]
  simp only [Matrix.mulVec_diagonal, Matrix.conjTranspose_apply,
    qftMatrix_apply, uniformKet_ofLp, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  have hsq :
      (((Real.sqrt (d ^ m : ℕ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (d ^ m : ℕ) : ℝ) : ℂ)⁻¹) =
        ((d ^ m : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hconj :
      (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((y.1 * x.1 : ℕ) : ℂ) / ((d ^ m : ℕ) : ℂ)) =
        -2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((d ^ m : ℕ) : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Nat.mul_comm]
  rw [hconj]
  calc
    ((Real.sqrt (d ^ m : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((d ^ m : ℕ) : ℂ)) *
        (quditFourierEig hN Φ k x * ((Real.sqrt (d ^ m : ℕ) : ℝ) : ℂ)⁻¹)
        = (((Real.sqrt (d ^ m : ℕ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d ^ m : ℕ) : ℝ) : ℂ)⁻¹) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((d ^ m : ℕ) : ℂ)) *
              quditFourierEig hN Φ k x) := by ring
    _ = ((d ^ m : ℕ) : ℂ)⁻¹ *
          (Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / ((d ^ m : ℕ) : ℂ)) *
            quditFourierEig hN Φ k x) := by rw [hsq]

/-- **Exact uniform-overlap invariance for qudits** (refutes
$|\langle u | \psi_k \rangle|^2 = \sin^2((2k+1)\theta)$ at `main.tex:1251`):
$|u\rangle$ is an eigenvector of `quditEvolution` with unit-modulus eigenvalue
$e^{i\sum_{\ell < k}\Phi_\ell(0)}$, so $|\langle u | \psi_k \rangle|^2 = N^{-1}$ for ALL $k$. -/
theorem quditState_uniform_overlap_sq (d m : ℕ) [NeZero d] (Φ : ℕ → Fin (d ^ m) → ℝ) (k : ℕ) :
    ‖inner ℂ (uniformKet (d ^ m)) (quditState d m Φ k)‖ ^ 2 = ((d ^ m : ℕ) : ℝ)⁻¹ := by
  have hN : 0 < d ^ m := Nat.pow_pos (NeZero.pos d)
  let c : ℂ := quditFourierEig hN Φ k ⟨0, hN⟩
  have hc_norm : ‖c‖ = 1 := by
    simp only [c, quditFourierEig, ↓reduceIte, one_mul]
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  have heig : matrixToCLM (quditEvolution (d ^ m) Φ k) (uniformKet (d ^ m)) =
      c • uniformKet (d ^ m) := by
    ext y
    rw [matrixToCLM_apply_ofLp, quditEvolution_eq_conj_diag hN, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, qftMatrix_mulVec_uniformKet hN]
    have hdiag :
        Matrix.diagonal (quditFourierEig hN Φ k) *ᵥ (ket (⟨0, hN⟩ : Fin (d ^ m))).ofLp =
          c • (ket (⟨0, hN⟩ : Fin (d ^ m))).ofLp := by
      ext x
      simp only [Matrix.mulVec_diagonal, ket_apply, Pi.smul_apply, smul_eq_mul, c]
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx]
    rw [hdiag, Matrix.mulVec_smul, qftMatrix_conjTranspose_mulVec_ket_zero hN]
    rfl
  have hinner :
      star c * inner ℂ (uniformKet (d ^ m)) (quditState d m Φ k) =
        inner ℂ (uniformKet (d ^ m)) (ket ⟨0, hN⟩) := by
    have hsmul : star c * inner ℂ (uniformKet (d ^ m)) (quditState d m Φ k) =
        inner ℂ (c • uniformKet (d ^ m)) (quditState d m Φ k) := by
      rw [inner_smul_left]; rfl
    rw [hsmul, ← heig, quditState]
    exact inner_matrixToCLM_of_unitary (quditEvolution_unitary hN Φ k) _ _
  have hnorm_eq :
      ‖inner ℂ (uniformKet (d ^ m)) (quditState d m Φ k)‖ =
        ‖inner ℂ (uniformKet (d ^ m)) (ket ⟨0, hN⟩)‖ := by
    have h1 := congrArg norm hinner
    rw [norm_mul, norm_star, hc_norm, one_mul] at h1
    exact h1
  rw [hnorm_eq]
  have heval :
      inner ℂ (uniformKet (d ^ m)) (ket (⟨0, hN⟩ : Fin (d ^ m))) =
        ((Real.sqrt (d ^ m : ℕ) : ℝ) : ℂ)⁻¹ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single ⟨0, hN⟩]
    · simp [uniformKet_ofLp, ket_apply, RCLike.star_def, Complex.conj_ofReal]
    · intro x _ hx
      have hx0 : x ≠ 0 := hx
      simp [ket_apply, hx0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [heval, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Deterministic zero-phase realization (`Φ = 0`, which lies in `[0, 2πλ]` for all `λ > 0`):
at every even step `2 * j`, `‖Q_{2j} - U‖_TV = 1 - N⁻¹` (`main.tex:1231`). -/
theorem quditOutputPMF_zero_phase_even {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (j : ℕ) :
    have : NeZero d := ⟨by omega⟩
    dist (quditOutputPMF d m 0 (2 * j)) (PMF.uniformOfFintype (Fin (d ^ m))) =
      1 - ((d ^ m : ℕ) : ℝ)⁻¹ := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  have hN : 0 < d ^ m := Nat.pow_pos (by omega)
  have hN2 : 2 ≤ d ^ m := by
    calc 2 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ m := Nat.pow_le_pow_right (by omega) hm
  have hst : quditState d m 0 (2 * j) = ket ⟨0, hN⟩ := by
    have hev : quditEvolution (d ^ m) 0 (2 * j) = 1 := by
      rw [quditEvolution_eq_conj_diag hN]
      have hd1 : Matrix.diagonal (quditFourierEig hN 0 (2 * j)) = 1 := by
        ext x y
        simp only [Matrix.diagonal_apply, Matrix.one_apply, quditFourierEig, Pi.zero_apply,
          Finset.sum_const_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        by_cases hxy : x = y
        · subst hxy
          by_cases hx : x = ⟨0, hN⟩
          · simp [hx]
          · have hev2j : Even (2 * j) := ⟨j, by omega⟩
            simp [hev2j.neg_one_pow]
        · simp [hxy]
      rw [hd1, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]
    rw [quditState, hev]
    ext y; simp [matrixToCLM_apply_ofLp]
  have hpmf : quditOutputPMF d m 0 (2 * j) = PMF.pure ⟨0, hN⟩ := by
    ext y
    rw [quditOutputPMF, Cslib.Quantum.measure_apply, hst, ket_apply, PMF.pure_apply]
    by_cases hy : y = 0
    · subst hy; simp
    · simp [hy]
  rw [hpmf, dist_eq_sum_filter_lt]
  have hfilt :
      Finset.univ.filter (fun x : Fin (d ^ m) =>
        ((PMF.uniformOfFintype (Fin (d ^ m))) x).toReal < (PMF.pure ⟨0, hN⟩ x).toReal) =
      {⟨0, hN⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin]
    by_cases hx : x = 0
    · subst hx
      have h0eq : (0 : Fin (d ^ m)) = ⟨0, hN⟩ := rfl
      rw [← h0eq]
      simp only [↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        iff_true]
      rw [inv_lt_one_iff₀]
      right; exact_mod_cast (by omega : 1 < d ^ m)
    · simp [hx]
  rw [hfilt, Finset.sum_singleton]
  simp [PMF.pure_apply, PMF.uniformOfFintype_apply]

/-! ### Expectation over I.I.D. Uniform Phases `φ_{ℓ, x} ~ Uniform(0, 2πλ]` (`main.tex:1255`) -/

/-- Uniform probability measure on `(0, 2πλ]`. -/
noncomputable def unifPhaseMeasure (lam : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi * lam)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi * lam))

theorem isProbabilityMeasure_unifPhaseMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (unifPhaseMeasure lam) := by
  constructor
  have hpos : 0 < 2 * Real.pi * lam := by positivity
  simp only [unifPhaseMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Product probability measure for `k` layers of `N` i.i.d. uniform phases in `(0, 2πλ]`. -/
noncomputable def quditPhaseMeasure (N : ℕ) (lam : ℝ) (k : ℕ) :
    Measure (Fin k × Fin N → ℝ) :=
  Measure.pi fun _ : Fin k × Fin N => unifPhaseMeasure lam

/-- Extend a finite phase table `φ : Fin k × Fin N → ℝ` to a sequence `ℕ → Fin N → ℝ`. -/
def extendPhase {N k : ℕ} (φ : Fin k × Fin N → ℝ) (l : ℕ) (x : Fin N) : ℝ :=
  if h : l < k then φ (⟨l, h⟩, x) else 0

/-- Expected total variation distance `𝔼[‖Q_k - U‖_TV]` over i.i.d. uniform phases in `(0, 2πλ]`
(`main.tex:1258`). -/
noncomputable def expectedQuditTV (d m : ℕ) [NeZero d] (lam : ℝ) (k : ℕ) : ℝ :=
  ∫ φ, dist (quditOutputPMF d m (extendPhase φ) k) (PMF.uniformOfFintype (Fin (d ^ m)))
    ∂(quditPhaseMeasure (d ^ m) lam k)

private lemma sum_extendPhase {N k : ℕ} (φ : Fin k × Fin N → ℝ) (x : Fin N) :
    ∑ l ∈ Finset.range k, extendPhase φ l x = ∑ l : Fin k, φ (l, x) := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => extendPhase φ l x)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [extendPhase, l.2]

private lemma integral_unifPhaseMeasure {lam : ℝ} (hlam : 0 < lam) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ θ, f θ ∂(unifPhaseMeasure lam) =
      (2 * Real.pi * lam)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi * lam), f θ := by
  have hpos : 0 < 2 * Real.pi * lam := by positivity
  rw [unifPhaseMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
    intervalIntegral.integral_of_le hpos.le]

private lemma continuous_quditOutput_prob (d m : ℕ) [NeZero d] (k : ℕ) (y : Fin (d ^ m)) :
    Continuous (fun φ : Fin k × Fin (d ^ m) → ℝ =>
      (quditOutputPMF d m (extendPhase φ) k y).toReal) := by
  have hN : 0 < d ^ m := Nat.pow_pos (NeZero.pos d)
  have heq : (fun φ : Fin k × Fin (d ^ m) → ℝ =>
      (quditOutputPMF d m (extendPhase φ) k y).toReal) =
      fun φ => ‖(quditState d m (extendPhase φ) k).ofLp y‖ ^ 2 := by
    ext φ
    rw [quditOutputPMF, Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [heq]
  have hamp : Continuous (fun φ : Fin k × Fin (d ^ m) → ℝ =>
      (quditState d m (extendPhase φ) k).ofLp y) := by
    simp_rw [quditState_ofLp_eq, quditFourierEig, sum_extendPhase]
    refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
    refine continuous_const.mul (continuous_const.mul ?_)
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun l _ => continuous_apply (l, x))
  exact (continuous_norm.comp hamp).pow 2

private lemma continuous_quditOutput_dist (d m : ℕ) [NeZero d] (k : ℕ) :
    Continuous (fun φ : Fin k × Fin (d ^ m) → ℝ =>
      dist (quditOutputPMF d m (extendPhase φ) k) (PMF.uniformOfFintype (Fin (d ^ m)))) := by
  simp_rw [dist_eq]
  refine (continuous_finsetSum _ fun y _ => ?_).div_const 2
  exact continuous_abs.comp ((continuous_quditOutput_prob d m k y).sub continuous_const)

private lemma integrable_of_continuous_bdd {N k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : (Fin k × Fin N → ℝ) → ℝ} (hcont : Continuous f) {C : ℝ} (hbdd : ∀ φ, ‖f φ‖ ≤ C) :
    Integrable f (quditPhaseMeasure N lam k) := by
  have : IsProbabilityMeasure (unifPhaseMeasure lam) := isProbabilityMeasure_unifPhaseMeasure hlam
  have : IsProbabilityMeasure (quditPhaseMeasure N lam k) := Measure.pi.instIsProbabilityMeasure _
  exact Integrable.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall hbdd)

/-- **Universal lower bound for `N = 2` (`d = 2, m = 1`) across ALL `λ > 0` and ALL `k`**:
$\mathbb{E}[\|Q_k - U\|_{\mathrm{TV}}] \ge 1/4$ for every $\lambda > 0$ and every $k \in \mathbb{N}$
(refuting `eq:qudit-mixing-bound` at `main.tex:1231,1258`). -/
theorem qudit_expected_tv_ge_quarter_two {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (1 / 4 : ℝ) ≤ expectedQuditTV 2 1 lam k := by
  have : IsProbabilityMeasure (unifPhaseMeasure lam) := isProbabilityMeasure_unifPhaseMeasure hlam
  let μ := quditPhaseMeasure (2 ^ 1) lam k
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let c : Fin (2 ^ 1) → ℝ := fun x => if x.1 = 1 then 2 else -2
  let g : (Fin k × Fin (2 ^ 1)) → ℝ → ℂ := fun p θ =>
    Complex.exp (Complex.I * ((c p.2 * θ : ℝ) : ℂ))
  have hpt : ∀ φ : Fin k × Fin (2 ^ 1) → ℝ,
      (1 + (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)).re) / 4 ≤
        dist (quditOutputPMF 2 1 (extendPhase φ) k) (PMF.uniformOfFintype (Fin (2 ^ 1))) := by
    intro φ
    let S0 : ℝ := ∑ l : Fin k, φ (l, ⟨0, by norm_num⟩)
    let S1 : ℝ := ∑ l : Fin k, φ (l, ⟨1, by norm_num⟩)
    let θ : ℝ := S1 - S0 + (k : ℝ) * Real.pi
    have hprod_eq :
        ∏ p : Fin k × Fin (2 ^ 1), g p (φ p) =
          Complex.exp (Complex.I * ((2 * (S1 - S0) : ℝ) : ℂ)) := by
      rw [Fintype.prod_prod_type]
      have hinner : ∀ l : Fin k,
          ∏ x : Fin (2 ^ 1), g (l, x) (φ (l, x)) =
            Complex.exp
              (Complex.I *
                ((2 * (φ (l, ⟨1, by norm_num⟩) - φ (l, ⟨0, by norm_num⟩)) : ℝ) : ℂ)) := by
        intro l
        change ∏ x : Fin 2, g (l, x) (φ (l, x)) = _
        rw [Fin.prod_univ_two]
        simp only [g, c, Fin.isValue, Fin.val_zero, Fin.val_one, show (0 : ℕ) ≠ 1 by decide,
          ↓reduceIte, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hinner, ← Complex.exp_sum]
      congr 1
      simp only [S0, S1, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_ofNat]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hre : (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)).re = Real.cos (2 * θ) := by
      rw [hprod_eq, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have h2θ : 2 * θ = 2 * (S1 - S0) + (k : ℕ) * (2 * Real.pi) := by dsimp [θ]; ring
      rw [h2θ, Real.cos_add_nat_mul_two_pi]
    have hamp0 :
        ‖(quditState 2 1 (extendPhase φ) k).ofLp ⟨0, by norm_num⟩‖ ^ 2 = (1 + Real.cos θ) / 2 := by
      rw [quditState_ofLp_eq]
      have hsum2 :
          (∑ x : Fin (2 ^ 1),
            Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * 0 : ℕ) : ℂ) / ((2 ^ 1 : ℕ) : ℂ)) *
              quditFourierEig (by norm_num) (extendPhase φ) k x) =
            Complex.exp (Complex.I * (S0 : ℂ)) +
              (-1 : ℂ) ^ k * Complex.exp (Complex.I * (S1 : ℂ)) := by
        change ∑ x : Fin 2, _ = _
        rw [Fin.sum_univ_two]
        simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul,
          quditFourierEig, sum_extendPhase,
          show (0 : Fin 2) = ⟨0, by norm_num⟩ by rfl,
          show (1 : Fin 2) = ⟨1, by norm_num⟩ by rfl,
          show (⟨1, by norm_num⟩ : Fin 2) ≠ ⟨0, by norm_num⟩ by decide, ↓reduceIte, S0, S1]
      rw [hsum2]
      have hfac :
          Complex.exp (Complex.I * (S0 : ℂ)) + (-1 : ℂ) ^ k * Complex.exp (Complex.I * (S1 : ℂ)) =
            Complex.exp (Complex.I * (S0 : ℂ)) * (1 + Complex.exp (Complex.I * (θ : ℂ))) := by
        have hm1 : (-1 : ℂ) ^ k = Complex.exp (Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) := by
          have : Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) = (k : ℂ) * (Real.pi * Complex.I) := by
            push_cast; ring
          rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        rw [hm1, mul_add, mul_one, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; dsimp [θ]; push_cast; ring
      rw [hfac, norm_mul, norm_mul]
      have hnormS0 : ‖Complex.exp (Complex.I * (S0 : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I S0
      rw [hnormS0, one_mul]
      have hnorm1 : ‖(1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 2 + 2 * Real.cos θ := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_comm Complex.I]
        simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
          Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [mul_pow, hnorm1]
      norm_num
      ring
    have htv_ge : |Real.cos θ| / 2 ≤
        dist (quditOutputPMF 2 1 (extendPhase φ) k) (PMF.uniformOfFintype (Fin (2 ^ 1))) := by
      have h1 := abs_toOuterMeasure_toReal_sub_le_dist
        (quditOutputPMF 2 1 (extendPhase φ) k) (PMF.uniformOfFintype (Fin (2 ^ 1)))
        ({0} : Set (Fin (2 ^ 1)))
      have hp : ((quditOutputPMF 2 1 (extendPhase φ) k).toOuterMeasure
          ({0} : Set (Fin (2 ^ 1)))).toReal = (1 + Real.cos θ) / 2 := by
        rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single (0 : Fin (2 ^ 1))]
        · simp only [Set.mem_singleton_iff, ↓reduceIte, quditOutputPMF, Cslib.Quantum.measure_apply]
          rw [show (0 : Fin (2 ^ 1)) = ⟨0, by norm_num⟩ by rfl, hamp0]
          exact ENNReal.toReal_ofReal (by linarith [Real.neg_one_le_cos θ])
        · intro a _ ha; simp [ha]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hu : ((PMF.uniformOfFintype (Fin (2 ^ 1))).toOuterMeasure
          ({0} : Set (Fin (2 ^ 1)))).toReal = 1 / 2 := by
        rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single (0 : Fin (2 ^ 1))]
        · simp [PMF.uniformOfFintype_apply]
        · intro a _ ha; simp [ha]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hp, hu] at h1
      have hsub : (1 + Real.cos θ) / 2 - 1 / 2 = Real.cos θ / 2 := by ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    rw [hre]
    have hcos_le : (1 + Real.cos (2 * θ)) / 4 ≤ |Real.cos θ| / 2 := by
      have hdouble : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      have habs_le : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hsq_le : Real.cos θ ^ 2 ≤ |Real.cos θ| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (Real.cos θ)]
      linarith
    exact hcos_le.trans htv_ge
  have hcont_g : Continuous (fun φ : Fin k × Fin (2 ^ 1) → ℝ =>
      (∏ p : Fin k × Fin (2 ^ 1), g p (φ p))) :=
    continuous_finsetProd _ fun p _ =>
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply p))))
  have hnorm_g : ∀ φ : Fin k × Fin (2 ^ 1) → ℝ,
      ‖∏ p : Fin k × Fin (2 ^ 1), g p (φ p)‖ ≤ 1 := by
    intro φ
    rw [norm_prod, Finset.prod_eq_one]
    intro p _
    dsimp only [g]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hint_g : Integrable (fun φ => ∏ p : Fin k × Fin (2 ^ 1), g p (φ p)) μ :=
    Integrable.of_bound hcont_g.aestronglyMeasurable 1 (Filter.Eventually.of_forall hnorm_g)
  have hint_lhs : Integrable (fun φ => (1 + (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)).re) / 4) μ :=
    ((integrable_const (1 : ℝ)).add (Complex.reCLM.integrable_comp hint_g)).div_const 4
  have hint_rhs : Integrable (fun φ =>
      dist (quditOutputPMF 2 1 (extendPhase φ) k) (PMF.uniformOfFintype (Fin (2 ^ 1)))) μ :=
    integrable_of_continuous_bdd hlam (continuous_quditOutput_dist 2 1 k)
      (fun φ => by rw [Real.norm_of_nonneg dist_nonneg]; exact dist_le_one _ _)
  have hint_le :
      ∫ φ, (1 + (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)).re) / 4 ∂μ ≤ expectedQuditTV 2 1 lam k :=
    integral_mono hint_lhs hint_rhs hpt
  have hlhs_eval :
      ∫ φ, (1 + (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)).re) / 4 ∂μ =
        (1 + (∫ φ, (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)) ∂μ).re) / 4 := by
    rw [integral_div]
    change (∫ φ, ((1 : ℝ) + Complex.reCLM (∏ p : Fin k × Fin (2 ^ 1), g p (φ p))) ∂μ) / 4 = _
    rw [integral_add (integrable_const _) (Complex.reCLM.integrable_comp hint_g),
      integral_const, probReal_univ, one_smul]
    congr 2
    exact Complex.reCLM.integral_comp_comm hint_g
  have hprod_int :
      (∫ φ, (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)) ∂μ).re ≥ 0 := by
    have hfub :
        ∫ φ, (∏ p : Fin k × Fin (2 ^ 1), g p (φ p)) ∂μ =
          ∏ p : Fin k × Fin (2 ^ 1), ∫ θ, g p θ ∂(unifPhaseMeasure lam) :=
      MeasureTheory.integral_fintype_prod_eq_prod g
    rw [hfub, Fintype.prod_prod_type]
    let z : ℂ := ∫ θ, Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ∂(unifPhaseMeasure lam)
    have hconj_int :
        ∫ θ, Complex.exp (Complex.I * ((-2 * θ : ℝ) : ℂ)) ∂(unifPhaseMeasure lam) = star z := by
      have hfn : (fun θ : ℝ => Complex.exp (Complex.I * ((-2 * θ : ℝ) : ℂ))) =
          fun θ => (starRingEnd ℂ) (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))) := by
        ext θ
        rw [← Complex.exp_conj]
        simp [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      rw [hfn, RCLike.star_def, integral_conj]
    have hpair : ∀ l : Fin k,
        ∏ x : Fin (2 ^ 1), ∫ θ, g (l, x) θ ∂(unifPhaseMeasure lam) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro l
      change ∏ x : Fin 2, ∫ θ, g (l, x) θ ∂(unifPhaseMeasure lam) = _
      rw [Fin.prod_univ_two]
      simp only [g, c, Fin.isValue, Fin.val_zero, Fin.val_one, show (0 : ℕ) ≠ 1 by decide,
        ↓reduceIte, hconj_int]
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    simp_rw [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact pow_nonneg (sq_nonneg _) k
  linarith

/-- One-dimensional Fourier integral vanishes on `(0, 2π]` for nonzero integers `r ≠ 0`. -/
private lemma integral_exp_int_unifPhase_one {r : ℤ} (hr : r ≠ 0) :
    ∫ θ, Complex.exp (Complex.I * (((r : ℝ) * θ : ℝ) : ℂ)) ∂(unifPhaseMeasure 1) = 0 := by
  rw [integral_unifPhaseMeasure (by norm_num : (0 : ℝ) < 1), mul_one]
  have hfn : (fun θ : ℝ => Complex.exp (Complex.I * (((r : ℝ) * θ : ℝ) : ℂ))) =
      fun θ : ℝ => Complex.exp ((Complex.I * (r : ℂ)) * (θ : ℂ)) := by
    ext θ; congr 1; push_cast; ring
  rw [hfn]
  have hc : (Complex.I * (r : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hr)
  rw [integral_exp_mul_complex hc]
  have h2pi : (Complex.I * (r : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
      (r : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_self, zero_div, smul_zero]

/-- **Universal lower bound for ALL `d ≥ 2`, `m : ℕ` (`N = d^m`), `λ = 1`, `k ≥ 1`**:
$\mathbb{E}[\|Q_k - U\|_{\mathrm{TV}}] \ge \frac{N - 1}{2 N^2}$ (refuting `eq:qudit-mixing-bound`
for every $d \ge 2, m \ge 1$ and every constant $C \in \mathbb{R}$). -/
theorem qudit_expected_tv_ge_of_lambda_one {d m : ℕ} (hd : 2 ≤ d) {k : ℕ}
    (hk : 1 ≤ k) :
    have : NeZero d := ⟨by omega⟩
    (((d ^ m : ℕ) : ℝ) - 1) / (2 * ((d ^ m : ℕ) : ℝ) ^ 2) ≤ expectedQuditTV d m 1 k := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  set N := d ^ m
  have hN : 0 < N := Nat.pow_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℕ) := by exact_mod_cast hN
  have : IsProbabilityMeasure (unifPhaseMeasure 1) := isProbabilityMeasure_unifPhaseMeasure one_pos
  let μ := quditPhaseMeasure N 1 k
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hpt : ∀ φ : Fin k × Fin N → ℝ,
      ((∑ y : Fin N, (quditOutputPMF d m (extendPhase φ) k y).toReal ^ 2) - (N : ℝ)⁻¹) / 2 ≤
        dist (quditOutputPMF d m (extendPhase φ) k) (PMF.uniformOfFintype (Fin N)) := by
    intro φ
    set p := quditOutputPMF d m (extendPhase φ) k
    have hsum_p : ∑ y : Fin N, (p y).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun y _ => p.apply_ne_top y]
    have hsq_id :
        ∑ y : Fin N, ((p y).toReal - (N : ℝ)⁻¹) ^ 2 =
          (∑ y : Fin N, (p y).toReal ^ 2) - (N : ℝ)⁻¹ := by
      have hexp : ∀ y : Fin N,
          ((p y).toReal - (N : ℝ)⁻¹) ^ 2 =
            (p y).toReal ^ 2 - 2 * (N : ℝ)⁻¹ * (p y).toReal + (N : ℝ)⁻¹ ^ 2 := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
      ring
    rw [← hsq_id, dist_eq]
    gcongr with y
    have hp1 : (p y).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p y)
    have hu1 : ((PMF.uniformOfFintype (Fin N)) y).toReal = (N : ℝ)⁻¹ := by
      simp [PMF.uniformOfFintype_apply]
    rw [hu1]
    have habs_le : |(p y).toReal - (N : ℝ)⁻¹| ≤ 1 := by
      rw [abs_le]
      have hinv_le : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
      have hinv_nonneg : 0 ≤ (N : ℝ)⁻¹ := by positivity
      constructor <;> linarith [ENNReal.toReal_nonneg (a := p y)]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((p y).toReal - (N : ℝ)⁻¹)]
  have hint_p2 : ∀ y : Fin N,
      Integrable (fun φ => (quditOutputPMF d m (extendPhase φ) k y).toReal ^ 2) μ := fun y =>
    integrable_of_continuous_bdd (C := 1) one_pos ((continuous_quditOutput_prob d m k y).pow 2)
      (fun φ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hp1 : (quditOutputPMF d m (extendPhase φ) k y).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
        nlinarith [ENNReal.toReal_nonneg (a := quditOutputPMF d m (extendPhase φ) k y)])
  have hint_lhs : Integrable (fun φ =>
      ((∑ y : Fin N, (quditOutputPMF d m (extendPhase φ) k y).toReal ^ 2) - (N : ℝ)⁻¹) / 2) μ :=
    ((MeasureTheory.integrable_finsetSum _ fun y _ => hint_p2 y).sub
      (integrable_const _)).div_const 2
  have hint_rhs : Integrable (fun φ =>
      dist (quditOutputPMF d m (extendPhase φ) k) (PMF.uniformOfFintype (Fin N))) μ :=
    integrable_of_continuous_bdd one_pos (continuous_quditOutput_dist d m k)
      (fun φ => by rw [Real.norm_of_nonneg dist_nonneg]; exact dist_le_one _ _)
  have hint_le :
      ∫ φ, ((∑ y : Fin N, (quditOutputPMF d m (extendPhase φ) k y).toReal ^ 2) - (N : ℝ)⁻¹) / 2
          ∂μ ≤ expectedQuditTV d m 1 k :=
    integral_mono hint_lhs hint_rhs hpt
  have hmoment : ∀ y : Fin N,
      ∫ φ, (quditOutputPMF d m (extendPhase φ) k y).toReal ^ 2 ∂μ =
        (2 * (N : ℝ) - 1) / (N : ℝ) ^ 3 := by
    intro y
    apply Complex.ofReal_injective
    change Complex.ofRealCLM _ = _
    rw [← Complex.ofRealCLM.integral_comp_comm (hint_p2 y)]
    simp only [Complex.ofRealCLM_apply]
    have hexpand : ∀ φ : Fin k × Fin N → ℝ,
        (((quditOutputPMF d m (extendPhase φ) k y).toReal ^ 2 : ℝ) : ℂ) =
          ((N : ℂ) ^ 4)⁻¹ *
            ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ e : Fin N,
              (Complex.exp (-2 * Real.pi * Complex.I *
                  (((a.1 : ℤ) + (b.1 : ℤ) - (c.1 : ℤ) - (e.1 : ℤ) : ℤ) : ℂ) * (y.1 : ℂ) / (N : ℂ)) *
                ((if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                 (if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                 (if c = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                 (if e = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k))) *
              ∏ p : Fin k × Fin N,
                Complex.exp (Complex.I *
                  ((((if p.2 = a then (1 : ℤ) else 0) + (if p.2 = b then 1 else 0) -
                    (if p.2 = c then 1 else 0) - (if p.2 = e then 1 else 0) : ℤ) : ℝ) *
                    φ p : ℝ)) := by
      intro φ
      have hprob : ((quditOutputPMF d m (extendPhase φ) k y).toReal : ℂ) =
          (quditState d m (extendPhase φ) k).ofLp y *
            star ((quditState d m (extendPhase φ) k).ofLp y) := by
        rw [quditOutputPMF, Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _),
          RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_pow, hprob, sq]
      simp_rw [quditState_ofLp_eq]
      have hconj_amp :
          star (((N : ℂ)⁻¹ *
            ∑ x : Fin N,
              Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / (N : ℂ)) *
                quditFourierEig hN (extendPhase φ) k x)) =
          (N : ℂ)⁻¹ *
            ∑ x : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / (N : ℂ)) *
                star (quditFourierEig hN (extendPhase φ) k x) := by
        rw [RCLike.star_def, map_mul, map_inv₀, map_natCast, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        congr 1
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj_amp]
      have hfactor4 : ∀ (f1 f2 f3 f4 : Fin N → ℂ),
          (((N : ℂ)⁻¹ * ∑ a, f1 a) * ((N : ℂ)⁻¹ * ∑ c, f3 c)) *
            (((N : ℂ)⁻¹ * ∑ b, f2 b) * ((N : ℂ)⁻¹ * ∑ e, f4 e)) =
          ((N : ℂ) ^ 4)⁻¹ *
            ∑ a, ∑ b, ∑ c, ∑ e, f1 a * f2 b * f3 c * f4 e := by
        intro f1 f2 f3 f4
        have hN4 : (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) = ((N : ℂ) ^ 4)⁻¹ := by
          rw [← inv_pow]; ring
        calc
          (((N : ℂ)⁻¹ * ∑ a, f1 a) * ((N : ℂ)⁻¹ * ∑ c, f3 c)) *
              (((N : ℂ)⁻¹ * ∑ b, f2 b) * ((N : ℂ)⁻¹ * ∑ e, f4 e))
              = ((N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ * (N : ℂ)⁻¹)) *
                  ((∑ a, f1 a) * (∑ b, f2 b) * (∑ c, f3 c) * (∑ e, f4 e)) := by ring
          _ = ((N : ℂ) ^ 4)⁻¹ *
                ∑ a, ∑ b, ∑ c, ∑ e, f1 a * f2 b * f3 c * f4 e := by
            rw [hN4]
            congr 1
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum (a := f1 a), Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum (a := f1 a * f2 b), Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
      rw [hfactor4]
      congr 1
      refine Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun e _ => ?_
      have hstar_eig : ∀ x : Fin N,
          star (quditFourierEig hN (extendPhase φ) k x) =
            (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
              Complex.exp (-(Complex.I * ((∑ l : Fin k, φ (l, x) : ℝ) : ℂ))) := by
        intro x
        simp only [quditFourierEig, sum_extendPhase, RCLike.star_def, map_mul, ← Complex.exp_conj]
        have hsign : (starRingEnd ℂ) (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) =
            if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k := by
          by_cases hx : x = ⟨0, hN⟩
          · rw [ite_eq_left hx]; simp
          · rw [ite_eq_right hx]; simp
        rw [hsign]
        congr 2
        simp [Complex.conj_I, Complex.conj_ofReal]
      have heig_eq : ∀ x : Fin N,
          quditFourierEig hN (extendPhase φ) k x =
            (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
              Complex.exp (Complex.I * ((∑ l : Fin k, φ (l, x) : ℝ) : ℂ)) := by
        intro x; simp only [quditFourierEig, sum_extendPhase]
      rw [heig_eq a, heig_eq b, hstar_eig c, hstar_eig e]
      have hprod_phi :
          ∏ p : Fin k × Fin N,
            Complex.exp (Complex.I *
              ((((if p.2 = a then (1 : ℤ) else 0) + (if p.2 = b then 1 else 0) -
                (if p.2 = c then 1 else 0) - (if p.2 = e then 1 else 0) : ℤ) : ℝ) * φ p : ℝ)) =
          Complex.exp (Complex.I * ((∑ l : Fin k, φ (l, a) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((∑ l : Fin k, φ (l, b) : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((∑ l : Fin k, φ (l, c) : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * ((∑ l : Fin k, φ (l, e) : ℝ) : ℂ))) := by
        rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [Fintype.sum_prod_type]
        have hinner : ∀ l : Fin k,
            ∑ x : Fin N, Complex.I *
              ((((if x = a then (1 : ℤ) else 0) + (if x = b then 1 else 0) -
                (if x = c then 1 else 0) - (if x = e then 1 else 0) : ℤ) : ℝ) * φ (l, x) : ℝ) =
            Complex.I * (φ (l, a) : ℂ) + Complex.I * (φ (l, b) : ℂ) -
              Complex.I * (φ (l, c) : ℂ) - Complex.I * (φ (l, e) : ℂ) := by
          intro l
          have hterm : ∀ x : Fin N,
              Complex.I *
                ((((if x = a then (1 : ℤ) else 0) + (if x = b then 1 else 0) -
                  (if x = c then 1 else 0) - (if x = e then 1 else 0) : ℤ) : ℝ) * φ (l, x) : ℝ) =
              (if x = a then Complex.I * (φ (l, x) : ℂ) else 0) +
              (if x = b then Complex.I * (φ (l, x) : ℂ) else 0) -
              (if x = c then Complex.I * (φ (l, x) : ℂ) else 0) -
              (if x = e then Complex.I * (φ (l, x) : ℂ) else 0) := by
            intro x
            have h1 : ∀ (q : Prop) [Decidable q],
                Complex.I * (((if q then (1 : ℤ) else 0 : ℤ) : ℂ) * (φ (l, x) : ℂ)) =
                  if q then Complex.I * (φ (l, x) : ℂ) else 0 := by
              intro q _; split_ifs <;> simp
            simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
              Int.cast_sub, Int.cast_add, Complex.ofReal_intCast]
            rw [sub_mul, sub_mul, add_mul, mul_sub, mul_sub, mul_add, h1, h1, h1, h1]
          simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Complex.ofReal_sum]
        ring
      have hphase_y :
          Complex.exp (-2 * Real.pi * Complex.I * ((a.1 * y.1 : ℕ) : ℂ) / (N : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((b.1 * y.1 : ℕ) : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((c.1 * y.1 : ℕ) : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((e.1 * y.1 : ℕ) : ℂ) / (N : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I *
            (((a.1 : ℤ) + (b.1 : ℤ) - (c.1 : ℤ) - (e.1 : ℤ) : ℤ) : ℂ) * (y.1 : ℂ) / (N : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hprod_phi, ← hphase_y]
      ring
    simp_rw [hexpand]
    rw [integral_const_mul]
    have hint_term : ∀ a b c e : Fin N,
        Integrable (fun φ : Fin k × Fin N → ℝ =>
          (Complex.exp (-2 * Real.pi * Complex.I *
              (((a.1 : ℤ) + (b.1 : ℤ) - (c.1 : ℤ) - (e.1 : ℤ) : ℤ) : ℂ) * (y.1 : ℂ) / (N : ℂ)) *
            ((if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if c = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if e = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k))) *
          ∏ p : Fin k × Fin N,
            Complex.exp (Complex.I *
              ((((if p.2 = a then (1 : ℤ) else 0) + (if p.2 = b then 1 else 0) -
                (if p.2 = c then 1 else 0) - (if p.2 = e then 1 else 0) : ℤ) : ℝ) * φ p : ℝ)))
          μ := by
      intro a b c e
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun φ => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine continuous_finsetProd _ fun p _ =>
          Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply p))))
      · rw [norm_prod, Finset.prod_eq_one]
        intro p _
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [MeasureTheory.integral_finsetSum _ fun a _ =>
        MeasureTheory.integrable_finsetSum _ fun b _ =>
        MeasureTheory.integrable_finsetSum _ fun c _ =>
        MeasureTheory.integrable_finsetSum _ fun e _ => hint_term a b c e]
    have heval_quad : ∀ a b c e : Fin N,
        ∫ φ,
          ((Complex.exp (-2 * Real.pi * Complex.I *
              (((a.1 : ℤ) + (b.1 : ℤ) - (c.1 : ℤ) - (e.1 : ℤ) : ℤ) : ℂ) * (y.1 : ℂ) / (N : ℂ)) *
            ((if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if c = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if e = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k))) *
          ∏ p : Fin k × Fin N,
            Complex.exp (Complex.I *
              ((((if p.2 = a then (1 : ℤ) else 0) + (if p.2 = b then 1 else 0) -
                (if p.2 = c then 1 else 0) - (if p.2 = e then 1 else 0) : ℤ) : ℝ) * φ p : ℝ)))
          ∂μ =
        if (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (1 : ℂ) else 0 := by
      intro a b c e
      let mult : Fin N → ℤ := fun x =>
        (if x = a then 1 else 0) + (if x = b then 1 else 0) -
          (if x = c then 1 else 0) - (if x = e then 1 else 0)
      have hfub :
          ∫ φ, (∏ p : Fin k × Fin N,
              Complex.exp (Complex.I * (((mult p.2 : ℝ) * φ p : ℝ) : ℂ))) ∂μ =
            ∏ p : Fin k × Fin N,
              ∫ θ, Complex.exp (Complex.I * (((mult p.2 : ℝ) * θ : ℝ) : ℂ))
                ∂(unifPhaseMeasure 1) :=
        MeasureTheory.integral_fintype_prod_eq_prod
          (fun (p : Fin k × Fin N) (θ : ℝ) =>
            Complex.exp (Complex.I * (((mult p.2 : ℝ) * θ : ℝ) : ℂ)))
      rw [integral_const_mul, hfub]
      by_cases hmatch : (a = c ∧ b = e) ∨ (a = e ∧ b = c)
      · rw [ite_eq_left hmatch]
        have hmult0 : ∀ x : Fin N, mult x = 0 := by
          intro x
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [mult] <;> ring
        have hprod1 :
            ∏ p : Fin k × Fin N,
              ∫ θ, Complex.exp (Complex.I * (((mult p.2 : ℝ) * θ : ℝ) : ℂ))
                ∂(unifPhaseMeasure 1) = 1 := by
          refine Finset.prod_eq_one fun p _ => ?_
          rw [hmult0 p.2]
          simp [integral_const, probReal_univ]
        rw [hprod1, mul_one]
        have hsum_zero : (a.1 : ℤ) + (b.1 : ℤ) - (c.1 : ℤ) - (e.1 : ℤ) = 0 := by
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        have hsign1 :
            (if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
            (if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
            (if c = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
            (if e = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) = 1 := by
          have hsq : ∀ x : Fin N,
              (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                (if x = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) = 1 := by
            intro x
            by_cases hx : x = ⟨0, hN⟩
            · simp [hx]
            · simp only [hx, ↓reduceIte, ← mul_pow]; norm_num
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · calc
              _ = ((if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                    (if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k)) *
                  ((if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                    (if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k)) := by ring
              _ = 1 := by rw [hsq a, hsq b, mul_one]
          · calc
              _ = ((if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                    (if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k)) *
                  ((if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
                    (if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k)) := by ring
              _ = 1 := by rw [hsq a, hsq b, mul_one]
        rw [hsum_zero, hsign1]
        simp
      · rw [ite_eq_right hmatch]
        have hex : ∃ x : Fin N, mult x ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hmatch
          have ha := hall a
          have hb := hall b
          dsimp [mult] at ha hb
          by_cases hac : a = c
          · left
            refine ⟨hac, ?_⟩
            by_cases hbe : b = e
            · exact hbe
            · subst hac
              by_cases hab : b = a
              · subst hab; simp [hbe] at ha
              · simp [hab, hbe] at hb
          · by_cases hae : a = e
            · right
              refine ⟨hae, ?_⟩
              by_cases hbc : b = c
              · exact hbc
              · subst hae
                by_cases hab : b = a
                · subst hab; simp [hbc] at ha
                · simp [hab, hbc] at hb
            · simp [hac, hae] at ha
              by_cases hab : a = b <;> simp [hab] at ha
        obtain ⟨x, hx⟩ := hex
        have hprod0 :
            ∏ p : Fin k × Fin N,
              ∫ θ, Complex.exp (Complex.I * (((mult p.2 : ℝ) * θ : ℝ) : ℂ))
                ∂(unifPhaseMeasure 1) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ((⟨0, by omega⟩ : Fin k), x)) ?_
          exact integral_exp_int_unifPhase_one hx
        rw [hprod0, mul_zero]
    have hsum4 :
        ∑ a : Fin N, ∫ φ, (∑ b : Fin N, ∑ c : Fin N, ∑ e : Fin N,
          (Complex.exp (-2 * Real.pi * Complex.I *
              (((a.1 : ℤ) + (b.1 : ℤ) - (c.1 : ℤ) - (e.1 : ℤ) : ℤ) : ℂ) * (y.1 : ℂ) / (N : ℂ)) *
            ((if a = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if b = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if c = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k) *
             (if e = ⟨0, hN⟩ then (1 : ℂ) else (-1 : ℂ) ^ k))) *
          ∏ p : Fin k × Fin N,
            Complex.exp (Complex.I *
              ((((if p.2 = a then (1 : ℤ) else 0) + (if p.2 = b then 1 else 0) -
                (if p.2 = c then 1 else 0) - (if p.2 = e then 1 else 0) : ℤ) : ℝ) * φ p : ℝ)))
          ∂μ =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ e : Fin N,
          if (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun b _ =>
          MeasureTheory.integrable_finsetSum _ fun c _ =>
          MeasureTheory.integrable_finsetSum _ fun e _ => hint_term a b c e]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun c _ =>
          MeasureTheory.integrable_finsetSum _ fun e _ => hint_term a b c e]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun e _ => hint_term a b c e]
      refine Finset.sum_congr rfl fun e _ => heval_quad a b c e
    rw [hsum4]
    have hcount :
        (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ e : Fin N,
          if (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (1 : ℂ) else 0) =
        (N : ℂ) * (2 * (N : ℂ) - 1) := by
      have hinner : ∀ a b : Fin N,
          (∑ c : Fin N, ∑ e : Fin N,
            if (a = c ∧ b = e) ∨ (a = e ∧ b = c) then (1 : ℂ) else 0) =
          if a = b then (1 : ℂ) else 2 := by
        intro a b
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left rfl, Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro e _ he; simp [Ne.symm he]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · intro c _ hc
            refine Finset.sum_eq_zero fun e _ => ?_
            simp [Ne.symm hc]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [ite_eq_right hab, Finset.sum_eq_add a b hab]
          · have h1 :
                (∑ e : Fin N, if (a = a ∧ b = e) ∨ (a = e ∧ b = a) then (1 : ℂ) else 0) = 1 := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro e _ he; simp [Ne.symm he, Ne.symm hab]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            have h2 :
                (∑ e : Fin N, if (a = b ∧ b = e) ∨ (a = e ∧ b = b) then (1 : ℂ) else 0) = 1 := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro e _ he; simp [hab, Ne.symm he]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            rw [h1, h2]; norm_num
          · intro c _ hc
            refine Finset.sum_eq_zero fun e _ => ?_
            simp [Ne.symm hc.1, Ne.symm hc.2]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp_rw [hinner]
      have hinner2 :
          ∀ a : Fin N, (∑ b : Fin N, if a = b then (1 : ℂ) else 2) = 2 * (N : ℂ) - 1 := by
        intro a
        have hsplit : ∀ b : Fin N, (if a = b then (1 : ℂ) else 2) = 2 - if a = b then 1 else 0 := by
          intro b; by_cases h : a = b <;> simp [h]; norm_num
        simp_rw [hsplit, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hinner2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcount]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast
    field_simp [hN_ne]
  have hlhs_eval :
      ∫ φ, ((∑ y : Fin N, (quditOutputPMF d m (extendPhase φ) k y).toReal ^ 2) - (N : ℝ)⁻¹) / 2
          ∂μ =
        ((N : ℝ) - 1) / (2 * (N : ℝ) ^ 2) := by
    rw [integral_div,
      integral_sub (MeasureTheory.integrable_finsetSum _ fun y _ => hint_p2 y)
        (integrable_const _),
      MeasureTheory.integral_finsetSum _ fun y _ => hint_p2 y, integral_const,
      probReal_univ, one_smul]
    rw [Finset.sum_congr rfl fun y _ => hmoment y, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
    ring
  rw [hlhs_eval] at hint_le
  exact hint_le

/-- **Disproof of Theorem 4 (`thm:qudit-mixing`, `main.tex:1227-1240`)**:
For EVERY `d ≥ 2`, EVERY `m ≥ 1` (`N = d^m`), and EVERY constant `C : ℝ`:
(1) in expectation over i.i.d. uniform phases at `λ = 1` (`main.tex:1258`), there exists `k ≥ 1`
with `C * exp (-k / N) < 𝔼[‖Q_k - U‖_TV]`;
(2) for `d = 2, m = 1`, for EVERY `λ > 0` and EVERY `C : ℝ`, there exists `k` with
`C * exp (-λ * k / 2) < 𝔼[‖Q_k - U‖_TV]`;
(3) deterministically at `Φ = 0` (`main.tex:1231`), for EVERY `λ > 0` and EVERY `C : ℝ`, there
exists `k` with `C * exp (-λ * k / N) < ‖Q_k - U‖_TV`. -/
theorem qudit_mixing_time_expected_refuted :
    (∀ (d m : ℕ) (_hd : 2 ≤ d), 1 ≤ m → ∀ C : ℝ,
      have : NeZero d := ⟨by omega⟩
      ∃ k : ℕ, 1 ≤ k ∧
        C * Real.exp (-(1 : ℝ) * (k : ℝ) / ((d ^ m : ℕ) : ℝ)) < expectedQuditTV d m 1 k) ∧
    (∀ lam : ℝ, 0 < lam → ∀ C : ℝ,
      ∃ k : ℕ, C * Real.exp (-lam * (k : ℝ) / 2) < expectedQuditTV 2 1 lam k) ∧
    (∀ (d m : ℕ) (_hd : 2 ≤ d), 1 ≤ m → ∀ lam : ℝ, 0 < lam → ∀ C : ℝ,
      have : NeZero d := ⟨by omega⟩
      ∃ k : ℕ,
        C * Real.exp (-lam * (k : ℝ) / ((d ^ m : ℕ) : ℝ)) <
          dist (quditOutputPMF d m 0 k) (PMF.uniformOfFintype (Fin (d ^ m)))) := by
  have hexp_lt : ∀ {a b C : ℝ}, 0 < a → 0 < b → ∃ k : ℕ, 1 ≤ k ∧ C * Real.exp (-a * k) < b := by
    intro a b C ha hb
    let M : ℝ := max (C / b) 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    let k : ℕ := max 1 (Nat.ceil (Real.log M / a) + 1)
    refine ⟨k, le_max_left _ _, ?_⟩
    have hk_gt : Real.log M / a < (k : ℝ) := by
      have h1 : (Nat.ceil (Real.log M / a) + 1 : ℕ) ≤ k := le_max_right _ _
      have h2 : Real.log M / a ≤ (Nat.ceil (Real.log M / a) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (Real.log M / a) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have hlog_lt : Real.log M < a * (k : ℝ) := by rwa [div_lt_iff₀ ha, mul_comm] at hk_gt
    have hM_lt : M < Real.exp (a * k) := by
      rw [← Real.exp_log hM_pos]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hC_le : C ≤ b * M := by
      have : C / b ≤ M := le_max_left _ _
      rwa [div_le_iff₀' hb] at this
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have hbM : b * M < b * Real.exp (a * k) := mul_lt_mul_of_pos_left hM_lt hb
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro d m hd hm C
    dsimp only
    have : NeZero d := ⟨by omega⟩
    have hN2 : (2 : ℝ) ≤ (d ^ m : ℕ) := by
      have h2 : 2 ≤ d ^ m := le_trans hd (by simpa using Nat.pow_le_pow_right (by omega : 0 < d) hm)
      exact_mod_cast h2
    have ha : (0 : ℝ) < 1 / ((d ^ m : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < (((d ^ m : ℕ) : ℝ) - 1) / (2 * ((d ^ m : ℕ) : ℝ) ^ 2) := by
      apply div_pos <;> nlinarith
    obtain ⟨k, hk1, hlt⟩ := hexp_lt ha hb (C := C)
    have hge := qudit_expected_tv_ge_of_lambda_one hd (m := m) hk1
    dsimp only at hge
    refine ⟨k, hk1, lt_of_lt_of_le ?_ hge⟩
    have heq : -(1 : ℝ) * (k : ℝ) / ((d ^ m : ℕ) : ℝ) = -(1 / ((d ^ m : ℕ) : ℝ)) * (k : ℝ) := by
      ring
    rwa [heq]
  · intro lam hlam C
    obtain ⟨k, _, hlt⟩ := hexp_lt (a := lam / 2) (b := 1 / 4) (C := C) (by positivity) (by norm_num)
    refine ⟨k, lt_of_lt_of_le ?_ (qudit_expected_tv_ge_quarter_two hlam k)⟩
    have heq : -lam * (k : ℝ) / 2 = -(lam / 2) * (k : ℝ) := by ring
    rwa [heq]
  · intro d m hd hm lam hlam C
    dsimp only
    have : NeZero d := ⟨by omega⟩
    have hN2 : (2 : ℝ) ≤ (d ^ m : ℕ) := by
      have h2 : 2 ≤ d ^ m := le_trans hd (by simpa using Nat.pow_le_pow_right (by omega : 0 < d) hm)
      exact_mod_cast h2
    have ha : (0 : ℝ) < 2 * lam / ((d ^ m : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < 1 - ((d ^ m : ℕ) : ℝ)⁻¹ := by
      have hinv : ((d ^ m : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    obtain ⟨j, _, hlt⟩ := hexp_lt ha hb (C := C)
    refine ⟨2 * j, ?_⟩
    have hzero := quditOutputPMF_zero_phase_even hd hm j
    dsimp only at hzero
    rw [hzero]
    have heq : -lam * ((2 * j : ℕ) : ℝ) / ((d ^ m : ℕ) : ℝ) =
        -(2 * lam / ((d ^ m : ℕ) : ℝ)) * (j : ℝ) := by push_cast; ring
    rwa [heq]

/-- Non-vacuity witness for the standing hypotheses of Theorem 4 (`d = 2, m = 1`,
`λ = 1 ∈ (0, 1]`, probability measure on phases, unit-norm qudit state). -/
theorem qudit_standing_hyps_nonvacuity :
    (2 : ℕ) ≤ 2 ∧ (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      IsProbabilityMeasure (unifPhaseMeasure 1) ∧ ‖quditState 2 1 0 0‖ = 1 :=
  ⟨le_rfl, le_rfl, one_pos, le_rfl, isProbabilityMeasure_unifPhaseMeasure one_pos,
    norm_quditState 2 1 0 0⟩

end Papers.arxiv_2606_13034
