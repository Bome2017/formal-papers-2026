module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "Filon Methods
   for Highly Oscillatory Controlled Quantum Systems", arXiv:2607.13580 (v2),
   https://arxiv.org/abs/2607.13580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2607_13580.MatrixFilon

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Explicit System Matrices for Filon and Controlled Filon Methods

Formalization of Appendices A and B of Spencer Lee and Daniel Appelö, *Filon Methods for Highly
Oscillatory Controlled Quantum Systems* (`arXiv:2607.13580v2`, `lines 826–981`):

1. **State and envelope derivative matrices (`Appendix A`, `lines 830–853`)**:
   recursive product-rule matrices $D_m(t)$ (`Papers.arxiv_2607_13580.stateDerivMatrix`)
   satisfying $\boldsymbol{\psi}^{(m)}(t) = D_m(t)\boldsymbol{\psi}(t)$
   (`Papers.arxiv_2607_13580.iteratedDerivWithin_eq_stateDerivMatrix_mulVec`), envelope
   derivative matrices $F_m(t)$ (`Papers.arxiv_2607_13580.envelopeDerivMatrix`) satisfying
   $\boldsymbol{f}^{(m)}(t) = R(t) F_m(t)\boldsymbol{\psi}(t)$
   (`Papers.arxiv_2607_13580.iteratedDerivWithin_envelopeVec_eq`), and closed-form
   expansions for $m = 0, 1, 2, 3$.
2. **Filon system matrices $S_{\mathrm{E}}^s$ and $S_{\mathrm{I}}^s$ (`Appendix A`,
   `lines 854–916`)**:
   diagonal weight-phase matrices $W_{\mathrm{E}/\mathrm{I},j}^s$
   (`Papers.arxiv_2607_13580.filonWeightPhaseLeft`,
   `Papers.arxiv_2607_13580.filonWeightPhaseRight`), carrier-absorption identities
   (`Papers.arxiv_2607_13580.filonWeightMatrixLeft_mul_carrierMatrix`,
   `Papers.arxiv_2607_13580.filonWeightMatrixRight_mul_carrierMatrix`), system matrices
   $S_{\mathrm{E}/\mathrm{I}}^s$ (`Papers.arxiv_2607_13580.filonSysMatrixLeft`,
   `Papers.arxiv_2607_13580.filonSysMatrixRight`), swapped-order reuse formulas, explicit
   $s = 0, 1, 2$ instantiations, and scalar-controlled gathered forms
   (`Papers.arxiv_2607_13580.filonGatherDiagLeft`,
   `Papers.arxiv_2607_13580.filonGatherDiagRight`,
   `Papers.arxiv_2607_13580.filonSysMatrixLeft_efficient`,
   `Papers.arxiv_2607_13580.filonSysMatrixRight_efficient`).
3. **Controlled Filon system matrices (`Appendix B`, `lines 919–981`)**:
   modified weight-phase matrices $W_{\mathrm{E}/\mathrm{I},j,k,l}^s$
   (`Papers.arxiv_2607_13580.controlledFilonWeightPhaseLeft`,
   `Papers.arxiv_2607_13580.controlledFilonWeightPhaseRight`), carrier phase factors
   $\phi_{\mathrm{E}/\mathrm{I},k,l}(t)$ (`Papers.arxiv_2607_13580.controlledFilonPhaseLeft`,
   `Papers.arxiv_2607_13580.controlledFilonPhaseRight`), gathered diagonal matrices
   $G_{\mathrm{E}/\mathrm{I},k,m}^s$ (`Papers.arxiv_2607_13580.controlledFilonGatherDiagLeft`,
   `Papers.arxiv_2607_13580.controlledFilonGatherDiagRight`), and the efficient Controlled
   Filon system matrices (`Papers.arxiv_2607_13580.controlledFilonSysMatrixLeft`,
   `Papers.arxiv_2607_13580.controlledFilonSysMatrixRight`).

## Source correspondence

Source file: `main.tex` (`arXiv:2607.13580v2`):

* Appendix A (`\Cref{app:filon-method-S-formulas}`, `\eqref{eq:state-derivatives-product-rule}`,
  `\eqref{eq:F-matrix-definition}`, `\eqref{eq:efficient-filon-S-formula}`, lines 826–916):
  `stateDerivMatrix`, `iteratedDerivWithin_eq_stateDerivMatrix_mulVec`, `envelopeDerivMatrix`,
  `iteratedDerivWithin_envelopeVec_eq`, `filonWeightPhaseLeft`, `filonWeightPhaseRight`,
  `filonSysMatrixLeft`, `filonSysMatrixRight`, `filonGatherDiagLeft`, `filonGatherDiagRight`.
* Appendix B (`\Cref{app:controlled-filon-method-S-formulas}`,
  `\eqref{eq:controlled-filon-G-definition}`, `\eqref{eq:explicit-controlled-filon-efficient}`,
  lines 919–981): `controlledFilonWeightPhaseLeft`, `controlledFilonWeightPhaseRight`,
  `controlledFilonPhaseLeft`, `controlledFilonPhaseRight`, `controlledFilonGatherDiagLeft`,
  `controlledFilonGatherDiagRight`, `controlledFilonSysMatrixLeft`,
  `controlledFilonSysMatrixRight`.
-/

@[expose] public section

namespace Papers.arxiv_2607_13580

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. State and Envelope Derivative Matrices (`Appendix A`, `lines 830–853`) -/

/-- Recursive state-derivative matrices $D_m(t)$ (`\eqref{eq:state-derivatives-product-rule}`,
`lines 830–837`) defined on a domain `s : Set ℝ` by $D_0(t) = I$ and
$D_{m+1}(t) = \sum_{k=0}^m \binom{m}{k} A^{(m-k)}(t) D_k(t)$. -/
noncomputable def stateDerivMatrix {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) :
    ℕ → ℝ → Matrix (Fin N) (Fin N) ℂ
  | 0, _ => 1
  | m + 1, t =>
      ∑ k ∈ (Finset.range (m + 1)).attach,
        (m.choose k.1 : ℂ) •
          (iteratedDerivWithin (m - k.1) A s t * stateDerivMatrix A s k.1 t)
termination_by m _ => m
decreasing_by
  exact Finset.mem_range.mp k.2

@[simp]
theorem stateDerivMatrix_zero {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (t : ℝ) :
    stateDerivMatrix A s 0 t = 1 := by
  simp [stateDerivMatrix]

theorem stateDerivMatrix_succ {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ)
    (m : ℕ) (t : ℝ) :
    stateDerivMatrix A s (m + 1) t =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) • (iteratedDerivWithin (m - k) A s t * stateDerivMatrix A s k t) := by
  rw [stateDerivMatrix]
  exact Finset.sum_attach (Finset.range (m + 1))
    (fun k ↦ (m.choose k : ℂ) • (iteratedDerivWithin (m - k) A s t * stateDerivMatrix A s k t))

/-- Explicit formula $D_1(t) = A(t)$ (`line 836`). -/
theorem stateDerivMatrix_one {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (t : ℝ) :
    stateDerivMatrix A s 1 t = A t := by
  simp [stateDerivMatrix_succ]

/-- Explicit formula $D_2(t) = \dot{A}(t) + A(t)^2$ (`line 836`). -/
theorem stateDerivMatrix_two {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (t : ℝ) :
    stateDerivMatrix A s 2 t = derivWithin A s t + A t * A t := by
  rw [stateDerivMatrix_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [stateDerivMatrix_one]
  rfl

/-- Explicit formula $D_3(t) = \ddot{A}(t) + 2\dot{A}(t)A(t) + A(t)\dot{A}(t) + A(t)^3$
(`line 836`). -/
theorem stateDerivMatrix_three {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (t : ℝ) :
    stateDerivMatrix A s 3 t =
      iteratedDerivWithin 2 A s t + (2 : ℂ) • (derivWithin A s t * A t) +
        A t * derivWithin A s t + A t * A t * A t := by
  rw [stateDerivMatrix_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, stateDerivMatrix_zero,
    mul_one, Nat.choose_one_right, Nat.cast_ofNat, stateDerivMatrix_one, Nat.choose_self,
    tsub_self, iteratedDerivWithin_zero, stateDerivMatrix_two, mul_add, mul_assoc]
  rw [iteratedDerivWithin_one]
  ac_rfl

private lemma iteratedDerivWithin_mul_coord {t₀ t₁ : ℝ} (ht : t₀ < t₁) (m : ℕ)
    {f g : ℝ → ℂ}
    (hf : ContDiffOn ℝ m f (Set.Icc t₀ t₁)) (hg : ContDiffOn ℝ m g (Set.Icc t₀ t₁))
    {t : ℝ} (ht_mem : t ∈ Set.Icc t₀ t₁) :
    iteratedDerivWithin m (fun u ↦ f u * g u) (Set.Icc t₀ t₁) t =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) *
          (iteratedDerivWithin (m - k) f (Set.Icc t₀ t₁) t *
            iteratedDerivWithin k g (Set.Icc t₀ t₁) t) := by
  change iteratedDerivWithin m (f * g) (Set.Icc t₀ t₁) t = _
  rw [iteratedDerivWithin_mul ht_mem (uniqueDiffOn_Icc ht) (hf t ht_mem) (hg t ht_mem),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hk_le, Nat.choose_symm hk_le]
  ring

private lemma iteratedDerivWithin_pi_apply {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (m : ℕ)
    {g : ℝ → Fin N → ℂ} (hg : ContDiffOn ℝ m g (Set.Icc t₀ t₁))
    {t : ℝ} (ht_mem : t ∈ Set.Icc t₀ t₁) (i : Fin N) :
    iteratedDerivWithin m g (Set.Icc t₀ t₁) t i =
      iteratedDerivWithin m (fun u ↦ g u i) (Set.Icc t₀ t₁) t := by
  let proj : (Fin N → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i
  have hcomp :=
    proj.iteratedFDerivWithin_comp_left (hg t ht_mem) (uniqueDiffOn_Icc ht) ht_mem le_rfl
  exact (congrFun (congrArg DFunLike.coe hcomp) (fun _ ↦ 1)).symm

private lemma iteratedDerivWithin_matrix_apply {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (m : ℕ)
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} (hA : ContDiffOn ℝ m A (Set.Icc t₀ t₁))
    {t : ℝ} (ht_mem : t ∈ Set.Icc t₀ t₁) (i j : Fin N) :
    iteratedDerivWithin m A (Set.Icc t₀ t₁) t i j =
      iteratedDerivWithin m (fun u ↦ A u i j) (Set.Icc t₀ t₁) t := by
  let proj : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℂ) i) |>.toContinuousLinearMap
  have hcomp :=
    proj.iteratedFDerivWithin_comp_left (hA t ht_mem) (uniqueDiffOn_Icc ht) ht_mem le_rfl
  exact (congrFun (congrArg DFunLike.coe hcomp) (fun _ ↦ 1)).symm

/-- State-derivative product-rule identity (`\eqref{eq:state-derivatives-product-rule}`,
`line 830`): for any solution $\boldsymbol{\psi}$ of $\dot{\boldsymbol{\psi}}(t) =
A(t)\boldsymbol{\psi}(t)$ on `[t₀, t₁]`,
$\boldsymbol{\psi}^{(m)}(t) = D_m(t)\boldsymbol{\psi}(t)$. -/
theorem iteratedDerivWithin_eq_stateDerivMatrix_mulVec {N : ℕ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {ψ : ℝ → Fin N → ℂ}
    (hode : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt ψ (A t *ᵥ ψ t) (Set.Icc t₀ t₁) t) :
    ∀ (m : ℕ), ContDiffOn ℝ m A (Set.Icc t₀ t₁) → ContDiffOn ℝ m ψ (Set.Icc t₀ t₁) →
      ∀ t ∈ Set.Icc t₀ t₁,
        iteratedDerivWithin m ψ (Set.Icc t₀ t₁) t =
          stateDerivMatrix A (Set.Icc t₀ t₁) m t *ᵥ ψ t
  | 0, _, _, t, _ => by simp
  | m + 1, hA, hψ, t, ht_mem => by
    have hu := uniqueDiffOn_Icc ht
    have hAm : ContDiffOn ℝ m A (Set.Icc t₀ t₁) :=
      hA.of_le (by exact_mod_cast Nat.le_succ m)
    have hψm : ContDiffOn ℝ m ψ (Set.Icc t₀ t₁) :=
      hψ.of_le (by exact_mod_cast Nat.le_succ m)
    have hderiv_eq : Set.EqOn (derivWithin ψ (Set.Icc t₀ t₁))
        (fun u ↦ A u *ᵥ ψ u) (Set.Icc t₀ t₁) :=
      fun u hu_mem ↦ (hode u hu_mem).derivWithin (hu u hu_mem)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_eq ht_mem]
    ext i
    have hAij_cd : ∀ r c : Fin N, ContDiffOn ℝ m (fun u ↦ A u r c) (Set.Icc t₀ t₁) := fun r c ↦ by
      let proj : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) c).comp
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℂ) r) |>.toContinuousLinearMap
      exact proj.contDiff.comp_contDiffOn hAm
    have hψj_cd : ∀ c : Fin N, ContDiffOn ℝ m (fun u ↦ ψ u c) (Set.Icc t₀ t₁) := fun c ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) c).contDiff.comp_contDiffOn hψm
    have hmulvec_cd : ContDiffOn ℝ m (fun u ↦ A u *ᵥ ψ u) (Set.Icc t₀ t₁) := by
      rw [contDiffOn_pi]
      intro r
      have hcoord : (fun u ↦ (A u *ᵥ ψ u) r) = fun u ↦ ∑ j : Fin N, A u r j * ψ u j := by
        ext u; simp [Matrix.mulVec, dotProduct]
      rw [hcoord]
      exact ContDiffOn.sum fun j _ ↦ (hAij_cd r j).mul (hψj_cd j)
    rw [iteratedDerivWithin_pi_apply ht m hmulvec_cd ht_mem i]
    have hcoord : (fun u ↦ (A u *ᵥ ψ u) i) = ∑ j : Fin N, fun u ↦ A u i j * ψ u j := by
      ext u; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [hcoord, iteratedDerivWithin_sum ht_mem hu
      (fun j _ ↦ ((hAij_cd i j).mul (hψj_cd j)) t ht_mem)]
    have hterm_eq : ∀ j : Fin N,
        iteratedDerivWithin m (fun u ↦ A u i j * ψ u j) (Set.Icc t₀ t₁) t =
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) *
              (iteratedDerivWithin (m - k) A (Set.Icc t₀ t₁) t i j *
                (stateDerivMatrix A (Set.Icc t₀ t₁) k t *ᵥ ψ t) j) := fun j ↦ by
      rw [iteratedDerivWithin_mul_coord ht m (hAij_cd i j) (hψj_cd j) ht_mem]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← iteratedDerivWithin_matrix_apply ht (m - k)
            (hAm.of_le (by exact_mod_cast Nat.sub_le m k)) ht_mem i j,
          ← iteratedDerivWithin_pi_apply ht k
            (hψm.of_le (by exact_mod_cast hk_le)) ht_mem j,
          iteratedDerivWithin_eq_stateDerivMatrix_mulVec ht hode k
            (hAm.of_le (by exact_mod_cast hk_le))
            (hψm.of_le (by exact_mod_cast hk_le)) t ht_mem]
    simp_rw [hterm_eq]
    rw [Finset.sum_comm]
    simp only [stateDerivMatrix_succ, Finset.sum_apply, Matrix.sum_mulVec, Matrix.smul_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]

/-- Diagonal carrier-frequency matrix $\Omega = \mathrm{diag}(\boldsymbol{\omega})$
(`line 845`). -/
noncomputable def omegaDiagMatrix {N : ℕ} (ω : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦ (ω k : ℂ)

theorem omegaDiagMatrix_def {N : ℕ} (ω : Fin N → ℝ) :
    omegaDiagMatrix ω = Matrix.diagonal fun k ↦ (ω k : ℂ) :=
  rfl

/-- Envelope derivative matrices $F_m(t) = \sum_{k=0}^m \binom{m}{k}(-\mathrm{i}\Omega)^{m-k}
D_k(t)$ (`\eqref{eq:F-matrix-definition}`, `line 843`). -/
noncomputable def envelopeDerivMatrix {N : ℕ} (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (m : ℕ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    (m.choose k : ℂ) • ((-Complex.I • omegaDiagMatrix ω) ^ (m - k) * stateDerivMatrix A s k t)

theorem envelopeDerivMatrix_def {N : ℕ} (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (m : ℕ) (t : ℝ) :
    envelopeDerivMatrix ω A s m t =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℂ) •
          ((-Complex.I • omegaDiagMatrix ω) ^ (m - k) * stateDerivMatrix A s k t) :=
  rfl

/-- Explicit formula $F_0(t) = I$ (`line 848`). -/
@[simp]
theorem envelopeDerivMatrix_zero {N : ℕ} (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (t : ℝ) :
    envelopeDerivMatrix ω A s 0 t = 1 := by
  simp [envelopeDerivMatrix_def]

/-- Explicit formula $F_1(t) = -\mathrm{i}\Omega + A(t)$ (`line 850`). -/
theorem envelopeDerivMatrix_one {N : ℕ} (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (t : ℝ) :
    envelopeDerivMatrix ω A s 1 t = -Complex.I • omegaDiagMatrix ω + A t := by
  rw [envelopeDerivMatrix_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [stateDerivMatrix_one]

/-- Explicit formula $F_2(t) = -\Omega^2 - 2\mathrm{i}\Omega A(t) + (\dot{A}(t) + A(t)^2)$
(`line 852`). -/
theorem envelopeDerivMatrix_two {N : ℕ} (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (s : Set ℝ) (t : ℝ) :
    envelopeDerivMatrix ω A s 2 t =
      -(omegaDiagMatrix ω * omegaDiagMatrix ω) - (2 * Complex.I) • (omegaDiagMatrix ω * A t) +
        (derivWithin A s t + A t * A t) := by
  rw [envelopeDerivMatrix_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, stateDerivMatrix_zero,
    mul_one, Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, pow_one, stateDerivMatrix_one,
    Nat.choose_self, tsub_self, pow_zero, one_mul, stateDerivMatrix_two]
  ext i j
  simp only [sq, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul]
  calc
    (∑ x : Fin N, (-Complex.I * omegaDiagMatrix ω i x) * (-Complex.I * omegaDiagMatrix ω x j)) +
        2 * ∑ x : Fin N, (-Complex.I * omegaDiagMatrix ω i x) * A t x j +
        (derivWithin A s t i j + ∑ x : Fin N, A t i x * A t x j)
      = -(∑ x : Fin N, omegaDiagMatrix ω i x * omegaDiagMatrix ω x j) -
          2 * Complex.I * ∑ x : Fin N, omegaDiagMatrix ω i x * A t x j +
          (derivWithin A s t i j + ∑ x : Fin N, A t i x * A t x j) := by
        have h1 : (∑ x : Fin N, (-Complex.I * omegaDiagMatrix ω i x) *
              (-Complex.I * omegaDiagMatrix ω x j)) =
            -(∑ x : Fin N, omegaDiagMatrix ω i x * omegaDiagMatrix ω x j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          calc (-Complex.I * omegaDiagMatrix ω i x) * (-Complex.I * omegaDiagMatrix ω x j)
              = Complex.I ^ 2 * (omegaDiagMatrix ω i x * omegaDiagMatrix ω x j) := by ring
            _ = -(omegaDiagMatrix ω i x * omegaDiagMatrix ω x j) := by rw [Complex.I_sq]; ring
        have h2 : 2 * ∑ x : Fin N, (-Complex.I * omegaDiagMatrix ω i x) * A t x j =
            -(2 * Complex.I * ∑ x : Fin N, omegaDiagMatrix ω i x * A t x j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [h1, h2]
        ring

private lemma diag_negI_omega_pow_apply {N : ℕ} (ω : Fin N → ℝ) (r : ℕ) (i j : Fin N) :
    ((-Complex.I • omegaDiagMatrix ω) ^ r) i j =
      if i = j then (-Complex.I * (ω i : ℂ)) ^ r else 0 := by
  have hdiag : (-Complex.I • omegaDiagMatrix ω) =
      Matrix.diagonal fun k ↦ -Complex.I * (ω k : ℂ) := by
    ext a b; simp [omegaDiagMatrix_def, Matrix.diagonal_apply]
  rw [hdiag, Matrix.diagonal_pow, Matrix.diagonal_apply, Pi.pow_apply]

private lemma hasDerivAt_cexp_const_mul_local (r : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (r * (u : ℂ))) (r * Complex.exp (r * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ r * (u : ℂ)) r t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_mul r
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

private lemma iteratedDeriv_cexp_const_mul_local (n : ℕ) (r : ℂ) (t : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ Complex.exp (r * (u : ℂ))) t =
      r ^ n * Complex.exp (r * (t : ℂ)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun u : ℝ ↦ Complex.exp (r * (u : ℂ))) =
        fun u : ℝ ↦ r * Complex.exp (r * (u : ℂ)) := by
      ext u
      exact (hasDerivAt_cexp_const_mul_local r u).deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih t]
    ring

/-- Envelope derivative identity (`\eqref{eq:F-matrix-definition}`, `line 842`):
for any solution $\boldsymbol{\psi}$ of $\dot{\boldsymbol{\psi}}(t) = A(t)\boldsymbol{\psi}(t)$
on `[t₀, t₁]`, $\boldsymbol{f}^{(m)}(t) = R(t) F_m(t)\boldsymbol{\psi}(t)$. -/
theorem iteratedDerivWithin_envelopeVec_eq {N : ℕ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (m : ℕ)
    (ω : Fin N → ℝ) {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {ψ : ℝ → Fin N → ℂ}
    (hode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt ψ (A t *ᵥ ψ t) (Set.Icc t₀ t₁) t)
    (hA : ContDiffOn ℝ m A (Set.Icc t₀ t₁)) (hψ : ContDiffOn ℝ m ψ (Set.Icc t₀ t₁))
    {t : ℝ} (ht_mem : t ∈ Set.Icc t₀ t₁) :
    iteratedDerivWithin m (envelopeVec ω ψ) (Set.Icc t₀ t₁) t =
      (carrierMatrix ω t * envelopeDerivMatrix ω A (Set.Icc t₀ t₁) m t) *ᵥ ψ t := by
  have hu := uniqueDiffOn_Icc ht
  have hexp_all : ∀ i : Fin N,
      ContDiff ℝ ⊤ (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω i : ℂ) * (u : ℂ))) := fun i ↦
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hfn : ∀ i : Fin N, (fun u : ℝ ↦ envelopeVec ω ψ u i) =
      fun u : ℝ ↦ Complex.exp (-Complex.I * (ω i : ℂ) * (u : ℂ)) * ψ u i := fun i ↦ by
    ext u
    simp
  have henv_cd : ContDiffOn ℝ m (envelopeVec ω ψ) (Set.Icc t₀ t₁) := by
    rw [contDiffOn_pi]
    intro i
    rw [hfn i]
    have hexp_cd : ContDiffOn ℝ m
        (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω i : ℂ) * (u : ℂ))) (Set.Icc t₀ t₁) :=
      (hexp_all i).contDiffOn.of_le le_top
    have hψi : ContDiffOn ℝ m (fun u ↦ ψ u i) (Set.Icc t₀ t₁) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i).contDiff.comp_contDiffOn hψ
    exact hexp_cd.mul hψi
  ext i
  rw [iteratedDerivWithin_pi_apply ht m henv_cd ht_mem i, hfn i]
  have hexp_cd : ContDiffOn ℝ m
      (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω i : ℂ) * (u : ℂ))) (Set.Icc t₀ t₁) :=
    (hexp_all i).contDiffOn.of_le le_top
  have hψi : ContDiffOn ℝ m (fun u ↦ ψ u i) (Set.Icc t₀ t₁) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i).contDiff.comp_contDiffOn hψ
  rw [iteratedDerivWithin_mul_coord ht m hexp_cd hψi ht_mem]
  simp only [envelopeDerivMatrix_def, carrierMatrix_def, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp_deriv :
      iteratedDerivWithin (m - k) (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω i : ℂ) * (u : ℂ)))
        (Set.Icc t₀ t₁) t =
      (-Complex.I * (ω i : ℂ)) ^ (m - k) *
        Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hexp_all i).contDiffAt.of_le le_top) ht_mem]
    exact iteratedDeriv_cexp_const_mul_local (m - k) (-Complex.I * (ω i : ℂ)) t
  have hψ_deriv :
      iteratedDerivWithin k (fun u ↦ ψ u i) (Set.Icc t₀ t₁) t =
        (stateDerivMatrix A (Set.Icc t₀ t₁) k t *ᵥ ψ t) i := by
    rw [← iteratedDerivWithin_pi_apply ht k
          (hψ.of_le (by exact_mod_cast hk_le)) ht_mem i,
        iteratedDerivWithin_eq_stateDerivMatrix_mulVec ht hode k
          (hA.of_le (by exact_mod_cast hk_le))
          (hψ.of_le (by exact_mod_cast hk_le)) t ht_mem]
  rw [hexp_deriv, hψ_deriv]
  have hrow :
      (((Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * (ω k : ℂ) * (t : ℂ))) *
          ((-Complex.I • omegaDiagMatrix ω) ^ (m - k) *
            stateDerivMatrix A (Set.Icc t₀ t₁) k t)) *ᵥ ψ t) i =
      Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) *
        ((-Complex.I * (ω i : ℂ)) ^ (m - k) *
          (stateDerivMatrix A (Set.Icc t₀ t₁) k t *ᵥ ψ t) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [diag_negI_omega_pow_apply]
    simp only [neg_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrow]
  ring

/-! ### 2. Weight-Phase Matrices and Filon System Matrices (`Appendix A`, `lines 854–916`) -/

/-- Left (explicit) diagonal weight-phase matrix
$W_{\mathrm{E},j}^s = (\Delta t / 2)^{j+1}\mathrm{diag}(\{e^{\mathrm{i}\hat\omega_k}
b_{\mathrm{E},j}^{[-1,1],s}(\hat\omega_k)\}_{k=1}^N)$ (`lines 856–862`). -/
noncomputable def filonWeightPhaseLeft {N : ℕ} (Δt : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((Δt / 2 : ℂ) ^ (j + 1)) •
    Matrix.diagonal fun k ↦
      Complex.exp (Complex.I * (ω k : ℂ) * (Δt / 2 : ℂ)) *
        Quadrature.filonRefWeightLeft s j (ω k * Δt / 2)

/-- Right (implicit) diagonal weight-phase matrix
$W_{\mathrm{I},j}^s = (\Delta t / 2)^{j+1}\mathrm{diag}(\{e^{-\mathrm{i}\hat\omega_k}
b_{\mathrm{I},j}^{[-1,1],s}(\hat\omega_k)\}_{k=1}^N)$ (`lines 856–862`). -/
noncomputable def filonWeightPhaseRight {N : ℕ} (Δt : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((Δt / 2 : ℂ) ^ (j + 1)) •
    Matrix.diagonal fun k ↦
      Complex.exp (-Complex.I * (ω k : ℂ) * (Δt / 2 : ℂ)) *
        Quadrature.filonRefWeightRight s j (ω k * Δt / 2)

/-- Carrier-absorption identity $B_{\mathrm{E},j}^s(\boldsymbol{\omega}) R(t_0) =
W_{\mathrm{E},j}^s$ on $[t_0, t_0 + \Delta t]$ (`line 857`). -/
theorem filonWeightMatrixLeft_mul_carrierMatrix {N : ℕ} (t₀ Δt : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    filonWeightMatrixLeft t₀ (t₀ + Δt) s j ω * carrierMatrix ω t₀ =
      filonWeightPhaseLeft Δt s j ω := by
  ext a b
  simp only [filonWeightMatrixLeft_def, Quadrature.filonRescaledWeightLeft_def, carrierMatrix_def,
    filonWeightPhaseLeft, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    push_cast
    have hd : ((t₀ : ℂ) + (Δt : ℂ) - (t₀ : ℂ)) / 2 = (Δt : ℂ) / 2 := by ring
    have ha : ω a * ((t₀ + Δt - t₀) / 2) = ω a * Δt / 2 := by ring
    rw [hd, ha,
      show Complex.I * (ω a : ℂ) * (((t₀ : ℂ) + ((t₀ : ℂ) + (Δt : ℂ))) / 2) =
        Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2) + Complex.I * (ω a : ℂ) * (t₀ : ℂ) by ring,
      Complex.exp_add]
    have hexp : Complex.exp (Complex.I * (ω a : ℂ) * (t₀ : ℂ)) *
        Complex.exp (-Complex.I * (ω a : ℂ) * (t₀ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (ω a : ℂ) * (t₀ : ℂ) + -Complex.I * (ω a : ℂ) * (t₀ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc
      ((Δt : ℂ) / 2) ^ (j + 1) *
          (Complex.exp (Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
            Complex.exp (Complex.I * (ω a : ℂ) * (t₀ : ℂ))) *
          Quadrature.filonRefWeightLeft s j (ω a * Δt / 2) *
          Complex.exp (-Complex.I * (ω a : ℂ) * (t₀ : ℂ))
        = ((Δt : ℂ) / 2) ^ (j + 1) *
            (Complex.exp (Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
              Quadrature.filonRefWeightLeft s j (ω a * Δt / 2)) *
            (Complex.exp (Complex.I * (ω a : ℂ) * (t₀ : ℂ)) *
              Complex.exp (-Complex.I * (ω a : ℂ) * (t₀ : ℂ))) := by ring
      _ = ((Δt : ℂ) / 2) ^ (j + 1) *
            (Complex.exp (Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
              Quadrature.filonRefWeightLeft s j (ω a * Δt / 2)) := by
          rw [hexp, mul_one]
  · simp [hab]

/-- Carrier-absorption identity $B_{\mathrm{I},j}^s(\boldsymbol{\omega}) R(t_0 + \Delta t) =
W_{\mathrm{I},j}^s$ on $[t_0, t_0 + \Delta t]$ (`line 857`). -/
theorem filonWeightMatrixRight_mul_carrierMatrix {N : ℕ} (t₀ Δt : ℝ) (s j : ℕ) (ω : Fin N → ℝ) :
    filonWeightMatrixRight t₀ (t₀ + Δt) s j ω * carrierMatrix ω (t₀ + Δt) =
      filonWeightPhaseRight Δt s j ω := by
  ext a b
  simp only [filonWeightMatrixRight_def, Quadrature.filonRescaledWeightRight_def, carrierMatrix_def,
    filonWeightPhaseRight, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    push_cast
    have hd : ((t₀ : ℂ) + (Δt : ℂ) - (t₀ : ℂ)) / 2 = (Δt : ℂ) / 2 := by ring
    have ha : ω a * ((t₀ + Δt - t₀) / 2) = ω a * Δt / 2 := by ring
    rw [hd, ha,
      show Complex.I * (ω a : ℂ) * (((t₀ : ℂ) + ((t₀ : ℂ) + (Δt : ℂ))) / 2) =
        -Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2) +
          Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)) by ring,
      Complex.exp_add]
    have hexp : Complex.exp (Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ))) *
        Complex.exp (-Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)) +
          -Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc
      ((Δt : ℂ) / 2) ^ (j + 1) *
          (Complex.exp (-Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
            Complex.exp (Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)))) *
          Quadrature.filonRefWeightRight s j (ω a * Δt / 2) *
          Complex.exp (-Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)))
        = ((Δt : ℂ) / 2) ^ (j + 1) *
            (Complex.exp (-Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
              Quadrature.filonRefWeightRight s j (ω a * Δt / 2)) *
            (Complex.exp (Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ))) *
              Complex.exp (-Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)))) := by ring
      _ = ((Δt : ℂ) / 2) ^ (j + 1) *
            (Complex.exp (-Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
              Quadrature.filonRefWeightRight s j (ω a * Δt / 2)) := by
          rw [hexp, mul_one]
  · simp [hab]

/-- Explicit (left) Filon system matrix $S_{\mathrm{E}}^s(t_0) = I + \sum_{j=0}^s \sum_{k=0}^j
\binom{j}{k} A^{(j-k)}(t_0) W_{\mathrm{E},j}^s F_k(t_0)$ (`line 871`). -/
noncomputable def filonSysMatrixLeft {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 + ∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (j + 1),
    (j.choose k : ℂ) •
      (iteratedDerivWithin (j - k) A dom t₀ * filonWeightPhaseLeft Δt s j ω *
        envelopeDerivMatrix ω A dom k t₀)

/-- Implicit (right) Filon system matrix $S_{\mathrm{I}}^s(t_1) = I - \sum_{j=0}^s \sum_{k=0}^j
\binom{j}{k} A^{(j-k)}(t_1) W_{\mathrm{I},j}^s F_k(t_1)$ (`line 871`). -/
noncomputable def filonSysMatrixRight {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₁ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 - ∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (j + 1),
    (j.choose k : ℂ) •
      (iteratedDerivWithin (j - k) A dom t₁ * filonWeightPhaseRight Δt s j ω *
        envelopeDerivMatrix ω A dom k t₁)

private lemma sum_triangular_swap {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (j + 1), f j k) =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.Ico i (s + 1), f j (j - i) := by
  have h1 : (∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (j + 1), f j k) =
      ∑ j ∈ Finset.range (s + 1), ∑ i ∈ Finset.range (j + 1), f j (j - i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_range_reflect (fun k ↦ f j k) (j + 1)]
    simp
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ ↦ ⟨p.2, p.1⟩)
    (fun q : Σ _ : ℕ, ℕ ↦ ⟨q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢
    omega

/-- Reordered summation formula (`line 872`):
$S_{\mathrm{E}}^s = I + \sum_{i=0}^s A^{(i)} \sum_{j=i}^s \binom{j}{i}
W_{\mathrm{E},j}^s F_{j-i}$ so each $A^{(i)}$ is applied once. -/
theorem filonSysMatrixLeft_eq_swapped {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    filonSysMatrixLeft Δt s ω A dom t₀ =
      1 + ∑ i ∈ Finset.range (s + 1),
        iteratedDerivWithin i A dom t₀ *
          ∑ j ∈ Finset.Ico i (s + 1),
            (j.choose i : ℂ) •
              (filonWeightPhaseLeft Δt s j ω * envelopeDerivMatrix ω A dom (j - i) t₀) := by
  rw [filonSysMatrixLeft, sum_triangular_swap]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≤ j := (Finset.mem_Ico.mp hj).1
  rw [Nat.sub_sub_self hij, Nat.choose_symm hij, Matrix.mul_smul, Matrix.mul_assoc]

/-- Reordered summation formula (`line 872`):
$S_{\mathrm{I}}^s = I - \sum_{i=0}^s A^{(i)} \sum_{j=i}^s \binom{j}{i}
W_{\mathrm{I},j}^s F_{j-i}$. -/
theorem filonSysMatrixRight_eq_swapped {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₁ : ℝ) :
    filonSysMatrixRight Δt s ω A dom t₁ =
      1 - ∑ i ∈ Finset.range (s + 1),
        iteratedDerivWithin i A dom t₁ *
          ∑ j ∈ Finset.Ico i (s + 1),
            (j.choose i : ℂ) •
              (filonWeightPhaseRight Δt s j ω * envelopeDerivMatrix ω A dom (j - i) t₁) := by
  rw [filonSysMatrixRight, sum_triangular_swap]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≤ j := (Finset.mem_Ico.mp hj).1
  rw [Nat.sub_sub_self hij, Nat.choose_symm hij, Matrix.mul_smul, Matrix.mul_assoc]

/-- Explicit $s = 0$ formula $S_{\mathrm{E}}^0(t_0) = I + A(t_0) W_{\mathrm{E},0}^0$
(`line 876`). -/
theorem filonSysMatrixLeft_zero {N : ℕ} (Δt : ℝ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    filonSysMatrixLeft Δt 0 ω A dom t₀ =
      1 + A t₀ * filonWeightPhaseLeft Δt 0 0 ω := by
  simp [filonSysMatrixLeft]

/-- Explicit $s = 0$ formula $S_{\mathrm{I}}^0(t_1) = I - A(t_1) W_{\mathrm{I},0}^0$
(`line 876`). -/
theorem filonSysMatrixRight_zero {N : ℕ} (Δt : ℝ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₁ : ℝ) :
    filonSysMatrixRight Δt 0 ω A dom t₁ =
      1 - A t₁ * filonWeightPhaseRight Δt 0 0 ω := by
  simp [filonSysMatrixRight]

/-- Explicit $s = 1$ formula
$S_{\mathrm{E}}^1 = I + A W_{\mathrm{E},0}^1 + \dot{A} W_{\mathrm{E},1}^1 +
A W_{\mathrm{E},1}^1 (A - \mathrm{i}\Omega)$ (`lines 877–879`). -/
theorem filonSysMatrixLeft_one {N : ℕ} (Δt : ℝ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    filonSysMatrixLeft Δt 1 ω A dom t₀ =
      1 + (A t₀ * filonWeightPhaseLeft Δt 1 0 ω +
        derivWithin A dom t₀ * filonWeightPhaseLeft Δt 1 1 ω +
        A t₀ * filonWeightPhaseLeft Δt 1 1 ω * (A t₀ - Complex.I • omegaDiagMatrix ω)) := by
  simp only [filonSysMatrixLeft, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_self, Nat.cast_one, one_smul, tsub_self, iteratedDerivWithin_zero,
    envelopeDerivMatrix_zero, mul_one, Nat.choose_zero_right, Nat.sub_zero,
    iteratedDerivWithin_one, envelopeDerivMatrix_one]
  rw [neg_smul]
  ac_rfl

/-- Explicit $s = 2$ formula for $S_{\mathrm{E}}^2$ (`lines 880–885`). -/
theorem filonSysMatrixLeft_two {N : ℕ} (Δt : ℝ) (ω : Fin N → ℝ)
    (A : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    filonSysMatrixLeft Δt 2 ω A dom t₀ =
      1 + (A t₀ * filonWeightPhaseLeft Δt 2 0 ω +
        derivWithin A dom t₀ * filonWeightPhaseLeft Δt 2 1 ω +
        iteratedDerivWithin 2 A dom t₀ * filonWeightPhaseLeft Δt 2 2 ω +
        A t₀ * filonWeightPhaseLeft Δt 2 1 ω * (A t₀ - Complex.I • omegaDiagMatrix ω) +
        (2 : ℂ) • (derivWithin A dom t₀ * filonWeightPhaseLeft Δt 2 2 ω *
          (-Complex.I • omegaDiagMatrix ω + A t₀)) +
        A t₀ * filonWeightPhaseLeft Δt 2 2 ω *
          (-(omegaDiagMatrix ω * omegaDiagMatrix ω) - (2 * Complex.I) • (omegaDiagMatrix ω * A t₀) +
            (derivWithin A dom t₀ + A t₀ * A t₀))) := by
  simp only [filonSysMatrixLeft, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_self, Nat.cast_one, one_smul, tsub_self, iteratedDerivWithin_zero,
    envelopeDerivMatrix_zero, mul_one, Nat.choose_zero_right, Nat.sub_zero,
    iteratedDerivWithin_one, envelopeDerivMatrix_one, Nat.choose_one_right, Nat.cast_ofNat,
    Nat.reduceSub, envelopeDerivMatrix_two]
  rw [neg_smul]
  ac_rfl

/-- Gathered diagonal matrix $G_{\mathrm{E},k,m}^s(t) = \sum_{j=m}^s \binom{j}{m}
c_k^{(j-m)}(t) W_{\mathrm{E},j}^s$ for scalar-controlled Hamiltonians (`line 914`). -/
noncomputable def filonGatherDiagLeft {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (c : ℝ → ℂ) (dom : Set ℝ) (m : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ Finset.Ico m (s + 1),
    (j.choose m : ℂ) • (iteratedDerivWithin (j - m) c dom t • filonWeightPhaseLeft Δt s j ω)

/-- Gathered diagonal matrix $G_{\mathrm{I},k,m}^s(t) = \sum_{j=m}^s \binom{j}{m}
c_k^{(j-m)}(t) W_{\mathrm{I},j}^s$ (`line 914`). -/
noncomputable def filonGatherDiagRight {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (c : ℝ → ℂ) (dom : Set ℝ) (m : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ Finset.Ico m (s + 1),
    (j.choose m : ℂ) • (iteratedDerivWithin (j - m) c dom t • filonWeightPhaseRight Δt s j ω)

/-- Efficient gathered Filon system matrix
$S_{\mathrm{E}}^s = I + \sum_{k=1}^{N_{\mathrm{H}}} A_k \sum_{m=0}^s G_{\mathrm{E},k,m}^s F_m$
(`\eqref{eq:efficient-filon-S-formula}`, `line 912`). -/
noncomputable def filonSysMatrixLeft_efficient {N NH : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A_const : Fin NH → Matrix (Fin N) (Fin N) ℂ) (c : Fin NH → ℝ → ℂ)
    (A_full : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 + ∑ k : Fin NH, A_const k * ∑ m ∈ Finset.range (s + 1),
    filonGatherDiagLeft Δt s ω (c k) dom m t₀ * envelopeDerivMatrix ω A_full dom m t₀

/-- Efficient gathered Filon system matrix
$S_{\mathrm{I}}^s = I - \sum_{k=1}^{N_{\mathrm{H}}} A_k \sum_{m=0}^s G_{\mathrm{I},k,m}^s F_m$
(`\eqref{eq:efficient-filon-S-formula}`, `line 912`). -/
noncomputable def filonSysMatrixRight_efficient {N NH : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (A_const : Fin NH → Matrix (Fin N) (Fin N) ℂ) (c : Fin NH → ℝ → ℂ)
    (A_full : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₁ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 - ∑ k : Fin NH, A_const k * ∑ m ∈ Finset.range (s + 1),
    filonGatherDiagRight Δt s ω (c k) dom m t₁ * envelopeDerivMatrix ω A_full dom m t₁

/-! ### 3. Explicit Formulas for the Controlled Filon Method (`Appendix B`, `lines 919–981`) -/

/-- Controlled Filon left (explicit) weight-phase matrix
$W_{\mathrm{E},j,k,l}^s = (\Delta t / 2)^{j+1}\mathrm{diag}(\{e^{\mathrm{i}\hat\omega_i}
b_{\mathrm{E},j}^{[-1,1],s}((\omega_i + \nu_{k,l})\Delta t / 2)\}_{i=1}^N)$ (`lines 948–953`). -/
noncomputable def controlledFilonWeightPhaseLeft {N : ℕ} (Δt : ℝ) (s j : ℕ)
    (ω : Fin N → ℝ) (ν_kl : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((Δt / 2 : ℂ) ^ (j + 1)) •
    Matrix.diagonal fun i ↦
      Complex.exp (Complex.I * (ω i : ℂ) * (Δt / 2 : ℂ)) *
        Quadrature.filonRefWeightLeft s j ((ω i + ν_kl) * Δt / 2)

/-- Controlled Filon right (implicit) weight-phase matrix
$W_{\mathrm{I},j,k,l}^s = (\Delta t / 2)^{j+1}\mathrm{diag}(\{e^{-\mathrm{i}\hat\omega_i}
b_{\mathrm{I},j}^{[-1,1],s}((\omega_i + \nu_{k,l})\Delta t / 2)\}_{i=1}^N)$ (`lines 948–953`). -/
noncomputable def controlledFilonWeightPhaseRight {N : ℕ} (Δt : ℝ) (s j : ℕ)
    (ω : Fin N → ℝ) (ν_kl : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((Δt / 2 : ℂ) ^ (j + 1)) •
    Matrix.diagonal fun i ↦
      Complex.exp (-Complex.I * (ω i : ℂ) * (Δt / 2 : ℂ)) *
        Quadrature.filonRefWeightRight s j ((ω i + ν_kl) * Δt / 2)

/-- Explicit-side carrier phase factor $\phi_{\mathrm{E},k,l}(t) =
e^{\mathrm{i}\nu_{k,l}(t + \Delta t / 2)}$ (`line 967`). -/
noncomputable def controlledFilonPhaseLeft (Δt ν_kl t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ν_kl : ℂ) * ((t : ℂ) + (Δt : ℂ) / 2))

/-- Implicit-side carrier phase factor $\phi_{\mathrm{I},k,l}(t) =
e^{\mathrm{i}\nu_{k,l}(t - \Delta t / 2)}$ (`line 967`). -/
noncomputable def controlledFilonPhaseRight (Δt ν_kl t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ν_kl : ℂ) * ((t : ℂ) - (Δt : ℂ) / 2))

/-- Carrier-phase absorption identity (`line 956`, explicit side):
$B_{\mathrm{E},j}^s(\tilde{\boldsymbol{\omega}}_{k,l}) R(t_0) =
\phi_{\mathrm{E},k,l}(t_0) W_{\mathrm{E},j,k,l}^s$ on $[t_0, t_0 + \Delta t]$. -/
theorem controlledFilon_weightPhase_identity_left {N : ℕ} (t₀ Δt : ℝ) (s j : ℕ)
    (ω : Fin N → ℝ) (ν_kl : ℝ) :
    filonWeightMatrixLeft t₀ (t₀ + Δt) s j (fun i ↦ ω i + ν_kl) * carrierMatrix ω t₀ =
      controlledFilonPhaseLeft Δt ν_kl t₀ •
        controlledFilonWeightPhaseLeft Δt s j ω ν_kl := by
  ext a b
  simp only [filonWeightMatrixLeft_def, Quadrature.filonRescaledWeightLeft_def, carrierMatrix_def,
    controlledFilonPhaseLeft, controlledFilonWeightPhaseLeft, Matrix.diagonal_mul_diagonal,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    push_cast
    have hd : ((t₀ : ℂ) + (Δt : ℂ) - (t₀ : ℂ)) / 2 = (Δt : ℂ) / 2 := by ring
    have ha : (ω a + ν_kl) * ((t₀ + Δt - t₀) / 2) = (ω a + ν_kl) * Δt / 2 := by ring
    rw [hd, ha,
      show Complex.I * ((ω a : ℂ) + (ν_kl : ℂ)) * (((t₀ : ℂ) + ((t₀ : ℂ) + (Δt : ℂ))) / 2) =
        Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) / 2) +
          Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2) +
          Complex.I * (ω a : ℂ) * (t₀ : ℂ) by ring,
      Complex.exp_add, Complex.exp_add]
    have hexp : Complex.exp (Complex.I * (ω a : ℂ) * (t₀ : ℂ)) *
        Complex.exp (-Complex.I * (ω a : ℂ) * (t₀ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (ω a : ℂ) * (t₀ : ℂ) + -Complex.I * (ω a : ℂ) * (t₀ : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc
      ((Δt : ℂ) / 2) ^ (j + 1) *
          (Complex.exp (Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) / 2)) *
              Complex.exp (Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
              Complex.exp (Complex.I * (ω a : ℂ) * (t₀ : ℂ))) *
          Quadrature.filonRefWeightLeft s j ((ω a + ν_kl) * Δt / 2) *
          Complex.exp (-Complex.I * (ω a : ℂ) * (t₀ : ℂ))
        = Complex.exp (Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) / 2)) *
            (((Δt : ℂ) / 2) ^ (j + 1) *
              (Complex.exp (Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
                Quadrature.filonRefWeightLeft s j ((ω a + ν_kl) * Δt / 2))) *
            (Complex.exp (Complex.I * (ω a : ℂ) * (t₀ : ℂ)) *
              Complex.exp (-Complex.I * (ω a : ℂ) * (t₀ : ℂ))) := by ring
      _ = Complex.exp (Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) / 2)) *
            (((Δt : ℂ) / 2) ^ (j + 1) *
              (Complex.exp (Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
                Quadrature.filonRefWeightLeft s j ((ω a + ν_kl) * Δt / 2))) := by
          rw [hexp, mul_one]
  · simp [hab]

/-- Carrier-phase absorption identity (`line 939`, `line 956`, implicit side):
$B_{\mathrm{I},j}^s(\tilde{\boldsymbol{\omega}}_{k,l}) R(t_0 + \Delta t) =
\phi_{\mathrm{I},k,l}(t_0 + \Delta t) W_{\mathrm{I},j,k,l}^s$. -/
theorem controlledFilon_weightPhase_identity_right {N : ℕ} (t₀ Δt : ℝ) (s j : ℕ)
    (ω : Fin N → ℝ) (ν_kl : ℝ) :
    filonWeightMatrixRight t₀ (t₀ + Δt) s j (fun i ↦ ω i + ν_kl) *
        carrierMatrix ω (t₀ + Δt) =
      controlledFilonPhaseRight Δt ν_kl (t₀ + Δt) •
        controlledFilonWeightPhaseRight Δt s j ω ν_kl := by
  ext a b
  simp only [filonWeightMatrixRight_def, Quadrature.filonRescaledWeightRight_def, carrierMatrix_def,
    controlledFilonPhaseRight, controlledFilonWeightPhaseRight, Matrix.diagonal_mul_diagonal,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    push_cast
    have hd : ((t₀ : ℂ) + (Δt : ℂ) - (t₀ : ℂ)) / 2 = (Δt : ℂ) / 2 := by ring
    have ha : (ω a + ν_kl) * ((t₀ + Δt - t₀) / 2) = (ω a + ν_kl) * Δt / 2 := by ring
    rw [hd, ha,
      show Complex.I * ((ω a : ℂ) + (ν_kl : ℂ)) * (((t₀ : ℂ) + ((t₀ : ℂ) + (Δt : ℂ))) / 2) =
        Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) - (Δt : ℂ) / 2) +
          -Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2) +
          Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)) by ring,
      Complex.exp_add, Complex.exp_add]
    have hexp : Complex.exp (Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ))) *
        Complex.exp (-Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)) +
          -Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc
      ((Δt : ℂ) / 2) ^ (j + 1) *
          (Complex.exp (Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) - (Δt : ℂ) / 2)) *
              Complex.exp (-Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
              Complex.exp (Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)))) *
          Quadrature.filonRefWeightRight s j ((ω a + ν_kl) * Δt / 2) *
          Complex.exp (-Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)))
        = Complex.exp (Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) - (Δt : ℂ) / 2)) *
            (((Δt : ℂ) / 2) ^ (j + 1) *
              (Complex.exp (-Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
                Quadrature.filonRefWeightRight s j ((ω a + ν_kl) * Δt / 2))) *
            (Complex.exp (Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ))) *
              Complex.exp (-Complex.I * (ω a : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)))) := by ring
      _ = Complex.exp (Complex.I * (ν_kl : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) - (Δt : ℂ) / 2)) *
            (((Δt : ℂ) / 2) ^ (j + 1) *
              (Complex.exp (-Complex.I * (ω a : ℂ) * ((Δt : ℂ) / 2)) *
                Quadrature.filonRefWeightRight s j ((ω a + ν_kl) * Δt / 2))) := by
          rw [hexp, mul_one]
  · simp [hab]

/-- Gathered diagonal matrix $G_{\mathrm{E},k,m}^s(t) = \sum_{l=1}^{N_{\mathrm{F},k}}
\phi_{\mathrm{E},k,l}(t) \sum_{j=m}^s \binom{j}{m} \tilde{c}_{k,l}^{(j-m)}(t)
W_{\mathrm{E},j,k,l}^s$ (`\eqref{eq:controlled-filon-G-definition}`, `line 971`). -/
noncomputable def controlledFilonGatherDiagLeft {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (NFk : ℕ) (c_k : Fin NFk → ℝ → ℂ) (ν_k : Fin NFk → ℝ) (dom : Set ℝ) (m : ℕ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ l : Fin NFk,
    controlledFilonPhaseLeft Δt (ν_k l) t •
      ∑ j ∈ Finset.Ico m (s + 1),
        (j.choose m : ℂ) •
          (iteratedDerivWithin (j - m) (c_k l) dom t •
            controlledFilonWeightPhaseLeft Δt s j ω (ν_k l))

/-- Gathered diagonal matrix $G_{\mathrm{I},k,m}^s(t) = \sum_{l=1}^{N_{\mathrm{F},k}}
\phi_{\mathrm{I},k,l}(t) \sum_{j=m}^s \binom{j}{m} \tilde{c}_{k,l}^{(j-m)}(t)
W_{\mathrm{I},j,k,l}^s$ (`\eqref{eq:controlled-filon-G-definition}`, `line 971`). -/
noncomputable def controlledFilonGatherDiagRight {N : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (NFk : ℕ) (c_k : Fin NFk → ℝ → ℂ) (ν_k : Fin NFk → ℝ) (dom : Set ℝ) (m : ℕ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ l : Fin NFk,
    controlledFilonPhaseRight Δt (ν_k l) t •
      ∑ j ∈ Finset.Ico m (s + 1),
        (j.choose m : ℂ) •
          (iteratedDerivWithin (j - m) (c_k l) dom t •
            controlledFilonWeightPhaseRight Δt s j ω (ν_k l))

/-- Efficient explicit Controlled Filon system matrix
$S_{\mathrm{E}}^s(t_0) = I + \sum_{k=1}^{N_{\mathrm{H}}} A_k \sum_{m=0}^s
G_{\mathrm{E},k,m}^s(t_0) F_m(t_0)$ (`\eqref{eq:explicit-controlled-filon-efficient}`,
`line 975`). -/
noncomputable def controlledFilonSysMatrixLeft {N NH : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (A_full : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 + ∑ k : Fin NH, A k * ∑ m ∈ Finset.range (s + 1),
    controlledFilonGatherDiagLeft Δt s ω (NF k) (c k) (ν k) dom m t₀ *
      envelopeDerivMatrix ω A_full dom m t₀

/-- Efficient implicit Controlled Filon system matrix
$S_{\mathrm{I}}^s(t_1) = I - \sum_{k=1}^{N_{\mathrm{H}}} A_k \sum_{m=0}^s
G_{\mathrm{I},k,m}^s(t_1) F_m(t_1)$ (`\eqref{eq:explicit-controlled-filon-efficient}`,
`line 975`). -/
noncomputable def controlledFilonSysMatrixRight {N NH : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (A_full : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₁ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 - ∑ k : Fin NH, A k * ∑ m ∈ Finset.range (s + 1),
    controlledFilonGatherDiagRight Δt s ω (NF k) (c k) (ν k) dom m t₁ *
      envelopeDerivMatrix ω A_full dom m t₁

/-- Equivalence of the gathered Controlled Filon system matrix with the ungathered
carrier-sum representation (`lines 960–975`). -/
theorem controlledFilonSysMatrixLeft_eq_ungathered {N NH : ℕ} (Δt : ℝ) (s : ℕ) (ω : Fin N → ℝ)
    (NF : Fin NH → ℕ) (A : Fin NH → Matrix (Fin N) (Fin N) ℂ)
    (c : (k : Fin NH) → Fin (NF k) → ℝ → ℂ) (ν : (k : Fin NH) → Fin (NF k) → ℝ)
    (A_full : ℝ → Matrix (Fin N) (Fin N) ℂ) (dom : Set ℝ) (t₀ : ℝ) :
    controlledFilonSysMatrixLeft Δt s ω NF A c ν A_full dom t₀ =
      1 + ∑ k : Fin NH, A k * ∑ l : Fin (NF k),
        controlledFilonPhaseLeft Δt (ν k l) t₀ •
          ∑ j ∈ Finset.range (s + 1), ∑ m ∈ Finset.range (j + 1),
            (j.choose m : ℂ) •
              (iteratedDerivWithin (j - m) (c k l) dom t₀ •
                (controlledFilonWeightPhaseLeft Δt s j ω (ν k l) *
                  envelopeDerivMatrix ω A_full dom m t₀)) := by
  rw [controlledFilonSysMatrixLeft]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [controlledFilonGatherDiagLeft, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.smul_sum]
  congr 1
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ ↦ ⟨p.2, p.1⟩)
    (fun q : Σ _ : ℕ, ℕ ↦ ⟨q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢
    omega

end Papers.arxiv_2607_13580
