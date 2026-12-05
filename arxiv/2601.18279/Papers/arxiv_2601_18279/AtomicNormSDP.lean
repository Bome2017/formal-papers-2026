module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiale Tang and Bin Zhu,
"Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors",
arXiv:2601.18279 (v1), https://arxiv.org/abs/2601.18279.
Original paper copyright (c) 2026 Jiale Tang and Bin Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv_2601_18279/README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_18279.CovarianceDecomposition

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# G-Filter Atomic Norm Minimization, SDP Equivalence, and Simulation Hyperparameters

This module formalizes Section 3.1 (the continuous G-filter atomic set and weighted MOV atomic
norm), Section 3.3 (Theorem 2 `\label{thm_AN_noiseless}` semidefinite programming equivalence for
noiseless atomic norm evaluation `\eqref{AN_semidef_program}` and noisy atomic-norm denoising
`\eqref{ANM_noisy}`/`\eqref{noisy_SDP}`), and Section 4 (simulation hyperparameter definitions)
of `arXiv:2601.18279v1`.

## Main declarations

- **G-filter atomic set and MOV atomic norm (`\eqref{atomic_decomp}`, `\eqref{dictionary_MMV}`,
  `\eqref{atomic_norm_mmv}`)**:
  `gFilterAtom`, `gFilterAtom_def`, `gFilterAtom_apply`, `isGFilterAtom`, `isGFilterAtom_def`,
  `isGFilterAtom_iff`, `gFilterAtomicSet`, `gFilterAtomicSet_def`, `mem_gFilterAtomicSet_iff`,
  `gFilterAtomicNorm`, `gFilterAtomicNorm_def`, `gFilterAtomicNorm_nonneg`,
  `gFilterAtomicNorm_zero`, `gFilterAtomicNorm_le_of_decomp`, `gFilterAtomicNorm_smul`,
  `gFilterAtomicNorm_add_le`, `gFilterMatrix_mul_le`.
- **Noiseless and noisy SDP equivalence (`\label{thm_AN_noiseless}`, `\eqref{AN_semidef_program}`,
  `\eqref{ANM_noisy}`, `\eqref{noisy_SDP}`)**:
  `IsNoiselessSDPFeasible`, `isNoiselessSDPFeasible_def`, `isNoiselessSDPFeasible_iff`,
  `noiselessSDPObj`, `noiselessSDPObj_def`, `noiselessSDPOptVal`, `noiselessSDPOptVal_def`,
  `exists_isNoiselessSDPFeasible`, `gFilterAtomicNorm_eq_noiselessSDPOptVal`,
  `gFilterAtomicNorm_eq_noiselessSDPOptVal_of_cisoidSignal`, `noisyANMObj`, `noisyANMObj_def`,
  `noisySDPObj`, `noisySDPObj_def`, `noisySDPObj_eq_add_mul_noiselessSDPObj`,
  `inf_noisyANMObj_eq_inf_noisySDPObj`.
- **Simulation hyperparameter definitions (Section 4)**:
  `fftResolution`, `fftResolution_def`, `fftResolution_pos`, `regParamAlpha`,
  `regParamAlpha_def`, `regParamAlpha_pos`, `regParamBeta`, `regParamBeta_def`,
  `regParamBeta_pos`, `heuristicRegParamLambda`, `heuristicRegParamLambda_def`,
  `heuristicRegParamLambda_pos`, `IsNumericalRankIndex`, `isNumericalRankIndex_def`,
  `isNumericalRankIndex_iff`.

## Source correspondence

Corresponds to `arXiv:2601.18279v1` (`G-filter-MOV-v1.tex`):
- Subsection 3.1 (`\eqref{atomic_decomp}`, `\eqref{dictionary_MMV}`, `\eqref{atomic_norm_mmv}`,
  lines 376–401): `gFilterAtom`, `isGFilterAtom`, `gFilterAtomicSet`, `gFilterAtomicNorm`,
  `gFilterAtomicNorm_nonneg`, `gFilterAtomicNorm_zero`, `gFilterAtomicNorm_le_of_decomp`,
  `gFilterAtomicNorm_smul`, `gFilterAtomicNorm_add_le`, `gFilterMatrix_mul_le`.
- Subsection 3.3 (`\label{thm_AN_noiseless}`, `\eqref{AN_semidef_program}`, `\eqref{ANM_noisy}`,
  `\eqref{noisy_SDP}`, lines 441–481): `IsNoiselessSDPFeasible`, `noiselessSDPObj`,
  `noiselessSDPOptVal`, `exists_isNoiselessSDPFeasible`,
  `gFilterAtomicNorm_eq_noiselessSDPOptVal`,
  `gFilterAtomicNorm_eq_noiselessSDPOptVal_of_cisoidSignal`, `noisyANMObj`, `noisySDPObj`,
  `inf_noisyANMObj_eq_inf_noisySDPObj`.
- Section 4 (`\label{sec_sims}`, `\eqref{lambda_value_in_sims}`, lines 484–512): `fftResolution`,
  `regParamAlpha`, `regParamBeta`, `heuristicRegParamLambda`, `IsNumericalRankIndex`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Topology Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_18279

/-! ### Helper lemmas -/

private lemma norm_toLp_sq_eq_sum_normSq {m : ℕ} (v : Fin m → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin m, Complex.normSq (v i) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖v i‖ ^ 2 = Complex.normSq (v i)
  exact (Complex.normSq_eq_norm_sq (v i)).symm

private lemma norm_toLp_star {m : ℕ} (v : Fin m → ℂ) :
    ‖WithLp.toLp 2 (star v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [norm_toLp_sq_eq_sum_normSq, Pi.star_apply, Complex.star_def, Complex.normSq_conj]

private lemma trace_mul_conjTranspose_re {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) :
    (M * Mᴴ).trace.re = ∑ i : Fin a, ∑ j : Fin b, Complex.normSq (M i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma diagonal_sqrt_mul_conjTranspose_eq {r : ℕ} {ρ : Fin r → ℝ} (hρ : ∀ k, 0 ≤ ρ k) :
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k ↦ (Real.sqrt (ρ k) : ℂ))
    D * Dᴴ = Matrix.diagonal (Complex.ofReal ∘ ρ) := by
  dsimp only
  ext i j
  by_cases hij : i = j
  · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ i)]
  · simp [hij]

private lemma posSemidef_fromBlocks_11 {m n : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    {S : Matrix (Fin n) (Fin m) ℂ} {SigmaMat : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks Z Sᴴ S SigmaMat).PosSemidef) :
    Z.PosSemidef := by
  have hZ_herm : Z.IsHermitian := by
    ext i j
    simpa [Matrix.fromBlocks] using
      congr_fun (congr_fun hM.isHermitian (Sum.inl i)) (Sum.inl j)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hZ_herm fun x ↦ ?_
  have hquad : 0 ≤ star (Sum.elim x 0) ⬝ᵥ (Matrix.fromBlocks Z Sᴴ S SigmaMat *ᵥ Sum.elim x 0) := by
    simpa [Finsupp.sum_fintype, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using
      hM.2 (Finsupp.equivFunOnFinite.symm (Sum.elim x 0))
  have heq : star (Sum.elim x 0) ⬝ᵥ (Matrix.fromBlocks Z Sᴴ S SigmaMat *ᵥ Sum.elim x 0) =
      star x ⬝ᵥ (Z *ᵥ x) := by
    simp [Matrix.fromBlocks, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rwa [heq] at hquad

private lemma posSemidef_fromBlocks_22 {m n : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    {S : Matrix (Fin n) (Fin m) ℂ} {SigmaMat : Matrix (Fin n) (Fin n) ℂ}
    (hM : (Matrix.fromBlocks Z Sᴴ S SigmaMat).PosSemidef) :
    SigmaMat.PosSemidef := by
  have hSigma_herm : SigmaMat.IsHermitian := by
    ext i j
    simpa [Matrix.fromBlocks] using
      congr_fun (congr_fun hM.isHermitian (Sum.inr i)) (Sum.inr j)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hSigma_herm fun x ↦ ?_
  have hquad : 0 ≤ star (Sum.elim 0 x) ⬝ᵥ (Matrix.fromBlocks Z Sᴴ S SigmaMat *ᵥ Sum.elim 0 x) := by
    simpa [Finsupp.sum_fintype, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using
      hM.2 (Finsupp.equivFunOnFinite.symm (Sum.elim 0 x))
  have heq : star (Sum.elim 0 x) ⬝ᵥ (Matrix.fromBlocks Z Sᴴ S SigmaMat *ᵥ Sum.elim 0 x) =
      star x ⬝ᵥ (SigmaMat *ᵥ x) := by
    simp [Matrix.fromBlocks, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rwa [heq] at hquad

private def atomicNormSet {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) : Set ℝ :=
  {v : ℝ | ∃ (q : ℕ) (c : Fin q → ℝ) (θ : Fin q → ℝ) (d : Fin q → Fin L_x → ℂ),
    (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
    (∀ k, c k ≠ 0) ∧
    (∀ k, ‖WithLp.toLp 2 (d k)‖ = 1) ∧
    S = ∑ k : Fin q, (c k : ℂ) • (Matrix.vecMulVec (gFilterFreqVec A b (θ k)) (star (d k))) ∧
    v = ∑ k : Fin q, |c k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖}

private lemma bddBelow_atomicNormSet {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) :
    BddBelow (atomicNormSet A b S) := by
  refine ⟨0, ?_⟩
  rintro v ⟨q, c, θ, d, _, _, _, _, rfl⟩
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)

/-! ### 1. G-filter atomic set and MOV atomic norm (`\eqref{dictionary_MMV}`,
`\eqref{atomic_norm_mmv}`) -/

section GFilterAtomicNorm

/-- Rank-one G-filter atom $\mathcal{G}(e^{i\theta}) = G(e^{i\theta}) \mathbf{d}^* \in
\mathbb{C}^{n \times L_{\mathbf{x}}}$ from `\eqref{dictionary_MMV}` for angular frequency
$\theta \in \mathbb{R}$ and direction vector $\mathbf{d} \in \mathbb{C}^{L_{\mathbf{x}}}$. -/
def gFilterAtom {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (θ : ℝ)
    (d : Fin L_x → ℂ) : Matrix (Fin n) (Fin L_x) ℂ :=
  Matrix.vecMulVec (gFilterFreqVec A b θ) (star d)

/-- Definitional unfolding of `gFilterAtom`. -/
theorem gFilterAtom_def {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (θ : ℝ)
    (d : Fin L_x → ℂ) :
    gFilterAtom A b θ d = Matrix.vecMulVec (gFilterFreqVec A b θ) (star d) := rfl

@[simp, grind =] theorem gFilterAtom_apply {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (θ : ℝ) (d : Fin L_x → ℂ) (i : Fin n) (j : Fin L_x) :
    gFilterAtom A b θ d i j = gFilterFreqVec A b θ i * star (d j) := rfl

/-- Membership predicate for the continuous G-filter atomic set $\mathcal{A}$ in
`\eqref{dictionary_MMV}`: $M = G(e^{i\theta}) \mathbf{d}^*$ for some $\theta \in [0, 2\pi)$ and
unit-norm vector $\mathbf{d} \in \mathbb{C}^{L_{\mathbf{x}}}$ with $\|\mathbf{d}\|_2 = 1$. -/
def isGFilterAtom {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin L_x) ℂ) : Prop :=
  ∃ (θ : ℝ) (d : Fin L_x → ℂ),
    θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ ‖WithLp.toLp 2 d‖ = 1 ∧ M = gFilterAtom A b θ d

/-- Definitional unfolding of `isGFilterAtom`. -/
theorem isGFilterAtom_def {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin L_x) ℂ) :
    isGFilterAtom A b M =
      (∃ (θ : ℝ) (d : Fin L_x → ℂ),
        θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ ‖WithLp.toLp 2 d‖ = 1 ∧ M = gFilterAtom A b θ d) :=
  rfl

@[simp, grind =] theorem isGFilterAtom_iff {n L_x : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} {M : Matrix (Fin n) (Fin L_x) ℂ} :
    isGFilterAtom A b M ↔
      ∃ (θ : ℝ) (d : Fin L_x → ℂ),
        θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ ‖WithLp.toLp 2 d‖ = 1 ∧ M = gFilterAtom A b θ d :=
  Iff.rfl

/-- The G-filter atomic set $\mathcal{A} = \{ G(e^{i\theta}) \mathbf{d}^* : \theta \in [0, 2\pi),
\|\mathbf{d}\|_2 = 1 \}$ from `\eqref{dictionary_MMV}`. -/
def gFilterAtomicSet {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    Set (Matrix (Fin n) (Fin L_x) ℂ) :=
  {M | isGFilterAtom A b M}

/-- Definitional unfolding of `gFilterAtomicSet`. -/
theorem gFilterAtomicSet_def {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    (gFilterAtomicSet A b : Set (Matrix (Fin n) (Fin L_x) ℂ)) = {M | isGFilterAtom A b M} := rfl

@[simp, grind =] theorem mem_gFilterAtomicSet_iff {n L_x : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} {M : Matrix (Fin n) (Fin L_x) ℂ} :
    M ∈ gFilterAtomicSet A b ↔ isGFilterAtom A b M := Iff.rfl

/-- Weighted G-filter atomic norm $\|\tilde{S}\|_{\mathcal{A}}$ from `\eqref{atomic_norm_mmv}`
for a matrix $\tilde{S} \in \mathbb{C}^{n \times L_{\mathbf{x}}}$. -/
def gFilterAtomicNorm {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) : ℝ :=
  sInf {v : ℝ | ∃ (q : ℕ) (c : Fin q → ℝ) (θ : Fin q → ℝ) (d : Fin q → Fin L_x → ℂ),
    (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
    (∀ k, c k ≠ 0) ∧
    (∀ k, ‖WithLp.toLp 2 (d k)‖ = 1) ∧
    S = ∑ k : Fin q, (c k : ℂ) • gFilterAtom A b (θ k) (d k) ∧
    v = ∑ k : Fin q, |c k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖}

/-- Definitional unfolding of `gFilterAtomicNorm`. -/
theorem gFilterAtomicNorm_def {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) :
    gFilterAtomicNorm A b S =
      sInf {v : ℝ | ∃ (q : ℕ) (c : Fin q → ℝ) (θ : Fin q → ℝ) (d : Fin q → Fin L_x → ℂ),
        (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        (∀ k, c k ≠ 0) ∧
        (∀ k, ‖WithLp.toLp 2 (d k)‖ = 1) ∧
        S = ∑ k : Fin q, (c k : ℂ) • gFilterAtom A b (θ k) (d k) ∧
        v = ∑ k : Fin q, |c k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖} := rfl

private lemma gFilterAtomicNorm_eq_sInf_atomicNormSet {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (S : Matrix (Fin n) (Fin L_x) ℂ) :
    gFilterAtomicNorm A b S = sInf (atomicNormSet A b S) := rfl

/-- Nonnegativity $0 \le \|\tilde{S}\|_{\mathcal{A}}$ of the G-filter atomic norm. -/
theorem gFilterAtomicNorm_nonneg {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) :
    0 ≤ gFilterAtomicNorm A b S :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hv⟩ ↦
    hv ▸ Finset.sum_nonneg fun _k _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Upper bound on $\|\tilde{S}\|_{\mathcal{A}}$ from any finite atomic combination (even when
some coefficients vanish). -/
theorem gFilterAtomicNorm_le_of_decomp {n L_x q : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) {S : Matrix (Fin n) (Fin L_x) ℂ} {c : Fin q → ℝ} {θ : Fin q → ℝ}
    {d : Fin q → Fin L_x → ℂ} (hθ : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hd : ∀ k, ‖WithLp.toLp 2 (d k)‖ = 1)
    (hS : S = ∑ k : Fin q, (c k : ℂ) • gFilterAtom A b (θ k) (d k)) :
    gFilterAtomicNorm A b S ≤
      ∑ k : Fin q, |c k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ := by
  classical
  let s : Finset (Fin q) := Finset.univ.filter fun k ↦ c k ≠ 0
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let c' : Fin s.card → ℝ := fun i ↦ c (e i).1
  let θ' : Fin s.card → ℝ := fun i ↦ θ (e i).1
  let d' : Fin s.card → Fin L_x → ℂ := fun i ↦ d (e i).1
  have hmem :
      (∑ k : Fin q, |c k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖) ∈ atomicNormSet A b S := by
    refine ⟨s.card, c', θ', d', fun i ↦ hθ (e i).1,
      fun i ↦ (Finset.mem_filter.mp (e i).2).2, fun i ↦ hd (e i).1, ?_, ?_⟩
    · rw [hS, ← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk ↦ by
        have hc0 : c k = 0 := Classical.not_not.mp fun hne ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        simp [hc0])]
      rw [← Finset.sum_coe_sort s]
      exact (Equiv.sum_comp e fun x : s ↦
        (c x.1 : ℂ) • gFilterAtom A b (θ x.1) (d x.1)).symm
    · rw [← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk ↦ by
        have hc0 : c k = 0 := Classical.not_not.mp fun hne ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        simp [hc0])]
      rw [← Finset.sum_coe_sort s]
      exact (Equiv.sum_comp e fun x : s ↦
        |c x.1| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ x.1))‖).symm
  rw [gFilterAtomicNorm_eq_sInf_atomicNormSet]
  exact csInf_le (bddBelow_atomicNormSet A b S) hmem

/-- Vanishing of the G-filter atomic norm at the zero matrix: $\|0\|_{\mathcal{A}} = 0$. -/
@[simp] theorem gFilterAtomicNorm_zero {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    gFilterAtomicNorm A b (0 : Matrix (Fin n) (Fin L_x) ℂ) = 0 := by
  refine le_antisymm ?_ (gFilterAtomicNorm_nonneg A b 0)
  rw [gFilterAtomicNorm_eq_sInf_atomicNormSet]
  exact csInf_le (bddBelow_atomicNormSet A b 0)
    ⟨0, ![], ![], ![], fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp, by simp⟩

/-- Real homogeneity $\|\alpha \tilde{S}\|_{\mathcal{A}} = |\alpha| \|\tilde{S}\|_{\mathcal{A}}$
for $\alpha \in \mathbb{R}$. -/
theorem gFilterAtomicNorm_smul {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (α : ℝ) (S : Matrix (Fin n) (Fin L_x) ℂ) :
    gFilterAtomicNorm A b ((α : ℂ) • S) = |α| * gFilterAtomicNorm A b S := by
  by_cases hα : α = 0
  · subst hα; simp
  · have habs_pos : 0 < |α| := abs_pos.mpr hα
    have hmap_fwd : ∀ v ∈ atomicNormSet A b S, |α| * v ∈ atomicNormSet A b ((α : ℂ) • S) := by
      rintro v ⟨q, c, θ, d, hθ, hc, hd, hS, rfl⟩
      refine ⟨q, fun k ↦ α * c k, θ, d, hθ, fun k ↦ mul_ne_zero hα (hc k), hd, ?_, ?_⟩
      · rw [hS, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.ofReal_mul, mul_smul]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, mul_assoc]
    have hmap_bwd : ∀ v' ∈ atomicNormSet A b ((α : ℂ) • S),
        |α|⁻¹ * v' ∈ atomicNormSet A b S := by
      rintro v' ⟨q, c', θ, d, hθ, hc', hd, hS', rfl⟩
      refine ⟨q, fun k ↦ α⁻¹ * c' k, θ, d, hθ, fun k ↦ mul_ne_zero (inv_ne_zero hα) (hc' k),
        hd, ?_, ?_⟩
      · have hinv : S = ((α⁻¹ : ℝ) : ℂ) • ((α : ℂ) • S) := by
          rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hα, Complex.ofReal_one, one_smul]
        rw [hinv, hS', Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.ofReal_mul, mul_smul]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_inv, mul_assoc]
    rw [gFilterAtomicNorm_eq_sInf_atomicNormSet, gFilterAtomicNorm_eq_sInf_atomicNormSet]
    by_cases hne : (atomicNormSet A b S).Nonempty
    · have hne' : (atomicNormSet A b ((α : ℂ) • S)).Nonempty :=
        let ⟨v, hv⟩ := hne; ⟨|α| * v, hmap_fwd v hv⟩
      refine le_antisymm ?_ ?_
      · refine (div_le_iff₀' habs_pos).mp (le_csInf hne fun v hv ↦ ?_)
        exact (div_le_iff₀' habs_pos).mpr
          (csInf_le (bddBelow_atomicNormSet A b ((α : ℂ) • S)) (hmap_fwd v hv))
      · refine le_csInf hne' fun v' hv' ↦ ?_
        have hle := csInf_le (bddBelow_atomicNormSet A b S) (hmap_bwd v' hv')
        calc |α| * sInf (atomicNormSet A b S)
            ≤ |α| * (|α|⁻¹ * v') := mul_le_mul_of_nonneg_left hle habs_pos.le
          _ = v' := by rw [← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul]
    · have hemp : atomicNormSet A b S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hemp' : atomicNormSet A b ((α : ℂ) • S) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp fun ⟨v', hv'⟩ ↦ hne ⟨|α|⁻¹ * v', hmap_bwd v' hv'⟩
      change sInf (atomicNormSet A b ((α : ℂ) • S)) = |α| * sInf (atomicNormSet A b S)
      rw [hemp, hemp', Real.sInf_empty, mul_zero]

private lemma nonempty_atomicNormSet {n L_x : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (S : Matrix (Fin n) (Fin L_x) ℂ) :
    (atomicNormSet A b S).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, ![], ![], ![], fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, Subsingleton.elim _ _, by simp⟩
  · rcases Nat.eq_zero_or_pos L_x with rfl | hLx
    · exact ⟨0, 0, ![], ![], ![], fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k, Subsingleton.elim _ _, by simp⟩
    · let θ : Fin n → ℝ := fun k ↦ (k.1 : ℝ) * (Real.pi / (n : ℝ))
      have hθ_mem : ∀ k : Fin n, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun k ↦ by
        refine ⟨by positivity, ?_⟩
        have hk_lt : (k.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        calc (k.1 : ℝ) * (Real.pi / (n : ℝ))
            < (n : ℝ) * (Real.pi / (n : ℝ)) :=
              mul_lt_mul_of_pos_right hk_lt (div_pos Real.pi_pos hn_pos)
          _ = Real.pi := mul_div_cancel₀ Real.pi hn_pos.ne'
          _ < 2 * Real.pi := by linarith [Real.pi_pos]
      have hθ_inj : Function.Injective θ := fun k₁ k₂ heq ↦ by
        have hpi_ne : Real.pi / (n : ℝ) ≠ 0 :=
          div_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
        exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hpi_ne heq))
      have hG_unit : IsUnit (gFilterMatrix A b θ) := isUnit_gFilterMatrix hG hθ_inj hθ_mem
      have hG_det : IsUnit (gFilterMatrix A b θ).det := (isUnit_iff_isUnit_det _).mp hG_unit
      let C : Matrix (Fin n) (Fin L_x) ℂ := (gFilterMatrix A b θ)⁻¹ * S
      have hGC : gFilterMatrix A b θ * C = S := by
        dsimp [C]; rw [← Matrix.mul_assoc, mul_nonsing_inv _ hG_det, Matrix.one_mul]
      let d₀ : Fin L_x → ℂ := Pi.single ⟨0, hLx⟩ 1
      have hd₀ : ‖WithLp.toLp 2 d₀‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [norm_toLp_sq_eq_sum_normSq, one_pow,
          Finset.sum_eq_single ⟨0, hLx⟩ (fun j _ hj ↦ by simp [d₀, hj])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [d₀]
      let c : Fin n → ℝ := fun k ↦ ‖WithLp.toLp 2 (C k)‖
      let d : Fin n → Fin L_x → ℂ := fun k ↦
        if c k = 0 then d₀ else ((c k)⁻¹ : ℂ) • star (C k)
      have hd : ∀ k : Fin n, ‖WithLp.toLp 2 (d k)‖ = 1 := fun k ↦ by
        dsimp [d]
        split_ifs with hck
        · exact hd₀
        · have hck_pos : 0 < c k := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hck)
          change ‖((c k)⁻¹ : ℂ) • WithLp.toLp 2 (star (C k))‖ = 1
          rw [norm_smul, norm_toLp_star, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hck_pos.le, inv_mul_cancel₀ hck]
      have hdecomp : S = ∑ k : Fin n, (c k : ℂ) • gFilterAtom A b (θ k) (d k) := by
        rw [← hGC]
        ext i j
        simp only [Matrix.mul_apply, gFilterMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
          gFilterAtom_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [d]
        split_ifs with hck
        · have hCk0 : C k = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hck)
          simp [c, hck, hCk0]
        · have hck_c : (c k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hck
          simp only [Pi.smul_apply, Pi.star_apply, RCLike.star_def, smul_eq_mul, map_mul,
            map_inv₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
          rw [mul_left_comm (gFilterFreqVec A b (θ k) i), ← mul_assoc,
            mul_inv_cancel₀ hck_c, one_mul]
      classical
      let s : Finset (Fin n) := Finset.univ.filter fun k ↦ c k ≠ 0
      let e : Fin s.card ≃ s := (Finset.equivFin s).symm
      refine ⟨∑ k : Fin n, |c k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖,
        s.card, fun i ↦ c (e i).1, fun i ↦ θ (e i).1, fun i ↦ d (e i).1,
        fun i ↦ hθ_mem (e i).1, fun i ↦ (Finset.mem_filter.mp (e i).2).2,
        fun i ↦ hd (e i).1, ?_, ?_⟩
      · rw [hdecomp, ← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk ↦ by
          have hc0 : c k = 0 := Classical.not_not.mp fun hne ↦
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          simp [hc0]), ← Finset.sum_coe_sort s]
        exact (Equiv.sum_comp e fun x : s ↦
          (c x.1 : ℂ) • gFilterAtom A b (θ x.1) (d x.1)).symm
      · rw [← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk ↦ by
          have hc0 : c k = 0 := Classical.not_not.mp fun hne ↦
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          simp [hc0]), ← Finset.sum_coe_sort s]
        exact (Equiv.sum_comp e fun x : s ↦
          |c x.1| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ x.1))‖).symm

/-- Triangle inequality $\|\tilde{S}_1 + \tilde{S}_2\|_{\mathcal{A}} \le
\|\tilde{S}_1\|_{\mathcal{A}} + \|\tilde{S}_2\|_{\mathcal{A}}$ for the G-filter atomic norm. -/
theorem gFilterAtomicNorm_add_le {n L_x : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (S₁ S₂ : Matrix (Fin n) (Fin L_x) ℂ) :
    gFilterAtomicNorm A b (S₁ + S₂) ≤ gFilterAtomicNorm A b S₁ + gFilterAtomicNorm A b S₂ := by
  rw [gFilterAtomicNorm_eq_sInf_atomicNormSet, gFilterAtomicNorm_eq_sInf_atomicNormSet,
    gFilterAtomicNorm_eq_sInf_atomicNormSet]
  have hne₁ : (atomicNormSet A b S₁).Nonempty := nonempty_atomicNormSet hG S₁
  have hne₂ : (atomicNormSet A b S₂).Nonempty := nonempty_atomicNormSet hG S₂
  have hadd : ∀ v₁ ∈ atomicNormSet A b S₁, ∀ v₂ ∈ atomicNormSet A b S₂,
      sInf (atomicNormSet A b (S₁ + S₂)) ≤ v₁ + v₂ := by
    rintro v₁ ⟨q₁, c₁, θ₁, d₁, hθ₁, hc₁, hd₁, hS₁, rfl⟩
      v₂ ⟨q₂, c₂, θ₂, d₂, hθ₂, hc₂, hd₂, hS₂, rfl⟩
    have hmem : (∑ k : Fin q₁, |c₁ k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ₁ k))‖) +
        (∑ k : Fin q₂, |c₂ k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ₂ k))‖) ∈
          atomicNormSet A b (S₁ + S₂) := by
      refine ⟨q₁ + q₂, Fin.append c₁ c₂, Fin.append θ₁ θ₂, Fin.append d₁ d₂,
        fun k ↦ Fin.addCases (fun i ↦ by simpa using hθ₁ i) (fun j ↦ by simpa using hθ₂ j) k,
        fun k ↦ Fin.addCases (fun i ↦ by simpa using hc₁ i) (fun j ↦ by simpa using hc₂ j) k,
        fun k ↦ Fin.addCases (fun i ↦ by simpa using hd₁ i) (fun j ↦ by simpa using hd₂ j) k,
        ?_, ?_⟩
      · rw [Fin.sum_univ_add, hS₁, hS₂]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp
      · rw [Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp
    exact csInf_le (bddBelow_atomicNormSet A b (S₁ + S₂)) hmem
  have h1 : ∀ v₁ ∈ atomicNormSet A b S₁,
      sInf (atomicNormSet A b (S₁ + S₂)) - v₁ ≤ sInf (atomicNormSet A b S₂) := fun v₁ hv₁ ↦
    le_csInf hne₂ fun v₂ hv₂ ↦ sub_le_iff_le_add'.mpr (hadd v₁ hv₁ v₂ hv₂)
  have h2 : sInf (atomicNormSet A b (S₁ + S₂)) - sInf (atomicNormSet A b S₂) ≤
      sInf (atomicNormSet A b S₁) :=
    le_csInf hne₁ fun v₁ hv₁ ↦ sub_le_comm.mp (h1 v₁ hv₁)
  linarith

/-- Row-normalization atomic norm bound (`\eqref{atomic_decomp}`): if
$\tilde{S} = \mathbf{G}(\boldsymbol{\theta}) C$ with $\theta_k \in [0, 2\pi)$, then
$\|\tilde{S}\|_{\mathcal{A}} \le \sum_{k=1}^m \|C_{k,\cdot}\|_2 \|G(e^{i\theta_k})\|_2$. -/
theorem gFilterMatrix_mul_le {n m L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    {θ : Fin m → ℝ} (hθ : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (C : Matrix (Fin m) (Fin L_x) ℂ) :
    gFilterAtomicNorm A b (gFilterMatrix A b θ * C) ≤
      ∑ k : Fin m, ‖WithLp.toLp 2 (C k)‖ * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ := by
  rcases Nat.eq_zero_or_pos L_x with rfl | hLx
  · have hzero : gFilterMatrix A b θ * C = 0 := Subsingleton.elim _ _
    rw [hzero, gFilterAtomicNorm_zero]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · let d₀ : Fin L_x → ℂ := Pi.single ⟨0, hLx⟩ 1
    have hd₀ : ‖WithLp.toLp 2 d₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_toLp_sq_eq_sum_normSq, one_pow,
        Finset.sum_eq_single ⟨0, hLx⟩ (fun j _ hj ↦ by simp [d₀, hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [d₀]
    let c : Fin m → ℝ := fun k ↦ ‖WithLp.toLp 2 (C k)‖
    let d : Fin m → Fin L_x → ℂ := fun k ↦
      if c k = 0 then d₀ else ((c k)⁻¹ : ℂ) • star (C k)
    have hd : ∀ k : Fin m, ‖WithLp.toLp 2 (d k)‖ = 1 := fun k ↦ by
      dsimp [d]
      split_ifs with hck
      · exact hd₀
      · have hck_pos : 0 < c k := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hck)
        change ‖((c k)⁻¹ : ℂ) • WithLp.toLp 2 (star (C k))‖ = 1
        rw [norm_smul, norm_toLp_star, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hck_pos.le, inv_mul_cancel₀ hck]
    have hdecomp : gFilterMatrix A b θ * C =
        ∑ k : Fin m, (c k : ℂ) • gFilterAtom A b (θ k) (d k) := by
      ext i j
      simp only [Matrix.mul_apply, gFilterMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        gFilterAtom_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [d]
      split_ifs with hck
      · have hCk0 : C k = 0 := by
          have hlp : WithLp.toLp 2 (C k) = 0 := norm_eq_zero.mp hck
          exact congrArg WithLp.ofLp hlp
        simp [c, hck, hCk0]
      · have hck_c : (c k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hck
        simp only [Pi.smul_apply, Pi.star_apply, RCLike.star_def, smul_eq_mul, map_mul,
          map_inv₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [mul_left_comm (gFilterFreqVec A b (θ k) i), ← mul_assoc,
          mul_inv_cancel₀ hck_c, one_mul]
    have hle := gFilterAtomicNorm_le_of_decomp A b hθ hd hdecomp
    refine hle.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [abs_of_nonneg (norm_nonneg _)]

end GFilterAtomicNorm

/-! ### 2. Noiseless and noisy SDP equivalence (`\label{thm_AN_noiseless}`,
`\eqref{AN_semidef_program}`, `\eqref{ANM_noisy}`, `\eqref{noisy_SDP}`) -/

section AtomicNormSDP

/-- Feasibility predicate for the noiseless G-filter atomic-norm semidefinite program
`\eqref{AN_semidef_program}`: $Z \in \mathcal{H}_{L_{\mathbf{x}}}$, $\Sigma \in \mathcal{H}_n$,
$\begin{bmatrix} Z & \tilde{S}^* \\ \tilde{S} & \Sigma \end{bmatrix} \succeq 0$, and
$(I - \Pi_{\mathbf{b}})(\Sigma - A \Sigma A^*)(I - \Pi_{\mathbf{b}}) = 0$. -/
def IsNoiselessSDPFeasible {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) (Z : Matrix (Fin L_x) (Fin L_x) ℂ)
    (SigmaMat : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Z.IsHermitian ∧ SigmaMat.IsHermitian ∧
    (Matrix.fromBlocks Z Sᴴ S SigmaMat).PosSemidef ∧
    IsGFilterCovarianceSubspace A b SigmaMat

/-- Definitional unfolding of `IsNoiselessSDPFeasible`. -/
theorem isNoiselessSDPFeasible_def {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) (Z : Matrix (Fin L_x) (Fin L_x) ℂ)
    (SigmaMat : Matrix (Fin n) (Fin n) ℂ) :
    IsNoiselessSDPFeasible A b S Z SigmaMat =
      (Z.IsHermitian ∧ SigmaMat.IsHermitian ∧
        (Matrix.fromBlocks Z Sᴴ S SigmaMat).PosSemidef ∧
        IsGFilterCovarianceSubspace A b SigmaMat) := rfl

@[simp, grind =] theorem isNoiselessSDPFeasible_iff {n L_x : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} {S : Matrix (Fin n) (Fin L_x) ℂ} {Z : Matrix (Fin L_x) (Fin L_x) ℂ}
    {SigmaMat : Matrix (Fin n) (Fin n) ℂ} :
    IsNoiselessSDPFeasible A b S Z SigmaMat ↔
      Z.IsHermitian ∧ SigmaMat.IsHermitian ∧
        (Matrix.fromBlocks Z Sᴴ S SigmaMat).PosSemidef ∧
        IsGFilterCovarianceSubspace A b SigmaMat := Iff.rfl

/-- Objective function $\frac{1}{2} (\mathrm{tr}(Z) + \mathrm{tr}(\Sigma))$ of the noiseless
semidefinite program `\eqref{AN_semidef_program}`. -/
def noiselessSDPObj {n L_x : ℕ} (Z : Matrix (Fin L_x) (Fin L_x) ℂ)
    (SigmaMat : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (Z.trace.re + SigmaMat.trace.re)

/-- Definitional unfolding of `noiselessSDPObj`. -/
theorem noiselessSDPObj_def {n L_x : ℕ} (Z : Matrix (Fin L_x) (Fin L_x) ℂ)
    (SigmaMat : Matrix (Fin n) (Fin n) ℂ) :
    noiselessSDPObj Z SigmaMat = (1 / 2 : ℝ) * (Z.trace.re + SigmaMat.trace.re) := rfl

/-- Optimal value $p$ of the noiseless semidefinite program `\eqref{AN_semidef_program}`. -/
def noiselessSDPOptVal {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) : ℝ :=
  sInf {v : ℝ | ∃ (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
    IsNoiselessSDPFeasible A b S Z SigmaMat ∧ v = noiselessSDPObj Z SigmaMat}

/-- Definitional unfolding of `noiselessSDPOptVal`. -/
theorem noiselessSDPOptVal_def {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (S : Matrix (Fin n) (Fin L_x) ℂ) :
    noiselessSDPOptVal A b S =
      sInf {v : ℝ | ∃ (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
        IsNoiselessSDPFeasible A b S Z SigmaMat ∧ v = noiselessSDPObj Z SigmaMat} := rfl

private lemma exists_sdp_witness_of_decomp {n L_x q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    {S : Matrix (Fin n) (Fin L_x) ℂ} {c : Fin q → ℝ} {θ : Fin q → ℝ}
    {d : Fin q → Fin L_x → ℂ} (hθ : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hd : ∀ k, ‖WithLp.toLp 2 (d k)‖ = 1)
    (hS : S = ∑ k : Fin q, (c k : ℂ) • gFilterAtom A b (θ k) (d k)) :
    ∃ (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
      IsNoiselessSDPFeasible A b S Z SigmaMat ∧
        noiselessSDPObj Z SigmaMat =
          ∑ k : Fin q, |c k| * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, ⟨isHermitian_zero, isHermitian_zero, ?_, isHermitian_zero, by simp⟩, ?_⟩
    · have h0 : Matrix.fromBlocks (0 : Matrix (Fin L_x) (Fin L_x) ℂ) Sᴴ S
          (0 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Subsingleton.elim S 0]
      rw [h0]; exact PosSemidef.zero
    · simp only [noiselessSDPObj_def, trace_zero, Complex.zero_re, add_zero, mul_zero]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hg0 : WithLp.toLp 2 (gFilterFreqVec A b (θ k)) = 0 := Subsingleton.elim _ _
      simp [hg0]
  · have : NeZero n := ⟨hn.ne'⟩
    let g_norm : Fin q → ℝ := fun k ↦ ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖
    have hg_pos : ∀ k : Fin q, 0 < g_norm k := fun k ↦ hG.norm_toLp_gFilterFreqVec_pos (θ k)
    let α : Fin q → ℝ := fun k ↦ |c k| * g_norm k
    have hα_nn : ∀ k : Fin q, 0 ≤ α k := fun k ↦ mul_nonneg (abs_nonneg _) (hg_pos k).le
    let ρ : Fin q → ℝ := fun k ↦ α k / g_norm k ^ 2
    have hρ_nn : ∀ k : Fin q, 0 ≤ ρ k := fun k ↦ div_nonneg (hα_nn k) (sq_nonneg _)
    let sgn : Fin q → ℝ := fun k ↦ if 0 ≤ c k then 1 else -1
    have hsgn_sq : ∀ k : Fin q, sgn k ^ 2 = 1 := fun k ↦ by
      dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : ∀ k : Fin q, sgn k * |c k| = c k := fun k ↦ by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
    let W : Matrix (Fin L_x) (Fin q) ℂ :=
      Matrix.of fun j k ↦ ((Real.sqrt (α k) * sgn k : ℝ) : ℂ) * d k j
    let Ψ : Matrix (Fin n) (Fin q) ℂ :=
      Matrix.of fun i k ↦ gFilterFreqVec A b (θ k) i * ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ)
    have hΨW : Ψ * Wᴴ = S := by
      rw [hS]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, gFilterAtom_apply, smul_eq_mul, star_mul', Complex.star_def,
        Complex.conj_ofReal, Ψ, W]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoeff : ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ) *
          ((Real.sqrt (α k) * sgn k : ℝ) : ℂ) = (c k : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        calc (Real.sqrt (α k) / g_norm k) * (Real.sqrt (α k) * sgn k)
            = ((Real.sqrt (α k) * Real.sqrt (α k)) * sgn k) / g_norm k := by ring
          _ = (α k * sgn k) / g_norm k := by rw [Real.mul_self_sqrt (hα_nn k)]
          _ = ((sgn k * |c k|) * g_norm k) / g_norm k := by dsimp [α]; ring
          _ = c k := by rw [hsgn_mul k, mul_div_cancel_right₀ _ (hg_pos k).ne']
      calc (gFilterFreqVec A b (θ k) i * ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ)) *
              (((Real.sqrt (α k) * sgn k : ℝ) : ℂ) * starRingEnd ℂ (d k j))
          = (((Real.sqrt (α k) / g_norm k : ℝ) : ℂ) * ((Real.sqrt (α k) * sgn k : ℝ) : ℂ)) *
              (gFilterFreqVec A b (θ k) i * starRingEnd ℂ (d k j)) := by ring
        _ = (c k : ℂ) * (gFilterFreqVec A b (θ k) i * starRingEnd ℂ (d k j)) := by rw [hcoeff]
    have hΨΨ : Ψ * Ψᴴ =
        gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) * (gFilterMatrix A b θ)ᴴ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, gFilterMatrix_apply, Function.comp_apply, Ψ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk])
        (fun h ↦ False.elim (h (Finset.mem_univ k)))]
      simp only [ite_true, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ) *
          ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ) = (ρ k : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        dsimp [ρ]
        rw [div_mul_div_comm, Real.mul_self_sqrt (hα_nn k), sq]
      calc (gFilterFreqVec A b (θ k) i * ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ)) *
              (starRingEnd ℂ (gFilterFreqVec A b (θ k) j) *
                ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ))
          = gFilterFreqVec A b (θ k) i *
              (((Real.sqrt (α k) / g_norm k : ℝ) : ℂ) *
                ((Real.sqrt (α k) / g_norm k : ℝ) : ℂ)) *
              starRingEnd ℂ (gFilterFreqVec A b (θ k) j) := by ring
        _ = gFilterFreqVec A b (θ k) i * (ρ k : ℂ) *
              starRingEnd ℂ (gFilterFreqVec A b (θ k) j) := by rw [hsq]
    have hSigma_sub : IsGFilterCovarianceSubspace A b (Ψ * Ψᴴ) := by
      rw [hΨΨ, ← gFilterCovarianceOp_sum_dirac A b hρ_nn hθ]
      have : MeasureTheory.IsFiniteMeasure
          (∑ k : Fin q, ENNReal.ofReal (2 * Real.pi * ρ k) • MeasureTheory.Measure.dirac (θ k)) :=
        ⟨by simp [ENNReal.sum_lt_top]⟩
      exact isGFilterCovarianceSubspace_gFilterCovarianceOp hG.isComplexSchurStable b _
    have hblocks : (Matrix.fromBlocks (W * Wᴴ) Sᴴ S (Ψ * Ψᴴ)).PosSemidef := by
      rw [← hΨW]
      exact posSemidef_fromBlocks_mul_conjTranspose W Ψ
    have hW_tr : (W * Wᴴ).trace.re = ∑ k : Fin q, α k := by
      rw [trace_mul_conjTranspose_re, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hd_sum : ∑ j : Fin L_x, Complex.normSq (d k j) = 1 := by
        rw [← norm_toLp_sq_eq_sum_normSq, hd k, one_pow]
      have hterm : ∀ j : Fin L_x, Complex.normSq (W j k) = α k * Complex.normSq (d k j) := by
        intro j
        dsimp [W]
        rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, mul_pow,
          Real.sq_sqrt (hα_nn k), hsgn_sq k, mul_one]
      simp_rw [hterm, ← Finset.mul_sum, hd_sum, mul_one]
    have hΨ_tr : (Ψ * Ψᴴ).trace.re = ∑ k : Fin q, α k := by
      rw [trace_mul_conjTranspose_re, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hg_sum : ∑ i : Fin n, Complex.normSq (gFilterFreqVec A b (θ k) i) = g_norm k ^ 2 := by
        rw [← norm_toLp_sq_eq_sum_normSq]
      have hterm : ∀ i : Fin n, Complex.normSq (Ψ i k) =
          (α k / g_norm k ^ 2) * Complex.normSq (gFilterFreqVec A b (θ k) i) := by
        intro i
        dsimp [Ψ]
        rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, div_pow,
          Real.sq_sqrt (hα_nn k), mul_comm]
      simp_rw [hterm, ← Finset.mul_sum, hg_sum, div_mul_cancel₀ _ (pow_ne_zero 2 (hg_pos k).ne')]
    refine ⟨W * Wᴴ, Ψ * Ψᴴ,
      ⟨isHermitian_mul_conjTranspose_self W, isHermitian_mul_conjTranspose_self Ψ,
        hblocks, hSigma_sub⟩,
      ?_⟩
    rw [noiselessSDPObj_def, hW_tr, hΨ_tr]
    dsimp [α, g_norm]
    ring

/-- Existence of a feasible point $(Z, \Sigma)$ for the noiseless SDP `\eqref{AN_semidef_program}`
for every matrix $\tilde{S} \in \mathbb{C}^{n \times L_{\mathbf{x}}}$ when $(A, \mathbf{b})$ is
a G-filter. -/
theorem exists_isNoiselessSDPFeasible {n L_x : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (S : Matrix (Fin n) (Fin L_x) ℂ) :
    ∃ (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
      IsNoiselessSDPFeasible A b S Z SigmaMat := by
  obtain ⟨_, q, c, θ, d, hθ, _, hd, hS, _⟩ := nonempty_atomicNormSet hG S
  obtain ⟨Z, SigmaMat, hfeas, _⟩ := exists_sdp_witness_of_decomp hG hθ hd hS
  exact ⟨Z, SigmaMat, hfeas⟩

/-- Theorem 2: for any G-filter $(A, \mathbf{b})$ and any matrix
$\tilde{S} \in \mathbb{C}^{n \times L_{\mathbf{x}}}$, the weighted G-filter atomic norm
$\|\tilde{S}\|_{\mathcal{A}}$ equals the optimal value $p$ of the semidefinite program
`\eqref{AN_semidef_program}`. -/
theorem gFilterAtomicNorm_eq_noiselessSDPOptVal {n L_x : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (S : Matrix (Fin n) (Fin L_x) ℂ) :
    gFilterAtomicNorm A b S = noiselessSDPOptVal A b S := by
  let F : Set ℝ :=
    {v : ℝ | ∃ (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
      IsNoiselessSDPFeasible A b S Z SigmaMat ∧ v = noiselessSDPObj Z SigmaMat}
  have hF_ne : F.Nonempty :=
    let ⟨Z, SigmaMat, hfeas⟩ := exists_isNoiselessSDPFeasible hG S
    ⟨noiselessSDPObj Z SigmaMat, Z, SigmaMat, hfeas, rfl⟩
  have hlower : ∀ v ∈ F, gFilterAtomicNorm A b S ≤ v := by
    rintro v ⟨Z, SigmaMat, ⟨_, hSigma_herm, hM_psd, hSigma_sub⟩, rfl⟩
    have hSigma_psd : SigmaMat.PosSemidef := posSemidef_fromBlocks_22 hM_psd
    obtain ⟨q, ρ, θ, _, hρ_pos, hθ_mem, hSigma_eq⟩ :=
      exists_cf_decomp_of_posSemidef hG hSigma_psd hSigma_sub
    let D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (fun k ↦ (Real.sqrt (ρ k) : ℂ))
    let Ψ : Matrix (Fin n) (Fin q) ℂ := gFilterMatrix A b θ * D
    have hΨΨ : Ψ * Ψᴴ = SigmaMat := by
      calc Ψ * Ψᴴ = gFilterMatrix A b θ * (D * Dᴴ) * (gFilterMatrix A b θ)ᴴ := by
            dsimp [Ψ]; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = SigmaMat := by
            rw [diagonal_sqrt_mul_conjTranspose_eq fun k ↦ (hρ_pos k).le, ← hSigma_eq]
    have hM_psd' : (Matrix.fromBlocks Z Sᴴ S (Ψ * Ψᴴ)).PosSemidef := by rwa [hΨΨ]
    obtain ⟨hΨW, _, hW_tr⟩ := exists_factor_and_posSemidef_sub_of_posSemidef_fromBlocks Ψ hM_psd'
    let W : Matrix (Fin L_x) (Fin q) ℂ := Sᴴ * (Ψ.pinv)ᴴ
    let C : Matrix (Fin q) (Fin L_x) ℂ := D * Wᴴ
    have hGC : gFilterMatrix A b θ * C = S := by
      dsimp [C]; rw [← Matrix.mul_assoc]; exact hΨW
    have hAN_le := gFilterMatrix_mul_le A b hθ_mem C
    rw [hGC] at hAN_le
    have hW_sum : (W * Wᴴ).trace.re = ∑ k : Fin q, ∑ j : Fin L_x, Complex.normSq (W j k) := by
      rw [trace_mul_conjTranspose_re, Finset.sum_comm]
    have hSigma_sum : SigmaMat.trace.re =
        ∑ k : Fin q, ρ k * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ ^ 2 := by
      rw [← hΨΨ, trace_mul_conjTranspose_re, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hg_sum : ∑ i : Fin n, Complex.normSq (gFilterFreqVec A b (θ k) i) =
          ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ ^ 2 :=
        (norm_toLp_sq_eq_sum_normSq _).symm
      have hterm : ∀ i : Fin n, Complex.normSq (Ψ i k) =
          ρ k * Complex.normSq (gFilterFreqVec A b (θ k) i) := by
        intro i
        have hΨik : Ψ i k = gFilterFreqVec A b (θ k) i * (Real.sqrt (ρ k) : ℂ) := by
          simp [Ψ, D, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hΨik, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hρ_pos k).le,
          mul_comm]
      simp_rw [hterm, ← Finset.mul_sum, hg_sum]
    have hcs : ∀ k : Fin q,
        ‖WithLp.toLp 2 (C k)‖ * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ ≤
          (1 / 2 : ℝ) * ((∑ j : Fin L_x, Complex.normSq (W j k)) +
            ρ k * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ ^ 2) := by
      intro k
      have hCk_sq : ‖WithLp.toLp 2 (C k)‖ ^ 2 = ρ k * ∑ j : Fin L_x, Complex.normSq (W j k) := by
        rw [norm_toLp_sq_eq_sum_normSq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hCkj : C k j = (Real.sqrt (ρ k) : ℂ) * star (W j k) := by
          simp [C, D, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hCkj, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hρ_pos k).le,
          Complex.star_def, Complex.normSq_conj]
      have hCk_eq : ‖WithLp.toLp 2 (C k)‖ =
          Real.sqrt (ρ k) * Real.sqrt (∑ j : Fin L_x, Complex.normSq (W j k)) := by
        rw [← Real.sqrt_mul (hρ_pos k).le, ← hCk_sq, Real.sqrt_sq (norm_nonneg _)]
      let a_k : ℝ := Real.sqrt (∑ j : Fin L_x, Complex.normSq (W j k))
      let b_k : ℝ := Real.sqrt (ρ k) * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖
      have hab : a_k * b_k ≤ (1 / 2 : ℝ) * (a_k ^ 2 + b_k ^ 2) := by
        nlinarith [sq_nonneg (a_k - b_k)]
      have ha_sq : a_k ^ 2 = ∑ j : Fin L_x, Complex.normSq (W j k) :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)
      have hb_sq : b_k ^ 2 = ρ k * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ ^ 2 := by
        dsimp [b_k]; rw [mul_pow, Real.sq_sqrt (hρ_pos k).le]
      calc ‖WithLp.toLp 2 (C k)‖ * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖
          = a_k * b_k := by rw [hCk_eq]; dsimp [a_k, b_k]; ring
        _ ≤ (1 / 2 : ℝ) * (a_k ^ 2 + b_k ^ 2) := hab
        _ = (1 / 2 : ℝ) * ((∑ j : Fin L_x, Complex.normSq (W j k)) +
              ρ k * ‖WithLp.toLp 2 (gFilterFreqVec A b (θ k))‖ ^ 2) := by rw [ha_sq, hb_sq]
    have hle_W : gFilterAtomicNorm A b S ≤
        (1 / 2 : ℝ) * ((W * Wᴴ).trace.re + SigmaMat.trace.re) := by
      refine hAN_le.trans ((Finset.sum_le_sum fun k _ ↦ hcs k).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hW_sum, ← hSigma_sum]
    rw [noiselessSDPObj_def]
    linarith
  have hF_bdd : BddBelow F := ⟨gFilterAtomicNorm A b S, hlower⟩
  refine le_antisymm (le_csInf hF_ne hlower) ?_
  rw [gFilterAtomicNorm_eq_sInf_atomicNormSet]
  refine le_csInf (nonempty_atomicNormSet hG S) ?_
  rintro v ⟨q, c, θ, d, hθ, _, hd, hS, rfl⟩
  obtain ⟨Z, SigmaMat, hfeas, hobj⟩ := exists_sdp_witness_of_decomp hG hθ hd hS
  rw [noiselessSDPOptVal_def, ← hobj]
  exact csInf_le hF_bdd ⟨Z, SigmaMat, hfeas, rfl⟩

/-- Specialization of Theorem 2 to the noiseless multi-snapshot
G-filter output matrix $\tilde{S} = \tilde{S}_{\mathrm{ss}}(A, \mathbf{b}, s, L_{\mathbf{x}})$
generated by a cisoidal signal $s(t) = \sum_{k=1}^m a_k e^{i \theta_k t}$
(`\eqref{signal_model}`). -/
theorem gFilterAtomicNorm_eq_noiselessSDPOptVal_of_cisoidSignal {n m L_x : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (a : Fin m → ℂ) (θ : Fin m → ℝ) :
    gFilterAtomicNorm A b (gFilterSteadyStateMatrix A b (cisoidSignal a θ) L_x) =
      noiselessSDPOptVal A b (gFilterSteadyStateMatrix A b (cisoidSignal a θ) L_x) :=
  gFilterAtomicNorm_eq_noiselessSDPOptVal hG _

/-- Objective function $\frac{1}{2} \|X - \tilde{S}\|_{\mathrm{F}}^2 + \lambda
\|\tilde{S}\|_{\mathcal{A}}$ of the noisy G-filter atomic-norm denoising problem
`\eqref{ANM_noisy}`. -/
def noisyANMObj {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (X S : Matrix (Fin n) (Fin L_x) ℂ) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X - S‖ ^ 2 + lam * gFilterAtomicNorm A b S

/-- Definitional unfolding of `noisyANMObj`. -/
theorem noisyANMObj_def {n L_x : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (X S : Matrix (Fin n) (Fin L_x) ℂ) (lam : ℝ) :
    noisyANMObj A b X S lam = (1 / 2 : ℝ) * ‖X - S‖ ^ 2 + lam * gFilterAtomicNorm A b S := rfl

/-- Objective function $\frac{1}{2} \|X - \tilde{S}\|_{\mathrm{F}}^2 + \frac{\lambda}{2}
(\mathrm{tr}(Z) + \mathrm{tr}(\Sigma))$ of the noisy semidefinite program `\eqref{noisy_SDP}`. -/
def noisySDPObj {n L_x : ℕ} (X S : Matrix (Fin n) (Fin L_x) ℂ)
    (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X - S‖ ^ 2 + (lam / 2 : ℝ) * (Z.trace.re + SigmaMat.trace.re)

/-- Definitional unfolding of `noisySDPObj`. -/
theorem noisySDPObj_def {n L_x : ℕ} (X S : Matrix (Fin n) (Fin L_x) ℂ)
    (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ) (lam : ℝ) :
    noisySDPObj X S Z SigmaMat lam =
      (1 / 2 : ℝ) * ‖X - S‖ ^ 2 + (lam / 2 : ℝ) * (Z.trace.re + SigmaMat.trace.re) := rfl

/-- Decomposition of `noisySDPObj` in terms of `noiselessSDPObj`. -/
theorem noisySDPObj_eq_add_mul_noiselessSDPObj {n L_x : ℕ} (X S : Matrix (Fin n) (Fin L_x) ℂ)
    (Z : Matrix (Fin L_x) (Fin L_x) ℂ) (SigmaMat : Matrix (Fin n) (Fin n) ℂ) (lam : ℝ) :
    noisySDPObj X S Z SigmaMat lam =
      (1 / 2 : ℝ) * ‖X - S‖ ^ 2 + lam * noiselessSDPObj Z SigmaMat := by
  rw [noisySDPObj_def, noiselessSDPObj_def]; ring

/-- Exact equivalence of the optimal values of the noisy atomic-norm denoising problem
`\eqref{ANM_noisy}` and the noisy semidefinite program `\eqref{noisy_SDP}` for any G-filter
$(A, \mathbf{b})$, observation matrix $X \in \mathbb{C}^{n \times L_{\mathbf{x}}}$, and
regularization parameter $\lambda \ge 0$. -/
theorem inf_noisyANMObj_eq_inf_noisySDPObj {n L_x : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (X : Matrix (Fin n) (Fin L_x) ℂ) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf {v : ℝ | ∃ S : Matrix (Fin n) (Fin L_x) ℂ, v = noisyANMObj A b X S lam} =
      sInf {v : ℝ | ∃ (S : Matrix (Fin n) (Fin L_x) ℂ) (Z : Matrix (Fin L_x) (Fin L_x) ℂ)
        (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
        IsNoiselessSDPFeasible A b S Z SigmaMat ∧ v = noisySDPObj X S Z SigmaMat lam} := by
  let E_ANM : Set ℝ := {v : ℝ | ∃ S : Matrix (Fin n) (Fin L_x) ℂ, v = noisyANMObj A b X S lam}
  let E_SDP : Set ℝ :=
    {v : ℝ | ∃ (S : Matrix (Fin n) (Fin L_x) ℂ) (Z : Matrix (Fin L_x) (Fin L_x) ℂ)
      (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
      IsNoiselessSDPFeasible A b S Z SigmaMat ∧ v = noisySDPObj X S Z SigmaMat lam}
  have hANM_ne : E_ANM.Nonempty := ⟨noisyANMObj A b X 0 lam, 0, rfl⟩
  have hSDP_ne : E_SDP.Nonempty :=
    let ⟨Z, SigmaMat, hfeas⟩ := exists_isNoiselessSDPFeasible hG 0
    ⟨noisySDPObj X 0 Z SigmaMat lam, 0, Z, SigmaMat, hfeas, rfl⟩
  have hANM_bdd : BddBelow E_ANM := by
    refine ⟨0, ?_⟩
    rintro v ⟨S, rfl⟩
    rw [noisyANMObj_def]
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg hlam (gFilterAtomicNorm_nonneg A b S))
  have hSDP_bdd : BddBelow E_SDP := by
    refine ⟨0, ?_⟩
    rintro v ⟨S, Z, SigmaMat, hfeas, rfl⟩
    rw [noisySDPObj_eq_add_mul_noiselessSDPObj]
    have hopt_le : gFilterAtomicNorm A b S ≤ noiselessSDPObj Z SigmaMat := by
      rw [gFilterAtomicNorm_eq_noiselessSDPOptVal hG S, noiselessSDPOptVal_def]
      refine csInf_le ⟨0, ?_⟩ ⟨Z, SigmaMat, hfeas, rfl⟩
      rintro u ⟨Z', Sigma', hfeas', rfl⟩
      have hM := hfeas'.2.2.1
      have hZ_tr : 0 ≤ Z'.trace.re :=
        (Complex.nonneg_iff.mp (posSemidef_fromBlocks_11 hM).trace_nonneg).1
      have hSigma_tr : 0 ≤ Sigma'.trace.re :=
        (Complex.nonneg_iff.mp (posSemidef_fromBlocks_22 hM).trace_nonneg).1
      rw [noiselessSDPObj_def]
      linarith
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg hlam ((gFilterAtomicNorm_nonneg A b S).trans hopt_le))
  refine le_antisymm ?_ ?_
  · refine le_csInf hSDP_ne ?_
    rintro v ⟨S, Z, SigmaMat, hfeas, rfl⟩
    have hopt_le : gFilterAtomicNorm A b S ≤ noiselessSDPObj Z SigmaMat := by
      rw [gFilterAtomicNorm_eq_noiselessSDPOptVal hG S, noiselessSDPOptVal_def]
      refine csInf_le ⟨0, ?_⟩ ⟨Z, SigmaMat, hfeas, rfl⟩
      rintro u ⟨Z', Sigma', hfeas', rfl⟩
      have hM := hfeas'.2.2.1
      have hZ_tr : 0 ≤ Z'.trace.re :=
        (Complex.nonneg_iff.mp (posSemidef_fromBlocks_11 hM).trace_nonneg).1
      have hSigma_tr : 0 ≤ Sigma'.trace.re :=
        (Complex.nonneg_iff.mp (posSemidef_fromBlocks_22 hM).trace_nonneg).1
      rw [noiselessSDPObj_def]
      linarith
    have hobj_le : noisyANMObj A b X S lam ≤ noisySDPObj X S Z SigmaMat lam := by
      rw [noisyANMObj_def, noisySDPObj_eq_add_mul_noiselessSDPObj]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hopt_le hlam) _
    exact (csInf_le hANM_bdd ⟨S, rfl⟩).trans hobj_le
  · refine le_csInf hANM_ne ?_
    rintro v ⟨S, rfl⟩
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · obtain ⟨Z, SigmaMat, hfeas⟩ := exists_isNoiselessSDPFeasible hG S
      have heq : noisySDPObj X S Z SigmaMat 0 = noisyANMObj A b X S 0 := by
        simp [noisySDPObj_def, noisyANMObj_def]
      rw [← heq]
      exact csInf_le hSDP_bdd ⟨S, Z, SigmaMat, hfeas, rfl⟩
    · have hdiv : (sInf E_SDP - (1 / 2 : ℝ) * ‖X - S‖ ^ 2) / lam ≤ gFilterAtomicNorm A b S := by
        rw [gFilterAtomicNorm_eq_noiselessSDPOptVal hG S, noiselessSDPOptVal_def]
        have hF_ne : {u : ℝ | ∃ (Z : Matrix (Fin L_x) (Fin L_x) ℂ)
            (SigmaMat : Matrix (Fin n) (Fin n) ℂ),
            IsNoiselessSDPFeasible A b S Z SigmaMat ∧ u = noiselessSDPObj Z SigmaMat}.Nonempty :=
          let ⟨Z, SigmaMat, hfeas⟩ := exists_isNoiselessSDPFeasible hG S
          ⟨noiselessSDPObj Z SigmaMat, Z, SigmaMat, hfeas, rfl⟩
        refine le_csInf hF_ne ?_
        rintro u ⟨Z, SigmaMat, hfeas, rfl⟩
        have hle := csInf_le hSDP_bdd ⟨S, Z, SigmaMat, hfeas, rfl⟩
        rw [noisySDPObj_eq_add_mul_noiselessSDPObj] at hle
        exact (div_le_iff₀' hlam_pos).mpr (sub_le_iff_le_add'.mpr hle)
      have hmul := (div_le_iff₀' hlam_pos).mp hdiv
      rw [noisyANMObj_def]
      linarith

end AtomicNormSDP

/-! ### 3. Simulation hyperparameter definitions (Section 4) -/

section SimulationHyperparameters

/-- FFT frequency grid spacing $\Delta_{\mathrm{FFT}} := 2\pi / L$ for sample length
$L \in \mathbb{N}$ (Section 4.2). -/
def fftResolution (L : ℕ) : ℝ :=
  2 * Real.pi / (L : ℝ)

/-- Definitional unfolding of `fftResolution`. -/
theorem fftResolution_def (L : ℕ) :
    fftResolution L = 2 * Real.pi / (L : ℝ) := rfl

/-- Positivity $\Delta_{\mathrm{FFT}} > 0$ for any positive sample length $L > 0$. -/
theorem fftResolution_pos {L : ℕ} (hL : 0 < L) : 0 < fftResolution L := by
  rw [fftResolution_def]
  exact div_pos (by positivity) (Nat.cast_pos.mpr hL)

/-- Auxiliary logarithmic dimension constant $\alpha = 8 \pi n \log n$ from Section 4.1
(`\eqref{lambda_value_in_sims}`). -/
def regParamAlpha (n : ℕ) : ℝ :=
  8 * Real.pi * (n : ℝ) * Real.log (n : ℝ)

/-- Definitional unfolding of `regParamAlpha`. -/
theorem regParamAlpha_def (n : ℕ) :
    regParamAlpha n = 8 * Real.pi * (n : ℝ) * Real.log (n : ℝ) := rfl

/-- Positivity $\alpha > 0$ for any state dimension $n \ge 2$. -/
theorem regParamAlpha_pos {n : ℕ} (hn : 2 ≤ n) : 0 < regParamAlpha n := by
  rw [regParamAlpha_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  positivity

/-- Auxiliary dimension-horizon scaling factor
$\beta = \bigl(L_{\mathbf{x}} + \log(\alpha L_{\mathbf{x}}) +
\sqrt{2 L \log(\alpha L_{\mathbf{x}})} + \sqrt{\pi L_{\mathbf{x}} / 2} + 1\bigr)^{1/2}$
from Section 4.1 (`\eqref{lambda_value_in_sims}`). -/
def regParamBeta (n L L_x : ℕ) : ℝ :=
  Real.sqrt ((L_x : ℝ) + Real.log (regParamAlpha n * (L_x : ℝ)) +
    Real.sqrt (2 * (L : ℝ) * Real.log (regParamAlpha n * (L_x : ℝ))) +
    Real.sqrt (Real.pi * (L_x : ℝ) / 2) + 1)

/-- Definitional unfolding of `regParamBeta`. -/
theorem regParamBeta_def (n L L_x : ℕ) :
    regParamBeta n L L_x =
      Real.sqrt ((L_x : ℝ) + Real.log (regParamAlpha n * (L_x : ℝ)) +
        Real.sqrt (2 * (L : ℝ) * Real.log (regParamAlpha n * (L_x : ℝ))) +
        Real.sqrt (Real.pi * (L_x : ℝ) / 2) + 1) := rfl

/-- Positivity $\beta > 0$ for any $n \ge 2$, $L \in \mathbb{N}$, and $L_{\mathbf{x}} \ge 1$. -/
theorem regParamBeta_pos {n L L_x : ℕ} (hn : 2 ≤ n) (hLx : 1 ≤ L_x) :
    0 < regParamBeta n L L_x := by
  rw [regParamBeta_def]
  refine Real.sqrt_pos.mpr ?_
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := hlog2.trans (Real.log_le_log (by norm_num) hn2)
  have hLx1 : (1 : ℝ) ≤ (L_x : ℝ) := by exact_mod_cast hLx
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpin : (48 : ℝ) ≤ 8 * Real.pi * (n : ℝ) := by nlinarith
  have hα_ge : (24 : ℝ) ≤ regParamAlpha n := by
    rw [regParamAlpha_def]
    nlinarith
  have hαLx_gt : (1 : ℝ) < regParamAlpha n * (L_x : ℝ) := by nlinarith
  have hlog_pos : 0 < Real.log (regParamAlpha n * (L_x : ℝ)) := Real.log_pos hαLx_gt
  have h1 : 0 ≤ (L_x : ℝ) := by positivity
  have h2 : 0 ≤ Real.sqrt (2 * (L : ℝ) * Real.log (regParamAlpha n * (L_x : ℝ))) :=
    Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt (Real.pi * (L_x : ℝ) / 2) := Real.sqrt_nonneg _
  linarith

/-- Heuristic regularization parameter $\lambda = \hat{\sigma} (1 + 1 / \log n)^{1/2} \beta$
from `\eqref{lambda_value_in_sims}` (Section 4.1). -/
def heuristicRegParamLambda (sigmaHat : ℝ) (n L L_x : ℕ) : ℝ :=
  sigmaHat * Real.sqrt (1 + 1 / Real.log (n : ℝ)) * regParamBeta n L L_x

/-- Definitional unfolding of `heuristicRegParamLambda`. -/
theorem heuristicRegParamLambda_def (sigmaHat : ℝ) (n L L_x : ℕ) :
    heuristicRegParamLambda sigmaHat n L L_x =
      sigmaHat * Real.sqrt (1 + 1 / Real.log (n : ℝ)) * regParamBeta n L L_x := rfl

/-- Positivity $\lambda > 0$ for $\hat{\sigma} > 0$, $n \ge 2$, and $L_{\mathbf{x}} \ge 1$. -/
theorem heuristicRegParamLambda_pos {sigmaHat : ℝ} (hσ : 0 < sigmaHat) {n L L_x : ℕ}
    (hn : 2 ≤ n) (hLx : 1 ≤ L_x) :
    0 < heuristicRegParamLambda sigmaHat n L L_x := by
  rw [heuristicRegParamLambda_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsqrt : 0 < Real.sqrt (1 + 1 / Real.log (n : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (mul_pos hσ hsqrt) (regParamBeta_pos hn hLx)

/-- Numerical rank threshold condition from Section 4.2: for sorted eigenvalues
$\hat{\tau}_0 \ge \dots \ge \hat{\tau}_{n-1}$ (`tau : Fin n → ℝ`) and index `k : Fin n`,
there exists `hk : k.1 + 1 < n` such that either $\hat{\tau}_{k+1} < 10^{-3}$ or
$\hat{\tau}_k / \hat{\tau}_{k+1} > 10^3$. -/
def IsNumericalRankIndex {n : ℕ} (tau : Fin n → ℝ) (k : Fin n) : Prop :=
  ∃ hk : k.1 + 1 < n,
    tau ⟨k.1 + 1, hk⟩ < (10 : ℝ) ^ (-3 : ℤ) ∨
      (10 : ℝ) ^ (3 : ℕ) < tau k / tau ⟨k.1 + 1, hk⟩

/-- Definitional unfolding of `IsNumericalRankIndex`. -/
theorem isNumericalRankIndex_def {n : ℕ} (tau : Fin n → ℝ) (k : Fin n) :
    IsNumericalRankIndex tau k =
      (∃ hk : k.1 + 1 < n,
        tau ⟨k.1 + 1, hk⟩ < (10 : ℝ) ^ (-3 : ℤ) ∨
          (10 : ℝ) ^ (3 : ℕ) < tau k / tau ⟨k.1 + 1, hk⟩) := rfl

@[simp, grind =] theorem isNumericalRankIndex_iff {n : ℕ} {tau : Fin n → ℝ} {k : Fin n} :
    IsNumericalRankIndex tau k ↔
      ∃ hk : k.1 + 1 < n,
        tau ⟨k.1 + 1, hk⟩ < (10 : ℝ) ^ (-3 : ℤ) ∨
          (10 : ℝ) ^ (3 : ℕ) < tau k / tau ⟨k.1 + 1, hk⟩ := Iff.rfl

end SimulationHyperparameters

end Papers.arxiv_2601_18279
