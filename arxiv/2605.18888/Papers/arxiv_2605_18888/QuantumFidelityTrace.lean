/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Airat Bikchentaev, Trung Hoa Dinh, Anh Vu
   Le, Mohammad Sal Moslehian, "Spectral geometric mean and trace characterizations",
   arXiv:2605.18888 (v1), https://arxiv.org/abs/2605.18888. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_18888/README.md.
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2605_18888.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quantum Fidelity and Trace Characterizations

This module formalizes Section 4 ("Quantum fidelity and trace characterizations", lines 762–867)
of Bikchentaev, Dinh, Le, and Moslehian, *Spectral geometric mean and trace characterizations*
(`arXiv:2605.18888v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Density matrices (`Matrix.IsDensityMatrix`), quantum fidelity amplitude
   $\mathcal{F}(\rho, \sigma) = \mathrm{Tr}\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}$
   (`fidelityAmplitude`), and Uhlmann fidelity $F(\rho, \sigma) = \mathcal{F}(\rho, \sigma)^2$
   (`uhlmannFidelity`), including reduction to $|\langle u, v\rangle|^2$ on pure states.
2. The quantum overlap bound $\mathrm{Re}\mathrm{Tr}(\rho\sigma) \le F(\rho, \sigma)$
   (`re_trace_mul_le_uhlmannFidelity`, Eq. `\label{eq:overlap-fid}`).
3. Proposition 4.1 (`not_exists_densityMatrix_trace_mul_sq_le`, Eq. `\label{eq:quad-square}`):
   for $n \ge 2$, no density matrix $S$ satisfies
   $\mathrm{Re}\mathrm{Tr}(S Y^2) \le (\mathrm{Re}\mathrm{Tr}(S Y))^2$
   for all $Y > 0$.
4. Remark 4.2 (`diag_ge_one_trace_mul_sq_le`): in $\mathbb{M}_2(\mathbb{C})$, for
   $S = \mathrm{diag}(s, 1)$ with $s \ge 1$,
   $\mathrm{Re}\mathrm{Tr}(S Y^2) \le (\mathrm{Re}\mathrm{Tr}(S Y))^2$
   holds for all $Y \ge 0$, showing that normalization of $S$ is essential.
5. Proposition 4.3 (`eq_one_iff_trace_mul_sq_le_of_trace_eq_card`): for $S > 0$ with
   $\mathrm{Tr} S = n$,
   $\mathrm{Re}\mathrm{Tr}(S Y^2) \le (\mathrm{Re}\mathrm{Tr}(S Y))^2$
   holds for all $Y > 0$ if and only if $S = I$ (generalizing the paper's $n \ge 2$ statement to
   all finite dimensions).

## Main declarations

- `Papers.arxiv_2605_18888.isDensityMatrix_ketBra`: pure states $|u\rangle\langle u|$ are
  density matrices (`Matrix.IsDensityMatrix`).
- `Papers.arxiv_2605_18888.fidelityAmplitude`: fidelity amplitude $\mathcal{F}(\rho, \sigma)$.
- `Papers.arxiv_2605_18888.uhlmannFidelity`: Uhlmann fidelity $F(\rho, \sigma)$.
- `Papers.arxiv_2605_18888.uhlmannFidelity_pure_states`: pure-state fidelity
  $F(|u\rangle\langle u|, |v\rangle\langle v|) = |\langle u, v\rangle|^2$.
- `Papers.arxiv_2605_18888.re_trace_mul_le_uhlmannFidelity`,
  `Papers.arxiv_2605_18888.densityMatrix_re_trace_mul_le_uhlmannFidelity`: Eq.
  `\label{eq:overlap-fid}`.
- `Papers.arxiv_2605_18888.not_exists_densityMatrix_trace_mul_sq_le`: Proposition 4.1.
- `Papers.arxiv_2605_18888.diag_ge_one_trace_mul_sq_le`: Remark 4.2.
- `Papers.arxiv_2605_18888.eq_one_iff_trace_mul_sq_le_of_trace_eq_card`: Proposition 4.3.

## Source correspondence

- `arXiv:2605.18888v1`, Section 4 (`Dinh-Le-Moslehian-Bikchentaev_POS-revision1-final__1_.tex`,
  lines 765–770): `Matrix.IsDensityMatrix`, `fidelityAmplitude`, `uhlmannFidelity`.
- `arXiv:2605.18888v1`, Section 4 (`\label{eq:overlap-fid}`, lines 773–776):
  `re_trace_mul_le_uhlmannFidelity`, `densityMatrix_re_trace_mul_le_uhlmannFidelity`.
- `arXiv:2605.18888v1`, Section 4, Proposition 4.1 (`\label{eq:quad-square}`, lines 780–819):
  `not_exists_densityMatrix_trace_mul_sq_le`.
- `arXiv:2605.18888v1`, Section 4, Remark 4.2 (lines 832–836): `diag_ge_one_trace_mul_sq_le`.
- `arXiv:2605.18888v1`, Section 4, Proposition 4.3 (lines 847–867):
  `eq_one_iff_trace_mul_sq_le_of_trace_eq_card`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2605_18888

/-! ### Density Matrices and Quantum Fidelity -/

section Fidelity

/-- A rank-one outer product `ketBra u` of a unit vector `u` (`star u ⬝ᵥ u = 1`) is a density
matrix. -/
lemma isDensityMatrix_ketBra {n : Type*} [Fintype n] {u : n → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (ketBra u).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_ketBra u, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, ketBra_apply]
  simpa [dotProduct, mul_comm] using hu

/-- The quantum fidelity amplitude
$\mathcal{F}(\rho, \sigma) =
\mathrm{Re}\mathrm{Tr}\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}$. -/
def fidelityAmplitude {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re

/-- Definitional expansion of `fidelityAmplitude`. -/
lemma fidelityAmplitude_def {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    fidelityAmplitude ρ σ = (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re :=
  rfl

/-- The Uhlmann quantum fidelity $F(\rho, \sigma) = \mathcal{F}(\rho, \sigma)^2$. -/
def uhlmannFidelity {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  (fidelityAmplitude ρ σ) ^ 2

/-- Definitional expansion of `uhlmannFidelity`. -/
lemma uhlmannFidelity_def {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    uhlmannFidelity ρ σ = (fidelityAmplitude ρ σ) ^ 2 :=
  rfl

/-- The fidelity amplitude is always nonnegative. -/
theorem fidelityAmplitude_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) :
    0 ≤ fidelityAmplitude ρ σ := by
  rw [fidelityAmplitude_def]
  have hR : (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp hR.trace_nonneg).1

/-- The Uhlmann fidelity is always nonnegative. -/
theorem uhlmannFidelity_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) :
    0 ≤ uhlmannFidelity ρ σ :=
  sq_nonneg _

/-- For unit vectors `u, v : n → ℂ`, the Uhlmann fidelity between the pure states `ketBra u` and
`ketBra v` equals `‖star u ⬝ᵥ v‖ ^ 2`. -/
theorem uhlmannFidelity_pure_states {n : Type*} [Fintype n] [DecidableEq n]
    {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1) :
    uhlmannFidelity (ketBra u) (ketBra v) = ‖star u ⬝ᵥ v‖ ^ 2 := by
  have hsqrt_u : CFC.sqrt (ketBra u) = ketBra u :=
    CFC.sqrt_unique (ketBra_mul_self_of_dotProduct_eq_one hu)
      (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_ketBra u))
  set c : ℝ := ‖star u ⬝ᵥ v‖
  have hc_nonneg : 0 ≤ c := norm_nonneg _
  have hmul : CFC.sqrt (ketBra u) * ketBra v * CFC.sqrt (ketBra u) =
      ((c ^ 2 : ℝ) : ℂ) • ketBra u := by
    rw [hsqrt_u, ketBra_mul_ketBra]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, ketBra_apply,
      smul_eq_mul]
    have hsum : (∑ k : n, star u ⬝ᵥ v * (u i * star (v k)) * (u k * star (u j))) =
        ((star u ⬝ᵥ v) * star (star u ⬝ᵥ v)) * (u i * star (u j)) := by
      calc (∑ k : n, star u ⬝ᵥ v * (u i * star (v k)) * (u k * star (u j)))
          = (star u ⬝ᵥ v) * (∑ k : n, star (v k) * u k) * (u i * star (u j)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = ((star u ⬝ᵥ v) * star (star u ⬝ᵥ v)) * (u i * star (u j)) := by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            congr 2
            refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    convert hsum.trans _ using 1
    congr 1
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsqrt_sand : CFC.sqrt (CFC.sqrt (ketBra u) * ketBra v * CFC.sqrt (ketBra u)) =
      (c : ℂ) • ketBra u := by
    rw [hmul]
    refine CFC.sqrt_unique ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ketBra_mul_self_of_dotProduct_eq_one hu]
      congr 1
      push_cast
      ring
    · rw [Matrix.nonneg_iff_posSemidef, Complex.coe_smul]
      exact (posSemidef_ketBra u).smul hc_nonneg
  have htr : (ketBra u).trace = 1 := (isDensityMatrix_ketBra hu).trace
  rw [uhlmannFidelity_def, fidelityAmplitude_def, hsqrt_sand, Matrix.trace_smul, htr,
    smul_eq_mul, mul_one, Complex.ofReal_re]

/-- Helper: for nonnegative real numbers `μ : ι → ℝ`, the sum of squares is at most the square of
the sum. -/
private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {μ : ι → ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) :
    ∑ i ∈ s, (μ i) ^ 2 ≤ (∑ i ∈ s, μ i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h2 : 0 ≤ 2 * μ a * ∑ i ∈ s, μ i := by
      have ha0 : 0 ≤ μ a := hμ a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, μ i :=
        Finset.sum_nonneg fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)
      positivity
    have h3 : ∑ i ∈ s, (μ i) ^ 2 ≤ (∑ i ∈ s, μ i) ^ 2 :=
      ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)
    linarith

/-- Helper: for a Hermitian matrix `A : Matrix n n ℂ`, `Re Tr(A * A)` equals the sum of the
squares of its eigenvalues. -/
private lemma re_trace_mul_self_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ j : n, (hA.eigenvalues j) ^ 2 := by
  let U : Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hdiag : star (U : Matrix n n ℂ) * A * (U : Matrix n n ℂ) = D := by
    simpa [U, D, Unitary.conjStarAlgAut_star_apply] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hUstar : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have hAA_trace : (A * A).trace = (D * D).trace := by
    rw [← hdiag]
    calc (A * A).trace
        = (A * A * ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ))).trace := by
          rw [hUstar, Matrix.mul_one]
      _ = (star (U : Matrix n n ℂ) * (A * A * (U : Matrix n n ℂ))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (star (U : Matrix n n ℂ))]
      _ = ((star (U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) *
            (star (U : Matrix n n ℂ) * A * (U : Matrix n n ℂ))).trace := by
          congr 1
          calc star (U : Matrix n n ℂ) * (A * A * (U : Matrix n n ℂ))
              = star (U : Matrix n n ℂ) * A * ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) *
                  A * (U : Matrix n n ℂ) := by
                rw [hUstar, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
            _ = (star (U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) *
                  (star (U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)) := by
                simp only [Matrix.mul_assoc]
  rw [hAA_trace]
  simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [sq]
  · intro k _ hk; simp [hk]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Equation `\label{eq:overlap-fid}` (lines 773–776): for positive semidefinite matrices `ρ, σ`,
the quantum overlap `Re Tr(ρ * σ)` is nonnegative and bounded above by the Uhlmann fidelity
`uhlmannFidelity ρ σ`. -/
theorem re_trace_mul_le_uhlmannFidelity {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    0 ≤ (ρ * σ).trace.re ∧ (ρ * σ).trace.re ≤ uhlmannFidelity ρ σ := by
  set M := CFC.sqrt ρ * σ * CFC.sqrt ρ
  set R := CFC.sqrt M
  have hM : M.PosSemidef := by
    have hsqrtH : (CFC.sqrt ρ).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
    dsimp [M]
    nth_rw 1 [← hsqrtH.eq]
    exact hσ.conjTranspose_mul_mul_same (CFC.sqrt ρ)
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have htr_eq : (ρ * σ).trace = (R * R).trace := by
    calc (ρ * σ).trace
        = ((CFC.sqrt ρ * CFC.sqrt ρ) * σ).trace := by
          rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
      _ = (CFC.sqrt ρ * (CFC.sqrt ρ * σ)).trace := by rw [Matrix.mul_assoc]
      _ = ((CFC.sqrt ρ * σ) * CFC.sqrt ρ).trace := Matrix.trace_mul_comm _ _
      _ = M.trace := rfl
      _ = (R * R).trace := by rw [hRR]
  have hRherm : R.IsHermitian := hR.isHermitian
  let μ : n → ℝ := hRherm.eigenvalues
  have hμ_nonneg : ∀ j : n, 0 ≤ μ j := fun j ↦ hR.eigenvalues_nonneg j
  have hfid_eq : fidelityAmplitude ρ σ = ∑ j : n, μ j := by
    rw [fidelityAmplitude_def, hRherm.trace_eq_sum_eigenvalues]
    simp [μ]
  rw [htr_eq, re_trace_mul_self_eq_sum_sq_eigenvalues hRherm, uhlmannFidelity_def, hfid_eq]
  exact ⟨Finset.sum_nonneg fun j _ ↦ sq_nonneg (μ j),
    sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ hμ_nonneg j⟩

/-- Density-matrix specialization of `re_trace_mul_le_uhlmannFidelity`. -/
theorem densityMatrix_re_trace_mul_le_uhlmannFidelity {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ (ρ * σ).trace.re ∧ (ρ * σ).trace.re ≤ uhlmannFidelity ρ σ :=
  re_trace_mul_le_uhlmannFidelity hρ.posSemidef hσ.posSemidef

end Fidelity

/-! ### Trace Characterization and Counterexamples (Propositions 4.1 & 4.3, Remark 4.2) -/

section TraceCharacterizations

/-- Helper: if `Re Tr(S * Y ^ 2) ≤ (Re Tr(S * Y)) ^ 2` holds for all positive definite `Y`, then
for every unit vector `w`, `q ≤ q ^ 2` where `q = Re ⟨w, S w⟩`. -/
private lemma quad_le_sq_of_posDef_bound {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ}
    (hbound : ∀ Y : Matrix n n ℂ, Y.PosDef → (S * (Y ^ 2)).trace.re ≤ ((S * Y).trace.re) ^ 2)
    {w : n → ℂ} (hw : star w ⬝ᵥ w = 1) :
    (star w ⬝ᵥ (S *ᵥ w)).re ≤ ((star w ⬝ᵥ (S *ᵥ w)).re) ^ 2 := by
  let t : ℝ := S.trace.re
  let q : ℝ := (star w ⬝ᵥ (S *ᵥ w)).re
  have hstep : ∀ ε : ℝ, 0 < ε → ε ^ 2 * t + (2 * ε + 1) * q ≤ (ε * t + q) ^ 2 := by
    intro ε hε
    let Yε : Matrix n n ℂ := (ε : ℂ) • (1 : Matrix n n ℂ) + ketBra w
    have hYε_pos : Yε.PosDef := by
      have h1 : ((ε : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
        rw [Complex.coe_smul]
        exact Matrix.PosDef.one.smul hε
      exact h1.add_posSemidef (posSemidef_ketBra w)
    have htr1 : (S * Yε).trace.re = ε * t + q := by
      have hmul : S * Yε = (ε : ℂ) • S + S * ketBra w := by
        simp only [Yε, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      rw [hmul, Matrix.trace_add, Matrix.trace_smul, trace_mul_ketBra, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hYε_sq : Yε ^ 2 = ((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) +
        ((2 * ε + 1 : ℝ) : ℂ) • ketBra w := by
      rw [sq]
      simp only [Yε, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, ketBra_mul_self_of_dotProduct_eq_one hw,
        Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      module
    have htr2 : (S * (Yε ^ 2)).trace.re = ε ^ 2 * t + (2 * ε + 1) * q := by
      rw [hYε_sq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_mul_ketBra, smul_eq_mul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hb := hbound Yε hYε_pos
    rw [htr1, htr2] at hb
    exact hb
  by_contra hlt
  push Not at hlt
  have hdiff_pos : 0 < q - q ^ 2 := sub_pos.mpr hlt
  let C : ℝ := |t ^ 2 - t| + 2 * |t - 1| * |q| + 1
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := min 1 ((q - q ^ 2) / (2 * C))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hdiff_pos (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_bound : ε ≤ (q - q ^ 2) / (2 * C) := min_le_right _ _
  have h1 := hstep ε hε_pos
  have hquad_rewrite : q - q ^ 2 ≤ ε * (ε * (t ^ 2 - t) + 2 * (t - 1) * q) := by linarith
  have habs_le : ε * (t ^ 2 - t) + 2 * (t - 1) * q ≤ C := by
    have h2a : ε * (t ^ 2 - t) ≤ ε * |t ^ 2 - t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
    have h2b : ε * |t ^ 2 - t| ≤ 1 * |t ^ 2 - t| :=
      mul_le_mul_of_nonneg_right hε_le_one (abs_nonneg _)
    have h3 : 2 * (t - 1) * q ≤ 2 * |t - 1| * |q| := by
      have : (t - 1) * q ≤ |t - 1| * |q| := by
        rw [← abs_mul]
        exact le_abs_self _
      linarith
    dsimp [C]
    linarith
  have hmul_le : ε * (ε * (t ^ 2 - t) + 2 * (t - 1) * q) ≤ ε * C :=
    mul_le_mul_of_nonneg_left habs_le hε_pos.le
  have hεC : ε * C ≤ (q - q ^ 2) / 2 := by
    calc ε * C ≤ ((q - q ^ 2) / (2 * C)) * C :=
          mul_le_mul_of_nonneg_right hε_le_bound hC_pos.le
      _ = (q - q ^ 2) / 2 := by field_simp [hC_pos.ne']
  linarith

/-- Helper: the `j`-th column of `hHerm.eigenvectorUnitary` is a unit vector whose Rayleigh
quotient with `S` has real part `hHerm.eigenvalues j`. -/
private lemma eigenvectorUnitary_col_unit_and_rayleigh {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hHerm : S.IsHermitian) (j : n) :
    let w : n → ℂ := fun i ↦ (hHerm.eigenvectorUnitary : Matrix n n ℂ) i j
    star w ⬝ᵥ w = 1 ∧ (star w ⬝ᵥ (S *ᵥ w)).re = hHerm.eigenvalues j := by
  intro w
  let U : Matrix.unitaryGroup n ℂ := hHerm.eigenvectorUnitary
  have hstarU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hunit : star w ⬝ᵥ w = 1 := by
    have hjj := congrFun (congrFun hstarU j) j
    simpa [w, U, dotProduct, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hjj
  have hdiag : star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply] using
      hHerm.conjStarAlgAut_star_eigenvectorUnitary
  have hray : star w ⬝ᵥ (S *ᵥ w) = (hHerm.eigenvalues j : ℂ) := by
    have hjj := congrFun (congrFun hdiag j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, ↓reduceIte,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hjj
    have hdot_eq : star w ⬝ᵥ (S *ᵥ w) =
        ∑ x : n, (∑ x_1 : n, star ((U : Matrix n n ℂ) x_1 j) * S x_1 x) *
          (U : Matrix n n ℂ) x j := by
      simp only [w, U, dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    exact hdot_eq.trans hjj
  exact ⟨hunit, by rw [hray, Complex.ofReal_re]⟩

/-- Proposition 4.1 (`\label{eq:quad-square}`, lines 780–819): for `2 ≤ Fintype.card n`, there is
no density matrix `S` on `ℂ^n` satisfying `Re Tr(S * Y ^ 2) ≤ (Re Tr(S * Y)) ^ 2` for every
positive definite `Y`. -/
theorem not_exists_densityMatrix_trace_mul_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) :
    ¬ ∃ S : Matrix n n ℂ, S.IsDensityMatrix ∧
      ∀ Y : Matrix n n ℂ, Y.PosDef → (S * (Y ^ 2)).trace.re ≤ ((S * Y).trace.re) ^ 2 := by
  rintro ⟨S, hS_dens, hbound⟩
  have hS_psd : S.PosSemidef := hS_dens.posSemidef
  have hS_tr : S.trace = 1 := hS_dens.trace
  have hHerm : S.IsHermitian := hS_psd.isHermitian
  let lam : n → ℝ := hHerm.eigenvalues
  have hlam_nonneg : ∀ j : n, 0 ≤ lam j := fun j ↦ hS_psd.eigenvalues_nonneg j
  have hlam_dich : ∀ j : n, lam j = 0 ∨ 1 ≤ lam j := fun j ↦ by
    obtain ⟨hw, hray⟩ := eigenvectorUnitary_col_unit_and_rayleigh hHerm j
    have hq := quad_le_sq_of_posDef_bound hbound hw
    rw [hray] at hq
    have h0 := hlam_nonneg j
    by_cases hj : lam j = 0
    · exact Or.inl hj
    · refine Or.inr ?_
      have hpos : 0 < lam j := lt_of_le_of_ne h0 (Ne.symm hj)
      nlinarith
  have hsum_lam : ∑ j : n, lam j = 1 := by
    have h1 := congrArg Complex.re hHerm.trace_eq_sum_eigenvalues
    rw [hS_tr, Complex.one_re, Complex.re_sum] at h1
    simpa [lam] using h1.symm
  have hlam_zero_or_one : ∀ j : n, lam j = 0 ∨ lam j = 1 := fun j ↦ by
    rcases hlam_dich j with h0 | h1
    · exact Or.inl h0
    · refine Or.inr ?_
      have hle1 : lam j ≤ 1 := by
        calc lam j ≤ ∑ k : n, lam k :=
              Finset.single_le_sum (fun k _ ↦ hlam_nonneg k) (Finset.mem_univ j)
          _ = 1 := hsum_lam
      linarith
  obtain ⟨j₁, hj₁_ne⟩ : ∃ j₁ : n, lam j₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : n, lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
    linarith
  have hj₁ : lam j₁ = 1 := (hlam_zero_or_one j₁).resolve_left hj₁_ne
  have hother : ∀ j : n, j ≠ j₁ → lam j = 0 := fun j hne ↦ by
    by_contra hj_ne
    have hj1 : lam j = 1 := (hlam_zero_or_one j).resolve_left hj_ne
    have hle : lam j₁ + lam j ≤ ∑ k : n, lam k :=
      Finset.add_le_sum (fun k _ ↦ hlam_nonneg k) (Finset.mem_univ j₁) (Finset.mem_univ j) hne.symm
    linarith
  let U : Matrix.unitaryGroup n ℂ := hHerm.eigenvectorUnitary
  have hstarU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hS_conj : star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ) = ketBra (Pi.single j₁ 1) := by
    have hdiag : star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ) =
        Matrix.diagonal (RCLike.ofReal ∘ lam) := by
      simpa [U, lam, Unitary.conjStarAlgAut_star_apply] using
        hHerm.conjStarAlgAut_star_eigenvectorUnitary
    rw [hdiag]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases haj : a = j₁
      · subst haj; simp [hj₁]
      · simp [hother a haj, Ne.symm haj]
    · rw [Matrix.diagonal_apply_ne _ hab, ketBra_apply, Pi.single_apply, Pi.single_apply]
      split_ifs with ha hb
      · exact False.elim (hab (ha.trans hb.symm))
      · simp
      · simp
      · simp
  have hnot_sub : ¬ Subsingleton n := fun hsub ↦ by
    have hle1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : n, j₂ ≠ j₁ := by
    by_contra hall
    push Not at hall
    exact hnot_sub ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  let u₀ : n → ℂ := Pi.single j₁ 1 + Pi.single j₂ 1
  have hu₀_norm : star u₀ ⬝ᵥ u₀ = 2 := by
    simp only [u₀, star_add, dotProduct_add, add_dotProduct]
    have h11 : star (Pi.single j₁ (1 : ℂ)) ⬝ᵥ Pi.single j₁ 1 = 1 := by
      simp [dotProduct, Pi.single_apply]
    have h22 : star (Pi.single j₂ (1 : ℂ)) ⬝ᵥ Pi.single j₂ 1 = 1 := by
      simp [dotProduct, Pi.single_apply]
    have h12 : star (Pi.single j₁ (1 : ℂ)) ⬝ᵥ Pi.single j₂ 1 = 0 := by
      simp only [dotProduct, Pi.star_apply, Pi.single_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = j₁
      · subst hk; simp [hj₂.symm]
      · simp [hk]
    have h21 : star (Pi.single j₂ (1 : ℂ)) ⬝ᵥ Pi.single j₁ 1 = 0 := by
      simp only [dotProduct, Pi.star_apply, Pi.single_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = j₂
      · subst hk; simp [hj₂]
      · simp [hk]
    rw [h11, h12, h21, h22]
    norm_num
  let Y₀ : Matrix n n ℂ := ketBra u₀
  have hY₀_sq : Y₀ * Y₀ = (2 : ℂ) • Y₀ := by
    rw [ketBra_mul_ketBra, hu₀_norm]
    rfl
  let W₀ : Matrix n n ℂ := (U : Matrix n n ℂ) * Y₀ * star (U : Matrix n n ℂ)
  have hW₀_psd : W₀.PosSemidef := by
    have h := (posSemidef_ketBra u₀).conjTranspose_mul_mul_same (star (U : Matrix n n ℂ))
    simpa [W₀, Matrix.star_eq_conjTranspose] using h
  have hW₀_sq : W₀ * W₀ = (2 : ℂ) • W₀ := by
    calc W₀ * W₀
        = (U : Matrix n n ℂ) * Y₀ * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * Y₀ *
            star (U : Matrix n n ℂ) := by simp only [W₀, Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (Y₀ * Y₀) * star (U : Matrix n n ℂ) := by
          simp only [hstarU, Matrix.mul_one, Matrix.mul_assoc]
      _ = (2 : ℂ) • W₀ := by
          rw [hY₀_sq, Matrix.mul_smul, Matrix.smul_mul]
  have hSW₀ : (S * W₀).trace = 1 := by
    have htr_cyc : (S * W₀).trace = (ketBra (Pi.single j₁ 1) * Y₀).trace := by
      rw [← hS_conj]
      calc (S * ((U : Matrix n n ℂ) * Y₀ * star (U : Matrix n n ℂ))).trace
          = ((S * (U : Matrix n n ℂ) * Y₀) * star (U : Matrix n n ℂ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (star (U : Matrix n n ℂ) * (S * (U : Matrix n n ℂ) * Y₀)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (star (U : Matrix n n ℂ) * S * (U : Matrix n n ℂ) * Y₀).trace := by
            simp only [Matrix.mul_assoc]
    rw [htr_cyc, trace_mul_ketBra]
    have hmulVec : ketBra (Pi.single j₁ (1 : ℂ)) *ᵥ u₀ = Pi.single j₁ 1 := by
      ext i
      simp only [Matrix.mulVec, ketBra_apply, u₀, Pi.add_apply, dotProduct, Pi.single_apply,
        mul_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [hj₂]
    rw [hmulVec]
    simp only [u₀, star_add, add_dotProduct]
    have h11 : star (Pi.single j₁ (1 : ℂ)) ⬝ᵥ Pi.single j₁ 1 = 1 := by
      simp [dotProduct, Pi.single_apply]
    have h21 : star (Pi.single j₂ (1 : ℂ)) ⬝ᵥ Pi.single j₁ 1 = 0 := by
      simp only [dotProduct, Pi.star_apply, Pi.single_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = j₂
      · subst hk; simp [hj₂]
      · simp [hk]
    rw [h11, h21, add_zero]
  let Y₁ : Matrix n n ℂ := 1 + W₀
  have hY₁_pos : Y₁.PosDef := Matrix.PosDef.one.add_posSemidef hW₀_psd
  have htrY₁ : (S * Y₁).trace.re = 2 := by
    have h1 : (S * Y₁).trace = S.trace + (S * W₀).trace := by
      simp only [Y₁, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add]
    rw [h1, hS_tr, hSW₀]
    norm_num
  have htrY₁_sq : (S * (Y₁ ^ 2)).trace.re = 5 := by
    have hsq : Y₁ ^ 2 = 1 + (4 : ℂ) • W₀ := by
      rw [sq]
      simp only [Y₁, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hW₀_sq]
      module
    have h2 : (S * (Y₁ ^ 2)).trace = S.trace + (4 : ℂ) * (S * W₀).trace := by
      rw [hsq, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]
    rw [h2, hS_tr, hSW₀]
    norm_num
  have hb := hbound Y₁ hY₁_pos
  rw [htrY₁, htrY₁_sq] at hb
  norm_num at hb

/-- Remark 4.2 (lines 832–836): in `𝕄_2(ℂ)`, for `S = diagonal ![s, 1]` with `1 ≤ s`, the
inequality `Re Tr(S * Y ^ 2) ≤ (Re Tr(S * Y)) ^ 2` holds for all positive semidefinite `Y`. -/
theorem diag_ge_one_trace_mul_sq_le {s : ℝ} (hs : 1 ≤ s)
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosSemidef) :
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((s : ℂ)), 1]
    (S * (Y ^ 2)).trace.re ≤ ((S * Y).trace.re) ^ 2 := by
  intro S
  have hquad : ∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re := fun v ↦
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 v)).1
  have him : ∀ v : Fin 2 → ℂ, (star v ⬝ᵥ (Y *ᵥ v)).im = 0 := fun v ↦
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 v)).2.symm
  have h00_nonneg : 0 ≤ (Y 0 0).re := by
    simpa [dotProduct, Fin.sum_univ_two, Matrix.mulVec] using hquad ![1, 0]
  have h00_im : (Y 0 0).im = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, Matrix.mulVec] using him ![1, 0]
  have h11_nonneg : 0 ≤ (Y 1 1).re := by
    simpa [dotProduct, Fin.sum_univ_two, Matrix.mulVec] using hquad ![0, 1]
  have h11_im : (Y 1 1).im = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, Matrix.mulVec] using him ![0, 1]
  have h10 : Y 1 0 = star (Y 0 1) := by
    have h := congrFun (congrFun hY.isHermitian.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  let a : ℝ := (Y 0 0).re
  let b : ℝ := (Y 1 1).re
  let x : ℝ := (Y 0 1).re
  let y : ℝ := (Y 0 1).im
  have hY00 : Y 0 0 = (a : ℂ) := Complex.ext rfl h00_im
  have hY11 : Y 1 1 = (b : ℂ) := Complex.ext rfl h11_im
  have hdet : x ^ 2 + y ^ 2 ≤ a * b := by
    by_cases ha0 : a = 0
    · have hq := hquad ![(b + 1 : ℂ), -star (Y 0 1)]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply, star_neg, star_star, h10,
        hY00, hY11, ha0, Complex.ofReal_zero, zero_mul, zero_add] at hq
      have hre : (star ((b + 1 : ℂ)) * (Y 0 1 * -star (Y 0 1)) +
          -Y 0 1 * (star (Y 0 1) * (b + 1 : ℂ) + (b : ℂ) * -star (Y 0 1))).re =
          -(b + 2) * (x ^ 2 + y ^ 2) := by
        simp only [RCLike.star_def, map_add, map_one, Complex.conj_ofReal, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
          Complex.one_im]
        dsimp [x, y]
        ring
      have hq' : 0 ≤ -(b + 2) * (x ^ 2 + y ^ 2) := by simpa only [hre] using hq
      have hb2 : 0 < b + 2 := by dsimp [b]; linarith
      nlinarith
    · have hq := hquad ![-Y 0 1, Y 0 0]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply, star_neg, h10,
        hY00, hY11] at hq
      have hre : (-star (Y 0 1) * ((a : ℂ) * -Y 0 1 + Y 0 1 * (a : ℂ)) +
          star (a : ℂ) * (star (Y 0 1) * -Y 0 1 + (b : ℂ) * (a : ℂ))).re =
          a * (a * b - (x ^ 2 + y ^ 2)) := by
        simp only [RCLike.star_def, Complex.conj_ofReal, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        dsimp [x, y]
        ring
      have hq' : 0 ≤ a * (a * b - (x ^ 2 + y ^ 2)) := by simpa only [hre] using hq
      have ha_pos : 0 < a := lt_of_le_of_ne h00_nonneg (Ne.symm ha0)
      nlinarith
  have htr1 : (S * Y).trace.re = s * a + b := by
    simp only [S, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add, one_mul, hY00, hY11,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have htr2 : (S * (Y ^ 2)).trace.re = s * a ^ 2 + b ^ 2 + (s + 1) * (x ^ 2 + y ^ 2) := by
    rw [sq]
    simp only [S, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add, one_mul, h10,
      hY00, hY11, RCLike.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    dsimp [x, y]
    ring
  rw [htr1, htr2]
  have ha_nonneg : 0 ≤ a := h00_nonneg
  have hb_nonneg : 0 ≤ b := h11_nonneg
  have hs1 : 0 ≤ s - 1 := sub_nonneg.mpr hs
  have hprod : 0 ≤ (s - 1) * a * (s * a + b) := by positivity
  have hsp1 : 0 ≤ s + 1 := by linarith
  nlinarith

/-- Proposition 4.3 (lines 847–867): for a positive definite matrix `S : Matrix n n ℂ` with
`S.trace = Fintype.card n`, the inequality `Re Tr(S * Y ^ 2) ≤ (Re Tr(S * Y)) ^ 2` holds for all
positive definite `Y` if and only if `S = 1` (generalizing the paper's `n ≥ 2` statement to all
finite dimensions; for `Fintype.card n ≤ 1`, positive definiteness with `Tr S = card n` already
forces `S = 1`). -/
theorem eq_one_iff_trace_mul_sq_le_of_trace_eq_card {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosDef) (hStr : S.trace = (Fintype.card n : ℂ)) :
    (∀ Y : Matrix n n ℂ, Y.PosDef → (S * (Y ^ 2)).trace.re ≤ ((S * Y).trace.re) ^ 2) ↔
      S = 1 := by
  constructor
  · intro hbound
    have hHerm : S.IsHermitian := hS.isHermitian
    let lam : n → ℝ := hHerm.eigenvalues
    have hlam_pos : ∀ j : n, 0 < lam j := fun j ↦ hS.eigenvalues_pos j
    have hsum_lam : ∑ j : n, lam j = Fintype.card n := by
      have h1 := congrArg Complex.re hHerm.trace_eq_sum_eigenvalues
      rw [hStr, Complex.natCast_re, Complex.re_sum] at h1
      simpa [lam] using h1.symm
    by_contra hne
    have hex_ne : ∃ j₀ : n, lam j₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      have hdiag : star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * S *
          (hHerm.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
        have h1 := hHerm.conjStarAlgAut_star_eigenvectorUnitary
        rw [Unitary.conjStarAlgAut_star_apply] at h1
        rw [h1]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [lam, hall]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      have hUstar : (hHerm.eigenvectorUnitary : Matrix n n ℂ) *
          star (hHerm.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
        Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
      have hS1 : S = 1 := by
        calc S = ((hHerm.eigenvectorUnitary : Matrix n n ℂ) *
                star (hHerm.eigenvectorUnitary : Matrix n n ℂ)) * S *
              ((hHerm.eigenvectorUnitary : Matrix n n ℂ) *
                star (hHerm.eigenvectorUnitary : Matrix n n ℂ)) := by
              rw [hUstar, Matrix.one_mul, Matrix.mul_one]
          _ = (hHerm.eigenvectorUnitary : Matrix n n ℂ) *
                (star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * S *
                  (hHerm.eigenvectorUnitary : Matrix n n ℂ)) *
                star (hHerm.eigenvectorUnitary : Matrix n n ℂ) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hdiag, Matrix.mul_one, hUstar]
      exact hne hS1
    obtain ⟨j₁, hj₁_lt⟩ : ∃ j₁ : n, lam j₁ < 1 := by
      by_contra hall
      push Not at hall
      have hge1 : ∀ j ∈ (Finset.univ : Finset n), (1 : ℝ) ≤ lam j := fun j _ ↦ hall j
      have hsum_eq : ∑ j ∈ (Finset.univ : Finset n), (1 : ℝ) = ∑ j ∈ Finset.univ, lam j := by
        simp [hsum_lam]
      obtain ⟨j₀, hj₀⟩ := hex_ne
      have h1 := (Finset.sum_eq_sum_iff_of_le hge1).mp hsum_eq j₀ (Finset.mem_univ j₀)
      exact hj₀ h1.symm
    obtain ⟨hw, hray⟩ := eigenvectorUnitary_col_unit_and_rayleigh hHerm j₁
    have hq := quad_le_sq_of_posDef_bound hbound hw
    rw [hray] at hq
    have hpos : 0 < lam j₁ := hlam_pos j₁
    nlinarith
  · rintro rfl Y hY
    rw [Matrix.one_mul, Matrix.one_mul, sq]
    have hYherm : Y.IsHermitian := hY.isHermitian
    let μ : n → ℝ := hYherm.eigenvalues
    have hμ_nonneg : ∀ j : n, 0 ≤ μ j := fun j ↦ hY.posSemidef.eigenvalues_nonneg j
    have htrY : Y.trace.re = ∑ j : n, μ j := by
      have h1 := congrArg Complex.re hYherm.trace_eq_sum_eigenvalues
      rw [Complex.re_sum] at h1
      simpa [μ] using h1
    rw [htrY, re_trace_mul_self_eq_sum_sq_eigenvalues hYherm]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ hμ_nonneg j

end TraceCharacterizations

end Papers.arxiv_2605_18888
