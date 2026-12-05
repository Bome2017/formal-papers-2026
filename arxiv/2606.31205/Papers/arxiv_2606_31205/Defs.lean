module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atirat Meunson, Tanapat Deesuwan,
   "Cumulant-based quantum relative Rényi functional", arXiv:2606.31205 (v1),
   https://arxiv.org/abs/2606.31205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.Rpow

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Core Definitions for the Cumulant-Based Quantum Relative Rényi Functional

Formalizes the mathematical framework, classical and quantum preliminaries, support-compressed
cumulant-generating functional, regularized states, non-commutative cumulants, and local Taylor
and asymptotic expansions from Sections 2–4 and Appendix A of Meunson and Deesuwan,
*"Cumulant-based quantum relative Rényi functional"* (`arXiv:2606.31205v1`).

## Main declarations

- `IsAdmissiblePair`, `ker_le_iff_support_le`, `IsAdmissiblePair.re_trace_mul_pos`,
  `IsAdmissiblePair.of_posDef`, `isAdmissiblePair_conj_iff_of_isometry`.
- `classicalSurprisal`, `shannonEntropy`, `classicalRelSurprisal`, `classicalRelEntropy`,
  `classicalRenyiEntropy`, `classicalRenyiDiv`, `classicalCGF`, `classicalCGF_classicalSurprisal`,
  `classicalRenyiEntropy_eq_cgf`, `classicalRenyiDiv_eq_cgf`.
- `petzRenyiDiv`, `sandwichedRenyiDiv`.
- `quantumRelSurprisal`, `supportRelSurprisal`, `cuQGenFun`, `cuQGenFun_eq_sum_exp`,
  `cuQGenFun_of_posDef`, `cuQGenFun_eq_of_isometry_conj`, `cuQCGF`, `analyticOnNhd_cuQCGF`,
  `cuQRenyiReal`, `cuQRenyi`, `regState`, `posDef_regState`, `isDensityMatrix_regState`,
  `loewner_le_regState`, `isAdmissiblePair_regState`, `regCuQRenyi`.
- `cuQCumulant`, `hasDerivAt_cuQGenFun`, `hasDerivAt_cuQCGF`, `cuQCumulant_zero`,
  `cuQCumulant_one`, `cuQCumulant_two`, `cuQCumulant_two_nonneg`,
  `exists_radius_hasSum_cuQCGF`, `exists_radius_hasSum_cuQRenyiReal`,
  `cuQRenyiReal_asymptotic_one`.

## Source correspondence

Corresponds to `{section02,section03,section04,appendix1}.tex`
(`arXiv:2606.31205v1`):
- Sections 2–3 (`\label{Math}`, support condition & admissible set):
  `IsAdmissiblePair`, `ker_le_iff_support_le`, `IsAdmissiblePair.re_trace_mul_pos`.
- Section 3.1 & Appendix A: classical entropies, divergences, and CGF identities.
- Section 3.2:
  `petzRenyiDiv`, `sandwichedRenyiDiv`, `quantumRelSurprisal`.
- Section 4: `cuQGenFun`, `cuQCGF`,
  `cuQRenyiReal`, `cuQRenyi`, `regState`, `regCuQRenyi`, `cuQCumulant`, local Taylor expansions,
  and second-order asymptotics.

## Formalization Notes

In Section 4 (`section04.tex`), Eqs. and state the cumulant power series of the cumulant-generating
functional and `cuQRenyiReal` without a radius-of-convergence bound; for non-scalar relative
surprisals the complex generating functional can vanish off the real axis, giving a finite
radius of convergence. Here `exists_radius_hasSum_cuQCGF` and `exists_radius_hasSum_cuQRenyiReal`
prove the sharp local series expansions; an explicit full-rank counterexample showing divergence
for `|τ| > π / 2` (and `α = 3 > 1`) is given in `WitnessesAndErrata.lean` and documented in
`README.md#formalization-notes`.
-/

public section
noncomputable section

open Filter Matrix NormedSpace Topology
open scoped Asymptotics ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2606_31205

/-! ### Section 1: Support Condition and Admissible Pairs -/
section AdmissiblePair
variable {n : Type*} [Fintype n]

/-- Admissible set `ℛ` of density-operator pairs `(ρ, σ)` with `supp(ρ) ⊆ supp(σ)`, equivalently
`ker(σ) ≤ ker(ρ)`. For density matrices, `0 < (ρ * σ).trace.re` (`ρ ∤ σ`) follows automatically
(`IsAdmissiblePair.re_trace_mul_pos`). -/
def IsAdmissiblePair (ρ σ : Matrix n n ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin

theorem isAdmissiblePair_def (ρ σ : Matrix n n ℂ) : IsAdmissiblePair ρ σ =
    (ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) := by rfl
theorem isAdmissiblePair_iff {ρ σ : Matrix n n ℂ} : IsAdmissiblePair ρ σ ↔
    ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by rfl
theorem IsAdmissiblePair.isDensityMatrix_left {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    ρ.IsDensityMatrix := h.1
theorem IsAdmissiblePair.isDensityMatrix_right {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    σ.IsDensityMatrix := h.2.1
theorem IsAdmissiblePair.ker_le {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := h.2.2
theorem IsAdmissiblePair.nonempty {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    Nonempty n := h.1.nonempty
theorem IsAdmissiblePair.refl {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    IsAdmissiblePair ρ ρ := ⟨hρ, hρ, le_rfl⟩

theorem IsAdmissiblePair.of_isDensityMatrix_posDef {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (htrσ : σ.trace = 1) : IsAdmissiblePair ρ σ :=
  ⟨hρ, isDensityMatrix_iff.mpr ⟨hσ.posSemidef, htrσ⟩, by
    rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le⟩

/-- Any pair of full-rank density matrices (`ρ, σ ∈ 𝒟₊(ℋ)`) is admissible. -/
theorem IsAdmissiblePair.of_posDef {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (htrρ : ρ.trace = 1) (htrσ : σ.trace = 1) : IsAdmissiblePair ρ σ :=
  IsAdmissiblePair.of_isDensityMatrix_posDef (isDensityMatrix_iff.mpr ⟨hρ.posSemidef, htrρ⟩)
    hσ htrσ

/-- `ker(σ) ≤ ker(ρ)` is equivalent to `supp(ρ) ≤ supp(σ)` where `supp(A) := ker(A)ᗮ`. -/
theorem ker_le_iff_support_le [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ↔
      (LinearMap.ker ρ.toEuclideanLin)ᗮ ≤ (LinearMap.ker σ.toEuclideanLin)ᗮ := by
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ↔
      LinearMap.ker σ.toEuclideanLin ≤ LinearMap.ker ρ.toEuclideanLin := by
    refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · rw [LinearMap.mem_ker] at hv ⊢
      exact PiLp.ext fun i ↦ by
        have hv' : σ *ᵥ v.ofLp = 0 := by simpa [toLpLin_apply] using congrArg WithLp.ofLp hv
        simpa [toLpLin_apply] using congrFun (h hv') i
    · rw [LinearMap.mem_ker] at hv ⊢
      simpa [toLpLin_apply] using congrArg WithLp.ofLp
        (h (PiLp.ext fun i ↦ by simpa [toLpLin_apply] using congrFun hv i))
  rw [hker]
  refine ⟨fun h ↦ Submodule.orthogonal_le h, fun h ↦ ?_⟩
  rw [← Submodule.orthogonal_orthogonal (LinearMap.ker σ.toEuclideanLin),
    ← Submodule.orthogonal_orthogonal (LinearMap.ker ρ.toEuclideanLin)]
  exact Submodule.orthogonal_le h

/-- For any admissible pair `(ρ, σ)`, `0 < (ρ * σ).trace.re`, so `ρ ∤ σ` is automatic. -/
theorem IsAdmissiblePair.re_trace_mul_pos {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    0 < (ρ * σ).trace.re := by
  classical
  have hρ := h.isDensityMatrix_left; have hσ := h.isDensityMatrix_right
  rw [show (ρ * σ).trace.re = ∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
      hσ.isHermitian.eigenvalues j *
      ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 by
    simpa [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint, cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint] using
      IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian
        (fun x : ℝ ↦ x) (fun x : ℝ ↦ x)]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp fun h0 ↦
    (fun h0' ↦ by have htr := hρ.trace; simp [h0'] at htr)
      (hρ.isHermitian.eigenvalues_eq_zero_iff.mp h0)
  have hl₀ : 0 < hρ.isHermitian.eigenvalues i₀ :=
    lt_of_le_of_ne (hρ.posSemidef.eigenvalues_nonneg i₀) hi₀.symm
  obtain ⟨j₀, hj₀⟩ :
      ∃ j₀, ⟪hρ.isHermitian.eigenvectorBasis i₀, hσ.isHermitian.eigenvectorBasis j₀⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 : ∑ j, ‖⟪hρ.isHermitian.eigenvectorBasis i₀,
        hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
      rw [OrthonormalBasis.sum_sq_norm_inner_left,
        hρ.isHermitian.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    simp [hall] at h1
  have hmu₀ : 0 < hσ.isHermitian.eigenvalues j₀ :=
    lt_of_le_of_ne (hσ.posSemidef.eigenvalues_nonneg j₀) fun h0 ↦
      hl₀.ne' (hρ.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero
        hσ.isHermitian h.ker_le hj₀ h0.symm)
  have hnn (i j : n) : 0 ≤ hρ.isHermitian.eigenvalues i * hσ.isHermitian.eigenvalues j *
      ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hρ.posSemidef.eigenvalues_nonneg i)
      (hσ.posSemidef.eigenvalues_nonneg j)) (sq_nonneg _)
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ hnn i₀ j)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos hl₀ hmu₀) (pow_pos (norm_pos_iff.mpr hj₀) 2)⟩⟩

/-- Conjugation by an isometry `W` (`Wᴴ * W = 1`) preserves and reflects admissibility. -/
theorem isAdmissiblePair_conj_iff_of_isometry {m : Type*} [Fintype m] [DecidableEq n]
    {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) {ρ σ : Matrix n n ℂ} :
    IsAdmissiblePair (W * ρ * Wᴴ) (W * σ * Wᴴ) ↔ IsAdmissiblePair ρ σ := by
  rw [isAdmissiblePair_iff, isAdmissiblePair_iff,
    isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW,
    isDensityMatrix_conj_iff_of_conjTranspose_mul_self hW]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    have h2 : (W * ρ * Wᴴ) *ᵥ (W *ᵥ x) = 0 := h (by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc (W * σ), hW,
        Matrix.mul_one, ← mulVec_mulVec, hx, mulVec_zero])
    rw [mulVec_mulVec, Matrix.mul_assoc (W * ρ), hW, Matrix.mul_one, ← mulVec_mulVec] at h2
    have h3 := congrArg (Wᴴ *ᵥ ·) h2
    rwa [mulVec_mulVec, hW, one_mulVec, mulVec_zero] at h3
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hy ⊢
    have h1 : σ *ᵥ (Wᴴ *ᵥ y) = 0 := by
      have := congrArg (Wᴴ *ᵥ ·) hy
      rwa [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul,
        ← mulVec_mulVec, mulVec_zero] at this
    have h3 := congrArg (W *ᵥ ·) (show ρ *ᵥ (Wᴴ *ᵥ y) = 0 from h h1)
    rwa [mulVec_mulVec, mulVec_mulVec, mulVec_zero] at h3
end AdmissiblePair

/-! ### Section 2: Classical Information Entropies and Appendix A CGF Identities -/
section ClassicalPointwise
variable {n : Type*}
/-- Classical surprisal `Λ(x) := -ln p(x)`. -/
def classicalSurprisal (p : n → ℝ) (x : n) : ℝ := -Real.log (p x)
theorem classicalSurprisal_def (p : n → ℝ) (x : n) :
    classicalSurprisal p x = -Real.log (p x) := by rfl
/-- Classical relative surprisal `ΔΛ(x) := ln p(x) - ln q(x)`. -/
def classicalRelSurprisal (p q : n → ℝ) (x : n) : ℝ := Real.log (p x) - Real.log (q x)
theorem classicalRelSurprisal_def (p q : n → ℝ) (x : n) :
    classicalRelSurprisal p q x = Real.log (p x) - Real.log (q x) := by rfl
end ClassicalPointwise

section ClassicalEntropies
variable {n : Type*} [Fintype n]
/-- Shannon entropy `-∑ x, p(x) ln p(x)`. -/
def shannonEntropy (p : n → ℝ) : ℝ := -∑ x, p x * Real.log (p x)
theorem shannonEntropy_def (p : n → ℝ) :
    shannonEntropy p = -∑ x, p x * Real.log (p x) := by rfl
/-- Classical relative entropy `∑ x, p(x) ln(p(x) / q(x))`. -/
def classicalRelEntropy (p q : n → ℝ) : ℝ := ∑ x, p x * Real.log (p x / q x)
theorem classicalRelEntropy_def (p q : n → ℝ) :
    classicalRelEntropy p q = ∑ x, p x * Real.log (p x / q x) := by rfl
/-- Classical Rényi entropy `(1 - α)⁻¹ ln (∑ x, p(x)^α)`. -/
def classicalRenyiEntropy (α : ℝ) (p : n → ℝ) : ℝ := (1 - α)⁻¹ * Real.log (∑ x, p x ^ α)
theorem classicalRenyiEntropy_def (α : ℝ) (p : n → ℝ) :
    classicalRenyiEntropy α p = (1 - α)⁻¹ * Real.log (∑ x, p x ^ α) := by rfl
/-- Classical Rényi divergence `(α - 1)⁻¹ ln (∑ x, p(x)^α q(x)^(1 - α))`. -/
def classicalRenyiDiv (α : ℝ) (p q : n → ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log (∑ x, p x ^ α * q x ^ (1 - α))
theorem classicalRenyiDiv_def (α : ℝ) (p q : n → ℝ) :
    classicalRenyiDiv α p q = (α - 1)⁻¹ * Real.log (∑ x, p x ^ α * q x ^ (1 - α)) := by rfl
/-- Classical cumulant-generating function `ln (∑ x, p(x) e^{ζ f(x)})`. -/
def classicalCGF (p : n → ℝ) (f : n → ℝ) (ζ : ℝ) : ℝ :=
  Real.log (∑ x, p x * Real.exp (ζ * f x))
theorem classicalCGF_def (p : n → ℝ) (f : n → ℝ) (ζ : ℝ) :
    classicalCGF p f ζ = Real.log (∑ x, p x * Real.exp (ζ * f x)) := by rfl

private lemma mul_exp_classicalSurprisal {a ζ : ℝ} (ha : 0 < a) :
    a * Real.exp (ζ * (-Real.log a)) = a ^ (1 - ζ) := by
  calc a * Real.exp (ζ * (-Real.log a))
      = Real.exp (Real.log a) * Real.exp (ζ * (-Real.log a)) := by rw [Real.exp_log ha]
    _ = Real.exp (Real.log a * (1 - ζ)) := by rw [← Real.exp_add]; congr 1; ring
    _ = a ^ (1 - ζ) := (Real.rpow_def_of_pos ha _).symm

private lemma rpow_mul_rpow_eq_mul_exp {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ α * b ^ (1 - α) = a * Real.exp ((α - 1) * (Real.log a - Real.log b)) := by
  calc a ^ α * b ^ (1 - α)
      = Real.exp (Real.log a * α) * Real.exp (Real.log b * (1 - α)) := by
        rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
    _ = Real.exp (Real.log a) * Real.exp ((α - 1) * (Real.log a - Real.log b)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = a * Real.exp ((α - 1) * (Real.log a - Real.log b)) := by rw [Real.exp_log ha]

/-- Surprisal cumulant-generating identity: `classicalCGF p (classicalSurprisal p) ζ =
Real.log (∑ x, p x ^ (1 - ζ))` for nonnegative weights `p` and `ζ ≠ 1`. -/
theorem classicalCGF_classicalSurprisal {p : n → ℝ} (hp : ∀ x, 0 ≤ p x) {ζ : ℝ} (hζ : ζ ≠ 1) :
    classicalCGF p (classicalSurprisal p) ζ = Real.log (∑ x, p x ^ (1 - ζ)) := by
  rw [classicalCGF_def]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases (hp x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, Real.zero_rpow (sub_ne_zero.mpr hζ.symm)]
  · rw [classicalSurprisal_def]; exact mul_exp_classicalSurprisal hpos

/-- Cumulant-generating characterization of classical Rényi entropy for nonnegative `p` and
`α ≠ 0`. -/
theorem classicalRenyiEntropy_eq_cgf {p : n → ℝ} (hp : ∀ x, 0 ≤ p x) {α : ℝ} (hα : α ≠ 0) :
    classicalRenyiEntropy α p = (1 - α)⁻¹ * classicalCGF p (classicalSurprisal p) (1 - α) := by
  rw [classicalCGF_classicalSurprisal hp (by intro h; exact hα (by linarith)), sub_sub_cancel,
    classicalRenyiEntropy_def]

theorem classicalRenyiEntropy_eq_cgf_of_pos {p : n → ℝ} (hp : ∀ x, 0 < p x) (α : ℝ) :
    classicalRenyiEntropy α p = (1 - α)⁻¹ * classicalCGF p (classicalSurprisal p) (1 - α) := by
  rw [classicalRenyiEntropy_def, classicalCGF_def]; congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [classicalSurprisal_def, mul_exp_classicalSurprisal (hp x), sub_sub_cancel]

/-- Cumulant-generating characterization of classical Rényi divergence for nonnegative `p, q`
with `supp(p) ⊆ supp(q)` and `α ≠ 0`. -/
theorem classicalRenyiDiv_eq_cgf {p q : n → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsupp : ∀ x, q x = 0 → p x = 0) {α : ℝ} (hα : α ≠ 0) :
    classicalRenyiDiv α p q = (α - 1)⁻¹ * classicalCGF p (classicalRelSurprisal p q) (α - 1) := by
  rw [classicalRenyiDiv_def, classicalCGF_def]; congr 2; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases (hp x).eq_or_lt with hpx0 | hpx
  · rw [← hpx0, Real.zero_rpow hα, zero_mul, zero_mul]
  · have hqx : 0 < q x := lt_of_le_of_ne (hq x) fun h0 ↦ hpx.ne' (hsupp x h0.symm)
    rw [classicalRelSurprisal_def]; exact rpow_mul_rpow_eq_mul_exp hpx hqx

theorem classicalRenyiDiv_eq_cgf_of_pos {p q : n → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (α : ℝ) :
    classicalRenyiDiv α p q = (α - 1)⁻¹ * classicalCGF p (classicalRelSurprisal p q) (α - 1) := by
  rw [classicalRenyiDiv_def, classicalCGF_def]; congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [classicalRelSurprisal_def]; exact rpow_mul_rpow_eq_mul_exp (hp x) (hq x)
end ClassicalEntropies

/-! ### Section 3: Petz and Sandwiched Quantum Rényi Divergences (Section 3.2) -/
section QuantumRenyiRefs
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Petz quantum Rényi divergence:
`(α - 1)⁻¹ ln Tr(ρ^α σ^{1 - α})` on admissible pairs, and `⊤` otherwise. -/
def petzRenyiDiv (α : ℝ) (ρ σ : Matrix n n ℂ) : EReal :=
  let _ := Classical.propDecidable (IsAdmissiblePair ρ σ)
  if IsAdmissiblePair ρ σ then
    (((α - 1)⁻¹ * Real.log ((ρ ^ α * σ ^ (1 - α)).trace.re) : ℝ) : EReal)
  else ⊤

theorem petzRenyiDiv_def (α : ℝ) (ρ σ : Matrix n n ℂ) : petzRenyiDiv α ρ σ =
    let _ := Classical.propDecidable (IsAdmissiblePair ρ σ)
    if IsAdmissiblePair ρ σ then
      (((α - 1)⁻¹ * Real.log ((ρ ^ α * σ ^ (1 - α)).trace.re) : ℝ) : EReal)
    else ⊤ := by rfl
theorem petzRenyiDiv_of_isAdmissiblePair (α : ℝ) {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    petzRenyiDiv α ρ σ = (((α - 1)⁻¹ * Real.log ((ρ ^ α * σ ^ (1 - α)).trace.re) : ℝ) : EReal) :=
  by simp [petzRenyiDiv_def, h]
theorem petzRenyiDiv_of_not_isAdmissiblePair (α : ℝ) {ρ σ : Matrix n n ℂ}
    (h : ¬IsAdmissiblePair ρ σ) : petzRenyiDiv α ρ σ = ⊤ := by simp [petzRenyiDiv_def, h]
@[simp] theorem petzRenyiDiv_eq_top_iff (α : ℝ) (ρ σ : Matrix n n ℂ) :
    petzRenyiDiv α ρ σ = ⊤ ↔ ¬IsAdmissiblePair ρ σ :=
  ⟨fun h hadm ↦ EReal.coe_ne_top _ (by rwa [petzRenyiDiv_of_isAdmissiblePair α hadm] at h),
    petzRenyiDiv_of_not_isAdmissiblePair α⟩

/-- Sandwiched quantum Rényi divergence:
`(α - 1)⁻¹ ln Tr[(σ^{(1 - α)/(2α)} ρ σ^{(1 - α)/(2α)})^α]` on admissible pairs, and `⊤`
otherwise. -/
def sandwichedRenyiDiv (α : ℝ) (ρ σ : Matrix n n ℂ) : EReal :=
  let _ := Classical.propDecidable (IsAdmissiblePair ρ σ)
  if IsAdmissiblePair ρ σ then
    (((α - 1)⁻¹ *
      Real.log (((σ ^ ((1 - α) / (2 * α)) * ρ * σ ^ ((1 - α) / (2 * α))) ^ α).trace.re) : ℝ) :
        EReal)
  else ⊤

theorem sandwichedRenyiDiv_def (α : ℝ) (ρ σ : Matrix n n ℂ) : sandwichedRenyiDiv α ρ σ =
    let _ := Classical.propDecidable (IsAdmissiblePair ρ σ)
    if IsAdmissiblePair ρ σ then
      (((α - 1)⁻¹ * Real.log (((σ ^ ((1 - α) / (2 * α)) * ρ *
        σ ^ ((1 - α) / (2 * α))) ^ α).trace.re) : ℝ) : EReal)
    else ⊤ := by rfl
theorem sandwichedRenyiDiv_of_isAdmissiblePair (α : ℝ) {ρ σ : Matrix n n ℂ}
    (h : IsAdmissiblePair ρ σ) : sandwichedRenyiDiv α ρ σ =
      (((α - 1)⁻¹ * Real.log (((σ ^ ((1 - α) / (2 * α)) * ρ *
        σ ^ ((1 - α) / (2 * α))) ^ α).trace.re) : ℝ) : EReal) := by
  simp [sandwichedRenyiDiv_def, h]
theorem sandwichedRenyiDiv_of_not_isAdmissiblePair (α : ℝ) {ρ σ : Matrix n n ℂ}
    (h : ¬IsAdmissiblePair ρ σ) : sandwichedRenyiDiv α ρ σ = ⊤ := by
  simp [sandwichedRenyiDiv_def, h]
@[simp] theorem sandwichedRenyiDiv_eq_top_iff (α : ℝ) (ρ σ : Matrix n n ℂ) :
    sandwichedRenyiDiv α ρ σ = ⊤ ↔ ¬IsAdmissiblePair ρ σ :=
  ⟨fun h hadm ↦ EReal.coe_ne_top _ (by rwa [sandwichedRenyiDiv_of_isAdmissiblePair α hadm] at h),
    sandwichedRenyiDiv_of_not_isAdmissiblePair α⟩
end QuantumRenyiRefs

/-! ### Section 4: Cu-Q Relative Rényi Functional, Support Compression, and Regularization -/
section CuQFunctional
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Quantum relative surprisal operator `ln ρ - ln σ`. -/
def quantumRelSurprisal (ρ σ : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log ρ - cfc Real.log σ
theorem quantumRelSurprisal_def (ρ σ : Matrix n n ℂ) :
    quantumRelSurprisal ρ σ = cfc Real.log ρ - cfc Real.log σ := by rfl
theorem isHermitian_quantumRelSurprisal (ρ σ : Matrix n n ℂ) :
    (quantumRelSurprisal ρ σ).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr ((cfc_predicate Real.log ρ).sub (cfc_predicate Real.log σ))

/-- Compression of `ln ρ - ln σ` onto `supp(ρ)` via `Matrix.supportIsometry hρ`. -/
def supportRelSurprisal {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) :
    Matrix (SupportIdx hρ) (SupportIdx hρ) ℂ :=
  cfc Real.log (supportState hρ) - (supportIsometry hρ)ᴴ * cfc Real.log σ * supportIsometry hρ
theorem supportRelSurprisal_def {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) :
    supportRelSurprisal hρ σ = cfc Real.log (supportState hρ) -
      (supportIsometry hρ)ᴴ * cfc Real.log σ * supportIsometry hρ := by rfl

/-- Because `Real.log 0 = 0`, `supportRelSurprisal hρ σ = Vᴴ * (ln ρ - ln σ) * V`. -/
theorem supportRelSurprisal_eq_conj {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) :
    supportRelSurprisal hρ σ =
      (supportIsometry hρ)ᴴ * quantumRelSurprisal ρ σ * supportIsometry hρ := by
  have hlogρ : cfc Real.log ρ =
      supportIsometry hρ * cfc Real.log (supportState hρ) * (supportIsometry hρ)ᴴ := by
    conv_lhs => rw [← supportIsometry_conj_supportState hρ]
    exact cfc_conj_of_conjTranspose_mul_self (conjTranspose_mul_supportIsometry hρ) Real.log_zero _
  rw [supportRelSurprisal_def, quantumRelSurprisal_def, Matrix.mul_sub, Matrix.sub_mul, hlogρ]
  congr 1; symm
  calc (supportIsometry hρ)ᴴ *
        (supportIsometry hρ * cfc Real.log (supportState hρ) * (supportIsometry hρ)ᴴ) *
        supportIsometry hρ
      = ((supportIsometry hρ)ᴴ * supportIsometry hρ) * cfc Real.log (supportState hρ) *
          ((supportIsometry hρ)ᴴ * supportIsometry hρ) := by simp only [Matrix.mul_assoc]
    _ = cfc Real.log (supportState hρ) := by
        rw [conjTranspose_mul_supportIsometry, Matrix.one_mul, Matrix.mul_one]

theorem isHermitian_supportRelSurprisal {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix n n ℂ) : (supportRelSurprisal hρ σ).IsHermitian := by
  rw [supportRelSurprisal_eq_conj, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, (isHermitian_quantumRelSurprisal ρ σ).eq, Matrix.mul_assoc]

theorem trace_supportState_mul_supportRelSurprisal {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix n n ℂ) :
    (supportState hρ * supportRelSurprisal hρ σ).trace = (ρ * quantumRelSurprisal ρ σ).trace := by
  rw [supportRelSurprisal_eq_conj, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    supportIsometry_conj_supportState]

theorem re_trace_supportState_mul_supportRelSurprisal {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix n n ℂ) :
    (supportState hρ * supportRelSurprisal hρ σ).trace.re =
      (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace.re := by
  simpa [quantumRelSurprisal_def] using
    congrArg Complex.re (trace_supportState_mul_supportRelSurprisal hρ σ)

theorem toReal_relativeEntropy_eq_re_trace_supportState {ρ σ : Matrix n n ℂ}
    (h : IsAdmissiblePair ρ σ) :
    (ρ.relativeEntropy σ).toReal =
      (supportState h.isDensityMatrix_left.posSemidef *
        supportRelSurprisal h.isDensityMatrix_left.posSemidef σ).trace.re := by
  rw [relativeEntropy_of_ker_le h.ker_le, EReal.toReal_coe,
    re_trace_supportState_mul_supportRelSurprisal]; rfl

open scoped Matrix.Norms.Operator in
private lemma exp_conj_of_unitary {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {W : Matrix m k ℂ} (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (A : Matrix m m ℂ) : exp (Wᴴ * A * W) = Wᴴ * exp A * W := by
  have hpow (r : ℕ) : (Wᴴ * A * W) ^ r = Wᴴ * A ^ r * W := by
    induction r with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hW1]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      calc Wᴴ * A ^ r * W * (Wᴴ * A * W) = Wᴴ * A ^ r * (W * Wᴴ) * A * W := by
            simp only [Matrix.mul_assoc]
        _ = Wᴴ * (A ^ r * A) * W := by rw [hW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let f : Matrix m m ℂ →L[ℚ] Matrix k k ℂ :=
    { toFun := fun X ↦ Wᴴ * X * W
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  have hsum : HasSum (fun r : ℕ ↦ (r.factorial⁻¹ : ℚ) • (Wᴴ * A * W) ^ r) (Wᴴ * exp A * W) := by
    convert (exp_series_hasSum_exp' (𝕂 := ℚ) A).map f.toAddMonoidHom f.continuous using 1
    · funext r
      change (r.factorial⁻¹ : ℚ) • (Wᴴ * A * W) ^ r = Wᴴ * ((r.factorial⁻¹ : ℚ) • A ^ r) * W
      rw [hpow r, Matrix.mul_smul, Matrix.smul_mul]
    · rfl
  exact (exp_series_hasSum_exp' (𝕂 := ℚ) (Wᴴ * A * W)).unique hsum

private lemma supportIsometry_mul_conjTranspose_eq_cfc {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    supportIsometry hρ * (supportIsometry hρ)ᴴ =
      cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) ρ := by
  have hS : cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) (supportState hρ) = 1 := by
    rw [show cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) (supportState hρ) =
        cfc (fun _ : ℝ ↦ (1 : ℝ)) (supportState hρ) from cfc_congr fun x hx ↦ by
          have hp := (isStrictlyPositive_iff_posDef.mpr (posDef_supportState hρ)).spectrum_pos hx
          simp [hp.ne'],
      cfc_const_one ℝ (supportState hρ) (posDef_supportState hρ).isHermitian.isSelfAdjoint]
  conv_rhs => rw [← supportIsometry_conj_supportState hρ]
  rw [cfc_conj_of_conjTranspose_mul_self (conjTranspose_mul_supportIsometry hρ) (by simp), hS,
    Matrix.mul_one]

private lemma supportIsometry_mul_conjTranspose_of_posDef {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    supportIsometry hρ.posSemidef * (supportIsometry hρ.posSemidef)ᴴ = 1 := by
  rw [supportIsometry_mul_conjTranspose_eq_cfc hρ.posSemidef,
    show cfc (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) ρ = cfc (fun _ : ℝ ↦ (1 : ℝ)) ρ from
      cfc_congr fun x hx ↦ by simp [(isStrictlyPositive_iff_posDef.mpr hρ).spectrum_pos hx |>.ne'],
    cfc_const_one ℝ ρ hρ.isHermitian.isSelfAdjoint]

/-- Support-compressed moment-generating functional `τ ↦ re Tr(ρ_supp e^{τ ΔΞ_supp})`. -/
def cuQGenFun (ρ σ : Matrix n n ℂ) (τ : ℝ) : ℝ :=
  let _ := Classical.propDecidable ρ.PosSemidef
  if hρ : ρ.PosSemidef then ((supportState hρ * exp (τ • supportRelSurprisal hρ σ)).trace).re
  else 0

theorem cuQGenFun_of_posSemidef {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ)
    (τ : ℝ) :
    cuQGenFun ρ σ τ = ((supportState hρ * exp (τ • supportRelSurprisal hρ σ)).trace).re := by
  simp [cuQGenFun, hρ]
theorem cuQGenFun_of_not_posSemidef {ρ : Matrix n n ℂ} (hρ : ¬ρ.PosSemidef) (σ : Matrix n n ℂ)
    (τ : ℝ) : cuQGenFun ρ σ τ = 0 := by simp [cuQGenFun, hρ]

/-- For positive definite `ρ`, `cuQGenFun ρ σ τ = re Tr(ρ e^{τ (ln ρ - ln σ)})`. -/
theorem cuQGenFun_of_posDef {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (σ : Matrix n n ℂ) (τ : ℝ) :
    cuQGenFun ρ σ τ = (ρ * exp (τ • quantumRelSurprisal ρ σ)).trace.re := by
  rw [cuQGenFun_of_posSemidef hρ.posSemidef, supportRelSurprisal_eq_conj,
    show τ • ((supportIsometry hρ.posSemidef)ᴴ * quantumRelSurprisal ρ σ *
      supportIsometry hρ.posSemidef) = (supportIsometry hρ.posSemidef)ᴴ *
      (τ • quantumRelSurprisal ρ σ) * supportIsometry hρ.posSemidef by
        simp only [Matrix.mul_smul, Matrix.smul_mul],
    exp_conj_of_unitary (conjTranspose_mul_supportIsometry hρ.posSemidef)
      (supportIsometry_mul_conjTranspose_of_posDef hρ)]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    supportIsometry_conj_supportState hρ.posSemidef]

private lemma re_trace_supportState_mul_cfc {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix n n ℂ) (f : ℝ → ℝ) :
    let hΔ := isHermitian_supportRelSurprisal hρ σ
    (supportState hρ * cfc f (supportRelSurprisal hρ σ)).trace.re =
      ∑ j : SupportIdx hρ, (⟪hΔ.eigenvectorBasis j,
        (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re * f (hΔ.eigenvalues j) := by
  intro hΔ
  set U : Matrix (SupportIdx hρ) (SupportIdx hρ) ℂ := ↑hΔ.eigenvectorUnitary
  have hdiag : (supportState hρ * cfc f (supportRelSurprisal hρ σ)).trace =
      ∑ j : SupportIdx hρ, (star U * supportState hρ * U) j j * (f (hΔ.eigenvalues j) : ℂ) := by
    rw [hΔ.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      ← Matrix.mul_assoc (supportState hρ), trace_mul_cycle, ← Matrix.mul_assoc]
    simp [U, Matrix.trace, Matrix.mul_diagonal]
  have hentry (j : SupportIdx hρ) : (star U * supportState hρ * U) j j =
      ⟪hΔ.eigenvectorBasis j, (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ := by
    simp only [Matrix.mul_apply, Matrix.star_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, toLpLin_apply, mulVec, Finset.sum_mul, Pi.star_apply, RCLike.star_def,
      IsHermitian.eigenvectorUnitary_apply, U]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hentry j, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma re_trace_supportState_mul_pow_exp {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix n n ℂ) (k : ℕ) (τ : ℝ) :
    let hΔ := isHermitian_supportRelSurprisal hρ σ
    (supportState hρ * (supportRelSurprisal hρ σ ^ k *
        exp (τ • supportRelSurprisal hρ σ))).trace.re =
      ∑ j : SupportIdx hρ,
        (⟪hΔ.eigenvectorBasis j,
          (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re *
          (hΔ.eigenvalues j ^ k * Real.exp (τ * hΔ.eigenvalues j)) := by
  intro hΔ
  have hexp : exp (τ • supportRelSurprisal hρ σ) =
      cfc (fun x : ℝ ↦ Real.exp (τ * x)) (supportRelSurprisal hρ σ) := by
    rw [← (hΔ.smul (IsSelfAdjoint.all τ)).cfc_exp,
      ← cfc_comp_smul τ Real.exp _ Real.continuous_exp.continuousOn hΔ.isSelfAdjoint]; rfl
  rw [show supportRelSurprisal hρ σ ^ k * exp (τ • supportRelSurprisal hρ σ) =
      cfc (fun x : ℝ ↦ x ^ k * Real.exp (τ * x)) (supportRelSurprisal hρ σ) by
    rw [← cfc_pow_id (R := ℝ) (supportRelSurprisal hρ σ) k hΔ.isSelfAdjoint, hexp,
      ← cfc_mul (R := ℝ) _ _ _
        ((supportRelSurprisal hρ σ).finite_real_spectrum.continuousOn _)
        ((supportRelSurprisal hρ σ).finite_real_spectrum.continuousOn _)]]
  exact re_trace_supportState_mul_cfc hρ σ (fun x : ℝ ↦ x ^ k * Real.exp (τ * x))

/-- Spectral weights `⟨vⱼ | ρ_supp | vⱼ⟩` in the eigenbasis of `ΔΞ_supp` are strictly positive. -/
theorem re_inner_supportState_eigenvector_pos {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix n n ℂ) (j : SupportIdx hρ) :
    let hΔ := isHermitian_supportRelSurprisal hρ σ
    0 < (⟪hΔ.eigenvectorBasis j,
      (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re := by
  intro hΔ
  have hne : (hΔ.eigenvectorBasis j).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hΔ.eigenvectorBasis.orthonormal.1 j
    rw [show hΔ.eigenvectorBasis j = 0 from PiLp.ext fun i ↦ congrFun h0 i, norm_zero] at hnorm
    exact zero_ne_one hnorm
  rw [show ⟪hΔ.eigenvectorBasis j, (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ =
      star (hΔ.eigenvectorBasis j).ofLp ⬝ᵥ supportState hρ *ᵥ (hΔ.eigenvectorBasis j).ofLp by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, toLpLin_apply, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  exact (Complex.pos_iff.mp ((posDef_supportState hρ).dotProduct_mulVec_pos hne)).1

/-- The spectral weights `⟨vⱼ | ρ_supp | vⱼ⟩` sum to `re Tr(ρ)`. -/
theorem sum_re_inner_supportState_eigenvector {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix n n ℂ) :
    let hΔ := isHermitian_supportRelSurprisal hρ σ
    ∑ j : SupportIdx hρ, (⟪hΔ.eigenvectorBasis j,
      (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re = ρ.trace.re := by
  intro hΔ
  have h := re_trace_supportState_mul_cfc hρ σ (fun _ : ℝ ↦ (1 : ℝ))
  simp only [cfc_const_one ℝ _ hΔ.isSelfAdjoint, mul_one, trace_supportState] at h; exact h.symm

/-- Spectral decomposition of `cuQGenFun`:
`cuQGenFun ρ σ τ = ∑ j, ⟨vⱼ | ρ_supp | vⱼ⟩ e^{τ λⱼ}` in an eigenbasis of `supportRelSurprisal`. -/
theorem cuQGenFun_eq_sum_exp {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) (τ : ℝ) :
    let hΔ := isHermitian_supportRelSurprisal hρ σ
    cuQGenFun ρ σ τ = ∑ j : SupportIdx hρ, (⟪hΔ.eigenvectorBasis j,
      (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re *
        Real.exp (τ * hΔ.eigenvalues j) := by
  rw [cuQGenFun_of_posSemidef hρ]
  simpa only [pow_zero, Matrix.one_mul, one_mul] using re_trace_supportState_mul_pow_exp hρ σ 0 τ

theorem cuQGenFun_pos {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hne : ρ ≠ 0) (σ : Matrix n n ℂ)
    (τ : ℝ) : 0 < cuQGenFun ρ σ τ := by
  rw [cuQGenFun_eq_sum_exp hρ σ τ]
  have : Nonempty (SupportIdx hρ) := nonempty_supportIdx_of_ne_zero hρ hne
  exact Finset.sum_pos
    (fun j _ ↦ mul_pos (re_inner_supportState_eigenvector_pos hρ σ j) (Real.exp_pos _))
    Finset.univ_nonempty

theorem cuQGenFun_pos_of_isDensityMatrix {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) (τ : ℝ) : 0 < cuQGenFun ρ σ τ :=
  cuQGenFun_pos hρ.posSemidef (fun h0 ↦ by have htr := hρ.trace; simp [h0] at htr) σ τ

theorem cuQGenFun_zero {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) :
    cuQGenFun ρ σ 0 = ρ.trace.re := by
  rw [cuQGenFun_of_posSemidef hρ, zero_smul, exp_zero, Matrix.mul_one, trace_supportState]

theorem cuQGenFun_zero_of_isDensityMatrix {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) : cuQGenFun ρ σ 0 = 1 := by
  rw [cuQGenFun_zero hρ.posSemidef, hρ.trace, Complex.one_re]

/-- Isometric conjugation invariance of `cuQGenFun` for any `W : Matrix m n ℂ` (`Wᴴ * W = 1`). -/
theorem cuQGenFun_eq_of_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) (ρ σ : Matrix n n ℂ) (τ : ℝ) :
    cuQGenFun (W * ρ * Wᴴ) (W * σ * Wᴴ) τ = cuQGenFun ρ σ τ := by
  by_cases hρ : ρ.PosSemidef
  · have hρ' : (W * ρ * Wᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same W
    rw [cuQGenFun_of_posSemidef hρ', cuQGenFun_of_posSemidef hρ]
    set V := supportIsometry hρ; set V' := supportIsometry hρ'
    have hV : Vᴴ * V = 1 := conjTranspose_mul_supportIsometry hρ
    have hV' : V'ᴴ * V' = 1 := conjTranspose_mul_supportIsometry hρ'
    have hproj : V' * V'ᴴ = W * (V * Vᴴ) * Wᴴ := by
      rw [supportIsometry_mul_conjTranspose_eq_cfc hρ', supportIsometry_mul_conjTranspose_eq_cfc hρ]
      exact cfc_conj_of_conjTranspose_mul_self hW (by simp) ρ
    have hWprojW : Wᴴ * (V' * V'ᴴ) * W = V * Vᴴ := by
      rw [hproj]; calc Wᴴ * (W * (V * Vᴴ) * Wᴴ) * W
          = (Wᴴ * W) * (V * Vᴴ) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
    set U : Matrix (SupportIdx hρ') (SupportIdx hρ) ℂ := V'ᴴ * W * V
    have hU1 : Uᴴ * U = 1 := by
      calc Uᴴ * U = Vᴴ * (Wᴴ * (V' * V'ᴴ) * W) * V := by
            simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Vᴴ * V) * (Vᴴ * V) := by rw [hWprojW]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV, Matrix.one_mul]
    have hU2 : U * Uᴴ = 1 := by
      calc U * Uᴴ = V'ᴴ * (W * (V * Vᴴ) * Wᴴ) * V' := by
            simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (V'ᴴ * V') * (V'ᴴ * V') := by rw [← hproj]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV', Matrix.one_mul]
    have hS : Uᴴ * supportState hρ' * U = supportState hρ := by
      calc Uᴴ * supportState hρ' * U = Vᴴ * Wᴴ * (V' * supportState hρ' * V'ᴴ) * W * V := by
            simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Vᴴ * (Wᴴ * W) * ρ * (Wᴴ * W) * V := by
            rw [supportIsometry_conj_supportState hρ']; simp only [Matrix.mul_assoc]
        _ = supportState hρ := by rw [hW, Matrix.mul_one, Matrix.mul_one, supportState_def]
    have hΔ : Uᴴ * supportRelSurprisal hρ' (W * σ * Wᴴ) * U = supportRelSurprisal hρ σ := by
      rw [supportRelSurprisal_eq_conj hρ', supportRelSurprisal_eq_conj hρ,
        show quantumRelSurprisal (W * ρ * Wᴴ) (W * σ * Wᴴ) = W * quantumRelSurprisal ρ σ * Wᴴ by
          rw [quantumRelSurprisal_def, quantumRelSurprisal_def,
            cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
            cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ, Matrix.mul_sub, Matrix.sub_mul]]
      calc Uᴴ * (V'ᴴ * (W * quantumRelSurprisal ρ σ * Wᴴ) * V') * U
          = Vᴴ * (Wᴴ * (V' * V'ᴴ) * W) * quantumRelSurprisal ρ σ *
              (Wᴴ * (V' * V'ᴴ) * W) * V := by
            simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Vᴴ * V) * (Vᴴ * quantumRelSurprisal ρ σ * V) * (Vᴴ * V) := by
            rw [hWprojW]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * quantumRelSurprisal ρ σ * V := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    have hexp : exp (τ • supportRelSurprisal hρ σ) =
        Uᴴ * exp (τ • supportRelSurprisal hρ' (W * σ * Wᴴ)) * U := by
      rw [← hΔ, show τ • (Uᴴ * supportRelSurprisal hρ' (W * σ * Wᴴ) * U) =
        Uᴴ * (τ • supportRelSurprisal hρ' (W * σ * Wᴴ)) * U by
          simp only [Matrix.mul_smul, Matrix.smul_mul]]
      exact exp_conj_of_unitary hU1 hU2 _
    rw [hexp, ← hS]; congr 1; symm
    calc (Uᴴ * supportState hρ' * U *
            (Uᴴ * exp (τ • supportRelSurprisal hρ' (W * σ * Wᴴ)) * U)).trace
        = (U * (Uᴴ * supportState hρ' * (U * Uᴴ) *
            exp (τ • supportRelSurprisal hρ' (W * σ * Wᴴ)))).trace := by
          rw [← Matrix.mul_assoc, trace_mul_comm _ U]; simp only [Matrix.mul_assoc]
      _ = (supportState hρ' * exp (τ • supportRelSurprisal hρ' (W * σ * Wᴴ))).trace := by
          rw [hU2, Matrix.mul_one, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U Uᴴ, hU2,
            Matrix.one_mul]
  · rw [cuQGenFun_of_not_posSemidef (mt (posSemidef_conj_iff_of_conjTranspose_mul_self hW).mp hρ),
      cuQGenFun_of_not_posSemidef hρ]

/-- Non-commutative cumulant-generating functional `τ ↦ ln (cuQGenFun ρ σ τ)`. -/
def cuQCGF (ρ σ : Matrix n n ℂ) (τ : ℝ) : ℝ := Real.log (cuQGenFun ρ σ τ)
theorem cuQCGF_def (ρ σ : Matrix n n ℂ) (τ : ℝ) :
    cuQCGF ρ σ τ = Real.log (cuQGenFun ρ σ τ) := by rfl
theorem cuQCGF_zero {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) :
    cuQCGF ρ σ 0 = 0 := by rw [cuQCGF_def, cuQGenFun_zero_of_isDensityMatrix hρ, Real.log_one]
theorem cuQCGF_eq_of_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) (ρ σ : Matrix n n ℂ) (τ : ℝ) :
    cuQCGF (W * ρ * Wᴴ) (W * σ * Wᴴ) τ = cuQCGF ρ σ τ := by
  rw [cuQCGF_def, cuQCGF_def, cuQGenFun_eq_of_isometry_conj hW]

/-- `τ ↦ cuQGenFun ρ σ τ` is real-analytic on all of `ℝ`. -/
theorem analyticOnNhd_cuQGenFun {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) :
    AnalyticOnNhd ℝ (cuQGenFun ρ σ) Set.univ := by
  rw [show cuQGenFun ρ σ = fun τ ↦ ∑ j : SupportIdx hρ,
      (⟪(isHermitian_supportRelSurprisal hρ σ).eigenvectorBasis j,
        (supportState hρ).toEuclideanLin
          ((isHermitian_supportRelSurprisal hρ σ).eigenvectorBasis j)⟫_ℂ).re *
        Real.exp (τ * (isHermitian_supportRelSurprisal hρ σ).eigenvalues j) from
      funext fun τ ↦ cuQGenFun_eq_sum_exp hρ σ τ]
  exact fun _ _ ↦ Finset.analyticAt_fun_sum Finset.univ fun _ _ ↦
    analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_id.mul analyticAt_const))

/-- `τ ↦ cuQCGF ρ σ τ` is real-analytic on all of `ℝ` for every density matrix `ρ`. -/
theorem analyticOnNhd_cuQCGF {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) :
    AnalyticOnNhd ℝ (cuQCGF ρ σ) Set.univ :=
  (analyticOnNhd_cuQGenFun hρ.posSemidef σ).log fun τ _ ↦ cuQGenFun_pos_of_isDensityMatrix hρ σ τ

/-- Normalized cumulant-generating functional `(α - 1)⁻¹ * cuQCGF ρ σ (α - 1)`. -/
def cuQRenyiReal (α : ℝ) (ρ σ : Matrix n n ℂ) : ℝ := (α - 1)⁻¹ * cuQCGF ρ σ (α - 1)
theorem cuQRenyiReal_def (α : ℝ) (ρ σ : Matrix n n ℂ) :
    cuQRenyiReal α ρ σ = (α - 1)⁻¹ * cuQCGF ρ σ (α - 1) := by rfl
theorem cuQRenyiReal_eq_of_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) (α : ℝ) (ρ σ : Matrix n n ℂ) :
    cuQRenyiReal α (W * ρ * Wᴴ) (W * σ * Wᴴ) = cuQRenyiReal α ρ σ := by
  rw [cuQRenyiReal_def, cuQRenyiReal_def, cuQCGF_eq_of_isometry_conj hW]

/-- Cumulant-based quantum relative Rényi functional:
`(α - 1)⁻¹ ln Tr(ρ_supp e^{(α - 1) ΔΞ_supp})` on admissible pairs, and `⊤` otherwise. -/
def cuQRenyi (α : ℝ) (ρ σ : Matrix n n ℂ) : EReal :=
  let _ := Classical.propDecidable (IsAdmissiblePair ρ σ)
  if IsAdmissiblePair ρ σ then (cuQRenyiReal α ρ σ : EReal) else ⊤

theorem cuQRenyi_def (α : ℝ) (ρ σ : Matrix n n ℂ) : cuQRenyi α ρ σ =
    let _ := Classical.propDecidable (IsAdmissiblePair ρ σ)
    if IsAdmissiblePair ρ σ then (cuQRenyiReal α ρ σ : EReal) else ⊤ := by rfl
theorem cuQRenyi_of_isAdmissiblePair (α : ℝ) {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    cuQRenyi α ρ σ = (cuQRenyiReal α ρ σ : EReal) := by simp [cuQRenyi_def, h]
theorem cuQRenyi_of_not_isAdmissiblePair (α : ℝ) {ρ σ : Matrix n n ℂ}
    (h : ¬IsAdmissiblePair ρ σ) : cuQRenyi α ρ σ = ⊤ := by simp [cuQRenyi_def, h]
@[simp] theorem cuQRenyi_eq_top_iff (α : ℝ) (ρ σ : Matrix n n ℂ) :
    cuQRenyi α ρ σ = ⊤ ↔ ¬IsAdmissiblePair ρ σ :=
  ⟨fun h hadm ↦ EReal.coe_ne_top _ (by rwa [cuQRenyi_of_isAdmissiblePair α hadm] at h),
    cuQRenyi_of_not_isAdmissiblePair α⟩

theorem cuQRenyi_eq_of_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) (α : ℝ) (ρ σ : Matrix n n ℂ) :
    cuQRenyi α (W * ρ * Wᴴ) (W * σ * Wᴴ) = cuQRenyi α ρ σ := by
  by_cases h : IsAdmissiblePair ρ σ
  · rw [cuQRenyi_of_isAdmissiblePair α ((isAdmissiblePair_conj_iff_of_isometry hW).mpr h),
      cuQRenyi_of_isAdmissiblePair α h, cuQRenyiReal_eq_of_isometry_conj hW]
  · rw [cuQRenyi_of_not_isAdmissiblePair α (mt (isAdmissiblePair_conj_iff_of_isometry hW).mp h),
      cuQRenyi_of_not_isAdmissiblePair α h]

/-- Regularized density operator `ρ_ε := (1 - ε) ρ + (ε / d) I`. -/
def regState (ρ : Matrix n n ℂ) (ε : ℝ) : Matrix n n ℂ :=
  (1 - ε) • ρ + (ε / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ)
theorem regState_def (ρ : Matrix n n ℂ) (ε : ℝ) :
    regState ρ ε = (1 - ε) • ρ + (ε / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ) := by rfl
@[simp] theorem regState_zero (ρ : Matrix n n ℂ) : regState ρ 0 = ρ := by simp [regState_def]

/-- Loewner lower bound `(ε / d) I ≤ regState ρ ε` for positive semidefinite `ρ` and `ε ≤ 1`. -/
theorem loewner_le_regState {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {ε : ℝ} (hε : ε ≤ 1) :
    (ε / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ) ≤ regState ρ ε := by
  rw [Matrix.le_iff, regState_def, add_sub_cancel_right]; exact hρ.smul (sub_nonneg.mpr hε)

theorem posDef_regState {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) {ε : ℝ}
    (hε : ε ∈ Set.Ioc 0 1) : (regState ρ ε).PosDef := by
  have : Nonempty n := hρ.nonempty
  have h1 : ((1 - ε) • ρ).PosSemidef := hρ.posSemidef.smul (sub_nonneg.mpr hε.2)
  have h2 : ((ε / (Fintype.card n : ℝ)) • (1 : Matrix n n ℂ)).PosDef :=
    PosDef.one.smul (div_pos hε.1 (Nat.cast_pos.mpr Fintype.card_pos))
  rw [regState_def]
  exact PosDef.of_dotProduct_mulVec_pos (h1.isHermitian.add h2.isHermitian) fun x hx ↦ by
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg x) (h2.dotProduct_mulVec_pos hx)

theorem isDensityMatrix_regState {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) {ε : ℝ}
    (hε : ε ∈ Set.Icc 0 1) : (regState ρ ε).IsDensityMatrix := by
  have : Nonempty n := hρ.nonempty
  rw [show regState ρ ε = (1 - ε) • ρ + ε • ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) by
    rw [regState_def, smul_smul, div_eq_mul_inv]]
  exact convex_setOf_isDensityMatrix hρ isDensityMatrix_inv_card_smul_one
    (sub_nonneg.mpr hε.2) hε.1 (sub_add_cancel 1 ε)

theorem isAdmissiblePair_regState {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    IsAdmissiblePair (regState ρ ε) (regState σ ε) :=
  IsAdmissiblePair.of_posDef (posDef_regState hρ hε) (posDef_regState hσ hε)
    (isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε)).trace
    (isDensityMatrix_regState hσ (Set.Ioc_subset_Icc_self hε)).trace

theorem regState_commutator (ρ σ : Matrix n n ℂ) (ε : ℝ) :
    regState ρ ε * regState σ ε - regState σ ε * regState ρ ε =
      (1 - ε) ^ 2 • (ρ * σ - σ * ρ) := by
  simp only [regState_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, smul_sub]
  rw [sq, mul_comm (1 - ε) (ε / (Fintype.card n : ℝ))]; abel

theorem tendsto_regState (ρ : Matrix n n ℂ) : Tendsto (regState ρ) (𝓝 0) (𝓝 ρ) := by
  have hcont : Continuous (regState ρ) := by unfold regState; fun_prop
  simpa only [regState_zero] using hcont.tendsto 0

/-- Regularized cumulant-based quantum relative Rényi functional `cuQRenyiReal α ρ_ε σ_ε`. -/
def regCuQRenyi (α : ℝ) (ρ σ : Matrix n n ℂ) (ε : ℝ) : ℝ :=
  cuQRenyiReal α (regState ρ ε) (regState σ ε)
theorem regCuQRenyi_def (α : ℝ) (ρ σ : Matrix n n ℂ) (ε : ℝ) :
    regCuQRenyi α ρ σ ε = cuQRenyiReal α (regState ρ ε) (regState σ ε) := by rfl

theorem regCuQRenyi_eq (α : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) : regCuQRenyi α ρ σ ε =
      (α - 1)⁻¹ * Real.log ((regState ρ ε *
        exp ((α - 1) • (cfc Real.log (regState ρ ε) - cfc Real.log (regState σ ε)))).trace.re) := by
  rw [regCuQRenyi_def, cuQRenyiReal_def, cuQCGF_def,
    cuQGenFun_of_posDef (posDef_regState hρ hε), quantumRelSurprisal_def]
end CuQFunctional

/-! ### Section 5: Cumulants, Local Taylor Expansion, and Asymptotics (Section 4) -/
section Cumulants
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `k`-th non-commutative cumulant `(d^k / dτ^k) cuQCGF ρ σ τ |_{τ = 0}`. -/
def cuQCumulant (ρ σ : Matrix n n ℂ) (k : ℕ) : ℝ := iteratedDeriv k (cuQCGF ρ σ) 0
theorem cuQCumulant_def (ρ σ : Matrix n n ℂ) (k : ℕ) :
    cuQCumulant ρ σ k = iteratedDeriv k (cuQCGF ρ σ) 0 := by rfl

private lemma hasDerivAt_re_trace_supportState_mul_pow_exp {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) (k : ℕ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (supportState hρ * (supportRelSurprisal hρ σ ^ k *
          exp (t • supportRelSurprisal hρ σ))).trace.re)
      ((supportState hρ * (supportRelSurprisal hρ σ ^ (k + 1) *
          exp (τ • supportRelSurprisal hρ σ))).trace.re) τ := by
  set hΔ := isHermitian_supportRelSurprisal hρ σ
  set w : SupportIdx hρ → ℝ := fun j ↦
    (⟪hΔ.eigenvectorBasis j, (supportState hρ).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re
  rw [show (fun t : ℝ ↦ (supportState hρ * (supportRelSurprisal hρ σ ^ k *
        exp (t • supportRelSurprisal hρ σ))).trace.re) = fun t : ℝ ↦ ∑ j : SupportIdx hρ,
        w j * (hΔ.eigenvalues j ^ k * Real.exp (t * hΔ.eigenvalues j)) from
      funext fun t ↦ re_trace_supportState_mul_pow_exp hρ σ k t,
    re_trace_supportState_mul_pow_exp hρ σ (k + 1) τ]
  have hterm (j : SupportIdx hρ) :
      HasDerivAt (fun t : ℝ ↦ w j * (hΔ.eigenvalues j ^ k * Real.exp (t * hΔ.eigenvalues j)))
        (w j * (hΔ.eigenvalues j ^ (k + 1) * Real.exp (τ * hΔ.eigenvalues j))) τ := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * hΔ.eigenvalues j))
        (Real.exp (τ * hΔ.eigenvalues j) * hΔ.eigenvalues j) τ := by
      simpa only [Function.comp_def, id_eq, one_mul] using
        (Real.hasDerivAt_exp (τ * hΔ.eigenvalues j)).comp τ
          ((hasDerivAt_id τ).mul_const (hΔ.eigenvalues j))
    convert (hexp.const_mul (hΔ.eigenvalues j ^ k)).const_mul (w j) using 1; ring
  simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j

/-- Derivative of `τ ↦ cuQGenFun ρ σ τ`. -/
theorem hasDerivAt_cuQGenFun {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) (τ : ℝ) :
    HasDerivAt (cuQGenFun ρ σ) ((supportState hρ *
        (supportRelSurprisal hρ σ * exp (τ • supportRelSurprisal hρ σ))).trace.re) τ := by
  rw [show cuQGenFun ρ σ = fun t : ℝ ↦ (supportState hρ * (supportRelSurprisal hρ σ ^ 0 *
        exp (t • supportRelSurprisal hρ σ))).trace.re from
      funext fun t ↦ by rw [cuQGenFun_of_posSemidef hρ, pow_zero, Matrix.one_mul]]
  simpa only [zero_add, pow_one] using hasDerivAt_re_trace_supportState_mul_pow_exp hρ σ 0 τ

/-- Derivative of the cumulant-generating functional `τ ↦ cuQCGF ρ σ τ`. -/
theorem hasDerivAt_cuQCGF {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) (τ : ℝ) :
    HasDerivAt (cuQCGF ρ σ) (((supportState hρ.posSemidef * (supportRelSurprisal hρ.posSemidef σ *
        exp (τ • supportRelSurprisal hρ.posSemidef σ))).trace.re) / cuQGenFun ρ σ τ) τ :=
  (hasDerivAt_cuQGenFun hρ.posSemidef σ τ).log (cuQGenFun_pos_of_isDensityMatrix hρ σ τ).ne'

theorem cuQCumulant_zero {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) :
    cuQCumulant ρ σ 0 = 0 := by rw [cuQCumulant_def, iteratedDeriv_zero, cuQCGF_zero hρ]

/-- The first cumulant coincides with the Umegaki quantum relative entropy on admissible pairs. -/
theorem cuQCumulant_one {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    cuQCumulant ρ σ 1 = (ρ.relativeEntropy σ).toReal := by
  have hρ := h.isDensityMatrix_left
  rw [cuQCumulant_def, iteratedDeriv_one, (hasDerivAt_cuQCGF hρ σ 0).deriv, zero_smul, exp_zero,
    Matrix.mul_one, cuQGenFun_zero_of_isDensityMatrix hρ, div_one,
    toReal_relativeEntropy_eq_re_trace_supportState h]

/-- The second cumulant equals the quantum relative variance
`re Tr(ρ_supp ΔΞ_supp²) - (re Tr(ρ_supp ΔΞ_supp))²`. -/
theorem cuQCumulant_two {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) :
    cuQCumulant ρ σ 2 =
      (supportState hρ.posSemidef * supportRelSurprisal hρ.posSemidef σ ^ 2).trace.re -
        ((supportState hρ.posSemidef * supportRelSurprisal hρ.posSemidef σ).trace.re) ^ 2 := by
  rw [cuQCumulant_def, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (cuQCGF ρ σ) = fun t : ℝ ↦
      ((supportState hρ.posSemidef * (supportRelSurprisal hρ.posSemidef σ ^ 1 *
          exp (t • supportRelSurprisal hρ.posSemidef σ))).trace.re) / cuQGenFun ρ σ t from
      funext fun t ↦ by simpa only [pow_one] using (hasDerivAt_cuQCGF hρ σ t).deriv]
  have hdiv := (hasDerivAt_re_trace_supportState_mul_pow_exp hρ.posSemidef σ 1 0).fun_div
    (hasDerivAt_cuQGenFun hρ.posSemidef σ 0) (cuQGenFun_pos_of_isDensityMatrix hρ σ 0).ne'
  rw [hdiv.deriv, cuQGenFun_zero_of_isDensityMatrix hρ]
  simp only [zero_smul, exp_zero, mul_one, pow_one, one_pow, div_one]; rw [← sq]

/-- Nonnegativity of the second cumulant (quantum relative variance): `0 ≤ C_2(ΔΞ)_ρ`. -/
theorem cuQCumulant_two_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) :
    0 ≤ cuQCumulant ρ σ 2 := by
  rw [cuQCumulant_two hρ σ]
  set hΔ := isHermitian_supportRelSurprisal hρ.posSemidef σ
  set w : SupportIdx hρ.posSemidef → ℝ := fun j ↦
    (⟪hΔ.eigenvectorBasis j,
      (supportState hρ.posSemidef).toEuclideanLin (hΔ.eigenvectorBasis j)⟫_ℂ).re
  set μ : ℝ := (supportState hρ.posSemidef * supportRelSurprisal hρ.posSemidef σ).trace.re
  have hw_sum : ∑ j, w j = 1 := by
    simpa [w, hΔ, hρ.trace] using sum_re_inner_supportState_eigenvector hρ.posSemidef σ
  have h1 : μ = ∑ j, w j * hΔ.eigenvalues j := by
    simpa [w, μ, hΔ, zero_smul, exp_zero, Matrix.mul_one, pow_one] using
      re_trace_supportState_mul_pow_exp hρ.posSemidef σ 1 0
  have h2 : (supportState hρ.posSemidef * supportRelSurprisal hρ.posSemidef σ ^ 2).trace.re =
      ∑ j, w j * hΔ.eigenvalues j ^ 2 := by
    simpa [w, hΔ, zero_smul, exp_zero, Matrix.mul_one] using
      re_trace_supportState_mul_pow_exp hρ.posSemidef σ 2 0
  rw [show (supportState hρ.posSemidef * supportRelSurprisal hρ.posSemidef σ ^ 2).trace.re -
      μ ^ 2 = ∑ j, w j * (hΔ.eigenvalues j - μ) ^ 2 by
    have hexp : ∑ j, w j * (hΔ.eigenvalues j - μ) ^ 2 = (∑ j, w j * hΔ.eigenvalues j ^ 2) -
        2 * μ * (∑ j, w j * hΔ.eigenvalues j) + μ ^ 2 * (∑ j, w j) := by
      simp_rw [show ∀ j, w j * (hΔ.eigenvalues j - μ) ^ 2 = w j * hΔ.eigenvalues j ^ 2 -
        2 * μ * (w j * hΔ.eigenvalues j) + μ ^ 2 * w j from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, ← h2, ← h1, hw_sum]; ring]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (re_inner_supportState_eigenvector_pos hρ.posSemidef σ j).le (sq_nonneg _)

/-- Local Taylor (cumulant) expansion of `cuQCGF ρ σ τ` within a positive radius around `τ = 0`. -/
theorem exists_radius_hasSum_cuQCGF {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) :
    ∃ R > 0, ∀ τ : ℝ, |τ| < R →
      HasSum (fun k ↦ τ ^ (k + 1) / ((k + 1).factorial : ℝ) * cuQCumulant ρ σ (k + 1))
        (cuQCGF ρ σ τ) := by
  obtain ⟨p, r, hr⟩ := analyticOnNhd_cuQCGF hρ σ 0 (Set.mem_univ 0)
  set R : ℝ := (min r 1).toReal
  have hmin_ne_top : min r 1 ≠ ⊤ := ((min_le_right r 1).trans_lt ENNReal.one_lt_top).ne
  have hR_pos : 0 < R := ENNReal.toReal_pos (lt_min hr.r_pos one_pos).ne' hmin_ne_top
  refine ⟨R, hR_pos, fun τ hτ ↦ ?_⟩
  have hsum0 := hr.hasSum_iteratedFDeriv (y := τ) <| by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |τ| < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hτ
      _ = min r 1 := ENNReal.ofReal_toReal hmin_ne_top
      _ ≤ r := min_le_left r 1
  simp only [zero_add] at hsum0
  simp_rw [show ∀ k : ℕ, ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (cuQCGF ρ σ) 0 fun _ ↦ τ) =
      τ ^ k / (k.factorial : ℝ) * cuQCumulant ρ σ k from fun k ↦ by
    rw [show (fun _ : Fin k ↦ τ) = fun _ : Fin k ↦ τ • (1 : ℝ) by ext _; simp,
      ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, smul_eq_mul,
      cuQCumulant_def]; ring] at hsum0
  rw [← hasSum_nat_add_iff' 1] at hsum0
  simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    cuQCumulant_zero hρ σ, sub_zero] using hsum0

/-- Local cumulant series expansion of `cuQRenyiReal α ρ σ` within a positive punctured radius
around `α = 1`. -/
theorem exists_radius_hasSum_cuQRenyiReal {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) :
    ∃ R > 0, ∀ α : ℝ, 0 < |α - 1| → |α - 1| < R →
      HasSum (fun k ↦ (α - 1) ^ k / ((k + 1).factorial : ℝ) * cuQCumulant ρ σ (k + 1))
        (cuQRenyiReal α ρ σ) := by
  obtain ⟨R, hR, hsum⟩ := exists_radius_hasSum_cuQCGF hρ σ
  refine ⟨R, hR, fun α hpos hlt ↦ ?_⟩
  have hmul := (hsum (α - 1) hlt).mul_left (α - 1)⁻¹
  rw [← cuQRenyiReal_def] at hmul
  convert hmul using 1; funext k; rw [pow_succ']; field_simp [abs_pos.mp hpos]

/-- Second-order asymptotic expansion of `cuQRenyiReal` as `α → 1`:
`cuQRenyiReal α ρ σ = S(ρ ‖ σ) + ((α - 1) / 2) Var_ρ(ΔΞ) + O((α - 1)²)`. -/
theorem cuQRenyiReal_asymptotic_one {ρ σ : Matrix n n ℂ} (h : IsAdmissiblePair ρ σ) :
    (fun α : ℝ ↦ cuQRenyiReal α ρ σ -
        ((ρ.relativeEntropy σ).toReal + ((α - 1) / 2) * cuQCumulant ρ σ 2)) =O[𝓝[≠] 1]
      (fun α : ℝ ↦ (α - 1) ^ 2) := by
  have hρ := h.isDensityMatrix_left
  obtain ⟨F, hFa, hF⟩ := (analyticOnNhd_cuQCGF hρ σ 0 (Set.mem_univ 0)).exists_eq_sum_add_pow_mul 3
  have hEq : (fun α : ℝ ↦ cuQRenyiReal α ρ σ -
        ((ρ.relativeEntropy σ).toReal + ((α - 1) / 2) * cuQCumulant ρ σ 2)) =ᶠ[𝓝[≠] 1]
      fun α : ℝ ↦ (α - 1) ^ 2 * F (α - 1) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 1)
    have hFα := hF (α - 1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, smul_eq_mul, ← cuQCumulant_def, cuQCumulant_zero hρ σ, cuQCumulant_one h,
      mul_zero, zero_add] at hFα
    rw [cuQRenyiReal_def, hFα]; field_simp [sub_ne_zero.mpr hα]; ring
  refine Asymptotics.IsBigO.congr' ?_ hEq.symm EventuallyEq.rfl
  have hFa' : ContinuousAt F ((fun α : ℝ ↦ α - 1) 1) := by simpa using hFa.continuousAt
  have hF_bd : (fun α : ℝ ↦ F (α - 1)) =O[𝓝[≠] 1] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hFa'.comp (f := fun α : ℝ ↦ α - 1)
      (continuousAt_id.sub continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  simpa only [mul_one] using
    (Asymptotics.isBigO_refl (fun α : ℝ ↦ (α - 1) ^ 2) (𝓝[≠] 1)).mul hF_bd
end Cumulants

end Papers.arxiv_2606_31205
