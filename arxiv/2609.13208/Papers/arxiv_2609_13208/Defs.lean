module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Raj Acharya, "H-integrable solutions
   to 2d dimensional canonical systems", arXiv:2609.13208, https://arxiv.org/abs/2609.13208.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.ODE.Caratheodory

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.ODE.Wronskian
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Definitions, Fundamental Matrix Solutions, and $H$-Integrable Subspaces

Core definitions and Carathéodory well-posedness for $2d$-dimensional trace-normed canonical
systems $J u'(t) = z H(t) u(t)$ on $[0, \infty)$ over $\mathbb{C}^{2d}$:

- `J`: the canonical $2d \times 2d$ symplectic matrix
  $\begin{pmatrix} 0 & I_d \\ -I_d & 0 \end{pmatrix}$.
- `IsTraceNormedHamiltonian`: local integrability, almost-everywhere positive semidefiniteness,
  and almost-everywhere unit trace $\mathrm{tr} H(t) = 1$ on $[0, \infty)$, together with the
  induced operator norm bound $\|H(t)\| \le 1$.
- `IsCanonicalSolution` and `IsFundamentalMatrix`: Carathéodory integral formulations of
  $J u'(t) = z H(t) u(t)$ and $J Y'(t) = z H(t) Y(t)$ with $Y(0) = I$, global construction of the
  fundamental matrix solution `fundMatrix` on $[0, \infty)$, uniqueness, and invertibility
  `isUnit_fundMatrix`.
- `IsHIntegrable` and `hIntegrableSubspace`: finite $H$-energy solutions
  $\int_0^\infty u(t)^* H(t) u(t)\,dt < \infty$ and the $\mathbb{C}$-subspace $\mathcal{S}$ of
  initial values yielding $H$-integrable solutions.
- `IsLimitCircleAtTop` and `IsLimitPointAtTop`: the limit-circle ($\mathcal{S} = \mathbb{C}^{2d}$)
  and limit-point ($\dim_{\mathbb{C}} \mathcal{S} \le d$) classifications at $+\infty$.

## Main declarations

- `Papers.arxiv_2609_13208.J`, `Papers.arxiv_2609_13208.J_conjTranspose`,
  `Papers.arxiv_2609_13208.J_mul_J`, `Papers.arxiv_2609_13208.isHermitian_I_mul_J`,
  `Papers.arxiv_2609_13208.l2_opNorm_J_le_one`.
- `Papers.arxiv_2609_13208.IsTraceNormedHamiltonian`,
  `Papers.arxiv_2609_13208.IsTraceNormedHamiltonian.ae_l2_opNorm_le_one`.
- `Papers.arxiv_2609_13208.IsCanonicalSolution`,
  `Papers.arxiv_2609_13208.IsFundamentalMatrix`,
  `Papers.arxiv_2609_13208.fundMatrix`,
  `Papers.arxiv_2609_13208.isFundamentalMatrix_fundMatrix`,
  `Papers.arxiv_2609_13208.isCanonicalSolution_solOfVec`,
  `Papers.arxiv_2609_13208.isUnit_fundMatrix`.
- `Papers.arxiv_2609_13208.IsHIntegrable`, `Papers.arxiv_2609_13208.hIntegrableSubspace`,
  `Papers.arxiv_2609_13208.IsLimitCircleAtTop`, `Papers.arxiv_2609_13208.IsLimitPointAtTop`.

## Source correspondence

- `main.tex` (`arXiv:2609.13208`):
  - Equation (1.1) (lines 69–88): `J`, `IsTraceNormedHamiltonian`, `IsCanonicalSolution`.
  - Section 2 preliminaries (lines 110–111, 278–282): `IsFundamentalMatrix`, `fundMatrix`,
    `IsHIntegrable`, `hIntegrableSubspace`.
  - Definition 2.8 (line 397): `IsLimitCircleAtTop`, `IsLimitPointAtTop`.
-/

public section

namespace Papers.arxiv_2609_13208

open Filter MeasureTheory Set Submodule
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### Canonical Symplectic Matrix $J$ -/

section SymplecticMatrix

/-- The canonical $2d \times 2d$ symplectic matrix
`J = !![0, I_d; -I_d, 0] : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ`. -/
@[expose] def J (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  -Matrix.J (Fin d) ℂ

/-- Block-matrix unfolding of `J d`. -/
theorem J_def (d : ℕ) : J d = Matrix.fromBlocks 0 1 (-1) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.J, Matrix.fromBlocks]

@[simp]
theorem J_transpose (d : ℕ) : (J d)ᵀ = -J d := by
  simp [J]

@[simp]
theorem J_conjTranspose (d : ℕ) : (J d)ᴴ = -J d := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [J, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

@[simp]
theorem J_mul_J (d : ℕ) : J d * J d = -1 := by
  simp [J, Matrix.J_squared]

@[simp]
theorem J_inv (d : ℕ) : (J d)⁻¹ = -J d := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_neg, J_mul_J, neg_neg]

theorem isUnit_J (d : ℕ) : IsUnit (J d) :=
  ⟨⟨J d, -J d, by simp, by simp⟩, rfl⟩

/-- The matrix `i • J d` is Hermitian. -/
theorem isHermitian_I_mul_J (d : ℕ) : (Complex.I • J d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    J_conjTranspose, neg_smul, smul_neg, neg_neg]

/-- `i • J d` is unitary: `(i • J d)ᴴ * (i • J d) = 1`. -/
theorem conjTranspose_I_mul_J_mul_self (d : ℕ) :
    (Complex.I • J d)ᴴ * (Complex.I • J d) = 1 := by
  rw [(isHermitian_I_mul_J d).eq, smul_mul_smul_comm, Complex.I_mul_I, J_mul_J, neg_smul,
    smul_neg, neg_neg, one_smul]

/-- In the Euclidean operator norm, `‖J d‖ ≤ 1`. -/
theorem l2_opNorm_J_le_one (d : ℕ) : ‖J d‖ ≤ 1 := by
  have hunit : (J d)ᴴ * J d = 1 := by
    rw [J_conjTranspose, neg_mul, J_mul_J, neg_neg]
  have hsq : ‖J d‖ ^ 2 ≤ 1 := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hunit]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (J d)]

end SymplecticMatrix

/-! ### Trace-Normed Hamiltonians -/

section Hamiltonian

variable {d : ℕ}

/-- A locally integrable matrix-valued function `H : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ`
is a *trace-normed Hamiltonian* on `[0, ∞)` if `H(t)` is positive semidefinite and satisfies
`tr H(t) = 1` for almost every `t ≥ 0`. -/
structure IsTraceNormedHamiltonian
    (H : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) : Prop where
  /-- `H` is almost everywhere strongly measurable on `[0, ∞)`. -/
  aeStronglyMeasurable : AEStronglyMeasurable H (volume.restrict (Ici 0))
  /-- `H` is integrable on every compact interval `[0, R]`. -/
  integrableOn_Icc : ∀ R : ℝ, IntegrableOn H (Icc 0 R)
  /-- `H(t)` is positive semidefinite for almost every `t ≥ 0`. -/
  ae_posSemidef : ∀ᵐ t ∂volume.restrict (Ici 0), (H t).PosSemidef
  /-- `tr H(t) = 1` for almost every `t ≥ 0`. -/
  ae_trace_eq_one : ∀ᵐ t ∂volume.restrict (Ici 0), (H t).trace = 1

/-- Any positive semidefinite matrix `B` on a nonempty index type has Euclidean operator norm at
most `Re (tr B)`. -/
theorem l2_opNorm_le_re_trace_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) : ‖B‖ ≤ RCLike.re B.trace := by
  rw [hB.l2_opNorm_eq_eigenvalues₀_zero]
  have htr : RCLike.re B.trace = ∑ i, hB.isHermitian.eigenvalues i := by
    have h1 := hB.isHermitian.trace_eq_sum_eigenvalues
    rw [h1]
    simp
  rw [htr]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have h0 : hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      hB.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [h0]
  exact Finset.single_le_sum (fun i _ ↦ hB.eigenvalues_nonneg i) (Finset.mem_univ _)

/-- For a trace-normed Hamiltonian, `‖H(t)‖ ≤ 1` for almost every `t ≥ 0`. -/
theorem IsTraceNormedHamiltonian.ae_l2_opNorm_le_one [NeZero d]
    {H : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ} (hH : IsTraceNormedHamiltonian H) :
    ∀ᵐ t ∂volume.restrict (Ici 0), ‖H t‖ ≤ 1 := by
  filter_upwards [hH.ae_posSemidef, hH.ae_trace_eq_one] with t hpsd htr
  calc ‖H t‖ ≤ RCLike.re (H t).trace := l2_opNorm_le_re_trace_of_posSemidef hpsd
    _ = 1 := by simp [htr]

/-- For a trace-normed Hamiltonian, `‖H(t)‖ ≤ 1` for almost every `t ∈ [0, R]`. -/
theorem IsTraceNormedHamiltonian.ae_l2_opNorm_le_one_Icc [NeZero d]
    {H : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ} (hH : IsTraceNormedHamiltonian H)
    (R : ℝ) : ∀ᵐ t ∂volume.restrict (Icc 0 R), ‖H t‖ ≤ 1 :=
  ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) hH.ae_l2_opNorm_le_one

end Hamiltonian

/-! ### Canonical Solutions and Fundamental Matrix Solutions -/

section Solutions

variable {d : ℕ}

/-- Abbreviation for the $2d$-dimensional complex state space $\mathbb{C}^{2d}$. -/
abbrev StateSpace (d : ℕ) := EuclideanSpace ℂ (Fin d ⊕ Fin d)

/-- Abbreviation for $2d \times 2d$ complex matrices. -/
abbrev Mat2d (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ

/-- A continuous curve `u : ℝ → StateSpace d` is a Carathéodory solution of the canonical system
`J u'(t) = z H(t) u(t)` on `[0, ∞)` if for all `t ≥ 0`,
`u(t) = u(0) + ∫ s in 0..t, (-z • (J d * H(s))) u(s)`. -/
@[expose] def IsCanonicalSolution (H : ℝ → Mat2d d) (z : ℂ) (u : ℝ → StateSpace d) : Prop :=
  ContinuousOn u (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      u t = u 0 + ∫ s in (0 : ℝ)..t, Matrix.toEuclideanLin (-z • (J d * H s)) (u s)

/-- A continuous matrix function `Y : ℝ → Mat2d d` is the fundamental matrix solution of
`J Y'(t) = z H(t) Y(t)` on `[0, ∞)` with `Y(0) = I` if `Y 0 = 1` and
`Y(t) = 1 + ∫ s in 0..t, (-z • (J d * H(s))) * Y(s)` for all `t ≥ 0`. -/
@[expose] def IsFundamentalMatrix (H : ℝ → Mat2d d) (z : ℂ) (Y : ℝ → Mat2d d) : Prop :=
  ContinuousOn Y (Ici 0) ∧ Y 0 = 1 ∧
    ∀ t : ℝ, 0 ≤ t → Y t = 1 + ∫ s in (0 : ℝ)..t, (-z • (J d * H s)) * Y s

private noncomputable def leftMulCLM {d : ℕ} (A : Mat2d d) : Mat2d d →L[ℝ] Mat2d d :=
  (LinearMap.mul ℝ (Mat2d d) A).toContinuousLinearMap

private lemma leftMulCLM_apply {d : ℕ} (A B : Mat2d d) :
    leftMulCLM A B = A * B := rfl

private lemma norm_leftMulCLM_le {d : ℕ} (A : Mat2d d) :
    ‖leftMulCLM A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun B ↦ ?_
  rw [leftMulCLM_apply]
  exact norm_mul_le A B

private lemma norm_neg_smul_J_mul_le {d : ℕ} (z : ℂ) {B : Mat2d d} (hB : ‖B‖ ≤ 1) :
    ‖-z • (J d * B)‖ ≤ ‖z‖ := by
  rw [neg_smul, norm_neg, norm_smul]
  calc ‖z‖ * ‖J d * B‖ ≤ ‖z‖ * (‖J d‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg z)
    _ ≤ ‖z‖ * (1 * 1) := by
        gcongr
        exact l2_opNorm_J_le_one d
    _ = ‖z‖ := by ring

private lemma generator_measurable_and_bound [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (n : ℕ) :
    AEStronglyMeasurable (fun s ↦ leftMulCLM (-z • (J d * H s)))
      (volume.restrict (Ioo 0 ((n : ℝ) + 1))) ∧
    ∀ᵐ s ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)),
      ‖leftMulCLM (-z • (J d * H s))‖ ≤ ‖z‖ := by
  have hgen_meas : AEStronglyMeasurable (fun s ↦ -z • (J d * H s)) (volume.restrict (Ici 0)) := by
    have h1 : AEStronglyMeasurable (fun s ↦ J d * H s) (volume.restrict (Ici 0)) :=
      (LinearMap.mul ℝ (Mat2d d) (J d)).continuous_of_finiteDimensional.comp_aestronglyMeasurable
        hH.aeStronglyMeasurable
    exact h1.const_smul (-z)
  have hsub : Ioo (0 : ℝ) ((n : ℝ) + 1) ⊆ Ici 0 := fun s hs ↦ hs.1.le
  have hcont_left : Continuous (fun A : Mat2d d ↦ leftMulCLM A) := by
    let φ : Mat2d d →ₗ[ℝ] (Mat2d d →L[ℝ] Mat2d d) :=
      { toFun := leftMulCLM
        map_add' := fun A B ↦ by ext X; simp [leftMulCLM_apply, add_mul]
        map_smul' := fun r A ↦ by ext X; simp [leftMulCLM_apply] }
    exact φ.continuous_of_finiteDimensional
  refine ⟨hcont_left.comp_aestronglyMeasurable
    (hgen_meas.mono_measure (Measure.restrict_mono hsub le_rfl)), ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hH.ae_l2_opNorm_le_one] with s hs
  exact (norm_leftMulCLM_le _).trans (norm_neg_smul_J_mul_le z hs)

private lemma fundMatrixOnNat_exists [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (n : ℕ) :
    ∃ Y : ℝ → Mat2d d, ContinuousOn Y (Icc 0 ((n : ℝ) + 1)) ∧ Y 0 = 1 ∧
      ∀ t ∈ Icc 0 ((n : ℝ) + 1), Y t = 1 + ∫ s in (0 : ℝ)..t, (-z • (J d * H s)) * Y s := by
  obtain ⟨Y, hcont, h0, heq⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    (generator_measurable_and_bound hH z n).1
    (generator_measurable_and_bound hH z n).2
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Mat2d d)) (Ioo 0 ((n : ℝ) + 1)))
    (1 : Mat2d d)
  refine ⟨Y, hcont, h0, fun t ht ↦ ?_⟩
  have h := heq t ht
  simpa [ODE.picard_apply, leftMulCLM_apply] using h

/-- Local fundamental matrix solution on `[0, n + 1]`. -/
private noncomputable def fundMatrixOnNat [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (n : ℕ) : ℝ → Mat2d d :=
  (fundMatrixOnNat_exists hH z n).choose

private lemma fundMatrixOnNat_spec [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (n : ℕ) :
    ContinuousOn (fundMatrixOnNat hH z n) (Icc 0 ((n : ℝ) + 1)) ∧
    fundMatrixOnNat hH z n 0 = 1 ∧
    ∀ t ∈ Icc 0 ((n : ℝ) + 1),
      fundMatrixOnNat hH z n t =
        1 + ∫ s in (0 : ℝ)..t, (-z • (J d * H s)) * fundMatrixOnNat hH z n s :=
  (fundMatrixOnNat_exists hH z n).choose_spec

private lemma fundMatrixOnNat_agree [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {m n : ℕ} (hmn : m ≤ n)
    {t : ℝ} (ht : t ∈ Icc 0 ((m : ℝ) + 1)) :
    fundMatrixOnNat hH z m t = fundMatrixOnNat hH z n t := by
  have hsub : Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) :=
    Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hm := fundMatrixOnNat_spec hH z m
  have hn := fundMatrixOnNat_spec hH z n
  exact TauCeti.eqOn_of_forall_mem_Icc_eq_picard
    (generator_measurable_and_bound hH z m).1
    (generator_measurable_and_bound hH z m).2
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Mat2d d)) (Ioo 0 ((m : ℝ) + 1)))
    hm.1 (hn.1.mono hsub)
    (fun s hs ↦ by
      have h := hm.2.2 s hs
      simpa [ODE.picard_apply, leftMulCLM_apply] using h)
    (fun s hs ↦ by
      have h := hn.2.2 s (hsub hs)
      simpa [ODE.picard_apply, leftMulCLM_apply] using h) ht

/-- Global Carathéodory fundamental matrix solution `Y(t, z)` of `J Y'(t) = z H(t) Y(t)` on
`[0, ∞)` with `Y(0, z) = 1`. -/
noncomputable def fundMatrix [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (t : ℝ) : Mat2d d :=
  fundMatrixOnNat hH z ⌊max t 0⌋₊ t

private lemma fundMatrix_eq_on_Icc [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 ((n : ℝ) + 1)) :
    fundMatrix hH z t = fundMatrixOnNat hH z n t := by
  change fundMatrixOnNat hH z ⌊max t 0⌋₊ t = fundMatrixOnNat hH z n t
  rw [max_eq_left ht.1]
  set m := ⌊t⌋₊
  have ht_m : t ∈ Icc 0 ((m : ℝ) + 1) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
  rcases le_or_gt m n with hmn | hnm
  · exact fundMatrixOnNat_agree hH z hmn ht_m
  · exact (fundMatrixOnNat_agree hH z hnm.le ht).symm

/-- `fundMatrix hH z` satisfies `IsFundamentalMatrix H z`. -/
theorem isFundamentalMatrix_fundMatrix [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) :
    IsFundamentalMatrix H z (fundMatrix hH z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have ht_lt : t < (n : ℝ) + 1 := by linarith
    have hcont := (fundMatrixOnNat_spec hH z n).1.congr
      (fun s hs ↦ fundMatrix_eq_on_Icc hH z n hs)
    have hnhds : Icc (0 : ℝ) ((n : ℝ) + 1) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio ((n : ℝ) + 1), isOpen_Iio, ht_lt, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact (hcont t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin hnhds
  · rw [fundMatrix_eq_on_Icc hH z 0 ⟨le_rfl, by norm_num⟩]
    exact (fundMatrixOnNat_spec hH z 0).2.1
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have ht_n : t ∈ Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, by linarith⟩
    rw [fundMatrix_eq_on_Icc hH z n ht_n, (fundMatrixOnNat_spec hH z n).2.2 t ht_n]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rw [fundMatrix_eq_on_Icc hH z n ⟨hs.1, hs.2.trans ht_n.2⟩]

/-- Any two fundamental matrix solutions agree on `[0, ∞)`. -/
theorem eqOn_fundMatrix [NeZero d] {H : ℝ → Mat2d d} (hH : IsTraceNormedHamiltonian H) (z : ℂ)
    {Y : ℝ → Mat2d d} (hY : IsFundamentalMatrix H z Y) :
    EqOn Y (fundMatrix hH z) (Ici 0) := by
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have ht_n : t ∈ Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, by linarith⟩
  have hF := isFundamentalMatrix_fundMatrix hH z
  exact TauCeti.eqOn_of_forall_mem_Icc_eq_picard
    (generator_measurable_and_bound hH z n).1
    (generator_measurable_and_bound hH z n).2
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Mat2d d)) (Ioo 0 ((n : ℝ) + 1)))
    (hY.1.mono Icc_subset_Ici_self) (hF.1.mono Icc_subset_Ici_self)
    (fun s hs ↦ by
      have h := hY.2.2 s hs.1
      simpa [ODE.picard_apply, leftMulCLM_apply] using h)
    (fun s hs ↦ by
      have h := hF.2.2 s hs.1
      simpa [ODE.picard_apply, leftMulCLM_apply] using h) ht_n

@[simp]
theorem fundMatrix_zero [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) :
    fundMatrix hH z 0 = 1 :=
  (isFundamentalMatrix_fundMatrix hH z).2.1

theorem continuousOn_fundMatrix [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) :
    ContinuousOn (fundMatrix hH z) (Ici 0) :=
  (isFundamentalMatrix_fundMatrix hH z).1

theorem fundMatrix_eq_add_intervalIntegral [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    fundMatrix hH z t = 1 + ∫ s in (0 : ℝ)..t, (-z • (J d * H s)) * fundMatrix hH z s :=
  (isFundamentalMatrix_fundMatrix hH z).2.2 t ht

/-- The vector trajectory `t ↦ Y(t, z) c` associated to initial value `c : StateSpace d`. -/
@[expose] noncomputable def solOfVec [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (c : StateSpace d) (t : ℝ) : StateSpace d :=
  Matrix.toEuclideanLin (fundMatrix hH z t) c

@[simp]
theorem solOfVec_apply [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (c : StateSpace d) (t : ℝ) :
    solOfVec hH z c t = Matrix.toEuclideanLin (fundMatrix hH z t) c := rfl

theorem solOfVec_zero [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (c : StateSpace d) :
    solOfVec hH z c 0 = c := by
  simp [solOfVec]

private noncomputable def evalVecCLM {d : ℕ} (c : StateSpace d) : Mat2d d →L[ℝ] StateSpace d :=
  ({ toFun := fun A : Mat2d d ↦ Matrix.toEuclideanLin A c
     map_add' := fun A B ↦ by simp [map_add]
     map_smul' := fun r A ↦ by
       ext i
       simp [Matrix.toEuclideanLin, Matrix.smul_mulVec] } :
      Mat2d d →ₗ[ℝ] StateSpace d).toContinuousLinearMap

private lemma evalVecCLM_apply {d : ℕ} (c : StateSpace d) (A : Mat2d d) :
    evalVecCLM c A = Matrix.toEuclideanLin A c := rfl

private noncomputable def toEuclideanℝCLM {d : ℕ} (A : Mat2d d) :
    StateSpace d →L[ℝ] StateSpace d :=
  ((Matrix.toEuclideanLin A).restrictScalars ℝ).toContinuousLinearMap

private lemma toEuclideanℝCLM_apply {d : ℕ} (A : Mat2d d) (x : StateSpace d) :
    toEuclideanℝCLM A x = Matrix.toEuclideanLin A x := rfl

/-- For every `c : StateSpace d`, `solOfVec hH z c` is a canonical solution with initial value
`c`. -/
theorem isCanonicalSolution_solOfVec [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (c : StateSpace d) :
    IsCanonicalSolution H z (solOfVec hH z c) := by
  have hF := isFundamentalMatrix_fundMatrix hH z
  refine ⟨(evalVecCLM c).continuous.comp_continuousOn hF.1, fun t ht ↦ ?_⟩
  rw [solOfVec_zero]
  have hint : IntervalIntegrable (fun s ↦ (-z • (J d * H s)) * fundMatrix hH z s) volume 0 t := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have h_int := TauCeti.integrableOn_clm_apply_add
      (generator_measurable_and_bound hH z n).1
      (generator_measurable_and_bound hH z n).2
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Mat2d d)) (Ioo 0 ((n : ℝ) + 1)))
      (hF.1.mono Icc_subset_Ici_self)
    simp only [leftMulCLM_apply, add_zero] at h_int
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
      (h_int.mono_set (Ioo_subset_Ioo_right (by linarith)))
  have hmap := (evalVecCLM c).intervalIntegral_comp_comm hint
  have h2 : solOfVec hH z c t = evalVecCLM c (fundMatrix hH z t) := rfl
  rw [h2, hF.2.2 t ht, map_add, ← hmap]
  congr 1
  · simp [evalVecCLM_apply]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i
    simp [evalVecCLM_apply, solOfVec, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- Every canonical solution `u` agrees with `solOfVec hH z (u 0)` on `[0, ∞)`. -/
theorem eqOn_solOfVec_of_isCanonicalSolution [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {u : ℝ → StateSpace d}
    (hu : IsCanonicalSolution H z u) :
    EqOn u (solOfVec hH z (u 0)) (Ici 0) := by
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have ht_n : t ∈ Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, by linarith⟩
  let opOfMat : Mat2d d →ₗ[ℝ] (StateSpace d →L[ℝ] StateSpace d) :=
    { toFun := toEuclideanℝCLM
      map_add' := fun A B ↦ by ext x; simp [toEuclideanℝCLM_apply, map_add]
      map_smul' := fun r A ↦ by
        ext x i
        simp [toEuclideanℝCLM_apply, Matrix.toEuclideanLin, Matrix.smul_mulVec] }
  let M : ℝ → StateSpace d →L[ℝ] StateSpace d := fun s ↦ opOfMat (-z • (J d * H s))
  have hgen_meas : AEStronglyMeasurable (fun s ↦ -z • (J d * H s)) (volume.restrict (Ici 0)) :=
    ((LinearMap.mul ℝ (Mat2d d) (J d)).continuous_of_finiteDimensional.comp_aestronglyMeasurable
      hH.aeStronglyMeasurable).const_smul (-z)
  have hsub : Ioo (0 : ℝ) ((n : ℝ) + 1) ⊆ Ici 0 := fun s hs ↦ hs.1.le
  have hM_meas : AEStronglyMeasurable M (volume.restrict (Ioo 0 ((n : ℝ) + 1))) :=
    opOfMat.continuous_of_finiteDimensional.comp_aestronglyMeasurable
      (hgen_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hM_bound : ∀ᵐ s ∂volume.restrict (Ioo 0 ((n : ℝ) + 1)), ‖M s‖ ≤ ‖z‖ := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hH.ae_l2_opNorm_le_one] with s hs
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun x ↦ ?_
    change ‖Matrix.toEuclideanLin (-z • (J d * H s)) x‖ ≤ ‖z‖ * ‖x‖
    exact ((-z • (J d * H s)).l2_opNorm_mulVec x).trans
      (mul_le_mul_of_nonneg_right (norm_neg_smul_J_mul_le z hs) (norm_nonneg x))
  have hsol := isCanonicalSolution_solOfVec hH z (u 0)
  exact TauCeti.eqOn_of_forall_mem_Icc_eq_picard hM_meas hM_bound
    (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : StateSpace d)) (Ioo 0 ((n : ℝ) + 1)))
    (hu.1.mono Icc_subset_Ici_self) (hsol.1.mono Icc_subset_Ici_self)
    (fun s hs ↦ by
      have h := hu.2 s hs.1
      simpa [ODE.picard_apply, M, opOfMat, toEuclideanℝCLM_apply] using h)
    (fun s hs ↦ by
      have h := hsol.2 s hs.1
      rw [solOfVec_zero] at h
      simpa [ODE.picard_apply, M, opOfMat, toEuclideanℝCLM_apply] using h) ht_n

/-- The fundamental matrix `fundMatrix hH z t` is invertible for every `t ≥ 0`. -/
theorem isUnit_fundMatrix [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (fundMatrix hH z t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let c : StateSpace d := (EuclideanSpace.equiv (Fin d ⊕ Fin d) ℂ).symm v
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hv_ne
    have := congr_arg (EuclideanSpace.equiv (Fin d ⊕ Fin d) ℂ) h0
    simpa [c] using this
  have hYt : solOfVec hH z c t = 0 := by
    ext i
    have hi := congr_fun hv_ker i
    simpa [solOfVec, Matrix.toEuclideanLin, c] using hi
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hF := isFundamentalMatrix_fundMatrix hH z
  have hsol := isCanonicalSolution_solOfVec hH z c
  have h_int : IntegrableOn (fun s ↦ (-z • (J d * H s)) * fundMatrix hH z s) (Icc 0 t) := by
    have h_oo := TauCeti.integrableOn_clm_apply_add
      (generator_measurable_and_bound hH z n).1
      (generator_measurable_and_bound hH z n).2
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : Mat2d d)) (Ioo 0 ((n : ℝ) + 1)))
      (hF.1.mono Icc_subset_Ici_self)
    simp only [leftMulCLM_apply, add_zero] at h_oo
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact h_oo.mono_set (Ioo_subset_Ioo_right (by linarith))
  have h_norm_le : ∀ s ∈ Icc 0 t,
      ‖solOfVec hH z c s‖ ≤ ‖solOfVec hH z c t‖ * Real.exp (‖z‖ * (t - s)) := by
    let u_rev : ℝ → ℝ := fun r ↦ ‖solOfVec hH z c (t - r)‖
    have hu_cont : ContinuousOn u_rev (Icc 0 t) :=
      continuous_norm.comp_continuousOn
        (hsol.1.comp (continuous_const.sub continuous_id).continuousOn
          (fun r hr ↦ by
            change 0 ≤ t - r
            linarith [hr.1, hr.2]))
    have hint_bound : ∀ r ∈ Icc 0 t,
        u_rev r ≤ u_rev 0 + ∫ s in (0 : ℝ)..r, ‖z‖ * u_rev s := by
      intro r hr
      have htr_nonneg : 0 ≤ t - r := sub_nonneg.mpr hr.2
      have htr_le : t - r ≤ t := sub_le_self t hr.1
      have h_ii_0t : IntervalIntegrable (fun s ↦ (-z • (J d * H s)) * fundMatrix hH z s)
          volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr h_int
      have h_ii_tr : IntervalIntegrable (fun s ↦ (-z • (J d * H s)) * fundMatrix hH z s)
          volume (t - r) t :=
        h_ii_0t.mono_set
          (by rw [uIcc_of_le htr_le, uIcc_of_le ht]
              exact Icc_subset_Icc_left htr_nonneg)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (h_ii_0t.mono_set
          (by rw [uIcc_of_le htr_nonneg, uIcc_of_le ht]
              exact Icc_subset_Icc_right htr_le))
        h_ii_tr
      have h1 : solOfVec hH z c t - solOfVec hH z c (t - r) =
          ∫ s in (t - r)..t, Matrix.toEuclideanLin (-z • (J d * H s)) (solOfVec hH z c s) := by
        have h_eq : solOfVec hH z c t - solOfVec hH z c (t - r) =
            evalVecCLM c (∫ s in (t - r)..t, (-z • (J d * H s)) * fundMatrix hH z s) := by
          change evalVecCLM c (fundMatrix hH z t) - evalVecCLM c (fundMatrix hH z (t - r)) = _
          rw [hF.2.2 t ht, hF.2.2 (t - r) htr_nonneg, ← hadj]
          simp [map_add]
        rw [h_eq, ← (evalVecCLM c).intervalIntegral_comp_comm h_ii_tr]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ext i
        simp [evalVecCLM_apply, solOfVec, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      have hnorm_diff : ‖solOfVec hH z c (t - r)‖ ≤
          ‖solOfVec hH z c t‖ + ‖solOfVec hH z c t - solOfVec hH z c (t - r)‖ := by
        simpa using norm_sub_le (solOfVec hH z c t) (solOfVec hH z c t - solOfVec hH z c (t - r))
      have h_int_norm : ‖∫ s in (t - r)..t,
          Matrix.toEuclideanLin (-z • (J d * H s)) (solOfVec hH z c s)‖ ≤
          ∫ s in (t - r)..t, ‖z‖ * ‖solOfVec hH z c s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le htr_le ?_ ?_
        · rw [← ae_restrict_iff' measurableSet_Ioc]
          have hsub_Ioc : Ioc (t - r) t ⊆ Ici 0 := fun s hs ↦ by
            change (0 : ℝ) ≤ s
            linarith [hs.1, htr_nonneg]
          filter_upwards [ae_mono (Measure.restrict_mono hsub_Ioc le_rfl) hH.ae_l2_opNorm_le_one]
            with s hs
          exact (Matrix.l2_opNorm_mulVec (-z • (J d * H s)) (solOfVec hH z c s)).trans
            (mul_le_mul_of_nonneg_right (norm_neg_smul_J_mul_le z hs) (norm_nonneg _))
        · have hcont_sol : ContinuousOn (fun s ↦ ‖z‖ * ‖solOfVec hH z c s‖) (Icc (t - r) t) :=
            ContinuousOn.mul continuousOn_const (continuous_norm.comp_continuousOn
              (hsol.1.mono (fun s hs ↦ by
                change 0 ≤ s
                linarith [hs.1, htr_nonneg])))
          exact hcont_sol.intervalIntegrable_of_Icc htr_le
      have h_change : (∫ s in (t - r)..t, ‖z‖ * ‖solOfVec hH z c s‖) =
          ∫ σ in (0 : ℝ)..r, ‖z‖ * u_rev σ := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun s ↦ ‖z‖ * ‖solOfVec hH z c s‖) t (a := 0) (b := r)
        simpa [u_rev] using hcomp.symm
      change ‖solOfVec hH z c (t - r)‖ ≤
        ‖solOfVec hH z c (t - 0)‖ + ∫ σ in (0 : ℝ)..r, ‖z‖ * u_rev σ
      rw [sub_zero, ← h_change]
      linarith [hnorm_diff, h1 ▸ h_int_norm]
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (ae_of_all _ fun _ ↦ norm_nonneg z) hint_bound
    intro s hs
    have hr : t - s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hgr_s := hgr (t - s) hr
    simpa [u_rev, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hgr_s
  have hc0 := h_norm_le 0 ⟨le_rfl, ht⟩
  rw [solOfVec_zero, hYt, norm_zero, zero_mul] at hc0
  exact hc_ne (norm_le_zero_iff.mp hc0)

end Solutions

/-! ### $H$-Integrable Solutions and the Subspace $\mathcal{S}$ -/

section HIntegrable

variable {d : ℕ}

/-- The nonnegative quadratic energy density `u(t)^* H(t) u(t)` along a trajectory `u`. -/
@[expose] noncomputable def hEnergyDensity (H : ℝ → Mat2d d) (u : ℝ → StateSpace d) (t : ℝ) : ℝ :=
  RCLike.re ⟪u t, Matrix.toEuclideanLin (H t) (u t)⟫_ℂ

@[simp]
theorem hEnergyDensity_apply (H : ℝ → Mat2d d) (u : ℝ → StateSpace d) (t : ℝ) :
    hEnergyDensity H u t = RCLike.re ⟪u t, Matrix.toEuclideanLin (H t) (u t)⟫_ℂ := rfl

/-- A trajectory `u : ℝ → StateSpace d` is *$H$-integrable* on `[0, ∞)` if
`∫_0^∞ u(t)^* H(t) u(t) dt < ∞`. -/
@[expose] def IsHIntegrable (H : ℝ → Mat2d d) (u : ℝ → StateSpace d) : Prop :=
  IntegrableOn (hEnergyDensity H u) (Ioi 0)

theorem isHIntegrable_iff (H : ℝ → Mat2d d) (u : ℝ → StateSpace d) :
    IsHIntegrable H u ↔ IntegrableOn (hEnergyDensity H u) (Ioi 0) :=
  Iff.rfl

theorem hEnergyDensity_nonneg_of_posSemidef {B : Mat2d d} (hB : B.PosSemidef) (x : StateSpace d) :
    0 ≤ RCLike.re ⟪x, Matrix.toEuclideanLin B x⟫_ℂ := by
  have h1 : ⟪x, Matrix.toEuclideanLin B x⟫_ℂ = star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [Matrix.toEuclideanLin]
  rw [h1]
  exact hB.re_dotProduct_nonneg x.ofLp

theorem hEnergyDensity_add_le_of_posSemidef {B : Mat2d d} (hB : B.PosSemidef)
    (x y : StateSpace d) :
    RCLike.re ⟪x + y, Matrix.toEuclideanLin B (x + y)⟫_ℂ ≤
      2 * RCLike.re ⟪x, Matrix.toEuclideanLin B x⟫_ℂ +
      2 * RCLike.re ⟪y, Matrix.toEuclideanLin B y⟫_ℂ := by
  have hsub : 0 ≤ RCLike.re ⟪x - y, Matrix.toEuclideanLin B (x - y)⟫_ℂ :=
    hEnergyDensity_nonneg_of_posSemidef hB (x - y)
  have hlin : ∀ u v : StateSpace d,
      RCLike.re ⟪u + v, Matrix.toEuclideanLin B (u + v)⟫_ℂ +
      RCLike.re ⟪u - v, Matrix.toEuclideanLin B (u - v)⟫_ℂ =
      2 * RCLike.re ⟪u, Matrix.toEuclideanLin B u⟫_ℂ +
      2 * RCLike.re ⟪v, Matrix.toEuclideanLin B v⟫_ℂ := by
    intro u v
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  linarith [hlin x y]

private lemma continuous_toEuclideanℝCLM (d : ℕ) :
    Continuous (fun A : Mat2d d ↦ toEuclideanℝCLM A) := by
  let opOfMat : Mat2d d →ₗ[ℝ] (StateSpace d →L[ℝ] StateSpace d) :=
    { toFun := toEuclideanℝCLM
      map_add' := fun A B ↦ by ext x; simp [toEuclideanℝCLM_apply, map_add]
      map_smul' := fun r A ↦ by
        ext x i
        simp [toEuclideanℝCLM_apply, Matrix.toEuclideanLin, Matrix.smul_mulVec] }
  exact opOfMat.continuous_of_finiteDimensional

private noncomputable def energyQuadForm (d : ℕ) (p : Mat2d d × StateSpace d) : ℝ :=
  RCLike.re ⟪p.2, toEuclideanℝCLM p.1 p.2⟫_ℂ

private lemma continuous_energyQuadForm (d : ℕ) : Continuous (energyQuadForm d) := by
  have h1 : Continuous (fun p : Mat2d d × StateSpace d ↦ toEuclideanℝCLM p.1 p.2) :=
    ((continuous_toEuclideanℝCLM d).comp continuous_fst).clm_apply continuous_snd
  exact RCLike.continuous_re.comp (Continuous.inner (𝕜 := ℂ) continuous_snd h1)

private lemma aestronglyMeasurable_hEnergyDensity {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) {u : ℝ → StateSpace d}
    (hu : ContinuousOn u (Ioi 0)) :
    AEStronglyMeasurable (hEnergyDensity H u) (volume.restrict (Ioi 0)) := by
  have h1 : hEnergyDensity H u = fun t ↦ energyQuadForm d (H t, u t) := rfl
  rw [h1]
  have hH_oi : AEStronglyMeasurable H (volume.restrict (Ioi 0)) :=
    hH.aeStronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  exact (continuous_energyQuadForm d).comp_aestronglyMeasurable
    (hH_oi.prodMk (hu.aestronglyMeasurable measurableSet_Ioi))

/-- The $\mathbb{C}$-subspace $\mathcal{S} \subseteq \mathbb{C}^{2d}$ of initial vectors `c`
whose corresponding canonical solution `t ↦ Y(t, z) c` is $H$-integrable. -/
noncomputable def hIntegrableSubspace [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) : Submodule ℂ (StateSpace d) where
  carrier := { c : StateSpace d | IsHIntegrable H (solOfVec hH z c) }
  zero_mem' := by
    have hzero : hEnergyDensity H (solOfVec hH z 0) = 0 := by
      ext t
      simp [hEnergyDensity, solOfVec]
    change IntegrableOn (hEnergyDensity H (solOfVec hH z 0)) (Ioi 0)
    rw [hzero]
    exact integrableOn_zero
  add_mem' {c₁ c₂} hc₁ hc₂ := by
    have hc₁' : IntegrableOn (hEnergyDensity H (solOfVec hH z c₁)) (Ioi 0) := hc₁
    have hc₂' : IntegrableOn (hEnergyDensity H (solOfVec hH z c₂)) (Ioi 0) := hc₂
    change IntegrableOn (hEnergyDensity H (solOfVec hH z (c₁ + c₂))) (Ioi 0)
    have hlin : ∀ t, solOfVec hH z (c₁ + c₂) t = solOfVec hH z c₁ t + solOfVec hH z c₂ t :=
      fun t ↦ map_add _ c₁ c₂
    have hcont : ContinuousOn (solOfVec hH z (c₁ + c₂)) (Ioi 0) :=
      (isCanonicalSolution_solOfVec hH z (c₁ + c₂)).1.mono Ioi_subset_Ici_self
    refine ((hc₁'.const_mul 2).add (hc₂'.const_mul 2)).mono'
      (aestronglyMeasurable_hEnergyDensity hH hcont) ?_
    filter_upwards [ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hH.ae_posSemidef]
      with t hpsd
    rw [hEnergyDensity, hlin t, Real.norm_of_nonneg (hEnergyDensity_nonneg_of_posSemidef hpsd _)]
    exact hEnergyDensity_add_le_of_posSemidef hpsd _ _
  smul_mem' a {c} hc := by
    change IntegrableOn (hEnergyDensity H (solOfVec hH z (a • c))) (Ioi 0)
    have hsmul : hEnergyDensity H (solOfVec hH z (a • c)) =
        fun t ↦ ‖a‖ ^ 2 * hEnergyDensity H (solOfVec hH z c) t := by
      ext t
      have h1 : solOfVec hH z (a • c) t = a • solOfVec hH z c t := map_smul _ a c
      simp only [hEnergyDensity, h1, map_smul, inner_smul_left, inner_smul_right]
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      rfl
    rw [hsmul]
    exact hc.const_mul (‖a‖ ^ 2)

@[simp]
theorem mem_hIntegrableSubspace_iff [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) (c : StateSpace d) :
    c ∈ hIntegrableSubspace hH z ↔ IsHIntegrable H (solOfVec hH z c) :=
  Iff.rfl

/-- A canonical system is in the *limit-circle case* at `+∞` if all solutions are $H$-integrable. -/
@[expose] def IsLimitCircleAtTop [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) : Prop :=
  hIntegrableSubspace hH z = ⊤

theorem isLimitCircleAtTop_iff [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) :
    IsLimitCircleAtTop hH z ↔ hIntegrableSubspace hH z = ⊤ :=
  Iff.rfl

/-- A canonical system is in the *limit-point case* at `+∞` if there are at most `d` linearly
independent $H$-integrable solutions. -/
@[expose] def IsLimitPointAtTop [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) : Prop :=
  Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d

theorem isLimitPointAtTop_iff [NeZero d] {H : ℝ → Mat2d d}
    (hH : IsTraceNormedHamiltonian H) (z : ℂ) :
    IsLimitPointAtTop hH z ↔ Module.finrank ℂ (hIntegrableSubspace hH z) ≤ d :=
  Iff.rfl

end HIntegrable

end Papers.arxiv_2609_13208
