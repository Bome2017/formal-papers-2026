module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import Papers.arxiv_2601_12230.GoldenThompson

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Multiplicative Weights Update Algorithm and Lemma 1

This module formalizes Section III (Algorithm 1) and Appendix A.1
(Lemma 1) of `arXiv:2601.12230v1`:

- Orthogonal projector helpers (`posSemidef_of_isStarProjection`,
  `re_trace_pos_of_isStarProjection`, `re_trace_le_card_of_isStarProjection`)
- MMWU weight matrices and mixed states (`mmwuWeight`, `mmwuState`, `mmwuSubspaceWeight`,
  `mmwuSubspaceState`)
- Regret and Loewner bounds (`mmwuSubspace_performance_bound`, `mmwuSubspace_loewner_bound`,
  `mmwu_performance_bound`, `mmwu_performance_bound_fin`, `mmwu_loewner_bound`).

## Main declarations

- `Papers.arxiv_2601_12230.mmwuWeight`, `Papers.arxiv_2601_12230.mmwuState`,
  `Papers.arxiv_2601_12230.mmwuSubspaceWeight`, `Papers.arxiv_2601_12230.mmwuSubspaceState`,
  `Papers.arxiv_2601_12230.mmwuSubspace_performance_bound`,
  `Papers.arxiv_2601_12230.mmwuSubspace_loewner_bound`,
  `Papers.arxiv_2601_12230.mmwu_performance_bound`,
  `Papers.arxiv_2601_12230.mmwu_performance_bound_fin`,
  `Papers.arxiv_2601_12230.mmwu_loewner_bound`
-/

public section

noncomputable section

open Matrix NormedSpace
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### Section III & Appendix A.1: Algorithm 1 (MMWU) and Lemma 1 -/

section MMWU

variable {X d : Type*}

private lemma isHermitian_neg_smul_sum_range (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    (-(ε • ∑ l' ∈ Finset.range l, M (x l'))).IsHermitian := by
  have hsum : (∑ l' ∈ Finset.range l, M (x l')).IsHermitian :=
    Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero
      fun l' hl' ↦ hM l' (Finset.mem_range.mp hl')
  exact (hsum.smul (IsSelfAdjoint.all ε)).neg

/-! #### Orthogonal Projectors (`IsStarProjection`) Helpers -/

section OrthogonalProj

private lemma mul_proj_eq_self_of_proj_mul_eq_self [Fintype d] {P H : Matrix d d ℂ}
    (hP : IsStarProjection P) (hH : H.IsHermitian) (hPH : P * H = H) :
    H * P = H := by
  calc H * P = Hᴴ * Pᴴ := by rw [hH.eq, hP.isHermitian.eq]
    _ = (P * H)ᴴ := (conjTranspose_mul P H).symm
    _ = H := by rw [hPH, hH.eq]

/-- Every orthogonal projector (`IsStarProjection P`) is positive semidefinite. -/
theorem posSemidef_of_isStarProjection [Fintype d] {P : Matrix d d ℂ} (hP : IsStarProjection P) :
    P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.isIdempotentElem.eq]
  rw [h]
  exact posSemidef_conjTranspose_mul_self P

/-- A nonzero orthogonal projector (`IsStarProjection P`) has strictly positive real trace. -/
theorem re_trace_pos_of_isStarProjection [Fintype d] {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) : 0 < RCLike.re P.trace :=
  (posSemidef_of_isStarProjection hP).re_trace_pos_of_ne_zero hPne

/-- The real trace of an orthogonal projector (`IsStarProjection P`) is at most `Fintype.card d`. -/
theorem re_trace_le_card_of_isStarProjection [Fintype d] {P : Matrix d d ℂ}
    (hP : IsStarProjection P) : RCLike.re P.trace ≤ Fintype.card d := by
  classical
  have h1P_psd : (1 - P).PosSemidef := posSemidef_of_isStarProjection hP.one_sub
  have h1P : 0 ≤ RCLike.re (1 - P).trace := by
    rw [h1P_psd.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using h1P_psd.eigenvalues_nonneg i
  rw [trace_sub, trace_one, map_sub, RCLike.natCast_re, sub_nonneg] at h1P
  exact h1P

end OrthogonalProj

variable [Fintype d] [DecidableEq d]

/-- The MMWU weight matrix $G(l+1) = \exp\bigl(-\varepsilon \sum_{l' < l} M(x_{l'})\bigr)$ at
0-indexed round `l : ℕ` (corresponding to `G(l+1)` in 1-indexed Algorithm 1,
with `mmwuWeight ε M x 0 = 1 = G(1)`). -/
def mmwuWeight (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) : Matrix d d ℂ :=
  NormedSpace.exp (-(ε • ∑ l' ∈ Finset.range l, M (x l')))

theorem mmwuWeight_def (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    mmwuWeight ε M x l = NormedSpace.exp (-(ε • ∑ l' ∈ Finset.range l, M (x l'))) := by rfl

@[simp, grind =]
theorem mmwuWeight_zero (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) :
    mmwuWeight ε M x 0 = 1 := by
  simp [mmwuWeight_def]

/-- The MMWU mixed state $F(l+1) = G(l+1) / \mathrm{Tr}(G(l+1))$ selected by the
$\mathcal{H}$-player at 0-indexed round `l : ℕ` in Algorithm 1. -/
def mmwuState (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) : Matrix d d ℂ :=
  (RCLike.re (mmwuWeight ε M x l).trace)⁻¹ • mmwuWeight ε M x l

theorem mmwuState_def (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    mmwuState ε M x l = (RCLike.re (mmwuWeight ε M x l).trace)⁻¹ • mmwuWeight ε M x l := by rfl

@[simp, grind =]
theorem mmwuState_zero (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) :
    mmwuState ε M x 0 = (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
  simp [mmwuState_def]

/-- When the cost matrices `M (x l')` for `l' < l` are Hermitian, `mmwuWeight ε M x l` is
positive definite. -/
theorem posDef_mmwuWeight (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    (mmwuWeight ε M x l).PosDef :=
  (isHermitian_neg_smul_sum_range ε hM).posDef_exp

/-- When the cost matrices `M (x l')` for `l' < l` are Hermitian, `mmwuWeight ε M x l` is
Hermitian. -/
theorem isHermitian_mmwuWeight (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    (mmwuWeight ε M x l).IsHermitian :=
  (posDef_mmwuWeight ε hM).isHermitian

/-- On a nonempty Hilbert space (`[Nonempty d]`), `mmwuWeight ε M x l` has strictly positive real
trace whenever `M (x l')` is Hermitian for all `l' < l`. -/
theorem re_trace_mmwuWeight_pos [Nonempty d] (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    0 < RCLike.re (mmwuWeight ε M x l).trace :=
  (isHermitian_neg_smul_sum_range ε hM).re_trace_exp_pos

/-- On a nonempty Hilbert space (`[Nonempty d]`), the MMWU state `mmwuState ε M x l` is a density
matrix whenever `M (x l')` is Hermitian for all `l' < l`. -/
theorem isDensityMatrix_mmwuState [Nonempty d] (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    (mmwuState ε M x l).IsDensityMatrix := by
  have hK := isHermitian_neg_smul_sum_range ε hM
  rw [isDensityMatrix_iff]
  refine ⟨(posDef_mmwuWeight ε hM).posSemidef.smul (inv_nonneg.mpr hK.re_trace_exp_pos.le), ?_⟩
  rw [mmwuState_def, mmwuWeight_def, trace_smul, hK.trace_exp_eq_ofReal_re, RCLike.ofReal_re,
    RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hK.re_trace_exp_pos.ne',
    RCLike.ofReal_one]

/-- The subspace-projected MMWU weight matrix `P * mmwuWeight ε M x l * P` on the subspace
determined by an orthogonal projector `P : Matrix d d ℂ` (modeling Algorithm 1 run on a subspace
such as $\mathrm{supp}(E_p)$, Section IV, line 334). -/
def mmwuSubspaceWeight (P : Matrix d d ℂ) (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X)
    (l : ℕ) : Matrix d d ℂ :=
  P * mmwuWeight ε M x l * P

theorem mmwuSubspaceWeight_def (P : Matrix d d ℂ) (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X)
    (l : ℕ) : mmwuSubspaceWeight P ε M x l = P * mmwuWeight ε M x l * P := by rfl

/-- The subspace-projected MMWU mixed state
$(\mathrm{Re}\mathrm{Tr}(G_P(l+1)))^{-1} G_P(l+1)$ on the subspace determined by an
orthogonal projector `P : Matrix d d ℂ`. -/
def mmwuSubspaceState (P : Matrix d d ℂ) (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X)
    (l : ℕ) : Matrix d d ℂ :=
  (RCLike.re (mmwuSubspaceWeight P ε M x l).trace)⁻¹ • mmwuSubspaceWeight P ε M x l

theorem mmwuSubspaceState_def (P : Matrix d d ℂ) (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X)
    (l : ℕ) :
    mmwuSubspaceState P ε M x l =
      (RCLike.re (mmwuSubspaceWeight P ε M x l).trace)⁻¹ • mmwuSubspaceWeight P ε M x l := by rfl

@[simp, grind =]
theorem mmwuSubspaceWeight_one (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    mmwuSubspaceWeight 1 ε M x l = mmwuWeight ε M x l := by
  simp [mmwuSubspaceWeight_def]

@[simp, grind =]
theorem mmwuSubspaceState_one (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    mmwuSubspaceState 1 ε M x l = mmwuState ε M x l := by
  simp [mmwuSubspaceState_def, mmwuState_def]

/-- At round `0` (step 1 of Algorithm 1 on subspace `P`), the subspace-projected MMWU weight matrix
equals the orthogonal projector `P`. -/
theorem mmwuSubspaceWeight_zero {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) :
    mmwuSubspaceWeight P ε M x 0 = P := by
  simp [mmwuSubspaceWeight_def, hP.isIdempotentElem.eq]

theorem mmwuSubspaceWeight_mul_proj {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    mmwuSubspaceWeight P ε M x l * P = mmwuSubspaceWeight P ε M x l := by
  rw [mmwuSubspaceWeight_def, Matrix.mul_assoc, hP.isIdempotentElem.eq]

theorem proj_mul_mmwuSubspaceWeight {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    P * mmwuSubspaceWeight P ε M x l = mmwuSubspaceWeight P ε M x l := by
  rw [mmwuSubspaceWeight_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]

theorem mmwuSubspaceState_mul_proj {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    mmwuSubspaceState P ε M x l * P = mmwuSubspaceState P ε M x l := by
  rw [mmwuSubspaceState_def, smul_mul_assoc, mmwuSubspaceWeight_mul_proj hP]

theorem proj_mul_mmwuSubspaceState {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (ε : ℝ) (M : X → Matrix d d ℂ) (x : ℕ → X) (l : ℕ) :
    P * mmwuSubspaceState P ε M x l = mmwuSubspaceState P ε M x l := by
  rw [mmwuSubspaceState_def, mul_smul_comm, proj_mul_mmwuSubspaceWeight hP]

/-- For an orthogonal projector `P` and Hermitian cost matrices `M (x l')` (`l' < l`),
`mmwuSubspaceWeight P ε M x l` is positive semidefinite. -/
theorem posSemidef_mmwuSubspaceWeight {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    (mmwuSubspaceWeight P ε M x l).PosSemidef := by
  have h := (posDef_mmwuWeight ε hM).posSemidef.mul_mul_conjTranspose_same P
  rwa [hP.isHermitian.eq, ← mmwuSubspaceWeight_def] at h

/-- For a nonzero orthogonal projector `P` and Hermitian cost matrices `M (x l')` (`l' < l`),
`mmwuSubspaceWeight P ε M x l` has strictly positive real trace. -/
theorem re_trace_mmwuSubspaceWeight_pos {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    0 < RCLike.re (mmwuSubspaceWeight P ε M x l).trace := by
  refine (posSemidef_mmwuSubspaceWeight hP ε hM).re_trace_pos_of_ne_zero fun hzero ↦ hPne ?_
  ext i j
  have hv : P *ᵥ Pi.single j (1 : ℂ) = 0 := by
    by_contra hne
    have hpos := (posDef_mmwuWeight ε hM).re_dotProduct_pos hne
    have hquad : star (P *ᵥ Pi.single j (1 : ℂ)) ⬝ᵥ
        mmwuWeight ε M x l *ᵥ (P *ᵥ Pi.single j (1 : ℂ)) =
        star (Pi.single j (1 : ℂ)) ⬝ᵥ
          mmwuSubspaceWeight P ε M x l *ᵥ Pi.single j (1 : ℂ) := by
      rw [mmwuSubspaceWeight_def, star_mulVec, hP.isHermitian.eq, dotProduct_mulVec,
        vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]
    rw [hquad, hzero, zero_mulVec, dotProduct_zero, map_zero] at hpos
    exact lt_irrefl 0 hpos
  simpa [mulVec_single] using congrFun hv i

/-- For a nonzero orthogonal projector `P` and Hermitian cost matrices `M (x l')` (`l' < l`),
the subspace MMWU state `mmwuSubspaceState P ε M x l` is a density matrix supported on `P`. -/
theorem isDensityMatrix_mmwuSubspaceState {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) :
    (mmwuSubspaceState P ε M x l).IsDensityMatrix := by
  have hpsd := posSemidef_mmwuSubspaceWeight hP ε hM
  have htr_pos := re_trace_mmwuSubspaceWeight_pos hP hPne ε hM
  rw [isDensityMatrix_iff]
  refine ⟨hpsd.smul (inv_nonneg.mpr htr_pos.le), ?_⟩
  have htr_eq : (mmwuSubspaceWeight P ε M x l).trace =
      RCLike.ofReal (RCLike.re (mmwuSubspaceWeight P ε M x l).trace) := by
    rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    simp
  rw [mmwuSubspaceState_def, trace_smul, htr_eq, RCLike.ofReal_re, RCLike.real_smul_eq_coe_mul,
    ← RCLike.ofReal_mul, inv_mul_cancel₀ htr_pos.ne', RCLike.ofReal_one]

theorem re_trace_mmwuSubspaceWeight_mul_eq {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian) (A : Matrix d d ℂ) :
    RCLike.re (mmwuSubspaceWeight P ε M x l * A).trace =
      RCLike.re (mmwuSubspaceWeight P ε M x l).trace *
        RCLike.re (mmwuSubspaceState P ε M x l * A).trace := by
  have htr_pos := re_trace_mmwuSubspaceWeight_pos hP hPne ε hM
  rw [mmwuSubspaceState_def, smul_mul_assoc, trace_smul, RCLike.smul_re,
    mul_inv_cancel_left₀ htr_pos.ne']

/-! #### Block Decomposition and Proof of Lemma 1 on an Invariant Subspace and Full Space -/

private lemma exp_eq_proj_mul_exp_mul_proj_add_one_sub {P H : Matrix d d ℂ}
    (hP : IsStarProjection P) (hH : H.IsHermitian) (hPH : P * H = H) :
    NormedSpace.exp H = P * NormedSpace.exp H * P + (1 - P) := by
  have hHP : H * P = H := mul_proj_eq_self_of_proj_mul_eq_self hP hH hPH
  have hcomm_H : H * P = P * H := hHP.trans hPH.symm
  have hexp_P : NormedSpace.exp H * P = P * NormedSpace.exp H := by
    rw [← hH.cfc_exp]
    exact hH.cfc_mul_eq_mul_cfc hH hcomm_H Real.exp
  have hH_one_sub : H * (1 - P) = (1 - P) * (0 : Matrix d d ℂ) := by
    rw [mul_sub, mul_one, hHP, sub_self, mul_zero]
  have hexp_one_sub : NormedSpace.exp H * (1 - P) = 1 - P := by
    have h0 := hH.cfc_mul_eq_mul_cfc isHermitian_zero hH_one_sub Real.exp
    rw [hH.cfc_exp, isHermitian_zero.cfc_exp, NormedSpace.exp_zero, mul_one] at h0
    exact h0
  calc NormedSpace.exp H
      = NormedSpace.exp H * P + NormedSpace.exp H * (1 - P) := by
        rw [← mul_add, add_sub_cancel, mul_one]
    _ = P * NormedSpace.exp H * P + (1 - P) := by
        rw [hexp_one_sub, ← hexp_P, Matrix.mul_assoc, hP.isIdempotentElem.eq]

/-- If `P` is an orthogonal projector and `P * M (x l') = M (x l')` for all `l' < l`, then the
full-space MMWU weight decomposes orthogonally as
`mmwuWeight ε M x l = mmwuSubspaceWeight P ε M x l + (1 - P)`. -/
theorem mmwuWeight_eq_mmwuSubspaceWeight_add_one_sub {P : Matrix d d ℂ}
    (hP : IsStarProjection P) (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {l : ℕ}
    (hM : ∀ l' < l, (M (x l')).IsHermitian)
    (hPM : ∀ l' < l, P * M (x l') = M (x l')) :
    mmwuWeight ε M x l = mmwuSubspaceWeight P ε M x l + (1 - P) := by
  have hPH : P * (-(ε • ∑ l' ∈ Finset.range l, M (x l'))) =
      -(ε • ∑ l' ∈ Finset.range l, M (x l')) := by
    rw [mul_neg, mul_smul_comm, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun l' hl' ↦ hPM l' (Finset.mem_range.mp hl')
  exact exp_eq_proj_mul_exp_mul_proj_add_one_sub hP (isHermitian_neg_smul_sum_range ε hM) hPH

/-- **Upper bound on the subspace MMWU weight trace (`\eqref{eq:appe:upperbound}` on subspace
`P`)**: if `P` is a nonzero orthogonal projector and `0 ≤ M (x l) ≤ 1` with
`P * M (x l) = M (x l)` for all `l < L`, then for `0 ≤ ε`,
$\mathrm{Re}\mathrm{Tr}(G_P(L+1)) \le \mathrm{Re}\mathrm{Tr}(P)\,
\exp\bigl(-(1 - e^{-\varepsilon})\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F_P(l+1) M(x_l))\bigr)$. -/
theorem mmwuSubspace_trace_weight_le {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1)
    (hPM : ∀ l < L, P * M (x l) = M (x l)) :
    RCLike.re (mmwuSubspaceWeight P ε M x L).trace ≤
      RCLike.re P.trace *
        Real.exp (-(1 - Real.exp (-ε)) *
          ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace) := by
  induction L with
  | zero =>
    simp [mmwuSubspaceWeight_zero hP]
  | succ L ih =>
    have hM0_L : ∀ l < L, (M (x l)).PosSemidef := fun l hl ↦ hM0 l (Nat.lt_succ_of_lt hl)
    have hM1_L : ∀ l < L, M (x l) ≤ 1 := fun l hl ↦ hM1 l (Nat.lt_succ_of_lt hl)
    have hPM_L : ∀ l < L, P * M (x l) = M (x l) := fun l hl ↦ hPM l (Nat.lt_succ_of_lt hl)
    have hMH_L : ∀ l < L, (M (x l)).IsHermitian := fun l hl ↦ (hM0_L l hl).isHermitian
    have hMH_succ : ∀ l < L + 1, (M (x l)).IsHermitian :=
      fun l hl ↦ (hM0 l hl).isHermitian
    set H₁ : Matrix d d ℂ := -(ε • ∑ l' ∈ Finset.range L, M (x l'))
    set H₂ : Matrix d d ℂ := -(ε • M (x L))
    have hH₁ : H₁.IsHermitian := isHermitian_neg_smul_sum_range ε hMH_L
    have hH₂ : H₂.IsHermitian :=
      ((hM0 L (Nat.lt_succ_self L)).isHermitian.smul (IsSelfAdjoint.all ε)).neg
    have hPH₂ : P * H₂ = H₂ := by
      dsimp [H₂]
      rw [mul_neg, mul_smul_comm, hPM L (Nat.lt_succ_self L)]
    have hadd : mmwuWeight ε M x (L + 1) = NormedSpace.exp (H₁ + H₂) := by
      rw [mmwuWeight_def, Finset.sum_range_succ, smul_add, neg_add]
    have hGT := re_trace_exp_add_le_re_trace_exp_mul_exp hH₁ hH₂
    rw [← hadd] at hGT
    have hdec_succ := mmwuWeight_eq_mmwuSubspaceWeight_add_one_sub hP ε hMH_succ hPM
    have hdec_L := mmwuWeight_eq_mmwuSubspaceWeight_add_one_sub hP ε hMH_L hPM_L
    have hdec_H₂ := exp_eq_proj_mul_exp_mul_proj_add_one_sub hP hH₂ hPH₂
    have hP_one_sub : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]
    have hone_sub_P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self]
    have hmul_orth :
        NormedSpace.exp H₁ * NormedSpace.exp H₂ =
          mmwuSubspaceWeight P ε M x L *
            (P * NormedSpace.exp H₂ * P) + (1 - P) := by
      set E₂ : Matrix d d ℂ := P * NormedSpace.exp H₂ * P
      have hPE₂ : P * E₂ = E₂ := by
        dsimp [E₂]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]
      have h1 : mmwuSubspaceWeight P ε M x L * (1 - P) = 0 := by
        rw [← mmwuSubspaceWeight_mul_proj hP, Matrix.mul_assoc, hP_one_sub, mul_zero]
      have h2 : (1 - P) * E₂ = 0 := by
        rw [← hPE₂, ← Matrix.mul_assoc, hone_sub_P, zero_mul]
      have hH₁_eq : NormedSpace.exp H₁ = mmwuSubspaceWeight P ε M x L + (1 - P) := hdec_L
      have hH₂_eq : NormedSpace.exp H₂ = E₂ + (1 - P) := hdec_H₂
      rw [hH₁_eq, hH₂_eq, add_mul, mul_add, mul_add, h1, h2, add_zero, zero_add,
        hP.one_sub.isIdempotentElem.eq]
    rw [hdec_succ, hmul_orth, trace_add, trace_add, map_add, map_add,
      add_le_add_iff_right] at hGT
    have hclaimA := exp_neg_smul_le_one_sub_of_posSemidef_le_one hε
      (hM0 L (Nat.lt_succ_self L)) (hM1 L (Nat.lt_succ_self L))
    have hP_claimA :
        (P - (1 - Real.exp (-ε)) • M (x L) - P * NormedSpace.exp H₂ * P).PosSemidef := by
      have hconj := (Matrix.le_iff.mp hclaimA).mul_mul_conjTranspose_same P
      have hPML : P * M (x L) * P = M (x L) := by
        rw [hPM L (Nat.lt_succ_self L),
          mul_proj_eq_self_of_proj_mul_eq_self hP (hM0 L (Nat.lt_succ_self L)).isHermitian
            (hPM L (Nat.lt_succ_self L))]
      rw [hP.isHermitian.eq, mul_sub, mul_sub, sub_mul, sub_mul, mul_one,
        hP.isIdempotentElem.eq, mul_smul_comm, smul_mul_assoc, hPML] at hconj
      exact hconj
    have htr_le :
        RCLike.re (mmwuSubspaceWeight P ε M x L * (P * NormedSpace.exp H₂ * P)).trace ≤
          RCLike.re (mmwuSubspaceWeight P ε M x L *
            (P - (1 - Real.exp (-ε)) • M (x L))).trace := by
      have hnn := re_trace_mul_nonneg_of_posSemidef
        (posSemidef_mmwuSubspaceWeight hP ε hMH_L) hP_claimA
      rw [mul_sub, trace_sub, map_sub, sub_nonneg] at hnn
      exact hnn
    have hstep1 :
        RCLike.re (mmwuSubspaceWeight P ε M x (L + 1)).trace ≤
          RCLike.re (mmwuSubspaceWeight P ε M x L).trace *
            Real.exp (-(1 - Real.exp (-ε)) *
              RCLike.re (mmwuSubspaceState P ε M x L * M (x L)).trace) := by
      have hlin :
          RCLike.re (mmwuSubspaceWeight P ε M x L *
              (P - (1 - Real.exp (-ε)) • M (x L))).trace =
            RCLike.re (mmwuSubspaceWeight P ε M x L).trace *
              (1 - (1 - Real.exp (-ε)) *
                RCLike.re (mmwuSubspaceState P ε M x L * M (x L)).trace) := by
        rw [mul_sub, mmwuSubspaceWeight_mul_proj hP, mul_smul_comm, trace_sub, trace_smul,
          map_sub, RCLike.smul_re, re_trace_mmwuSubspaceWeight_mul_eq hP hPne ε hMH_L]
        ring
      have h1add := Real.add_one_le_exp
        (-(1 - Real.exp (-ε)) * RCLike.re (mmwuSubspaceState P ε M x L * M (x L)).trace)
      have htr_nonneg : 0 ≤ RCLike.re (mmwuSubspaceWeight P ε M x L).trace :=
        (re_trace_mmwuSubspaceWeight_pos hP hPne ε hMH_L).le
      calc RCLike.re (mmwuSubspaceWeight P ε M x (L + 1)).trace
          ≤ RCLike.re (mmwuSubspaceWeight P ε M x L *
              (P - (1 - Real.exp (-ε)) • M (x L))).trace := hGT.trans htr_le
        _ = RCLike.re (mmwuSubspaceWeight P ε M x L).trace *
              (1 - (1 - Real.exp (-ε)) *
                RCLike.re (mmwuSubspaceState P ε M x L * M (x L)).trace) := hlin
        _ ≤ RCLike.re (mmwuSubspaceWeight P ε M x L).trace *
              Real.exp (-(1 - Real.exp (-ε)) *
                RCLike.re (mmwuSubspaceState P ε M x L * M (x L)).trace) :=
            mul_le_mul_of_nonneg_left (by linarith) htr_nonneg
    calc RCLike.re (mmwuSubspaceWeight P ε M x (L + 1)).trace
        ≤ RCLike.re (mmwuSubspaceWeight P ε M x L).trace *
            Real.exp (-(1 - Real.exp (-ε)) *
              RCLike.re (mmwuSubspaceState P ε M x L * M (x L)).trace) := hstep1
      _ ≤ (RCLike.re P.trace *
            Real.exp (-(1 - Real.exp (-ε)) *
              ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace)) *
            Real.exp (-(1 - Real.exp (-ε)) *
              RCLike.re (mmwuSubspaceState P ε M x L * M (x L)).trace) :=
          mul_le_mul_of_nonneg_right (ih hM0_L hM1_L hPM_L) (Real.exp_pos _).le
      _ = RCLike.re P.trace *
            Real.exp (-(1 - Real.exp (-ε)) *
              ∑ l ∈ Finset.range (L + 1),
                RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace) := by
          rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add]

private lemma re_inner_le_re_trace_of_posSemidef {G : Matrix d d ℂ} (hG : G.PosSemidef)
    {ψ : EuclideanSpace ℂ d} (hψ : ‖ψ‖ = 1) :
    RCLike.re ⟪ψ, G.toEuclideanLin ψ⟫_ℂ ≤ RCLike.re G.trace := by
  set b := hG.isHermitian.eigenvectorBasis
  have hsum_w : ∑ i : d, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 = 1 := by
    rw [b.sum_sq_norm_inner_right, hψ, one_pow]
  have hquad : RCLike.re ⟪ψ, G.toEuclideanLin ψ⟫_ℂ =
      ∑ i : d, hG.isHermitian.eigenvalues i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
    conv_lhs => rw [← b.sum_repr' ψ]
    rw [hG.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [hquad, hG.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [RCLike.ofReal_re]
  have hw_le : ‖⟪b i, ψ⟫_ℂ‖ ^ 2 ≤ 1 := by
    rw [← hsum_w]
    exact Finset.single_le_sum (f := fun j : d ↦ ‖⟪b j, ψ⟫_ℂ‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact mul_le_of_le_one_right (hG.eigenvalues_nonneg i) hw_le

private lemma exp_neg_mul_re_inner_le_re_inner_exp {S : Matrix d d ℂ} (hS : S.IsHermitian)
    (ε : ℝ) {ψ : EuclideanSpace ℂ d} (hψ : ‖ψ‖ = 1) :
    Real.exp (-ε * RCLike.re ⟪ψ, S.toEuclideanLin ψ⟫_ℂ) ≤
      RCLike.re ⟪ψ, (NormedSpace.exp (-(ε • S))).toEuclideanLin ψ⟫_ℂ := by
  set b := hS.eigenvectorBasis
  set w : d → ℝ := fun i ↦ ‖⟪b i, ψ⟫_ℂ‖ ^ 2
  have hw0 : ∀ i ∈ (Finset.univ : Finset d), 0 ≤ w i := fun i _ ↦ sq_nonneg _
  have hw1 : ∑ i : d, w i = 1 := by
    dsimp [w]
    rw [b.sum_sq_norm_inner_right, hψ, one_pow]
  have hquadS : RCLike.re ⟪ψ, S.toEuclideanLin ψ⟫_ℂ = ∑ i : d, w i * hS.eigenvalues i := by
    conv_lhs => rw [← b.sum_repr' ψ]
    rw [hS.inner_toEuclideanLin_sum_smul_eigenvectorBasis, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_comm]
  have hnegS : (-(ε • S)).IsHermitian := (hS.smul (IsSelfAdjoint.all ε)).neg
  have hquadExp :
      RCLike.re ⟪ψ, (NormedSpace.exp (-(ε • S))).toEuclideanLin ψ⟫_ℂ =
        ∑ i : d, w i * Real.exp (-ε * hS.eigenvalues i) := by
    have hcfc : NormedSpace.exp (-(ε • S)) = cfc (fun t : ℝ ↦ Real.exp (-ε * t)) S := by
      rw [← hnegS.cfc_exp, ← neg_smul,
        ← cfc_comp_smul (-ε) Real.exp S Real.continuous_exp.continuousOn hS.isSelfAdjoint]
      rfl
    have hlin_sum :
        (cfc (fun t : ℝ ↦ Real.exp (-ε * t)) S).toEuclideanLin (∑ i : d, ⟪b i, ψ⟫_ℂ • b i) =
          ∑ i : d, (⟪b i, ψ⟫_ℂ * RCLike.ofReal (Real.exp (-ε * hS.eigenvalues i))) • b i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hS.toEuclideanLin_cfc_apply_of_apply_eq_smul
        (fun t : ℝ ↦ Real.exp (-ε * t)) (hS.toEuclideanLin_eigenvectorBasis i), smul_smul]
    rw [hcfc]
    conv_lhs => rw [← b.sum_repr' ψ, hlin_sum]
    rw [b.orthonormal.inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, RCLike.ofReal_re]
  rw [hquadS, hquadExp, Finset.mul_sum]
  have hjensen := convexOn_exp.map_sum_le hw0 hw1
    (p := fun i : d ↦ -ε * hS.eigenvalues i) (fun _ _ ↦ Set.mem_univ _)
  convert hjensen using 2
  refine Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring

/-- **Lower bound on the subspace MMWU weight trace (`\eqref{eq:appe:lowerbound}` on subspace
`P`)**: for any unit vector `ψ : EuclideanSpace ℂ d` in `range P` (`P.toEuclideanLin ψ = ψ` and
`‖ψ‖ = 1`),
$\exp\bigl(-\varepsilon \sum_{l < L} \mathrm{Re}\langle\psi, M(x_l)\psi\rangle\bigr) \le
\mathrm{Re}\mathrm{Tr}(G_P(L+1))$. -/
theorem exp_neg_re_inner_le_mmwuSubspace_trace_weight {P : Matrix d d ℂ}
    (hP : IsStarProjection P) (ε : ℝ) {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef)
    {ψ : EuclideanSpace ℂ d} (hPψ : P.toEuclideanLin ψ = ψ) (hψ : ‖ψ‖ = 1) :
    Real.exp (-ε * ∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ) ≤
      RCLike.re (mmwuSubspaceWeight P ε M x L).trace := by
  set S : Matrix d d ℂ := ∑ l ∈ Finset.range L, M (x l)
  have hS : S.IsHermitian :=
    (posSemidef_sum (Finset.range L) fun l hl ↦ hM0 l (Finset.mem_range.mp hl)).isHermitian
  have hMH : ∀ l < L, (M (x l)).IsHermitian := fun l hl ↦ (hM0 l hl).isHermitian
  have hsum_inner :
      ∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ =
        RCLike.re ⟪ψ, S.toEuclideanLin ψ⟫_ℂ := by
    simp [S, map_sum, inner_sum]
  have hproj_inner :
      RCLike.re ⟪ψ, (NormedSpace.exp (-(ε • S))).toEuclideanLin ψ⟫_ℂ =
        RCLike.re ⟪ψ, (mmwuSubspaceWeight P ε M x L).toEuclideanLin ψ⟫_ℂ := by
    have hmul_apply (A B : Matrix d d ℂ) (v : EuclideanSpace ℂ d) :
        (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
      ext i; simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
    have hsymP := isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    rw [mmwuSubspaceWeight_def, mmwuWeight_def, hmul_apply, hmul_apply, ← hsymP, hPψ]
  rw [hsum_inner]
  exact (exp_neg_mul_re_inner_le_re_inner_exp hS ε hψ).trans
    (hproj_inner.trans_le
      (re_inner_le_re_trace_of_posSemidef (posSemidef_mmwuSubspaceWeight hP ε hMH) hψ))

/-- **Lemma 1 on an invariant subspace (tight projector-rank form)**: if `P` is a nonzero
orthogonal projector, `ε ∈ (0, 1 / 2]`, and
`0 ≤ M (x l) ≤ 1` with `P * M (x l) = M (x l)` for all `l < L`, then for every unit vector
`ψ : EuclideanSpace ℂ d` in `range P` (`P.toEuclideanLin ψ = ψ` and `‖ψ‖ = 1`),
$(1 - \varepsilon)\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F_P(l+1) M(x_l)) \le
\sum_{l < L} \mathrm{Re}\langle\psi, M(x_l)\psi\rangle +
\frac{\ln\mathrm{Re}\mathrm{Tr}(P)}{\varepsilon}$. -/
theorem mmwuSubspace_performance_bound_trace {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1)
    (hPM : ∀ l < L, P * M (x l) = M (x l))
    {ψ : EuclideanSpace ℂ d} (hPψ : P.toEuclideanLin ψ = ψ) (hψ : ‖ψ‖ = 1) :
    (1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace ≤
      ∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ +
        Real.log (RCLike.re P.trace) / ε := by
  have hlow := exp_neg_re_inner_le_mmwuSubspace_trace_weight hP ε hM0 hPψ hψ
  have hhigh := mmwuSubspace_trace_weight_le hP hPne hε0.le hM0 hM1 hPM
  have hcomb := hlow.trans hhigh
  have hP_pos := re_trace_pos_of_isStarProjection hP hPne
  have hlog := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_mul hP_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hsum_nonneg :
      0 ≤ ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace := by
    refine Finset.sum_nonneg fun l hl ↦ ?_
    have hl' := Finset.mem_range.mp hl
    have hMH : ∀ l' < l, (M (x l')).IsHermitian :=
      fun l' hl'' ↦ (hM0 l' (hl''.trans hl')).isHermitian
    exact re_trace_mul_nonneg_of_posSemidef
      (isDensityMatrix_mmwuSubspaceState hP hPne ε hMH).posSemidef (hM0 l hl')
  have hclaimB := mul_one_sub_le_one_sub_exp_neg hε0.le hε1
  have hmul_sum := mul_le_mul_of_nonneg_right hclaimB hsum_nonneg
  have hineq :
      ε * ((1 - ε) *
          ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace) ≤
        ε * (∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ +
          Real.log (RCLike.re P.trace) / ε) := by
    have hdiv : ε * (Real.log (RCLike.re P.trace) / ε) = Real.log (RCLike.re P.trace) :=
      mul_div_cancel₀ _ hε0.ne'
    linarith
  exact le_of_mul_le_mul_left hineq hε0

/-- **Lemma 1 on an invariant subspace (ambient dimension form)**:
if `P` is a nonzero orthogonal projector, `ε ∈ (0, 1 / 2]`, and `0 ≤ M (x l) ≤ 1` with
`P * M (x l) = M (x l)` for all `l < L`, then for every unit vector `ψ : EuclideanSpace ℂ d` in
`range P` (`P.toEuclideanLin ψ = ψ` and `‖ψ‖ = 1`),
$(1 - \varepsilon)\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F_P(l+1) M(x_l)) \le
\sum_{l < L} \mathrm{Re}\langle\psi, M(x_l)\psi\rangle +
\frac{\ln\dim(\mathcal{H})}{\varepsilon}$. -/
theorem mmwuSubspace_performance_bound {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1)
    (hPM : ∀ l < L, P * M (x l) = M (x l))
    {ψ : EuclideanSpace ℂ d} (hPψ : P.toEuclideanLin ψ = ψ) (hψ : ‖ψ‖ = 1) :
    (1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace ≤
      ∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ +
        Real.log (Fintype.card d) / ε := by
  have hlog : Real.log (RCLike.re P.trace) / ε ≤ Real.log (Fintype.card d) / ε :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (re_trace_pos_of_isStarProjection hP hPne)
        (re_trace_le_card_of_isStarProjection hP))
      hε0.le
  linarith [mmwuSubspace_performance_bound_trace hP hPne hε0 hε1 hM0 hM1 hPM hPψ hψ]

/-- **Subspace Loewner operator bound from Lemma 1 (projector-rank form, `\eqref{eq:sec4:MMWU}`)**:
under the hypotheses of `mmwuSubspace_performance_bound_trace`,
$\bigl((1 - \varepsilon)\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F_P(l+1) M(x_l)) -
\frac{\ln\mathrm{Re}\mathrm{Tr}(P)}{\varepsilon}\bigr) P \preceq
\sum_{l < L} M(x_l)$. -/
theorem mmwuSubspace_loewner_bound_trace {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1)
    (hPM : ∀ l < L, P * M (x l) = M (x l)) :
    ((1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace -
        Real.log (RCLike.re P.trace) / ε) • P ≤
      ∑ l ∈ Finset.range L, M (x l) := by
  set c : ℝ :=
    (1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace -
      Real.log (RCLike.re P.trace) / ε
  set S : Matrix d d ℂ := ∑ l ∈ Finset.range L, M (x l)
  have hS : S.IsHermitian :=
    (posSemidef_sum (Finset.range L) fun l hl ↦ hM0 l (Finset.mem_range.mp hl)).isHermitian
  have hScP : (S - c • P).IsHermitian := hS.sub (hP.isHermitian.smul (IsSelfAdjoint.all c))
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hScP fun v0 ↦
    RCLike.nonneg_iff.mpr ⟨?_, hScP.im_star_dotProduct_mulVec_self v0⟩
  set v : EuclideanSpace ℂ d := WithLp.toLp 2 v0
  have hinner_eq (A : Matrix d d ℂ) :
      star v0 ⬝ᵥ A *ᵥ v0 = ⟪v, A.toEuclideanLin v⟫_ℂ := by
    simp only [v, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re,
    sub_nonneg, hinner_eq S, hinner_eq P]
  have hmul_apply (A B : Matrix d d ℂ) (w : EuclideanSpace ℂ d) :
      (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := by
    ext i; simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  have hsymP := isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  set u : EuclideanSpace ℂ d := P.toEuclideanLin v
  have hPu : P.toEuclideanLin u = u := by
    dsimp [u]; rw [← hmul_apply, hP.isIdempotentElem.eq]
  have hvPv : RCLike.re ⟪v, P.toEuclideanLin v⟫_ℂ = ‖u‖ ^ 2 := by
    dsimp [u]
    conv_lhs => rw [← hP.isIdempotentElem.eq, hmul_apply, ← hsymP]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) u
  have hvSv : RCLike.re ⟪v, S.toEuclideanLin v⟫_ℂ = RCLike.re ⟪u, S.toEuclideanLin u⟫_ℂ := by
    have hPS : P * S = S := by
      dsimp [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl ↦ hPM l (Finset.mem_range.mp hl)
    have hSP : S * P = S := mul_proj_eq_self_of_proj_mul_eq_self hP hS hPS
    have hPSP : P * (S * P) = S := by rw [hSP, hPS]
    dsimp [u]
    conv_lhs => rw [← hPSP, hmul_apply, hmul_apply, ← hsymP]
  rw [hvPv, hvSv]
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · simp [hu0]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set ψ : EuclideanSpace ℂ d := ‖u‖⁻¹ • u
    have hPψ : P.toEuclideanLin ψ = ψ := by
      dsimp [ψ]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, hPu]
    have hψ_norm : ‖ψ‖ = 1 := by
      dsimp [ψ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
        inv_mul_cancel₀ hu_pos.ne']
    have hbound := mmwuSubspace_performance_bound_trace hP hPne hε0 hε1 hM0 hM1 hPM hPψ hψ_norm
    have hψSψ :
        ∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ =
          (‖u‖ ^ 2)⁻¹ * RCLike.re ⟪u, S.toEuclideanLin u⟫_ℂ := by
      have hsum : ∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ =
          RCLike.re ⟪ψ, S.toEuclideanLin ψ⟫_ℂ := by
        simp [S, map_sum, inner_sum]
      rw [hsum, show ψ = ‖u‖⁻¹ • u from rfl,
        RCLike.real_smul_eq_coe_smul (K := ℂ) (‖u‖⁻¹) u, map_smul, inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
        RCLike.re_ofReal_mul, ← mul_inv, ← sq]
    have hc_le : c ≤ (‖u‖ ^ 2)⁻¹ * RCLike.re ⟪u, S.toEuclideanLin u⟫_ℂ := by
      rw [hψSψ] at hbound
      exact sub_le_iff_le_add.mpr hbound
    have hmul := mul_le_mul_of_nonneg_left hc_le (sq_nonneg ‖u‖)
    rwa [mul_inv_cancel_left₀ (pow_ne_zero 2 hu_pos.ne'), mul_comm] at hmul

/-- **Subspace Loewner operator bound from Lemma 1 (ambient dimension form,
`\eqref{eq:sec4:MMWU}`)**: under the hypotheses of `mmwuSubspace_performance_bound`,
$\bigl((1 - \varepsilon)\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F_P(l+1) M(x_l)) -
\frac{\ln\dim(\mathcal{H})}{\varepsilon}\bigr) P \preceq \sum_{l < L} M(x_l)$. -/
theorem mmwuSubspace_loewner_bound {P : Matrix d d ℂ} (hP : IsStarProjection P)
    (hPne : P ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1)
    (hPM : ∀ l < L, P * M (x l) = M (x l)) :
    ((1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace -
        Real.log (Fintype.card d) / ε) • P ≤
      ∑ l ∈ Finset.range L, M (x l) := by
  have hlog : Real.log (RCLike.re P.trace) / ε ≤ Real.log (Fintype.card d) / ε :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (re_trace_pos_of_isStarProjection hP hPne)
        (re_trace_le_card_of_isStarProjection hP))
      hε0.le
  have hle_P :
      ((1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace -
          Real.log (Fintype.card d) / ε) • P ≤
        ((1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuSubspaceState P ε M x l * M (x l)).trace -
          Real.log (RCLike.re P.trace) / ε) • P := by
    rw [Matrix.le_iff, ← sub_smul]
    exact (posSemidef_of_isStarProjection hP).smul (by linarith)
  exact hle_P.trans (mmwuSubspace_loewner_bound_trace hP hPne hε0 hε1 hM0 hM1 hPM)

/-! #### Full-Space Specializations of Lemma 1 -/

variable [Nonempty d]

/-- **Upper bound on the full-space MMWU weight trace (`\eqref{eq:appe:upperbound}`)**: for
`0 ≤ ε` and cost matrices `0 ≤ M (x l) ≤ 1` (`l < L`),
$\mathrm{Re}\mathrm{Tr}(G(L+1)) \le \dim(\mathcal{H})\,
\exp\bigl(-(1 - e^{-\varepsilon})\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F(l+1) M(x_l))\bigr)$. -/
theorem mmwu_trace_weight_le {ε : ℝ} (hε : 0 ≤ ε) {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1) :
    RCLike.re (mmwuWeight ε M x L).trace ≤
      (Fintype.card d : ℝ) *
        Real.exp (-(1 - Real.exp (-ε)) *
          ∑ l ∈ Finset.range L, RCLike.re (mmwuState ε M x l * M (x l)).trace) := by
  simpa [mmwuSubspaceWeight_one, mmwuSubspaceState_one, trace_one] using
    mmwuSubspace_trace_weight_le (IsStarProjection.one _) one_ne_zero hε hM0 hM1
      (fun l _ ↦ one_mul (M (x l)))

/-- **Full-space Loewner operator bound from Lemma 1**: for
`ε ∈ (0, 1 / 2]` and cost matrices `0 ≤ M (x l) ≤ 1` (`l < L`),
$\bigl((1 - \varepsilon)\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F(l+1) M(x_l)) -
\frac{\ln\dim(\mathcal{H})}{\varepsilon}\bigr) I \preceq \sum_{l < L} M(x_l)$. -/
theorem mmwu_loewner_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1) :
    ((1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuState ε M x l * M (x l)).trace -
        Real.log (Fintype.card d) / ε) • (1 : Matrix d d ℂ) ≤
      ∑ l ∈ Finset.range L, M (x l) := by
  simpa [mmwuSubspaceState_one] using
    mmwuSubspace_loewner_bound (IsStarProjection.one _) one_ne_zero hε0 hε1 hM0 hM1
      (fun l _ ↦ one_mul (M (x l)))

/-- **Lemma 1 (`\label{lem:MMWU_Algorithm}`, `Finset.range L` form)**: for `ε ∈ (0, 1 / 2]`, cost
matrices `0 ≤ M (x l) ≤ 1` (`l < L`), and any unit vector `ψ : EuclideanSpace ℂ d` (`‖ψ‖ = 1`),
$(1 - \varepsilon)\sum_{l < L} \mathrm{Re}\mathrm{Tr}(F(l+1) M(x_l)) \le
\sum_{l < L} \mathrm{Re}\langle\psi, M(x_l)\psi\rangle +
\frac{\ln\dim(\mathcal{H})}{\varepsilon}$. -/
theorem mmwu_performance_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l < L, (M (x l)).PosSemidef) (hM1 : ∀ l < L, M (x l) ≤ 1)
    {ψ : EuclideanSpace ℂ d} (hψ : ‖ψ‖ = 1) :
    (1 - ε) * ∑ l ∈ Finset.range L, RCLike.re (mmwuState ε M x l * M (x l)).trace ≤
      ∑ l ∈ Finset.range L, RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ +
        Real.log (Fintype.card d) / ε := by
  simpa [mmwuSubspaceState_one] using
    mmwuSubspace_performance_bound (IsStarProjection.one _) one_ne_zero hε0 hε1 hM0 hM1
      (fun l _ ↦ one_mul (M (x l))) (by simp) hψ

/-- **Lemma 1 (`\label{lem:MMWU_Algorithm}`, `Fin L` form)**: for `ε ∈ (0, 1 / 2]`, cost matrices
`0 ≤ M (x l) ≤ 1` (`l : Fin L`), and any unit vector `ψ : EuclideanSpace ℂ d` (`‖ψ‖ = 1`),
$(1 - \varepsilon)\sum_{l : \mathrm{Fin}\,L} \mathrm{Re}\mathrm{Tr}(F(l+1) M(x_l)) \le
\sum_{l : \mathrm{Fin}\,L} \mathrm{Re}\langle\psi, M(x_l)\psi\rangle +
\frac{\ln\dim(\mathcal{H})}{\varepsilon}$. -/
theorem mmwu_performance_bound_fin {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {M : X → Matrix d d ℂ} {x : ℕ → X} {L : ℕ}
    (hM0 : ∀ l : Fin L, (M (x l.1)).PosSemidef) (hM1 : ∀ l : Fin L, M (x l.1) ≤ 1)
    {ψ : EuclideanSpace ℂ d} (hψ : ‖ψ‖ = 1) :
    (1 - ε) * ∑ l : Fin L, RCLike.re (mmwuState ε M x l.1 * M (x l.1)).trace ≤
      ∑ l : Fin L, RCLike.re ⟪ψ, (M (x l.1)).toEuclideanLin ψ⟫_ℂ +
        Real.log (Fintype.card d) / ε := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ RCLike.re (mmwuState ε M x l * M (x l)).trace),
    Fin.sum_univ_eq_sum_range (fun l ↦ RCLike.re ⟪ψ, (M (x l)).toEuclideanLin ψ⟫_ℂ)]
  exact mmwu_performance_bound hε0 hε1 (fun l hl ↦ hM0 ⟨l, hl⟩) (fun l hl ↦ hM1 ⟨l, hl⟩) hψ

end MMWU

end Papers.arxiv_2601_12230
