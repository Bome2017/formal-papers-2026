module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.KrylovBasis
public import Papers.arxiv_2609_07281.NestedPLE

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Sqrt

/-!
# High-Gain Asymptotic Scaling of Nested Parametric Lyapunov Equations

This module formalizes the high-gain ($\gamma \to \infty$) asymptotic scaling theory for the nested
parametric Lyapunov equations (PLEs) in multi-input Luenberger canonical form and for general
controllable systems with closed left-half-plane open-loop eigenvalues from Section III.A,
Section III.B, and Appendix B of Xie–Zhou (*Semi-Global Exact Prescribed-Time Stabilization of
Linear Systems by Bounded Linear Time-Varying Feedback*, `arXiv:2609.07281v1`):

1. **Spectral scaling and continuous Hurwitz Lyapunov / positive-definite square-root limits**:
   scalar homogeneity of `eigenvalueMultiset`, Kronecker-sum vectorization continuity of
   linear Lyapunov solutions at Hurwitz-stable limits, Sylvester-energy continuity of `CFC.sqrt` at
   positive-definite limits, and symmetry-sandwich spectral convergence for `lambdaMax (M * P⁻¹)`.
2. **High-gain scaling in Luenberger canonical form**:
   limiting high-gain matrices `Papers.«arxiv-2609.07281».luenbergerPiXInf` ($\Pi_X^\infty$),
   `luenbergerPiYInf` ($\Pi_Y^\infty$), and `luenbergerPiInf`
   ($\Pi_\infty = \Pi_Y^\infty - \Pi_X^\infty$); positive definiteness and limiting algebraic
   Riccati equation; scaled finite-gain matrices $\mathcal{A}(\gamma)$, $\Pi_X(\gamma)$,
   $W_X(\gamma)$, $A_X(\gamma)$, $\Pi_Y(\gamma)$, and $W_Y(\gamma)$ with their PLE, inverse
   Lyapunov, and eigenvalue reflection identities; and the matrix limits
   $\gamma^{-1} L(\gamma)^{-1} X_L(\gamma) L(\gamma)^{-1} \to \Pi_X^\infty$,
   $\gamma^{-1} L(\gamma)^{-1} Y_L(\gamma) L(\gamma)^{-1} \to \Pi_Y^\infty$, and
   $\gamma^{-1} L(\gamma)^{-1} P_L(\gamma) L(\gamma)^{-1} \to \Pi_\infty$.
3. **General high-gain spectral limits and uniform operator-norm polynomial growth**:
   convergence of $\lambda_{\max}((Y(\gamma) + X(\gamma)) P(\gamma)^{-1})$ as $\gamma \to \infty$,
   strictly positive polynomial scaling limit
   $\lim_{\gamma \to \infty} \lambda_{\max}(P(\gamma)) / \gamma^{2\mu_{\mathrm{c}} - 1} = c_1 > 0$,
   uniform operator-norm upper bound $\|P(\gamma)\| \le \varphi(\gamma_0) \gamma^{2\mu_{\mathrm{c}}
   - 1}$ on $[\gamma_0, \infty)$ for every $\gamma_0 > 0$, and a concrete `3`-state, `2`-input
   unequal-block MIMO non-vacuity witness.

## Main declarations

- `Papers.«arxiv-2609.07281».eigenvalueMultiset_smul`.
- `luenbergerPiXInf`, `luenbergerPiYInf`, `luenbergerPiInf`,
  `Papers.«arxiv-2609.07281».isControllableClosedLHP_luenbergerShift`,
  `posDef_luenbergerPiXInf`, `posDef_luenbergerPiYInf`,
  `posDef_luenbergerPiInf`, `luenbergerPiInf_riccati`,
  `Papers.«arxiv-2609.07281».eigenvalueMultiset_luenbergerShift_sub_mul_luenbergerPiInf`,
  `Papers.«arxiv-2609.07281».isStabilizingCARE_luenbergerPiInf`.
- `luenbergerScaledDrift`, `luenbergerPiX`, `luenbergerWX`,
  `luenbergerAX`, `luenbergerPiY`, `luenbergerWY`,
  `Papers.«arxiv-2609.07281».luenbergerPiX_ple`, `Papers.«arxiv-2609.07281».luenbergerWX_lyapunov`,
  `eigenvalueMultiset_luenbergerAX`, `luenbergerPiY_ple`,
  `Papers.«arxiv-2609.07281».luenbergerWY_lyapunov`.
- `tendsto_luenbergerWX_atTop`, `tendsto_highGain_nestedX`,
  `tendsto_luenbergerAX_atTop`, `tendsto_luenbergerWY_atTop`,
  `tendsto_highGain_nestedY`, `tendsto_highGain_nestedP`.
- `Papers.«arxiv-2609.07281».tendsto_lambdaMax_add_mul_nestedP_inv_luenberger_atTop`,
  `Papers.«arxiv-2609.07281».exists_tendsto_lambdaMax_add_mul_nestedP_inv_atTop`,
  `Papers.«arxiv-2609.07281».exists_pos_tendsto_lambdaMax_nestedP_div_pow_atTop`,
  `Papers.«arxiv-2609.07281».exists_pos_norm_nestedP_le_pow_of_ge`,
  `Papers.«arxiv-2609.07281».exists_mimo_highGain_scaling_witness`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- `\label{defPiX}`, `\label{eqPiX}`, `\label{eqWX}`, `\label{eigAX}`, `\label{eqPiY}`,
  `\label{eqWY}`, `\label{eqPiInf}`, `\label{eqLx}`, `\label{eqLy}`, `\label{eqLp}`
  (lines 920–1054): `luenbergerPiXInf`, `luenbergerPiYInf`, `luenbergerPiInf`,
  `luenbergerScaledDrift`, `luenbergerPiX`, `luenbergerWX`, `luenbergerAX`, `luenbergerPiY`,
  `luenbergerWY`, `luenbergerPiX_ple`, `luenbergerWX_lyapunov`, `eigenvalueMultiset_luenbergerAX`,
  `luenbergerPiY_ple`, `luenbergerWY_lyapunov`, `luenbergerPiInf_riccati`,
  `tendsto_highGain_nestedX`, `tendsto_highGain_nestedY`, `tendsto_highGain_nestedP`.
- `\label{theoP}`, `\label{pli}`, `\label{kbig}` (lines 317–320, 912, 1056):
  `tendsto_lambdaMax_add_mul_nestedP_inv_luenberger_atTop`,
  `exists_tendsto_lambdaMax_add_mul_nestedP_inv_atTop`.
- `\label{theoP}`, `\label{eigmaP}` high-gain part and operator-norm growth bound
  (lines 321–325, 445, 1225–1229): `exists_pos_tendsto_lambdaMax_nestedP_div_pow_atTop`,
  `exists_pos_norm_nestedP_le_pow_of_ge`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Polynomial Set
open scoped InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Spectral Scaling and Continuous Lyapunov / Matrix-Root Convergence Helpers -/

section SpectralAndContinuityHelpers

private lemma charpoly_smul_complex {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    (μ • M).charpoly =
      Polynomial.C μ ^ Fintype.card n * M.charpoly.comp (Polynomial.C μ⁻¹ * Polynomial.X) := by
  let ψ : ℂ[X] →+* ℂ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.C μ⁻¹ * Polynomial.X)
  have hmat : (Matrix.charmatrix M).map ψ =
      Polynomial.C μ⁻¹ • Matrix.charmatrix (μ • M) :=
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.map_apply, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul]
        change Polynomial.eval₂ Polynomial.C (Polynomial.C μ⁻¹ * Polynomial.X)
            (Polynomial.X - Polynomial.C (M i i)) = _
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
          mul_sub, ← Polynomial.C_mul, inv_mul_cancel_left₀ hμ]
      · simp only [Matrix.map_apply, Matrix.charmatrix_apply_ne M i j hij,
          Matrix.charmatrix_apply_ne (μ • M) i j hij, Matrix.smul_apply, smul_eq_mul]
        change Polynomial.eval₂ Polynomial.C (Polynomial.C μ⁻¹ * Polynomial.X)
            (-Polynomial.C (M i j)) = _
        rw [Polynomial.eval₂_neg, Polynomial.eval₂_C, mul_neg,
          ← Polynomial.C_mul, inv_mul_cancel_left₀ hμ]
  have hdet : ψ M.charmatrix.det = (M.charmatrix.map ψ).det := RingHom.map_det ψ M.charmatrix
  rw [hmat, Matrix.det_smul] at hdet
  have hψ : ψ M.charmatrix.det = M.charpoly.comp (Polynomial.C μ⁻¹ * Polynomial.X) := by
    simp [Matrix.charpoly, ψ, Polynomial.comp]
  rw [hψ] at hdet
  change M.charpoly.comp (Polynomial.C μ⁻¹ * Polynomial.X) =
    Polynomial.C μ⁻¹ ^ Fintype.card n * (μ • M).charpoly at hdet
  calc
    (μ • M).charpoly =
        (Polynomial.C μ ^ Fintype.card n * Polynomial.C μ⁻¹ ^ Fintype.card n) *
          (μ • M).charpoly := by
      rw [← mul_pow, ← Polynomial.C_mul, mul_inv_cancel₀ hμ, Polynomial.C_1, one_pow, one_mul]
    _ = Polynomial.C μ ^ Fintype.card n *
          (Polynomial.C μ⁻¹ ^ Fintype.card n * (μ • M).charpoly) := mul_assoc _ _ _
    _ = Polynomial.C μ ^ Fintype.card n * M.charpoly.comp (Polynomial.C μ⁻¹ * Polynomial.X) := by
      rw [← hdet]

/-- Scaling a real square matrix `A` by `c : ℝ` scales every complex eigenvalue in
`Papers.«arxiv-2609.07281».eigenvalueMultiset A` by `(c : ℂ)`. -/
theorem eigenvalueMultiset_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (c : ℝ) :
    eigenvalueMultiset (c • A) = (eigenvalueMultiset A).map (fun z ↦ (c : ℂ) * z) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, eigenvalueMultiset_def]
    have hmap0 : (0 : Matrix n n ℝ).map (algebraMap ℝ ℂ) = 0 := by ext i j; simp
    have hchar0 : (0 : Matrix n n ℂ).charpoly = Polynomial.X ^ Fintype.card n := by
      simp [Matrix.charpoly, Matrix.charmatrix]
    have hroots0 : (Polynomial.X ^ Fintype.card n : ℂ[X]).roots =
        Multiset.replicate (Fintype.card n) 0 := by
      rw [Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton]
    have hrhs : (eigenvalueMultiset A).map (fun z : ℂ ↦ (0 : ℝ) * z) =
        Multiset.replicate (Fintype.card n) 0 := by
      simp [Multiset.map_const', card_eigenvalueMultiset]
    rw [hmap0, hchar0, hroots0, hrhs]
  · set M : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
    set μ : ℂ := (c : ℂ)
    have hμ : μ ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hmap : (c • A).map (algebraMap ℝ ℂ) = μ • M := by ext i j; simp [M, μ]
    rw [eigenvalueMultiset_def, eigenvalueMultiset_def, hmap, charpoly_smul_complex M hμ]
    let s : Multiset ℂ := M.charpoly.roots
    have hfac : M.charpoly = (s.map (Polynomial.X - Polynomial.C ·)).prod :=
      (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic M)
    have hcard : s.card = Fintype.card n := card_eigenvalueMultiset A
    let ψ : ℂ[X] →+* ℂ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.C μ⁻¹ * Polynomial.X)
    have hcomp : Polynomial.C μ ^ Fintype.card n *
        M.charpoly.comp (Polynomial.C μ⁻¹ * Polynomial.X) =
        ((s.map (fun z ↦ μ * z)).map (Polynomial.X - Polynomial.C ·)).prod := by
      change Polynomial.C μ ^ Fintype.card n * ψ M.charpoly = _
      conv_lhs => rw [hfac]
      rw [map_multiset_prod, Multiset.map_map]
      have hstep : (s.map (⇑ψ ∘ (Polynomial.X - Polynomial.C ·))).prod =
          (Polynomial.C μ⁻¹) ^ s.card *
            ((s.map (fun z ↦ μ * z)).map (Polynomial.X - Polynomial.C ·)).prod := by
        rw [Multiset.map_map]
        have h1 : s.map (⇑ψ ∘ (Polynomial.X - Polynomial.C ·)) =
            s.map (fun z ↦ Polynomial.C μ⁻¹ * (Polynomial.X - Polynomial.C (μ * z))) :=
          Multiset.map_congr rfl fun z _ ↦ by
            change Polynomial.eval₂ Polynomial.C (Polynomial.C μ⁻¹ * Polynomial.X)
              (Polynomial.X - Polynomial.C z) = _
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, mul_sub,
              ← Polynomial.C_mul, inv_mul_cancel_left₀ hμ]
        rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
        rfl
      rw [hstep, hcard, ← mul_assoc, ← mul_pow, ← Polynomial.C_mul,
        mul_inv_cancel₀ hμ, Polynomial.C_1, one_pow, one_mul]
    rw [hcomp, Polynomial.roots_multiset_prod_X_sub_C]

private lemma tendsto_matrix_inv {κ α : Type*} [Fintype κ] [DecidableEq κ]
    {l : Filter α} {M : α → Matrix κ κ ℝ} {M₀ : Matrix κ κ ℝ}
    (hM : Filter.Tendsto M l (nhds M₀)) (hdet : IsUnit M₀.det) :
    Filter.Tendsto (fun x ↦ (M x)⁻¹) l (nhds M₀⁻¹) := by
  have hcont : ContinuousAt Inv.inv M₀ := by
    refine continuousAt_matrix_inv M₀ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hdet)
  exact hcont.tendsto.comp hM

private lemma tendsto_kroneckerSum {κ α : Type*} [DecidableEq κ]
    {l : Filter α} {F G : α → Matrix κ κ ℝ} {F₀ G₀ : Matrix κ κ ℝ}
    (hF : Filter.Tendsto F l (nhds F₀)) (hG : Filter.Tendsto G l (nhds G₀)) :
    Filter.Tendsto (fun x ↦ Matrix.kroneckerSum (F x) (G x)) l
      (nhds (Matrix.kroneckerSum F₀ G₀)) := by
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  simp only [Matrix.kroneckerSum_apply]
  have h1 : Filter.Tendsto (fun x ↦ if p.2 = q.2 then F x p.1 q.1 else 0) l
      (nhds (if p.2 = q.2 then F₀ p.1 q.1 else 0)) := by
    by_cases h2 : p.2 = q.2
    · simpa [h2] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hF p.1) q.1
    · simpa [h2] using tendsto_const_nhds
  have h2 : Filter.Tendsto (fun x ↦ if p.1 = q.1 then G x p.2 q.2 else 0) l
      (nhds (if p.1 = q.1 then G₀ p.2 q.2 else 0)) := by
    by_cases h1' : p.1 = q.1
    · simpa [h1'] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG p.2) q.2
    · simpa [h1'] using tendsto_const_nhds
  exact h1.add h2

private lemma tendsto_of_hurwitz_lyapunov {κ α : Type*} [Fintype κ] [DecidableEq κ]
    {l : Filter α} {F : α → Matrix κ κ ℝ} {F₀ Q : Matrix κ κ ℝ}
    {W : α → Matrix κ κ ℝ} {W₀ : Matrix κ κ ℝ}
    (hF : Filter.Tendsto F l (nhds F₀))
    (hHurw₀ : F₀.IsHurwitzStable)
    (hW : ∀ᶠ x in l, F x * W x + W x * (F x)ᵀ = -Q)
    (hW₀ : F₀ * W₀ + W₀ * F₀ᵀ = -Q) :
    Filter.Tendsto W l (nhds W₀) := by
  let K : α → Matrix (κ × κ) (κ × κ) ℝ := fun x ↦ Matrix.kroneckerSum (F x) (F x)
  let K₀ : Matrix (κ × κ) (κ × κ) ℝ := Matrix.kroneckerSum F₀ F₀
  have hK_lim : Filter.Tendsto K l (nhds K₀) := tendsto_kroneckerSum hF hF
  have hK₀_unit : IsUnit K₀.det :=
    ((Matrix.sylvesterAddLinearMap_bijective_tfae F₀ F₀).out 4 5).mp
      fun _ hZ ↦ hHurw₀.eq_zero_of_mul_add_mul_transpose_eq_zero hZ
  have hKinv_lim : Filter.Tendsto (fun x ↦ (K x)⁻¹) l (nhds K₀⁻¹) :=
    tendsto_matrix_inv hK_lim hK₀_unit
  have hdet_ev : ∀ᶠ x in l, IsUnit (K x).det := by
    have hdet_lim : Filter.Tendsto (fun x ↦ (K x).det) l (nhds K₀.det) :=
      (continuous_id.matrix_det.tendsto K₀).comp hK_lim
    filter_upwards [hdet_lim.eventually_ne (isUnit_iff_ne_zero.mp hK₀_unit)] with x hx
    exact isUnit_iff_ne_zero.mpr hx
  have hvec_W₀ : W₀.vec = K₀⁻¹ *ᵥ (-Q).vec := by
    have hv : K₀ *ᵥ W₀.vec = (-Q).vec := by
      dsimp only [K₀]
      rw [← Matrix.vec_sylvesterAddLinearMap, Matrix.sylvesterAddLinearMap_apply, hW₀]
    calc
      W₀.vec = (1 : Matrix (κ × κ) (κ × κ) ℝ) *ᵥ W₀.vec := (Matrix.one_mulVec _).symm
      _ = (K₀⁻¹ * K₀) *ᵥ W₀.vec := by rw [Matrix.nonsing_inv_mul _ hK₀_unit]
      _ = K₀⁻¹ *ᵥ (-Q).vec := by rw [← Matrix.mulVec_mulVec, hv]
  have hvec_lim : Filter.Tendsto (fun x ↦ (K x)⁻¹ *ᵥ (-Q).vec) l (nhds W₀.vec) := by
    rw [hvec_W₀]
    exact ((continuous_id.matrix_mulVec continuous_const).tendsto K₀⁻¹).comp hKinv_lim
  have hW_vec_lim : Filter.Tendsto (fun x ↦ (W x).vec) l (nhds W₀.vec) := by
    refine hvec_lim.congr' ?_
    filter_upwards [hdet_ev, hW] with x hx_unit hx_lyap
    have hv : K x *ᵥ (W x).vec = (-Q).vec := by
      dsimp only [K]
      rw [← Matrix.vec_sylvesterAddLinearMap, Matrix.sylvesterAddLinearMap_apply, hx_lyap]
    calc
      (K x)⁻¹ *ᵥ (-Q).vec = ((K x)⁻¹ * K x) *ᵥ (W x).vec := by
        rw [← hv, Matrix.mulVec_mulVec]
      _ = (W x).vec := by rw [Matrix.nonsing_inv_mul _ hx_unit, Matrix.one_mulVec]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hentry : ∀ M : Matrix κ κ ℝ, M i j = M.vec (j, i) := fun M ↦ by
    rw [← Matrix.coe_vecLinearEquiv (R := ℝ), Matrix.vecLinearEquiv_apply]
  simp_rw [hentry]
  exact tendsto_pi_nhds.mp hW_vec_lim (j, i)

section MatrixSqrtAndSpectralSandwich

open scoped MatrixOrder

private lemma posDef_cfc_sqrt_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℝ} (hP : P.PosDef) :
    (CFC.sqrt P).PosDef ∧ IsUnit (CFC.sqrt P).det := by
  have hS_psd : (CFC.sqrt P).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hS_sq : CFC.sqrt P * CFC.sqrt P = P :=
    CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hP.posSemidef)
  have hS_det : IsUnit (CFC.sqrt P).det := by
    rw [isUnit_iff_ne_zero]
    intro hzero
    have hpos := hP.det_pos
    rw [← hS_sq, Matrix.det_mul, hzero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hS_psd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hS_det), hS_det⟩

private lemma tendsto_sum_zero {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_cfc_sqrt_inv_of_posDef {κ α : Type*} [Fintype κ] [DecidableEq κ]
    {l : Filter α} {P : α → Matrix κ κ ℝ} {P₀ : Matrix κ κ ℝ}
    (hP_lim : Filter.Tendsto P l (nhds P₀))
    (hP_psd : ∀ᶠ x in l, (P x).PosSemidef)
    (hP₀ : P₀.PosDef) :
    Filter.Tendsto (fun x ↦ (CFC.sqrt (P x))⁻¹) l (nhds (CFC.sqrt P₀)⁻¹) := by
  refine tendsto_matrix_inv ?_ (posDef_cfc_sqrt_of_posDef hP₀).2
  cases isEmpty_or_nonempty κ
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  · set S₀ : Matrix κ κ ℝ := CFC.sqrt P₀
    have hS₀_pd : S₀.PosDef := (posDef_cfc_sqrt_of_posDef hP₀).1
    have hS₀_symm : S₀.IsSymm := hS₀_pd.isHermitian.isSymm
    have hS₀_sq : S₀ * S₀ = P₀ :=
      CFC.sqrt_mul_sqrt_self P₀ (Matrix.nonneg_iff_posSemidef.mpr hP₀.posSemidef)
    set c : ℝ := lambdaMin S₀
    have hc_pos : 0 < c := lambdaMin_pos_of_posDef hS₀_pd
    have hbound : ∀ᶠ x in l, ∀ i₀ j₀ : κ,
        (CFC.sqrt (P x) i₀ j₀ - S₀ i₀ j₀) ^ 2 ≤
          c⁻¹ ^ 2 * ∑ i : κ, ∑ j : κ, (P x i j - P₀ i j) ^ 2 := by
      filter_upwards [hP_psd] with x hPx i₀ j₀
      set S : Matrix κ κ ℝ := CFC.sqrt (P x)
      set Z : Matrix κ κ ℝ := S - S₀
      set Δ : Matrix κ κ ℝ := P x - P₀
      have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (P x))
      have hS_sq : S * S = P x :=
        CFC.sqrt_mul_sqrt_self (P x) (Matrix.nonneg_iff_posSemidef.mpr hPx)
      have hsylv : S * Z + Z * S₀ᵀ = Δ := by
        dsimp only [Z, Δ]
        rw [hS₀_symm.eq, Matrix.mul_sub, Matrix.sub_mul, hS_sq, hS₀_sq]
        abel
      have henergy := Matrix.sum_mul_sylvesterAddLinearMap S S₀ Z
      rw [hsylv] at henergy
      have hS_nonneg : 0 ≤ ∑ j : κ, (fun i : κ ↦ Z i j) ⬝ᵥ (S *ᵥ fun i : κ ↦ Z i j) :=
        Finset.sum_nonneg fun j _ ↦ by
          simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg (fun i ↦ Z i j)
      have hS₀_lower : c * (∑ i : κ, ∑ j : κ, (Z i j) ^ 2) ≤
          ∑ i : κ, (fun j : κ ↦ Z i j) ⬝ᵥ (S₀ *ᵥ fun j : κ ↦ Z i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let v : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j : κ ↦ Z i j)
        have hnorm : ‖v‖ ^ 2 = ∑ j : κ, (Z i j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [v]
        rw [← hnorm]
        exact lambdaMin_mul_norm_sq_le_quadForm hS₀_symm v
      have hcs : ∑ i : κ, ∑ j : κ, Z i j * Δ i j ≤
          (c / 2) * (∑ i : κ, ∑ j : κ, (Z i j) ^ 2) +
            (2 * c)⁻¹ * (∑ i : κ, ∑ j : κ, (Δ i j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq_nn : 0 ≤ (2 * c)⁻¹ * (c * Z i j - Δ i j) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
        have hid : (c / 2) * (Z i j) ^ 2 + (2 * c)⁻¹ * (Δ i j) ^ 2 - Z i j * Δ i j =
            (2 * c)⁻¹ * (c * Z i j - Δ i j) ^ 2 := by
          field_simp [hc_pos.ne']
          ring
        linarith
      have hsum_Z_le : ∑ i : κ, ∑ j : κ, (Z i j) ^ 2 ≤
          c⁻¹ ^ 2 * ∑ i : κ, ∑ j : κ, (Δ i j) ^ 2 := by
        have hhalf : (c / 2) * (∑ i : κ, ∑ j : κ, (Z i j) ^ 2) ≤
            (2 * c)⁻¹ * (∑ i : κ, ∑ j : κ, (Δ i j) ^ 2) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * c⁻¹ by positivity)
        have hl : (2 * c⁻¹) * ((c / 2) * (∑ i : κ, ∑ j : κ, (Z i j) ^ 2)) =
            ∑ i : κ, ∑ j : κ, (Z i j) ^ 2 := by
          field_simp [hc_pos.ne']
        have hr : (2 * c⁻¹) * ((2 * c)⁻¹ * (∑ i : κ, ∑ j : κ, (Δ i j) ^ 2)) =
            c⁻¹ ^ 2 * (∑ i : κ, ∑ j : κ, (Δ i j) ^ 2) := by
          field_simp [hc_pos.ne']
        linarith
      have hsingle_i : ∑ j : κ, (Z i₀ j) ^ 2 ≤ ∑ i : κ, ∑ j : κ, (Z i j) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀)
      have hsingle_j : (Z i₀ j₀) ^ 2 ≤ ∑ j : κ, (Z i₀ j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      exact (hsingle_j.trans hsingle_i).trans hsum_Z_le
    have hsum_zero : Filter.Tendsto
        (fun x ↦ c⁻¹ ^ 2 * ∑ i : κ, ∑ j : κ, (P x i j - P₀ i j) ^ 2) l (nhds 0) := by
      have hinner : Filter.Tendsto
          (fun x ↦ ∑ i : κ, ∑ j : κ, (P x i j - P₀ i j) ^ 2) l (nhds 0) :=
        tendsto_sum_zero Finset.univ fun i _ ↦
          tendsto_sum_zero Finset.univ fun j _ ↦ by
            have hij := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP_lim i) j).sub_const (P₀ i j)
            rw [sub_self] at hij
            simpa using hij.pow 2
      have hcmul := hinner.const_mul (c⁻¹ ^ 2)
      rwa [mul_zero] at hcmul
    refine tendsto_pi_nhds.mpr fun i₀ ↦ tendsto_pi_nhds.mpr fun j₀ ↦ ?_
    have hsq_zero : Filter.Tendsto
        (fun x ↦ (CFC.sqrt (P x) i₀ j₀ - S₀ i₀ j₀) ^ 2) l (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hbound.mono fun _ hx ↦ hx i₀ j₀) hsum_zero
    have hnorm_zero : Filter.Tendsto
        (fun x ↦ ‖CFC.sqrt (P x) i₀ j₀ - S₀ i₀ j₀‖) l (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun x ↦ ?_
      rw [Function.comp_apply, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero

private lemma lambdaMax_mul_inv_eq_sqrt_sandwich {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) {P : Matrix κ κ ℝ} (hP : P.PosDef) :
    lambdaMax (M * P⁻¹) = lambdaMax ((CFC.sqrt P)⁻¹ * M * (CFC.sqrt P)⁻¹) := by
  set S : Matrix κ κ ℝ := CFC.sqrt P
  have hS_unit : IsUnit S.det := (posDef_cfc_sqrt_of_posDef hP).2
  have hS_sq : S * S = P :=
    CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hP.posSemidef)
  have hP_inv : P⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      P * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by
        rw [← hS_sq]
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_unit]
  have hconj : S⁻¹ * (M * P⁻¹) * S = S⁻¹ * M * S⁻¹ := by
    calc
      S⁻¹ * (M * P⁻¹) * S = S⁻¹ * M * S⁻¹ * (S⁻¹ * S) := by
        rw [hP_inv]
        simp only [Matrix.mul_assoc]
      _ = S⁻¹ * M * S⁻¹ := by rw [Matrix.nonsing_inv_mul S hS_unit, Matrix.mul_one]
  rw [← lambdaMax_conj_of_isUnit hS_unit (P := M * P⁻¹) (S := S), hconj]

private lemma isSymm_sqrt_inv_sandwich {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M P : Matrix κ κ ℝ} (hM : M.IsSymm) :
    ((CFC.sqrt P)⁻¹ * M * (CFC.sqrt P)⁻¹).IsSymm := by
  have hS_symm : (CFC.sqrt P).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have hSinv_symm : (CFC.sqrt P)⁻¹.IsSymm := hS_symm.inv
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm.eq, hM.eq,
    Matrix.mul_assoc]

private lemma tendsto_lambdaMax_mul_inv_of_posDef {κ α : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {l : Filter α} {M P : α → Matrix κ κ ℝ} {M₀ P₀ : Matrix κ κ ℝ}
    (hM_lim : Filter.Tendsto M l (nhds M₀))
    (hP_lim : Filter.Tendsto P l (nhds P₀))
    (hM_symm : ∀ᶠ x in l, (M x).IsSymm)
    (hM₀_symm : M₀.IsSymm)
    (hP_pd : ∀ᶠ x in l, (P x).PosDef)
    (hP₀_pd : P₀.PosDef) :
    Filter.Tendsto (fun x ↦ lambdaMax (M x * (P x)⁻¹)) l (nhds (lambdaMax (M₀ * P₀⁻¹))) := by
  have hsqrt_inv_lim : Filter.Tendsto (fun x ↦ (CFC.sqrt (P x))⁻¹) l (nhds (CFC.sqrt P₀)⁻¹) :=
    tendsto_cfc_sqrt_inv_of_posDef hP_lim (hP_pd.mono fun _ h ↦ h.posSemidef) hP₀_pd
  let Q : α → Matrix κ κ ℝ := fun x ↦ (CFC.sqrt (P x))⁻¹ * M x * (CFC.sqrt (P x))⁻¹
  let Q₀ : Matrix κ κ ℝ := (CFC.sqrt P₀)⁻¹ * M₀ * (CFC.sqrt P₀)⁻¹
  have hQ_lim : Filter.Tendsto Q l (nhds Q₀) :=
    (hsqrt_inv_lim.mul hM_lim).mul hsqrt_inv_lim
  have hQ₀_symm : Q₀.IsSymm := isSymm_sqrt_inv_sandwich hM₀_symm
  have hdiff_zero : Filter.Tendsto (fun x ↦ lambdaMax (Q x) - lambdaMax Q₀) l (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hQ_lim)
    filter_upwards [hM_symm] with x hMx
    rw [Real.norm_eq_abs]
    exact abs_lambdaMax_sub_le_norm (isSymm_sqrt_inv_sandwich hMx) hQ₀_symm
  have hQ_lmax : Filter.Tendsto (fun x ↦ lambdaMax (Q x)) l (nhds (lambdaMax Q₀)) := by
    simpa using hdiff_zero.add_const (lambdaMax Q₀)
  rw [lambdaMax_mul_inv_eq_sqrt_sandwich M₀ hP₀_pd]
  refine hQ_lmax.congr' ?_
  filter_upwards [hP_pd] with x hPx
  exact (lambdaMax_mul_inv_eq_sqrt_sandwich (M x) hPx).symm

end MatrixSqrtAndSpectralSandwich

end SpectralAndContinuityHelpers

/-! ### 2. High-Gain Scaling in Multi-Input Luenberger Canonical Form -/

section LuenbergerHighGainDefs

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]

/-- Limiting high-gain matrix $\Pi_X^\infty = X(\Psi, B_L, 1)$ for the first nested PLE in
Luenberger canonical coordinates. -/
noncomputable def luenbergerPiXInf (μ : ι → ℕ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  nestedX (luenbergerShift μ) B_L 1

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerPiXInf`. -/
theorem luenbergerPiXInf_def (μ : ι → ℕ) (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    luenbergerPiXInf μ B_L = nestedX (luenbergerShift μ) B_L 1 := rfl

/-- Limiting high-gain matrix $\Pi_Y^\infty = Y(\Psi, B_L, 1)$ for the second nested PLE in
Luenberger canonical coordinates. -/
noncomputable def luenbergerPiYInf (μ : ι → ℕ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  nestedY (luenbergerShift μ) B_L 1

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerPiYInf`. -/
theorem luenbergerPiYInf_def (μ : ι → ℕ) (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    luenbergerPiYInf μ B_L = nestedY (luenbergerShift μ) B_L 1 := rfl

/-- Limiting high-gain matrix $\Pi_\infty = P(\Psi, B_L, 1) = \Pi_Y^\infty - \Pi_X^\infty$ for the
nested PLE Lyapunov matrix in Luenberger canonical coordinates. -/
noncomputable def luenbergerPiInf (μ : ι → ℕ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  nestedP (luenbergerShift μ) B_L 1

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerPiInf`. -/
theorem luenbergerPiInf_def (μ : ι → ℕ) (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    luenbergerPiInf μ B_L = nestedP (luenbergerShift μ) B_L 1 := rfl

/-- Decomposition $\Pi_\infty = \Pi_Y^\infty - \Pi_X^\infty$. -/
theorem luenbergerPiInf_eq_sub (μ : ι → ℕ) (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    luenbergerPiInf μ B_L = luenbergerPiYInf μ B_L - luenbergerPiXInf μ B_L := by
  rw [luenbergerPiInf_def, luenbergerPiYInf_def, luenbergerPiXInf_def, nestedP_def]

/-- `luenbergerPiXInf μ B_L` is symmetric. -/
theorem isSymm_luenbergerPiXInf (μ : ι → ℕ) (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    (luenbergerPiXInf μ B_L).IsSymm := by
  rw [luenbergerPiXInf_def]
  exact isSymm_nestedX (luenbergerShift μ) B_L 1

/-- `luenbergerPiYInf μ B_L` is symmetric. -/
theorem isSymm_luenbergerPiYInf (μ : ι → ℕ) (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    (luenbergerPiYInf μ B_L).IsSymm := by
  rw [luenbergerPiYInf_def]
  exact isSymm_nestedY (luenbergerShift μ) B_L 1

/-- `luenbergerPiInf μ B_L` is symmetric. -/
theorem isSymm_luenbergerPiInf (μ : ι → ℕ) (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) :
    (luenbergerPiInf μ B_L).IsSymm := by
  rw [luenbergerPiInf_def]
  exact isSymm_nestedP (luenbergerShift μ) B_L 1

/-- Scaled drift matrix $\mathcal{A}(\gamma) = \gamma^{-1} L(\gamma) A_L L(\gamma)^{-1}$ in
Luenberger canonical coordinates. -/
noncomputable def luenbergerScaledDrift (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ) (γ : ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  γ⁻¹ • (luenbergerScale μ γ * A_L * (luenbergerScale μ γ)⁻¹)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerScaledDrift`. -/
theorem luenbergerScaledDrift_def (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ) (γ : ℝ) :
    luenbergerScaledDrift μ A_L γ =
      γ⁻¹ • (luenbergerScale μ γ * A_L * (luenbergerScale μ γ)⁻¹) := rfl

/-- Scaled first nested PLE matrix
$\Pi_X(\gamma) = \gamma^{-1} L(\gamma)^{-1} X_L(\gamma) L(\gamma)^{-1}$ in Luenberger canonical
coordinates. -/
noncomputable def luenbergerPiX (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerPiX`. -/
theorem luenbergerPiX_def (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    luenbergerPiX μ A_L B_L γ =
      γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹) := rfl

/-- Scaled inverse Gramian $W_X(\gamma) = \gamma L(\gamma) X_L(\gamma)^{-1} L(\gamma)$ associated
with the first nested PLE in Luenberger canonical coordinates. -/
noncomputable def luenbergerWX (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  γ • (luenbergerScale μ γ * nestedXInv A_L B_L γ * luenbergerScale μ γ)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerWX`. -/
theorem luenbergerWX_def (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    luenbergerWX μ A_L B_L γ =
      γ • (luenbergerScale μ γ * nestedXInv A_L B_L γ * luenbergerScale μ γ) := rfl

/-- Shifted scaled drift matrix $A_X(\gamma) = \mathcal{A}(\gamma) + B_L B_L^{\mathrm{T}}
\Pi_X(\gamma)$ entering the second nested PLE in Luenberger canonical coordinates. -/
noncomputable def luenbergerAX (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  luenbergerScaledDrift μ A_L γ + B_L * B_Lᵀ * luenbergerPiX μ A_L B_L γ

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerAX`. -/
theorem luenbergerAX_def (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    luenbergerAX μ A_L B_L γ =
      luenbergerScaledDrift μ A_L γ + B_L * B_Lᵀ * luenbergerPiX μ A_L B_L γ := rfl

/-- Scaled second nested PLE matrix
$\Pi_Y(\gamma) = \gamma^{-1} L(\gamma)^{-1} Y_L(\gamma) L(\gamma)^{-1}$ in Luenberger canonical
coordinates. -/
noncomputable def luenbergerPiY (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedY A_L B_L γ * (luenbergerScale μ γ)⁻¹)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerPiY`. -/
theorem luenbergerPiY_def (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    luenbergerPiY μ A_L B_L γ =
      γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedY A_L B_L γ * (luenbergerScale μ γ)⁻¹) := rfl

/-- Scaled inverse Gramian $W_Y(\gamma) = \gamma L(\gamma) Y_L(\gamma)^{-1} L(\gamma)$ associated
with the second nested PLE in Luenberger canonical coordinates. -/
noncomputable def luenbergerWY (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ :=
  γ • (luenbergerScale μ γ * nestedYInv A_L B_L γ * luenbergerScale μ γ)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».luenbergerWY`. -/
theorem luenbergerWY_def (μ : ι → ℕ)
    (A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    (B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ) (γ : ℝ) :
    luenbergerWY μ A_L B_L γ =
      γ • (luenbergerScale μ γ * nestedYInv A_L B_L γ * luenbergerScale μ γ) := rfl

/-- For any pair `(A_L, B_L)` in Luenberger canonical form, the nilpotent shift pair
`(luenbergerShift μ, B_L)` satisfies `IsControllableClosedLHP`. -/
theorem isControllableClosedLHP_luenbergerShift {μ : ι → ℕ}
    {A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ}
    {B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ} (hL : IsInLuenbergerForm μ A_L B_L) :
    IsControllableClosedLHP (luenbergerShift μ) B_L := by
  rw [isControllableClosedLHP_iff]
  refine ⟨isControllable_luenbergerShift hL, fun z hz ↦ ?_⟩
  rw [eq_zero_of_mem_eigenvalueMultiset_luenbergerShift μ hz, Complex.zero_re]

end LuenbergerHighGainDefs

section LuenbergerHighGainTheory

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype m]
variable {μ : ι → ℕ} {A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ}
  {B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ}

/-- Positive definiteness of the high-gain limit matrix $\Pi_X^\infty$. -/
theorem posDef_luenbergerPiXInf (hL : IsInLuenbergerForm μ A_L B_L) :
    (luenbergerPiXInf μ B_L).PosDef := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  rw [luenbergerPiXInf_def]
  exact posDef_nestedX (isControllableClosedLHP_luenbergerShift hL) zero_lt_one

/-- Positive definiteness of the high-gain limit matrix $\Pi_Y^\infty$. -/
theorem posDef_luenbergerPiYInf (hL : IsInLuenbergerForm μ A_L B_L) :
    (luenbergerPiYInf μ B_L).PosDef := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  rw [luenbergerPiYInf_def]
  exact posDef_nestedY (isControllableClosedLHP_luenbergerShift hL) zero_lt_one

/-- Positive definiteness of the high-gain limit matrix $\Pi_\infty = \Pi_Y^\infty - \Pi_X^\infty$.
-/
theorem posDef_luenbergerPiInf (hL : IsInLuenbergerForm μ A_L B_L) :
    (luenbergerPiInf μ B_L).PosDef := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  rw [luenbergerPiInf_def]
  exact posDef_nestedP (isControllableClosedLHP_luenbergerShift hL) zero_lt_one

/-- Limiting algebraic Riccati equation satisfied by $\Pi_\infty$:
$\Psi^{\mathrm{T}} \Pi_\infty + \Pi_\infty \Psi - \Pi_\infty B_L B_L^{\mathrm{T}} \Pi_\infty =
  -\Pi_Y^\infty - \Pi_X^\infty$. -/
theorem luenbergerPiInf_riccati (hL : IsInLuenbergerForm μ A_L B_L) :
    (luenbergerShift μ)ᵀ * luenbergerPiInf μ B_L +
        luenbergerPiInf μ B_L * luenbergerShift μ -
        luenbergerPiInf μ B_L * B_L * B_Lᵀ * luenbergerPiInf μ B_L =
      -(luenbergerPiYInf μ B_L) - luenbergerPiXInf μ B_L := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  rw [luenbergerPiInf_def, luenbergerPiYInf_def, luenbergerPiXInf_def,
    nestedP_riccati (isControllableClosedLHP_luenbergerShift hL) zero_lt_one, one_smul]
  abel

/-- Every complex eigenvalue of the limiting closed-loop matrix
$\Psi - B_L B_L^{\mathrm{T}} \Pi_\infty$ equals $-2$. -/
theorem eigenvalueMultiset_luenbergerShift_sub_mul_luenbergerPiInf
    (hL : IsInLuenbergerForm μ A_L B_L) :
    eigenvalueMultiset (luenbergerShift μ - B_L * B_Lᵀ * luenbergerPiInf μ B_L) =
      Multiset.replicate (Fintype.card (Σ i : ι, Fin (μ i))) (-2 : ℂ) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  rw [luenbergerPiInf_def,
    eigenvalueMultiset_sub_mul_nestedP (isControllableClosedLHP_luenbergerShift hL) zero_lt_one]
  have hconst : (eigenvalueMultiset (luenbergerShift μ)).map (fun z : ℂ ↦ z - (2 * (1 : ℝ) : ℂ)) =
      (eigenvalueMultiset (luenbergerShift μ)).map (fun _ ↦ (-2 : ℂ)) :=
    Multiset.map_congr rfl fun z hz ↦ by
      rw [eq_zero_of_mem_eigenvalueMultiset_luenbergerShift μ hz]
      norm_num
  rw [hconst, Multiset.map_const', card_eigenvalueMultiset]

/-- When `m` has decidable equality, $\Pi_\infty$ is the unique stabilizing continuous-time
algebraic Riccati solution for $(\Psi, B_L)$ with unit input weight and state weight
$\Pi_X^\infty + \Pi_Y^\infty$. -/
theorem isStabilizingCARE_luenbergerPiInf [DecidableEq m] (hL : IsInLuenbergerForm μ A_L B_L) :
    Matrix.IsStabilizingCARE (luenbergerShift μ) B_L (1 : Matrix m m ℝ)
      (luenbergerPiXInf μ B_L + luenbergerPiYInf μ B_L) (luenbergerPiInf μ B_L) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  rw [luenbergerPiXInf_def, luenbergerPiYInf_def, luenbergerPiInf_def]
  simpa only [one_smul] using
    isStabilizingCARE_nestedP (isControllableClosedLHP_luenbergerShift hL) zero_lt_one

omit [Nonempty ι] in
private lemma luenbergerScale_inv_transpose {γ : ℝ} (hγ : γ ≠ 0) :
    ((luenbergerScale μ γ)⁻¹)ᵀ = (luenbergerScale μ γ)⁻¹ := by
  rw [luenbergerScale_inv_eq μ hγ, luenbergerScale_transpose]

omit [Nonempty ι] in
private lemma luenbergerScale_inv_mul_B (hL : IsInLuenbergerForm μ A_L B_L) {γ : ℝ} (hγ : γ ≠ 0) :
    (luenbergerScale μ γ)⁻¹ * B_L = B_L := by
  rw [luenbergerScale_inv_eq μ hγ, luenbergerScale_mul_B hL γ⁻¹]

omit [Nonempty ι] in
private lemma transpose_B_mul_luenbergerScale_inv (hL : IsInLuenbergerForm μ A_L B_L) {γ : ℝ}
    (hγ : γ ≠ 0) : B_Lᵀ * (luenbergerScale μ γ)⁻¹ = B_Lᵀ := by
  rw [luenbergerScale_inv_eq μ hγ, transpose_B_mul_luenbergerScale hL γ⁻¹]

omit [Nonempty ι] in
private lemma luenbergerAX_eq_conj (hL : IsInLuenbergerForm μ A_L B_L) {γ : ℝ} (hγ : γ ≠ 0) :
    luenbergerAX μ A_L B_L γ =
      γ⁻¹ • (luenbergerScale μ γ * (A_L + B_L * B_Lᵀ * nestedX A_L B_L γ) *
        (luenbergerScale μ γ)⁻¹) := by
  rw [luenbergerAX_def, luenbergerScaledDrift_def, luenbergerPiX_def, Matrix.mul_add,
    Matrix.add_mul, smul_add]
  congr 1
  rw [Matrix.mul_smul]
  congr 1
  calc
    B_L * B_Lᵀ * ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹) =
        (luenbergerScale μ γ * B_L) * (B_Lᵀ * (luenbergerScale μ γ)⁻¹) *
          nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹ := by
      nth_rw 1 [← luenbergerScale_mul_B hL γ]
      simp only [Matrix.mul_assoc]
    _ = luenbergerScale μ γ * (B_L * B_Lᵀ * nestedX A_L B_L γ) * (luenbergerScale μ γ)⁻¹ := by
      rw [transpose_B_mul_luenbergerScale_inv hL hγ]
      simp only [Matrix.mul_assoc]

/-- Scaled first nested PLE identity in Luenberger canonical form: for `0 < γ`,
$\mathcal{A}(\gamma)^{\mathrm{T}} \Pi_X(\gamma) + \Pi_X(\gamma) \mathcal{A}(\gamma) +
  \Pi_X(\gamma) B_L B_L^{\mathrm{T}} \Pi_X(\gamma) = \Pi_X(\gamma)$. -/
theorem luenbergerPiX_ple (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) {γ : ℝ} (hγ : 0 < γ) :
    (luenbergerScaledDrift μ A_L γ)ᵀ * luenbergerPiX μ A_L B_L γ +
        luenbergerPiX μ A_L B_L γ * luenbergerScaledDrift μ A_L γ +
        luenbergerPiX μ A_L B_L γ * B_L * B_Lᵀ * luenbergerPiX μ A_L B_L γ =
      luenbergerPiX μ A_L B_L γ := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  set L := luenbergerScale μ γ
  set X := nestedX A_L B_L γ
  have hLLinv : L * L⁻¹ = 1 := luenbergerScale_mul_inv μ hγ.ne'
  have hLinvL : L⁻¹ * L = 1 := inv_mul_luenbergerScale μ hγ.ne'
  have hple := (isFirstNestedPLESolution_iff.mp (isFirstNestedPLESolution_nestedX hAB hγ)).2
  have h1 : (luenbergerScaledDrift μ A_L γ)ᵀ * luenbergerPiX μ A_L B_L γ =
      (γ⁻¹ * γ⁻¹) • (L⁻¹ * (A_Lᵀ * X) * L⁻¹) := by
    rw [luenbergerScaledDrift_def, luenbergerPiX_def, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, luenbergerScale_transpose, luenbergerScale_inv_transpose hγ.ne',
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc
      (L⁻¹ * (A_Lᵀ * L)) * (L⁻¹ * X * L⁻¹) =
          L⁻¹ * A_Lᵀ * (L * L⁻¹) * X * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (A_Lᵀ * X) * L⁻¹ := by rw [hLLinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : luenbergerPiX μ A_L B_L γ * luenbergerScaledDrift μ A_L γ =
      (γ⁻¹ * γ⁻¹) • (L⁻¹ * (X * A_L) * L⁻¹) := by
    rw [luenbergerPiX_def, luenbergerScaledDrift_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc
      (L⁻¹ * X * L⁻¹) * (L * A_L * L⁻¹) =
          L⁻¹ * X * (L⁻¹ * L) * A_L * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (X * A_L) * L⁻¹ := by rw [hLinvL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h3 : luenbergerPiX μ A_L B_L γ * B_L * B_Lᵀ * luenbergerPiX μ A_L B_L γ =
      (γ⁻¹ * γ⁻¹) • (L⁻¹ * (X * B_L * B_Lᵀ * X) * L⁻¹) := by
    rw [luenbergerPiX_def, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    congr 1
    calc
      L⁻¹ * X * L⁻¹ * B_L * B_Lᵀ * (L⁻¹ * X * L⁻¹) =
          L⁻¹ * X * (L⁻¹ * B_L) * (B_Lᵀ * L⁻¹) * X * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (X * B_L * B_Lᵀ * X) * L⁻¹ := by
        rw [luenbergerScale_inv_mul_B hL hγ.ne', transpose_B_mul_luenbergerScale_inv hL hγ.ne']
        simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, ← smul_add, ← smul_add]
  have hsum : L⁻¹ * (A_Lᵀ * X) * L⁻¹ + L⁻¹ * (X * A_L) * L⁻¹ +
      L⁻¹ * (X * B_L * B_Lᵀ * X) * L⁻¹ =
      L⁻¹ * (A_Lᵀ * X + X * A_L + X * B_L * B_Lᵀ * X) * L⁻¹ := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  rw [hsum, hple, Matrix.mul_smul, Matrix.smul_mul, smul_smul, luenbergerPiX_def]
  congr 1
  calc
    γ⁻¹ * γ⁻¹ * γ = γ⁻¹ * (γ⁻¹ * γ) := by ring
    _ = γ⁻¹ := by rw [inv_mul_cancel₀ hγ.ne', mul_one]

/-- Nonsingular inverse identity `(luenbergerWX μ A_L B_L γ)⁻¹ = luenbergerPiX μ A_L B_L γ` for
`0 < γ`. -/
theorem luenbergerWX_inv_eq_luenbergerPiX (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) {γ : ℝ} (hγ : 0 < γ) :
    (luenbergerWX μ A_L B_L γ)⁻¹ = luenbergerPiX μ A_L B_L γ := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  refine Matrix.inv_eq_right_inv ?_
  rw [luenbergerWX_def, luenbergerPiX_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hγ.ne', one_smul]
  calc
    (luenbergerScale μ γ * nestedXInv A_L B_L γ * luenbergerScale μ γ) *
        ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹) =
      luenbergerScale μ γ * nestedXInv A_L B_L γ *
        (luenbergerScale μ γ * (luenbergerScale μ γ)⁻¹) *
        nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = luenbergerScale μ γ * (nestedXInv A_L B_L γ * nestedX A_L B_L γ) *
          (luenbergerScale μ γ)⁻¹ := by
      rw [luenbergerScale_mul_inv μ hγ.ne', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [nestedXInv_mul_nestedX hAB hγ, Matrix.mul_one, luenbergerScale_mul_inv μ hγ.ne']

/-- Scaled linear Lyapunov equation satisfied by $W_X(\gamma)$ for `0 < γ`:
$(\mathcal{A}(\gamma) - \frac{1}{2} I) W_X(\gamma) +
  W_X(\gamma) (\mathcal{A}(\gamma) - \frac{1}{2} I)^{\mathrm{T}} = -B_L B_L^{\mathrm{T}}$. -/
theorem luenbergerWX_lyapunov (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) {γ : ℝ} (hγ : 0 < γ) :
    (luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1) * luenbergerWX μ A_L B_L γ +
        luenbergerWX μ A_L B_L γ * (luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1)ᵀ =
      -(B_L * B_Lᵀ) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  set L := luenbergerScale μ γ
  set Xi := nestedXInv A_L B_L γ
  have hLinvL : L⁻¹ * L = 1 := inv_mul_luenbergerScale μ hγ.ne'
  have hLLinv : L * L⁻¹ = 1 := luenbergerScale_mul_inv μ hγ.ne'
  have hshift : luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1 =
      γ⁻¹ • (L * (A_L - (γ / 2) • 1) * L⁻¹) := by
    have hc : γ⁻¹ * (γ / 2) = 1 / 2 := by field_simp [hγ.ne']
    rw [luenbergerScaledDrift_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hLLinv, smul_sub, smul_smul, hc]
  have hleft : (luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1) * luenbergerWX μ A_L B_L γ =
      L * ((A_L - (γ / 2) • 1) * Xi) * L := by
    rw [hshift, luenbergerWX_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul]
    calc
      (L * (A_L - (γ / 2) • 1) * L⁻¹) * (L * Xi * L) =
          L * (A_L - (γ / 2) • 1) * (L⁻¹ * L) * Xi * L := by simp only [Matrix.mul_assoc]
      _ = L * ((A_L - (γ / 2) • 1) * Xi) * L := by
        rw [hLinvL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hright : luenbergerWX μ A_L B_L γ * (luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1)ᵀ =
      L * (Xi * (A_L - (γ / 2) • 1)ᵀ) * L := by
    rw [hshift, luenbergerWX_def, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_mul, luenbergerScale_transpose, luenbergerScale_inv_transpose hγ.ne',
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    calc
      (L * Xi * L) * (L⁻¹ * ((A_L - (γ / 2) • 1)ᵀ * L)) =
          L * Xi * (L * L⁻¹) * (A_L - (γ / 2) • 1)ᵀ * L := by simp only [Matrix.mul_assoc]
      _ = L * (Xi * (A_L - (γ / 2) • 1)ᵀ) * L := by
        rw [hLLinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hleft, hright, ← Matrix.add_mul, ← Matrix.mul_add, add_comm, nestedXInv_lyapunov hAB hγ,
    Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  calc
    L * (B_L * B_Lᵀ) * L = (L * B_L) * (B_Lᵀ * L) := by simp only [Matrix.mul_assoc]
    _ = B_L * B_Lᵀ := by rw [luenbergerScale_mul_B hL γ, transpose_B_mul_luenbergerScale hL γ]

/-- Complex eigenvalue multiset of the shifted scaled drift $A_X(\gamma)$: for `0 < γ`, every
eigenvalue `z` of `A_L` maps to `1 - z / γ`. -/
theorem eigenvalueMultiset_luenbergerAX (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) {γ : ℝ} (hγ : 0 < γ) :
    eigenvalueMultiset (luenbergerAX μ A_L B_L γ) =
      (eigenvalueMultiset A_L).map (fun z ↦ 1 - z / (γ : ℂ)) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [luenbergerAX_eq_conj hL hγ.ne', eigenvalueMultiset_smul,
    eigenvalueMultiset_mul_mul_of_mul_eq_one (luenbergerScale_mul_inv μ hγ.ne')
      (inv_mul_luenbergerScale μ hγ.ne'),
    eigenvalueMultiset_add_mul_nestedX hAB hγ, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast
  field_simp [hγC]

/-- Scaled second nested PLE identity in Luenberger canonical form: for `0 < γ`,
$A_X(\gamma)^{\mathrm{T}} \Pi_Y(\gamma) + \Pi_Y(\gamma) A_X(\gamma) -
  \Pi_Y(\gamma) B_L B_L^{\mathrm{T}} \Pi_Y(\gamma) = -\Pi_Y(\gamma)$. -/
theorem luenbergerPiY_ple (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) {γ : ℝ} (hγ : 0 < γ) :
    (luenbergerAX μ A_L B_L γ)ᵀ * luenbergerPiY μ A_L B_L γ +
        luenbergerPiY μ A_L B_L γ * luenbergerAX μ A_L B_L γ -
        luenbergerPiY μ A_L B_L γ * B_L * B_Lᵀ * luenbergerPiY μ A_L B_L γ =
      -luenbergerPiY μ A_L B_L γ := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  set L := luenbergerScale μ γ
  set F := A_L + B_L * B_Lᵀ * nestedX A_L B_L γ
  set Y := nestedY A_L B_L γ
  have hAX : luenbergerAX μ A_L B_L γ = γ⁻¹ • (L * F * L⁻¹) := luenbergerAX_eq_conj hL hγ.ne'
  have hLLinv : L * L⁻¹ = 1 := luenbergerScale_mul_inv μ hγ.ne'
  have hLinvL : L⁻¹ * L = 1 := inv_mul_luenbergerScale μ hγ.ne'
  have hple := (isSecondNestedPLESolution_iff.mp (isSecondNestedPLESolution_nestedY hAB hγ)).2
  have h1 : (luenbergerAX μ A_L B_L γ)ᵀ * luenbergerPiY μ A_L B_L γ =
      (γ⁻¹ * γ⁻¹) • (L⁻¹ * (Fᵀ * Y) * L⁻¹) := by
    rw [hAX, luenbergerPiY_def, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, luenbergerScale_transpose,
      luenbergerScale_inv_transpose hγ.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc
      (L⁻¹ * (Fᵀ * L)) * (L⁻¹ * Y * L⁻¹) =
          L⁻¹ * Fᵀ * (L * L⁻¹) * Y * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (Fᵀ * Y) * L⁻¹ := by rw [hLLinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : luenbergerPiY μ A_L B_L γ * luenbergerAX μ A_L B_L γ =
      (γ⁻¹ * γ⁻¹) • (L⁻¹ * (Y * F) * L⁻¹) := by
    rw [luenbergerPiY_def, hAX, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc
      (L⁻¹ * Y * L⁻¹) * (L * F * L⁻¹) =
          L⁻¹ * Y * (L⁻¹ * L) * F * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (Y * F) * L⁻¹ := by rw [hLinvL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h3 : luenbergerPiY μ A_L B_L γ * B_L * B_Lᵀ * luenbergerPiY μ A_L B_L γ =
      (γ⁻¹ * γ⁻¹) • (L⁻¹ * (Y * B_L * B_Lᵀ * Y) * L⁻¹) := by
    rw [luenbergerPiY_def, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    congr 1
    calc
      L⁻¹ * Y * L⁻¹ * B_L * B_Lᵀ * (L⁻¹ * Y * L⁻¹) =
          L⁻¹ * Y * (L⁻¹ * B_L) * (B_Lᵀ * L⁻¹) * Y * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (Y * B_L * B_Lᵀ * Y) * L⁻¹ := by
        rw [luenbergerScale_inv_mul_B hL hγ.ne', transpose_B_mul_luenbergerScale_inv hL hγ.ne']
        simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, ← smul_add, ← smul_sub]
  have hsum : L⁻¹ * (Fᵀ * Y) * L⁻¹ + L⁻¹ * (Y * F) * L⁻¹ -
      L⁻¹ * (Y * B_L * B_Lᵀ * Y) * L⁻¹ =
      L⁻¹ * (Fᵀ * Y + Y * F - Y * B_L * B_Lᵀ * Y) * L⁻¹ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsum, hple, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, luenbergerPiY_def]
  congr 2
  calc
    γ⁻¹ * γ⁻¹ * γ = γ⁻¹ * (γ⁻¹ * γ) := by ring
    _ = γ⁻¹ := by rw [inv_mul_cancel₀ hγ.ne', mul_one]

/-- Nonsingular inverse identity `(luenbergerWY μ A_L B_L γ)⁻¹ = luenbergerPiY μ A_L B_L γ` for
`0 < γ`. -/
theorem luenbergerWY_inv_eq_luenbergerPiY (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) {γ : ℝ} (hγ : 0 < γ) :
    (luenbergerWY μ A_L B_L γ)⁻¹ = luenbergerPiY μ A_L B_L γ := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  refine Matrix.inv_eq_right_inv ?_
  rw [luenbergerWY_def, luenbergerPiY_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hγ.ne', one_smul]
  calc
    (luenbergerScale μ γ * nestedYInv A_L B_L γ * luenbergerScale μ γ) *
        ((luenbergerScale μ γ)⁻¹ * nestedY A_L B_L γ * (luenbergerScale μ γ)⁻¹) =
      luenbergerScale μ γ * nestedYInv A_L B_L γ *
        (luenbergerScale μ γ * (luenbergerScale μ γ)⁻¹) *
        nestedY A_L B_L γ * (luenbergerScale μ γ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = luenbergerScale μ γ * (nestedYInv A_L B_L γ * nestedY A_L B_L γ) *
          (luenbergerScale μ γ)⁻¹ := by
      rw [luenbergerScale_mul_inv μ hγ.ne', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [nestedYInv_mul_nestedY hAB hγ, Matrix.mul_one, luenbergerScale_mul_inv μ hγ.ne']

/-- Scaled linear Lyapunov equation satisfied by $W_Y(\gamma)$ for `0 < γ`:
$(-A_X(\gamma) - \frac{1}{2} I) W_Y(\gamma) +
  W_Y(\gamma) (-A_X(\gamma) - \frac{1}{2} I)^{\mathrm{T}} = -B_L B_L^{\mathrm{T}}$. -/
theorem luenbergerWY_lyapunov (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) {γ : ℝ} (hγ : 0 < γ) :
    (-luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1) * luenbergerWY μ A_L B_L γ +
        luenbergerWY μ A_L B_L γ * (-luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1)ᵀ =
      -(B_L * B_Lᵀ) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  set L := luenbergerScale μ γ
  set F := A_L + B_L * B_Lᵀ * nestedX A_L B_L γ
  set Yi := nestedYInv A_L B_L γ
  have hAX : luenbergerAX μ A_L B_L γ = γ⁻¹ • (L * F * L⁻¹) := luenbergerAX_eq_conj hL hγ.ne'
  have hLinvL : L⁻¹ * L = 1 := inv_mul_luenbergerScale μ hγ.ne'
  have hLLinv : L * L⁻¹ = 1 := luenbergerScale_mul_inv μ hγ.ne'
  have hshift : -luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1 =
      -(γ⁻¹ • (L * (F + (γ / 2) • 1) * L⁻¹)) := by
    have hc : γ⁻¹ * (γ / 2) = 1 / 2 := by field_simp [hγ.ne']
    have hrhs : γ⁻¹ • (L * (F + (γ / 2) • 1) * L⁻¹) =
        γ⁻¹ • (L * F * L⁻¹) + (1 / 2 : ℝ) • 1 := by
      calc
        γ⁻¹ • (L * (F + (γ / 2) • 1) * L⁻¹) =
            γ⁻¹ • (L * F * L⁻¹ + L * ((γ / 2) • 1) * L⁻¹) := by
          rw [Matrix.mul_add, Matrix.add_mul]
        _ = γ⁻¹ • (L * F * L⁻¹) + (1 / 2 : ℝ) • 1 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hLLinv, smul_add, smul_smul, hc]
    rw [hAX, hrhs, neg_add, sub_eq_add_neg]
  have hleft : (-luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1) * luenbergerWY μ A_L B_L γ =
      -(L * ((F + (γ / 2) • 1) * Yi) * L) := by
    rw [hshift, luenbergerWY_def, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul]
    congr 1
    calc
      (L * (F + (γ / 2) • 1) * L⁻¹) * (L * Yi * L) =
          L * (F + (γ / 2) • 1) * (L⁻¹ * L) * Yi * L := by simp only [Matrix.mul_assoc]
      _ = L * ((F + (γ / 2) • 1) * Yi) * L := by
        rw [hLinvL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hright : luenbergerWY μ A_L B_L γ * (-luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1)ᵀ =
      -(L * (Yi * (F + (γ / 2) • 1)ᵀ) * L) := by
    rw [hshift, luenbergerWY_def, Matrix.transpose_neg, Matrix.mul_neg, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, luenbergerScale_transpose,
      luenbergerScale_inv_transpose hγ.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hγ.ne', one_smul]
    congr 1
    calc
      (L * Yi * L) * (L⁻¹ * ((F + (γ / 2) • 1)ᵀ * L)) =
          L * Yi * (L * L⁻¹) * (F + (γ / 2) • 1)ᵀ * L := by simp only [Matrix.mul_assoc]
      _ = L * (Yi * (F + (γ / 2) • 1)ᵀ) * L := by
        rw [hLLinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hleft, hright, ← neg_add, ← Matrix.add_mul, ← Matrix.mul_add, add_comm,
    nestedYInv_lyapunov hAB hγ]
  congr 1
  calc
    L * (B_L * B_Lᵀ) * L = (L * B_L) * (B_Lᵀ * L) := by simp only [Matrix.mul_assoc]
    _ = B_L * B_Lᵀ := by rw [luenbergerScale_mul_B hL γ, transpose_B_mul_luenbergerScale hL γ]

/-- High-gain convergence of the scaled inverse Gramian $W_X(\gamma)$ to
`nestedXInv (luenbergerShift μ) B_L 1` as $\gamma \to \infty$. -/
theorem tendsto_luenbergerWX_atTop (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) :
    Filter.Tendsto (luenbergerWX μ A_L B_L) Filter.atTop
      (nhds (nestedXInv (luenbergerShift μ) B_L 1)) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  have hPsi : IsControllableClosedLHP (luenbergerShift μ) B_L :=
    isControllableClosedLHP_luenbergerShift hL
  have hF_lim : Filter.Tendsto
      (fun γ : ℝ ↦ luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1)
      Filter.atTop (nhds (luenbergerShift μ - (1 / 2 : ℝ) • 1)) := by
    have hA_lim : Filter.Tendsto (luenbergerScaledDrift μ A_L) Filter.atTop
        (nhds (luenbergerShift μ)) := by
      simpa only [← luenbergerScaledDrift_def] using tendsto_scaled_luenberger_atTop hL
    exact hA_lim.sub_const _
  have hHurw : (luenbergerShift μ - (1 / 2 : ℝ) • 1).IsHurwitzStable :=
    isHurwitzStable_luenbergerShift_sub_smul_one μ (by norm_num)
  have hW_ev : ∀ᶠ γ : ℝ in Filter.atTop,
      (luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1) * luenbergerWX μ A_L B_L γ +
        luenbergerWX μ A_L B_L γ * (luenbergerScaledDrift μ A_L γ - (1 / 2 : ℝ) • 1)ᵀ =
        -(B_L * B_Lᵀ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact luenbergerWX_lyapunov hL hAB hγ
  have hW₀ : (luenbergerShift μ - (1 / 2 : ℝ) • 1) * nestedXInv (luenbergerShift μ) B_L 1 +
      nestedXInv (luenbergerShift μ) B_L 1 * (luenbergerShift μ - (1 / 2 : ℝ) • 1)ᵀ =
      -(B_L * B_Lᵀ) := by
    rw [add_comm]
    exact nestedXInv_lyapunov hPsi zero_lt_one
  exact tendsto_of_hurwitz_lyapunov hF_lim hHurw hW_ev hW₀

/-- **High-gain scaling limit for `nestedX` in Luenberger canonical form**:
$\lim_{\gamma \to \infty} \gamma^{-1} L(\gamma)^{-1} X_L(\gamma) L(\gamma)^{-1} = \Pi_X^\infty$. -/
theorem tendsto_highGain_nestedX (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) :
    Filter.Tendsto
      (fun γ : ℝ ↦ γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹))
      Filter.atTop (nhds (luenbergerPiXInf μ B_L)) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  have hPsi : IsControllableClosedLHP (luenbergerShift μ) B_L :=
    isControllableClosedLHP_luenbergerShift hL
  have hW₀_unit : IsUnit (nestedXInv (luenbergerShift μ) B_L 1).det :=
    isUnit_iff_ne_zero.mpr (posDef_nestedXInv hPsi zero_lt_one).det_pos.ne'
  have hinv_lim := tendsto_matrix_inv (tendsto_luenbergerWX_atTop hL hAB) hW₀_unit
  rw [luenbergerPiXInf_def, nestedX_eq_inv_nestedXInv]
  refine hinv_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [luenbergerWX_inv_eq_luenbergerPiX hL hAB hγ, luenbergerPiX_def]

/-- High-gain convergence of the shifted scaled drift $A_X(\gamma)$ to
$\Psi + B_L B_L^{\mathrm{T}} \Pi_X^\infty$ as $\gamma \to \infty$. -/
theorem tendsto_luenbergerAX_atTop (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) :
    Filter.Tendsto (luenbergerAX μ A_L B_L) Filter.atTop
      (nhds (luenbergerShift μ + B_L * B_Lᵀ * luenbergerPiXInf μ B_L)) := by
  have hA_lim : Filter.Tendsto (luenbergerScaledDrift μ A_L) Filter.atTop
      (nhds (luenbergerShift μ)) := by
    simpa only [← luenbergerScaledDrift_def] using tendsto_scaled_luenberger_atTop hL
  have hPiX_lim : Filter.Tendsto (luenbergerPiX μ A_L B_L) Filter.atTop
      (nhds (luenbergerPiXInf μ B_L)) := by
    simpa only [← luenbergerPiX_def] using tendsto_highGain_nestedX hL hAB
  have hmul_lim : Filter.Tendsto (fun γ ↦ B_L * B_Lᵀ * luenbergerPiX μ A_L B_L γ) Filter.atTop
      (nhds (B_L * B_Lᵀ * luenbergerPiXInf μ B_L)) :=
    tendsto_const_nhds.mul hPiX_lim
  simpa only [← luenbergerAX_def] using hA_lim.add hmul_lim

/-- High-gain convergence of the scaled inverse Gramian $W_Y(\gamma)$ to
`nestedYInv (luenbergerShift μ) B_L 1` as $\gamma \to \infty$. -/
theorem tendsto_luenbergerWY_atTop (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) :
    Filter.Tendsto (luenbergerWY μ A_L B_L) Filter.atTop
      (nhds (nestedYInv (luenbergerShift μ) B_L 1)) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  have hPsi : IsControllableClosedLHP (luenbergerShift μ) B_L :=
    isControllableClosedLHP_luenbergerShift hL
  let AX_inf := luenbergerShift μ + B_L * B_Lᵀ * luenbergerPiXInf μ B_L
  have hF_lim : Filter.Tendsto
      (fun γ : ℝ ↦ -luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1)
      Filter.atTop (nhds (-AX_inf - (1 / 2 : ℝ) • 1)) :=
    (tendsto_luenbergerAX_atTop hL hAB).neg.sub_const _
  have hHurw : (-AX_inf - (1 / 2 : ℝ) • 1).IsHurwitzStable := by
    dsimp only [AX_inf]
    rw [luenbergerPiXInf_def, isHurwitzStable_neg_sub_half_smul_one_iff]
    exact neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hPsi zero_lt_one
  have hW_ev : ∀ᶠ γ : ℝ in Filter.atTop,
      (-luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1) * luenbergerWY μ A_L B_L γ +
        luenbergerWY μ A_L B_L γ * (-luenbergerAX μ A_L B_L γ - (1 / 2 : ℝ) • 1)ᵀ =
        -(B_L * B_Lᵀ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact luenbergerWY_lyapunov hL hAB hγ
  have hW₀ : (-AX_inf - (1 / 2 : ℝ) • 1) * nestedYInv (luenbergerShift μ) B_L 1 +
      nestedYInv (luenbergerShift μ) B_L 1 * (-AX_inf - (1 / 2 : ℝ) • 1)ᵀ =
      -(B_L * B_Lᵀ) := by
    have hpos := nestedYInv_lyapunov hPsi zero_lt_one
    rw [← luenbergerPiXInf_def] at hpos
    have hneg_shift : -AX_inf - (1 / 2 : ℝ) • 1 = -(AX_inf + (1 / 2 : ℝ) • 1) := by abel
    rw [hneg_shift, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, add_comm,
      hpos]
  exact tendsto_of_hurwitz_lyapunov hF_lim hHurw hW_ev hW₀

/-- **High-gain scaling limit for `nestedY` in Luenberger canonical form**:
$\lim_{\gamma \to \infty} \gamma^{-1} L(\gamma)^{-1} Y_L(\gamma) L(\gamma)^{-1} = \Pi_Y^\infty$. -/
theorem tendsto_highGain_nestedY (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) :
    Filter.Tendsto
      (fun γ : ℝ ↦ γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedY A_L B_L γ * (luenbergerScale μ γ)⁻¹))
      Filter.atTop (nhds (luenbergerPiYInf μ B_L)) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  have hPsi : IsControllableClosedLHP (luenbergerShift μ) B_L :=
    isControllableClosedLHP_luenbergerShift hL
  have hW₀_unit : IsUnit (nestedYInv (luenbergerShift μ) B_L 1).det :=
    isUnit_iff_ne_zero.mpr (posDef_nestedYInv hPsi zero_lt_one).det_pos.ne'
  have hinv_lim := tendsto_matrix_inv (tendsto_luenbergerWY_atTop hL hAB) hW₀_unit
  rw [luenbergerPiYInf_def, nestedY_eq_inv_nestedYInv]
  refine hinv_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [luenbergerWY_inv_eq_luenbergerPiY hL hAB hγ, luenbergerPiY_def]

/-- **High-gain scaling limit for `nestedP` in Luenberger canonical form**:
$\lim_{\gamma \to \infty} \gamma^{-1} L(\gamma)^{-1} P_L(\gamma) L(\gamma)^{-1} = \Pi_\infty$. -/
theorem tendsto_highGain_nestedP (hL : IsInLuenbergerForm μ A_L B_L)
    (hAB : IsControllableClosedLHP A_L B_L) :
    Filter.Tendsto
      (fun γ : ℝ ↦ γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedP A_L B_L γ * (luenbergerScale μ γ)⁻¹))
      Filter.atTop (nhds (luenbergerPiInf μ B_L)) := by
  rw [luenbergerPiInf_eq_sub]
  refine ((tendsto_highGain_nestedY hL hAB).sub (tendsto_highGain_nestedX hL hAB)).congr ?_
  intro γ
  rw [nestedP_def, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

end LuenbergerHighGainTheory

/-! ### 3. General High-Gain Spectral Scaling and Operator-Norm Bounds -/

section GeneralHighGainLimits

private lemma posDef_scaled_luenberger_matrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℕ}
    {Q : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ} {γ : ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ) :
    (γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * Q * (luenbergerScale μ γ)⁻¹)).PosDef := by
  have hLinv_tr : ((luenbergerScale μ γ)⁻¹)ᵀ = (luenbergerScale μ γ)⁻¹ := by
    rw [luenbergerScale_inv_eq μ hγ.ne', luenbergerScale_transpose]
  have hcong : ((luenbergerScale μ γ)⁻¹ * Q * (luenbergerScale μ γ)⁻¹).PosDef := by
    nth_rw 1 [← hLinv_tr]
    exact posDef_transpose_mul_mul_of_mul_eq_one (luenbergerScale_mul_inv μ hγ.ne') hQ
  exact hcong.smul (inv_pos.mpr hγ)

private lemma lambdaMax_mul_inv_scaled_luenberger_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℕ}
    (S : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ)
    {Q : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ} {γ : ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ) :
    lambdaMax ((γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * S * (luenbergerScale μ γ)⁻¹)) *
        (γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * Q * (luenbergerScale μ γ)⁻¹))⁻¹) =
      lambdaMax (S * Q⁻¹) := by
  set L := luenbergerScale μ γ
  set M := γ⁻¹ • (L⁻¹ * S * L⁻¹)
  set PiQ := γ⁻¹ • (L⁻¹ * Q * L⁻¹)
  have hLLinv : L * L⁻¹ = 1 := luenbergerScale_mul_inv μ hγ.ne'
  have hLinvL : L⁻¹ * L = 1 := inv_mul_luenbergerScale μ hγ.ne'
  have hPiQ_unit : IsUnit PiQ.det :=
    isUnit_iff_ne_zero.mpr (posDef_scaled_luenberger_matrix hQ hγ).det_pos.ne'
  have hQ_rec : Q = γ • (L * PiQ * L) := by
    dsimp only [PiQ]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    calc
      Q = (L * L⁻¹) * Q * (L⁻¹ * L) := by rw [hLLinv, hLinvL, Matrix.one_mul, Matrix.mul_one]
      _ = L * (L⁻¹ * Q * L⁻¹) * L := by simp only [Matrix.mul_assoc]
  have hQ_inv : Q⁻¹ = γ⁻¹ • (L⁻¹ * PiQ⁻¹ * L⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hQ_rec, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    calc
      (L * PiQ * L) * (L⁻¹ * PiQ⁻¹ * L⁻¹) =
          L * PiQ * (L * L⁻¹) * PiQ⁻¹ * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * (PiQ * PiQ⁻¹) * L⁻¹ := by
        rw [hLLinv, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hPiQ_unit, Matrix.mul_one, hLLinv]
  have hS_rec : S = γ • (L * M * L) := by
    dsimp only [M]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    calc
      S = (L * L⁻¹) * S * (L⁻¹ * L) := by rw [hLLinv, hLinvL, Matrix.one_mul, Matrix.mul_one]
      _ = L * (L⁻¹ * S * L⁻¹) * L := by simp only [Matrix.mul_assoc]
  have hprod : S * Q⁻¹ = L * (M * PiQ⁻¹) * L⁻¹ := by
    rw [hS_rec, hQ_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hγ.ne',
      one_smul]
    calc
      (L * M * L) * (L⁻¹ * PiQ⁻¹ * L⁻¹) =
          L * M * (L * L⁻¹) * PiQ⁻¹ * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * (M * PiQ⁻¹) * L⁻¹ := by
        rw [hLLinv, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hprod, lambdaMax_mul_mul_of_mul_eq_one hLLinv hLinvL]

/-- High-gain limit of $\lambda_{\max}((Y_L(\gamma) + X_L(\gamma)) P_L(\gamma)^{-1})$ in Luenberger
canonical form, converging to
$\lambda_{\max}((\Pi_Y^\infty + \Pi_X^\infty) \Pi_\infty^{-1})$. -/
theorem tendsto_lambdaMax_add_mul_nestedP_inv_luenberger_atTop
    {ι m : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype m]
    {μ : ι → ℕ} {A_L : Matrix (Σ i : ι, Fin (μ i)) (Σ i : ι, Fin (μ i)) ℝ}
    {B_L : Matrix (Σ i : ι, Fin (μ i)) m ℝ}
    (hL : IsInLuenbergerForm μ A_L B_L) (hAB : IsControllableClosedLHP A_L B_L) :
    Filter.Tendsto
      (fun γ : ℝ ↦ lambdaMax ((nestedY A_L B_L γ + nestedX A_L B_L γ) * (nestedP A_L B_L γ)⁻¹))
      Filter.atTop
      (nhds (lambdaMax ((luenbergerPiYInf μ B_L + luenbergerPiXInf μ B_L) *
        (luenbergerPiInf μ B_L)⁻¹))) := by
  have : Nonempty (Σ i : ι, Fin (μ i)) := hL.nonempty_sigma
  have hM_lim := (tendsto_highGain_nestedY hL hAB).add (tendsto_highGain_nestedX hL hAB)
  have hP_lim := tendsto_highGain_nestedP hL hAB
  have hM_symm : ∀ᶠ γ : ℝ in Filter.atTop,
      (γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedY A_L B_L γ * (luenbergerScale μ γ)⁻¹) +
        γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹)).IsSymm := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hLinv_tr : ((luenbergerScale μ γ)⁻¹)ᵀ = (luenbergerScale μ γ)⁻¹ := by
      rw [luenbergerScale_inv_eq μ hγ.ne', luenbergerScale_transpose]
    have hYs : (γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedY A_L B_L γ *
        (luenbergerScale μ γ)⁻¹)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hLinv_tr, (isSymm_nestedY A_L B_L γ).eq, Matrix.mul_assoc]
    have hXs : (γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ *
        (luenbergerScale μ γ)⁻¹)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hLinv_tr, (isSymm_nestedX A_L B_L γ).eq, Matrix.mul_assoc]
    exact hYs.add hXs
  have hM₀_symm : (luenbergerPiYInf μ B_L + luenbergerPiXInf μ B_L).IsSymm :=
    (isSymm_luenbergerPiYInf μ B_L).add (isSymm_luenbergerPiXInf μ B_L)
  have hP_pd : ∀ᶠ γ : ℝ in Filter.atTop,
      (γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedP A_L B_L γ * (luenbergerScale μ γ)⁻¹)).PosDef := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact posDef_scaled_luenberger_matrix (posDef_nestedP hAB hγ) hγ
  have hscaled := tendsto_lambdaMax_mul_inv_of_posDef hM_lim hP_lim hM_symm hM₀_symm hP_pd
    (posDef_luenbergerPiInf hL)
  refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hadd : γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedY A_L B_L γ * (luenbergerScale μ γ)⁻¹) +
      γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedX A_L B_L γ * (luenbergerScale μ γ)⁻¹) =
      γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * (nestedY A_L B_L γ + nestedX A_L B_L γ) *
        (luenbergerScale μ γ)⁻¹) := by
    rw [← smul_add, ← Matrix.add_mul, ← Matrix.mul_add]
  rw [hadd]
  exact lambdaMax_mul_inv_scaled_luenberger_eq (nestedY A_L B_L γ + nestedX A_L B_L γ)
    (posDef_nestedP hAB hγ) hγ

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- **High-gain spectral ratio convergence**: for every `(A, B)` satisfying
`IsControllableClosedLHP A B`, $\lambda_{\max}((Y(\gamma) + X(\gamma)) P(\gamma)^{-1})$ converges
to a finite limit as $\gamma \to \infty$. -/
theorem exists_tendsto_lambdaMax_add_mul_nestedP_inv_atTop
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B) :
    ∃ L_inf : ℝ,
      Filter.Tendsto
        (fun γ : ℝ ↦ lambdaMax ((nestedY A B γ + nestedX A B γ) * (nestedP A B γ)⁻¹))
        Filter.atTop (nhds L_inf) := by
  obtain ⟨r, hFin, μ, P_inv, P_fwd, _, _, h_ip, h_pi, hL, _⟩ :=
    exists_isInLuenbergerForm_of_isControllable (isControllableClosedLHP_iff.mp hAB).1
  let _ : Nonempty (Fin r) := hFin
  set A_L := P_inv * A * P_fwd
  set B_L := P_inv * B
  have hAB_L : IsControllableClosedLHP A_L B_L :=
    (isControllableClosedLHP_conj_iff h_ip h_pi).mpr hAB
  refine ⟨lambdaMax ((luenbergerPiYInf μ B_L + luenbergerPiXInf μ B_L) *
      (luenbergerPiInf μ B_L)⁻¹), ?_⟩
  refine (tendsto_lambdaMax_add_mul_nestedP_inv_luenberger_atTop hL hAB_L).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hP_unit : IsUnit (nestedP A B γ).det :=
    isUnit_iff_ne_zero.mpr (posDef_nestedP hAB hγ).det_pos.ne'
  rw [nestedY_conj h_ip h_pi, nestedX_conj h_ip h_pi, nestedP_conj h_ip h_pi, nestedP_def A B γ,
    Matrix.mul_sub, Matrix.sub_mul,
    lambdaMax_add_mul_sub_inv_congruence h_ip h_pi (by rwa [← nestedP_def A B γ])]

/-- **High-gain polynomial scaling limit for `lambdaMax (nestedP A B γ)`**: for every `(A, B)`
satisfying `IsControllableClosedLHP A B`, there exists `c₁ > 0` such that
$\lim_{\gamma \to \infty} \lambda_{\max}(P(\gamma)) / \gamma^{2\mu_{\mathrm{c}} - 1} = c_1$, where
$\mu_{\mathrm{c}} = \mathrm{controllabilityIndex}(A, B)$. -/
theorem exists_pos_tendsto_lambdaMax_nestedP_div_pow_atTop
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B) :
    ∃ c₁ > 0,
      Filter.Tendsto
        (fun γ : ℝ ↦ lambdaMax (nestedP A B γ) / γ ^ (2 * controllabilityIndex A B - 1))
        Filter.atTop (nhds c₁) := by
  obtain ⟨r, hFin, μ, P_inv, P_fwd, _, _, h_ip, h_pi, hL, hsup⟩ :=
    exists_isInLuenbergerForm_of_isControllable (isControllableClosedLHP_iff.mp hAB).1
  let _ : Nonempty (Fin r) := hFin
  obtain ⟨i₀⟩ := hFin
  set A_L := P_inv * A * P_fwd
  set B_L := P_inv * B
  have hAB_L : IsControllableClosedLHP A_L B_L :=
    (isControllableClosedLHP_conj_iff h_ip h_pi).mpr hAB
  have hlim : Filter.Tendsto
      (fun γ : ℝ ↦ γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * (P_fwdᵀ * nestedP A B γ * P_fwd) *
        (luenbergerScale μ γ)⁻¹))
      Filter.atTop (nhds (luenbergerPiInf μ B_L)) := by
    simpa only [← nestedP_conj h_ip h_pi] using tendsto_highGain_nestedP hL hAB_L
  obtain ⟨hc₁_pos, hc₁_lim⟩ := tendsto_lambdaMax_div_pow_atTop_of_luenbergerScale h_ip h_pi
    ⟨i₀, hL.one_le i₀⟩ (posDef_luenbergerPiInf hL)
    (Filter.Eventually.of_forall (isSymm_nestedP A B)) hlim
  rw [hsup] at hc₁_lim
  exact ⟨_, hc₁_pos, hc₁_lim⟩

/-- **Uniform high-gain Euclidean operator-norm growth bound**: for every `(A, B)` satisfying
`IsControllableClosedLHP A B` and every threshold `γ₀ > 0`, there exists `φ > 0` such that
`‖nestedP A B γ‖ ≤ φ * γ ^ (2 * controllabilityIndex A B - 1)` for all `γ ≥ γ₀`. -/
theorem exists_pos_norm_nestedP_le_pow_of_ge
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    ∃ φ > 0, ∀ γ ≥ γ₀, ‖nestedP A B γ‖ ≤ φ * γ ^ (2 * controllabilityIndex A B - 1) := by
  let k : ℕ := 2 * controllabilityIndex A B - 1
  obtain ⟨c₁, hc₁_pos, hlim⟩ := exists_pos_tendsto_lambdaMax_nestedP_div_pow_atTop hAB
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (isOpen_Iio.mem_nhds (show c₁ < c₁ + 1 by linarith)))
  let R : ℝ := max γ₀ R₁
  let g : ℝ → ℝ := fun γ ↦ ‖nestedP A B γ‖ / γ ^ k
  have hIcc_sub : Set.Icc γ₀ R ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hγ ↦ lt_of_lt_of_le hγ₀ hγ.1
  have hg_cont : ContinuousOn g (Set.Icc γ₀ R) :=
    ((continuousOn_nestedP hAB).mono hIcc_sub).norm.div (continuous_pow k).continuousOn
      fun _ hγ ↦ pow_ne_zero k (hIcc_sub hγ).ne'
  obtain ⟨γ_m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left γ₀ R₁)) hg_cont
  let φ : ℝ := max (g γ_m) (c₁ + 1)
  refine ⟨φ, lt_of_lt_of_le (by linarith) (le_max_right (g γ_m) (c₁ + 1)), fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hpow_pos : 0 < γ ^ k := pow_pos hγ_pos k
  rw [← div_le_iff₀ hpow_pos]
  rcases le_or_gt γ R with hle | hgt
  · exact (hmax ⟨hγ, hle⟩).trans (le_max_left (g γ_m) (c₁ + 1))
  · have hγ_R₁ : R₁ ≤ γ := (le_max_right γ₀ R₁).trans hgt.le
    have hlt : lambdaMax (nestedP A B γ) / γ ^ k < c₁ + 1 := hR₁ γ hγ_R₁
    rw [lambdaMax_eq_l2_opNorm_of_posSemidef (posDef_nestedP hAB hγ_pos).posSemidef] at hlt
    exact hlt.le.trans (le_max_right (g γ_m) (c₁ + 1))

end GeneralHighGainLimits

/-! ### 4. Concrete Unequal-Block MIMO High-Gain Scaling Witness -/

section ConcreteWitness

/-- Non-vacuity witness on the `3`-state, `2`-input unequal-block MIMO carrier
`Σ i : Fin 2, Fin (![2, 1] i)` (`μ = ![2, 1]`, `controllabilityIndex = 2`, high-gain exponent
`2 * μ_c - 1 = 3`), verifying positive definiteness of $\Pi_\infty$, matrix convergence of
$\gamma^{-1} L(\gamma)^{-1} P(\gamma) L(\gamma)^{-1} \to \Pi_\infty$, spectral ratio convergence,
and cubic growth `c₁ > 0` of `lambdaMax (nestedP A B γ)`. -/
theorem exists_mimo_highGain_scaling_witness :
    let μ : Fin 2 → ℕ := ![2, 1]
    ∃ (A : Matrix (Σ i : Fin 2, Fin (μ i)) (Σ i : Fin 2, Fin (μ i)) ℝ)
      (B : Matrix (Σ i : Fin 2, Fin (μ i)) (Fin 2) ℝ),
      IsInLuenbergerForm μ A B ∧
        IsControllableClosedLHP A B ∧
        controllabilityIndex A B = 2 ∧
        (luenbergerPiInf μ B).PosDef ∧
        Filter.Tendsto
          (fun γ : ℝ ↦ γ⁻¹ • ((luenbergerScale μ γ)⁻¹ * nestedP A B γ * (luenbergerScale μ γ)⁻¹))
          Filter.atTop (nhds (luenbergerPiInf μ B)) ∧
        (∃ L_inf : ℝ,
          Filter.Tendsto
            (fun γ : ℝ ↦ lambdaMax ((nestedY A B γ + nestedX A B γ) * (nestedP A B γ)⁻¹))
            Filter.atTop (nhds L_inf)) ∧
        (∃ c₁ > 0, Filter.Tendsto (fun γ : ℝ ↦ lambdaMax (nestedP A B γ) / γ ^ 3)
          Filter.atTop (nhds c₁)) ∧
        (∃ φ > 0, ∀ γ ≥ 1, ‖nestedP A B γ‖ ≤ φ * γ ^ 3) := by
  dsimp only
  let μ : Fin 2 → ℕ := ![2, 1]
  obtain ⟨A₀, B, hL₀, _, _⟩ := exists_unequal_block_isInLuenbergerForm_witness
  let A := luenbergerShift μ
  have hL : IsInLuenbergerForm μ A B := hL₀.luenbergerShift
  have hCLHP : IsControllableClosedLHP A B := isControllableClosedLHP_luenbergerShift hL₀
  have : Nonempty (Σ i : Fin 2, Fin (μ i)) := hL.nonempty_sigma
  have hnot_one : Matrix.reachableSubmoduleUpTo A B 1 ≠ Matrix.reachableSubmodule A B := by
    rw [Matrix.isControllable_iff.mp (isControllableClosedLHP_iff.mp hCLHP).1]
    intro htop
    have h1 : Matrix.reachableSubmoduleUpTo A B 1 = LinearMap.range B.mulVecLin := by
      rw [Matrix.reachableSubmoduleUpTo_succ, Matrix.reachableSubmoduleUpTo_zero, bot_sup_eq,
        pow_zero, Matrix.one_mul]
    rw [h1] at htop
    let p_top : Σ i : Fin 2, Fin (μ i) := ⟨0, ⟨0, by decide⟩⟩
    let e_top : (Σ i : Fin 2, Fin (μ i)) → ℝ :=
      Pi.single (M := fun _ : Σ i : Fin 2, Fin (μ i) ↦ ℝ) p_top 1
    have hmem : e_top ∈ (⊤ : Submodule ℝ _) := trivial
    rw [← htop] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hval := congrFun hu p_top
    have hBu0 : (B *ᵥ u) p_top = 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      rw [hL.input_eq_zero_of_lt col (by decide : (p_top.2 : ℕ) < μ p_top.1 - 1), zero_mul]
    change (B *ᵥ u) p_top = e_top p_top at hval
    have he1 : e_top p_top = 1 := Pi.single_eq_same p_top 1
    rw [hBu0, he1] at hval
    exact zero_ne_one hval
  have hup2 : Matrix.reachableSubmoduleUpTo A B 2 = Matrix.reachableSubmodule A B := by
    have hcard : Fintype.card (Σ i : Fin 2, Fin (μ i)) = 3 := by decide
    have hpow2 : A ^ 2 = 0 :=
      luenbergerShift_pow_eq_zero_of_forall_le fun i ↦ by fin_cases i <;> decide
    have h23 : Matrix.reachableSubmoduleUpTo A B 3 = Matrix.reachableSubmoduleUpTo A B 2 := by
      rw [Matrix.reachableSubmoduleUpTo_succ, hpow2, Matrix.zero_mul, Matrix.mulVecLin_zero,
        LinearMap.range_zero, sup_bot_eq]
    rw [← Matrix.reachableSubmoduleUpTo_card A B, hcard, h23]
  have hμc : controllabilityIndex A B = 2 := by
    have hge1 : 1 ≤ controllabilityIndex A B :=
      one_le_controllabilityIndex_of_isControllable (isControllableClosedLHP_iff.mp hCLHP).1
    have hle2 : controllabilityIndex A B ≤ 2 := controllabilityIndex_le_of_eq hup2
    have hne1 : controllabilityIndex A B ≠ 1 := fun h1 ↦
      hnot_one (h1 ▸ reachableSubmoduleUpTo_controllabilityIndex A B)
    omega
  have hexp : 2 * controllabilityIndex A B - 1 = 3 := by rw [hμc]
  refine ⟨A, B, hL, hCLHP, hμc, posDef_luenbergerPiInf hL, tendsto_highGain_nestedP hL hCLHP,
    exists_tendsto_lambdaMax_add_mul_nestedP_inv_atTop hCLHP, ?_, ?_⟩
  · simpa only [hexp] using exists_pos_tendsto_lambdaMax_nestedP_div_pow_atTop hCLHP
  · simpa only [hexp] using exists_pos_norm_nestedP_le_pow_of_ge hCLHP zero_lt_one

end ConcreteWitness

end Papers.arxiv_2609_07281
