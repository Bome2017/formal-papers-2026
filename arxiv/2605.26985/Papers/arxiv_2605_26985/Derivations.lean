module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Laurent Condat, Peter
   Richtárik, "A Unified Primal-Dual Recipe for Accelerating Three-Operator Splitting Methods",
   arXiv:2605.26985 (arXiv:2605.26985v1), https://arxiv.org/abs/2605.26985v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalSplitting.CondatVu
public import Papers.arxiv_2605_26985.Algorithms

import TauCeti.Analysis.Convex.Conjugate

/-!
# Primal-Dual Derivations, Matrix-Scaled DRS, and Classical Ancestry

Formalizes the Bregman Chambolle-Pock derivations of `APGD`, `APGE`, `ACV-I`, and `APDTR-II`,
the matrix-scaled Douglas-Rachford splitting remark (showing it yields Euclidean Chambolle-Pock
Forms I and II in general and coincides with `APGD`/`APGE` for unit quadratic `f`), and the
algorithmic specializations/limits recovering `PGD`, `FRB`, `CV-I`, `CV-II`, `PDTR-I`, and
`PDTR-II`.

## Main declarations

- `Papers.arxiv_2605_26985.cpFormIStep_eq_condatVuStep`,
  `Papers.arxiv_2605_26985.bregmanCP_apgd_derivation`,
  `Papers.arxiv_2605_26985.bregmanCP_apge_derivation`: CP and Bregman-CP derivations of Alg. 1.
- `Papers.arxiv_2605_26985.IsDRSStepAB`, `Papers.arxiv_2605_26985.IsDRSStepBA`,
  `Papers.arxiv_2605_26985.drs_AB_recovers_cpFormI`,
  `Papers.arxiv_2605_26985.drs_BA_recovers_cpFormII`,
  `Papers.arxiv_2605_26985.drs_AB_recovers_apgd_quadratic`,
  `Papers.arxiv_2605_26985.drs_BA_recovers_apge_quadratic`,
  `Papers.arxiv_2605_26985.not_drs_AB_eq_apgd_general`: Section 4 matrix-scaled DRS analysis.
- `Papers.arxiv_2605_26985.pgdIter`, `Papers.arxiv_2605_26985.apgdIter_eq_pgdIter`,
  `Papers.arxiv_2605_26985.frbIter`, `Papers.arxiv_2605_26985.tendsto_apgeIter_frbIter`:
  `PGD` and `FRB` ancestry of `APGD` and `APGE`.
- `Papers.arxiv_2605_26985.bregmanCP_acvI_derivation`,
  `Papers.arxiv_2605_26985.bregmanCP_apdtrII_derivation`: Bregman-CP derivations of Alg. 2 & 3.
- `Papers.arxiv_2605_26985.cvIStep_eq_condatVuStep`, `Papers.arxiv_2605_26985.acvI_eq_cvI`,
  `Papers.arxiv_2605_26985.acvII_eq_cvII`, `Papers.arxiv_2605_26985.tendsto_apdtrI_pdtrI`,
  `Papers.arxiv_2605_26985.tendsto_apdtrII_pdtrII`: `CV-I/II` and `PDTR-I/II` ancestry.

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 4:
  - `\label{eq:dual_update_apgd_1}`, Bregman-CP derivation:
    `cpFormIStep_eq_condatVuStep`, `bregmanCP_apgd_derivation`, `bregmanCP_apge_derivation`.
  - Remark 2 (matrix-scaled DRS): `IsDRSStepAB`, `IsDRSStepBA`, `drs_AB_recovers_cpFormI`,
    `drs_BA_recovers_cpFormII`, `drs_AB_recovers_apgd_quadratic`, `drs_BA_recovers_apge_quadratic`,
    `not_drs_AB_eq_apgd_general`.
  - `PGD` and `FRB` ancestry: `pgdIter`, `apgdIter_eq_pgdIter`, `frbIter`,
    `tendsto_apgeIter_frbIter`.
- Section 5:
  - `\label{eq:acv_main}`, `\label{eq:apdtr_main}`: `bregmanCP_acvI_derivation`,
    `bregmanCP_apdtrII_derivation`.
  - `CV-I/II` and `PDTR-I/II` ancestry: `cvIStep_eq_condatVuStep`, `acvI_eq_cvI`, `acvII_eq_cvII`,
    `tendsto_apdtrI_pdtrI`, `tendsto_apdtrII_pdtrII`.

## Formalization Notes

Remark 2 (`main.tex:653-681`) asserts that matrix-scaled DRS
with operators `A, B` and diagonal metric `P` yields the exact iterates of `APGD` and `APGE`.
In fact, it derives Euclidean Chambolle-Pock Forms I and II, which agree with `APGD`/`APGE` for
`f(x) = ‖x‖² / 2` but
differ in general (witnessed by `not_drs_AB_eq_apgd_general` for `f(x) = x²`).
-/

public section

noncomputable section

open Filter Set Topology PaperLib
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

private lemma continuous_proxReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {η : ℝ} (hη : 0 < η) : Continuous (proxReal φ η) := by
  have hη_nn : (0 : ℝ≥0) < Real.toNNReal η := Real.toNNReal_pos.mpr hη
  change Continuous (TauCeti.proximalMap φ (Real.toNNReal η))
  convert (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hη_nn).continuous

/-! ### Section 4: CP and Bregman-CP Derivations of Algorithm 1 -/

section BregmanCPAlg1

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Standard Chambolle-Pock Form I on the `h = 0` saddle-point problem equals
`Optimization.condatVuStep` with `gradf = 0`, `K = id`,
and dual term `f`. -/
theorem cpFormIStep_eq_condatVuStep (f : H₁ → ℝ) (g : H₁ → EReal) {η_x η_u : ℝ}
    (hη_x : 0 ≤ η_x) (hη_u : 0 ≤ η_u) (x u : H₁) :
    Optimization.condatVuStep 0 g (fun z ↦ (f z : EReal)) (ContinuousLinearMap.id ℝ H₁)
        (Real.toNNReal η_x) (Real.toNNReal η_u) (WithLp.toLp 2 (x, u)) =
      let xNext := proxReal g η_x (x - η_x • u)
      let uNext := proxReal (TauCeti.fenchelConjugate (innerₗ H₁) (fun z ↦ (f z : EReal))) η_u
        (u + η_u • ((2 : ℝ) • xNext - x))
      WithLp.toLp 2 (xNext, uNext) := by
  simp only [Optimization.condatVuStep_zero_grad, Real.coe_toNNReal _ hη_x,
    Real.coe_toNNReal _ hη_u, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.coe_id',
    id_eq, proxReal_def]

omit [CompleteSpace H₁] in
private lemma bregman_z_step_iff
    {f : H₁ → ℝ} {gradf gradConj : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hdom : ∀ y : H₁, TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H₁,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y)
    {η_z : ℝ} (hη_z : 0 < η_z) (u u' w : H₁) :
    IsMinOn
        (fun v ↦ η_z * ((TauCeti.fenchelConjugate (innerₗ H₁)
            (fun y ↦ (f y : EReal)) v).toReal - ⟪v, w⟫_ℝ) +
          bregmanDivergence
            (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun y ↦ (f y : EReal)) z).toReal)
            v u) univ u' ↔
      gradConj u' = (1 / (1 + η_z)) • gradConj u + (η_z / (1 + η_z)) • w := by
  let fConjReal : H₁ → ℝ := fun z ↦
    (TauCeti.fenchelConjugate (innerₗ H₁) (fun y ↦ (f y : EReal)) z).toReal
  have hinv := inverse_gradient_of_conjugate_function hf_conv hf_diff hdom hConj
  have hfConj_conv : ConvexOn ℝ univ fConjReal := by
    have hraw := TauCeti.convexOn_toReal_fenchelConjugate_coe f
    have hdom_eq : {y : H₁ | TauCeti.fenchelConjugate (innerₗ H₁)
        (fun y ↦ (f y : EReal)) y ≠ ⊤} = univ := eq_univ_iff_forall.mpr hdom
    rwa [hdom_eq] at hraw
  have hmin_iff := isMinOn_bregmanProxGrad_iff hfConj_conv hConj hfConj_conv hConj hη_z (-w) u u'
  have hobj_eq : (fun v ↦ η_z * (fConjReal v - ⟪v, w⟫_ℝ) + bregmanDivergence fConjReal v u) =
      (fun v ↦ η_z * (fConjReal v + ⟪-w, v⟫_ℝ) + bregmanDivergence fConjReal v u) := by
    ext v; rw [inner_neg_left, real_inner_comm v w]; ring
  rw [show (fun v ↦ η_z * ((TauCeti.fenchelConjugate (innerₗ H₁) (fun y ↦ (f y : EReal)) v).toReal -
      ⟪v, w⟫_ℝ) + bregmanDivergence fConjReal v u) =
      (fun v ↦ η_z * (fConjReal v - ⟪v, w⟫_ℝ) + bregmanDivergence fConjReal v u)
    from rfl, hobj_eq, hmin_iff]
  have h1 : (1 + η_z : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hs : (1 + η_z) • gradConj u' = gradConj u + η_z • w := by
      rw [add_smul, one_smul]
      have h' : gradConj u' - gradConj u + (η_z • gradConj u' - η_z • w) = 0 := by
        simpa [smul_add, smul_neg, sub_eq_add_neg] using h
      rw [← sub_eq_zero]
      have h'' : gradConj u' + η_z • gradConj u' - (gradConj u + η_z • w) =
          gradConj u' - gradConj u + (η_z • gradConj u' - η_z • w) := by abel
      rw [h'']; exact h'
    calc
      gradConj u' = (1 / (1 + η_z)) • ((1 + η_z) • gradConj u') := by
        rw [smul_smul, one_div_mul_cancel h1, one_smul]
      _ = (1 / (1 + η_z)) • (gradConj u + η_z • w) := by rw [hs]
      _ = (1 / (1 + η_z)) • gradConj u + (η_z / (1 + η_z)) • w := by
        rw [smul_add, smul_smul, one_div_mul_eq_div]
  · intro hz
    rw [hz]
    have hc1 : (1 / (1 + η_z) + η_z * (1 / (1 + η_z)) - 1 : ℝ) = 0 := by field_simp; ring
    have hc2 : (η_z / (1 + η_z) + η_z * (η_z / (1 + η_z)) - η_z : ℝ) = 0 := by field_simp; ring
    calc
      ((1 / (1 + η_z)) • gradConj u + (η_z / (1 + η_z)) • w) - gradConj u +
          η_z • (((1 / (1 + η_z)) • gradConj u + (η_z / (1 + η_z)) • w) + -w)
          = (1 / (1 + η_z) + η_z * (1 / (1 + η_z)) - 1) • gradConj u +
              (η_z / (1 + η_z) + η_z * (η_z / (1 + η_z)) - η_z) • w := by
            simp only [smul_add, smul_neg, smul_smul, sub_smul, add_smul, one_smul]; abel
      _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]

omit [CompleteSpace H₁] in
/-- **Bregman Chambolle-Pock derivation of `APGD`**: replacing the Euclidean dual prox in
`\label{eq:dual_update_apgd_1}` by the `D_{f*}` Bregman step and changing variables via
`z = ∇f*(u)` produces `apgdStep`. -/
theorem bregmanCP_apgd_derivation {f : H₁ → ℝ} {gradf gradConj : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hdom : ∀ y : H₁, TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H₁,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y)
    (g : H₁ → EReal) {η_x η_z : ℝ} (hη_z : 0 < η_z) (x u x' u' : H₁) :
    (x' = proxReal g η_x (x - η_x • u) ∧
        IsMinOn
          (fun v ↦ η_z * ((TauCeti.fenchelConjugate (innerₗ H₁)
              (fun y ↦ (f y : EReal)) v).toReal - ⟪v, (2 : ℝ) • x' - x⟫_ℝ) +
            bregmanDivergence
              (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun y ↦ (f y : EReal)) z).toReal)
              v u) univ u') ↔
      (x', gradConj u') = apgdStep gradf g η_x η_z (x, gradConj u) := by
  have hinv := inverse_gradient_of_conjugate_function hf_conv hf_diff hdom hConj
  rw [bregman_z_step_iff hf_conv hf_diff hdom hConj hη_z u u' ((2 : ℝ) • x' - x)]
  simp only [Prod.ext_iff, apgdStep_fst, apgdStep_snd, hinv.2 u]
  constructor
  · rintro ⟨rfl, hz'⟩; exact ⟨rfl, hz'⟩
  · rintro ⟨hx', hz'⟩; subst hx'; exact ⟨rfl, hz'⟩

omit [CompleteSpace H₁] in
/-- **Bregman Chambolle-Pock derivation of `APGE`**: replacing the Euclidean dual prox in
`\label{eq:dual_update_apgd_2}` by the `D_{f*}` Bregman step and changing variables via
`z = ∇f*(u)` produces `apgeStep`. -/
theorem bregmanCP_apge_derivation {f : H₁ → ℝ} {gradf gradConj : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hdom : ∀ y : H₁, TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H₁,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y)
    (g : H₁ → EReal) {η_x η_z : ℝ} (hη_z : 0 < η_z) (x u x' u' : H₁) :
    (IsMinOn
        (fun v ↦ η_z * ((TauCeti.fenchelConjugate (innerₗ H₁)
            (fun y ↦ (f y : EReal)) v).toReal - ⟪v, x⟫_ℝ) +
          bregmanDivergence
            (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun y ↦ (f y : EReal)) z).toReal)
            v u) univ u' ∧
        x' = proxReal g η_x (x - η_x • ((2 : ℝ) • u' - u))) ↔
      (x', gradConj u') = apgeStep gradf g η_x η_z (x, gradConj u) := by
  have hinv := inverse_gradient_of_conjugate_function hf_conv hf_diff hdom hConj
  rw [bregman_z_step_iff hf_conv hf_diff hdom hConj hη_z u u' x]
  simp only [Prod.ext_iff, apgeStep_fst, apgeStep_snd, hinv.2 u]
  constructor
  · rintro ⟨hz', hx'⟩
    refine ⟨?_, hz'⟩
    rw [← hz', hinv.2 u']
    exact hx'
  · rintro ⟨hx', hz'⟩
    refine ⟨hz', ?_⟩
    rwa [← hz', hinv.2 u'] at hx'

end BregmanCPAlg1

/-! ### Section 4 Remark 2: Matrix-Scaled Douglas-Rachford Splitting -/

section MatrixScaledDRS

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Matrix-scaled Douglas-Rachford step `(P + B)(z) ∋ P v`, `(P + A)(wNext) = P(2 z - v)`,
`vNext = v + wNext - z` from Section 4 Remark 2 with `P = diag((1/η_x - η_u) I, (1/η_u) I)`,
`B(x, u) = (∂g(x) + u, -x)`, and `A(x, u) = (0, gradConj u)`. -/
@[expose] def IsDRSStepAB (g : H₁ → EReal) (gradConj : H₁ → H₁) (η_x η_u : ℝ)
    (z wNext v vNext : H₁ × H₁) : Prop :=
  (1 / η_x - η_u) • (v.1 - z.1) - z.2 ∈ TauCeti.subdifferential (innerₗ H₁) g z.1 ∧
    (1 / η_u) • z.2 - z.1 = (1 / η_u) • v.2 ∧
    (1 / η_x - η_u) • wNext.1 = (1 / η_x - η_u) • ((2 : ℝ) • z.1 - v.1) ∧
    (1 / η_u) • wNext.2 + gradConj wNext.2 = (1 / η_u) • ((2 : ℝ) • z.2 - v.2) ∧
    vNext = (v.1 + wNext.1 - z.1, v.2 + wNext.2 - z.2)

/-- Swapped matrix-scaled Douglas-Rachford step `(P + A)(z) = P v`,
`(P + B)(wNext) ∋ P(2 z - v)`, `vNext = v + wNext - z`. -/
@[expose] def IsDRSStepBA (g : H₁ → EReal) (gradConj : H₁ → H₁) (η_x η_u : ℝ)
    (z wNext v vNext : H₁ × H₁) : Prop :=
  (1 / η_x - η_u) • z.1 = (1 / η_x - η_u) • v.1 ∧
    (1 / η_u) • z.2 + gradConj z.2 = (1 / η_u) • v.2 ∧
    (1 / η_x - η_u) • ((2 : ℝ) • z.1 - v.1 - wNext.1) - wNext.2 ∈
      TauCeti.subdifferential (innerₗ H₁) g wNext.1 ∧
    (1 / η_u) • wNext.2 - wNext.1 = (1 / η_u) • ((2 : ℝ) • z.2 - v.2) ∧
    vNext = (v.1 + wNext.1 - z.1, v.2 + wNext.2 - z.2)

omit [CompleteSpace H₁] in
private lemma drs_smul_cancel {c : ℝ} (hc : c ≠ 0) {a b : H₁} (h : c • a = c • b) : a = b := by
  have h1 := congr_arg (c⁻¹ • ·) h
  simpa [smul_smul, hc] using h1

/-- Matrix-scaled DRS with `(A, B)` derives Euclidean Chambolle-Pock Form I for all `k ≥ 1`. -/
theorem drs_AB_recovers_cpFormI {f : H₁ → ℝ} {gradConj : H₁ → H₁}
    (hfConj_dom : ∀ y : H₁, TauCeti.fenchelConjugate (innerₗ H₁)
      (fun x ↦ (f x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H₁,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y)
    {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {η_x η_u : ℝ} (hη_x : 0 < η_x) (hη_u : 0 < η_u) (hP : 1 / η_x - η_u ≠ 0)
    (z w v : ℕ → H₁ × H₁) (hdrs : ∀ k : ℕ, IsDRSStepAB g gradConj η_x η_u (z k) (w (k + 1)) (v k)
      (v (k + 1))) (k : ℕ) :
    (z (k + 1)).1 = proxReal g η_x ((z k).1 - η_x • (w (k + 1)).2) ∧
      (w (k + 2)).2 = proxReal (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)))
        η_u ((w (k + 1)).2 + η_u • ((2 : ℝ) • (z (k + 1)).1 - (z k).1)) := by
  let fConj : H₁ → EReal := TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal))
  have hfConj_prop : TauCeti.IsProper fConj :=
    TauCeti.isProper_iff.mpr ⟨fun y ↦ TauCeti.fenchelConjugate_coe_ne_bot f y, ⟨0, hfConj_dom 0⟩⟩
  have hfConj_conv : Convex ℝ {p : H₁ × ℝ | fConj p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal))
  have hfConj_lsc : LowerSemicontinuous fConj :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun x ↦ (f x : EReal))
  have hfConjReal_conv : ConvexOn ℝ univ (fun y ↦ (fConj y).toReal) := by
    have hraw := TauCeti.convexOn_toReal_fenchelConjugate_coe f
    have hdom_eq : {y : H₁ | fConj y ≠ ⊤} = univ := eq_univ_iff_forall.mpr hfConj_dom
    rwa [hdom_eq] at hraw
  obtain ⟨_, hvu_k, hwx_k, _, hvnext_k⟩ := hdrs k
  obtain ⟨hg_k1, hvu_k1, _, hwu_k2, _⟩ := hdrs (k + 1)
  have hwx_eq : (w (k + 1)).1 = (2 : ℝ) • (z k).1 - (v k).1 := drs_smul_cancel hP hwx_k
  have hvx_k1 : (v (k + 1)).1 = (z k).1 := by
    rw [hvnext_k]; simp only [hwx_eq]; module
  have hvu_k1' : (v (k + 1)).2 = (v k).2 + (w (k + 1)).2 - (z k).2 := by
    rw [hvnext_k]
  have hzu_k1 : (z (k + 1)).2 = (w (k + 1)).2 + η_u • ((z (k + 1)).1 - (z k).1) := by
    have hstep1 : (1 / η_u) • (v (k + 1)).2 = (1 / η_u) • (w (k + 1)).2 - (z k).1 := by
      rw [hvu_k1', smul_sub, smul_add, ← hvu_k]; abel
    have hstep2 : (1 / η_u) • (z (k + 1)).2 =
        (1 / η_u) • (w (k + 1)).2 + ((z (k + 1)).1 - (z k).1) := by
      have hz_step : (1 / η_u) • (z (k + 1)).2 = (1 / η_u) • (v (k + 1)).2 + (z (k + 1)).1 :=
        sub_eq_iff_eq_add.mp hvu_k1
      rw [hz_step, hstep1]; abel
    have hmul := congr_arg (η_u • ·) hstep2
    simpa [smul_add, smul_smul, hη_u.ne'] using hmul
  have hx_sub : η_x⁻¹ • ((z k).1 - η_x • (w (k + 1)).2 - (z (k + 1)).1) ∈
      TauCeti.subdifferential (innerₗ H₁) g (z (k + 1)).1 := by
    have hid : η_x⁻¹ • ((z k).1 - η_x • (w (k + 1)).2 - (z (k + 1)).1) =
        (1 / η_x - η_u) • ((v (k + 1)).1 - (z (k + 1)).1) - (z (k + 1)).2 := by
      have hsx : ∀ u : H₁, η_x⁻¹ • (η_x • u) = u := fun u ↦ by
        rw [smul_smul, inv_mul_cancel₀ hη_x.ne', one_smul]
      rw [hvx_k1, hzu_k1, one_div]
      simp only [sub_smul, smul_sub, hsx]
      module
    rw [hid]
    exact hg_k1
  have hx_prox : (z (k + 1)).1 = proxReal g η_x ((z k).1 - η_x • (w (k + 1)).2) :=
    (eq_proxReal_iff_mem_subdifferential hg_prop hg_conv hg_lsc hη_x).mpr hx_sub
  have hw_rhs : (1 / η_u) • ((2 : ℝ) • (z (k + 1)).2 - (v (k + 1)).2) =
      (1 / η_u) • ((w (k + 1)).2 + η_u • ((2 : ℝ) • (z (k + 1)).1 - (z k).1)) := by
    have hv_eq : (1 / η_u) • (v (k + 1)).2 = (1 / η_u) • (z (k + 1)).2 - (z (k + 1)).1 :=
      hvu_k1.symm
    calc
      (1 / η_u) • ((2 : ℝ) • (z (k + 1)).2 - (v (k + 1)).2)
          = (2 : ℝ) • ((1 / η_u) • (z (k + 1)).2) - (1 / η_u) • (v (k + 1)).2 := by
            rw [smul_sub, smul_comm]
      _ = (1 / η_u) • (z (k + 1)).2 + (z (k + 1)).1 := by rw [hv_eq]; module
      _ = (1 / η_u) • ((w (k + 1)).2 + η_u • ((z (k + 1)).1 - (z k).1)) + (z (k + 1)).1 := by
            rw [hzu_k1]
      _ = (1 / η_u) • (w (k + 1)).2 + ((2 : ℝ) • (z (k + 1)).1 - (z k).1) := by
            rw [smul_add, smul_smul, one_div_mul_cancel hη_u.ne', one_smul]; module
      _ = (1 / η_u) • ((w (k + 1)).2 + η_u • ((2 : ℝ) • (z (k + 1)).1 - (z k).1)) := by
            rw [smul_add, smul_smul, one_div_mul_cancel hη_u.ne', one_smul]
  have hw_sub : η_u⁻¹ • ((w (k + 1)).2 + η_u • ((2 : ℝ) • (z (k + 1)).1 - (z k).1) -
      (w (k + 2)).2) ∈ TauCeti.subdifferential (innerₗ H₁) fConj (w (k + 2)).2 := by
    have hgrad : η_u⁻¹ • ((w (k + 1)).2 + η_u • ((2 : ℝ) • (z (k + 1)).1 - (z k).1) -
        (w (k + 2)).2) = gradConj (w (k + 2)).2 := by
      have h2 : gradConj (w (k + 2)).2 = (1 / η_u) •
          ((w (k + 1)).2 + η_u • ((2 : ℝ) • (z (k + 1)).1 - (z k).1) - (w (k + 2)).2) := by
        calc
          gradConj (w (k + 2)).2 = ((1 / η_u) • (w (k + 2)).2 + gradConj (w (k + 2)).2) -
              (1 / η_u) • (w (k + 2)).2 := by abel
          _ = (1 / η_u) • ((w (k + 1)).2 + η_u • ((2 : ℝ) • (z (k + 1)).1 - (z k).1)) -
              (1 / η_u) • (w (k + 2)).2 := hwu_k2.trans hw_rhs ▸ rfl
          _ = _ := by rw [← smul_sub]
      rw [one_div] at h2
      exact h2.symm
    rw [hgrad]
    have hfConj_eq : fConj = fun z ↦ ((fConj z).toReal : EReal) := by
      ext z'; exact (TauCeti.coe_toReal_fenchelConjugate_coe (hfConj_dom z')).symm
    rw [hfConj_eq, TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hfConjReal_conv
      (hConj (w (k + 2)).2)]
  exact ⟨hx_prox, (eq_proxReal_iff_mem_subdifferential hfConj_prop hfConj_conv hfConj_lsc
    hη_u).mpr hw_sub⟩

/-- Swapped matrix-scaled DRS with `(B, A)` derives Euclidean Chambolle-Pock Form II for all `k
≥ 1`. -/
theorem drs_BA_recovers_cpFormII {f : H₁ → ℝ} {gradConj : H₁ → H₁}
    (hfConj_dom : ∀ y : H₁, TauCeti.fenchelConjugate (innerₗ H₁)
      (fun x ↦ (f x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H₁,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y)
    {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {η_x η_u : ℝ} (hη_x : 0 < η_x) (hη_u : 0 < η_u) (hP : 1 / η_x - η_u ≠ 0)
    (z w v : ℕ → H₁ × H₁) (hdrs : ∀ k : ℕ, IsDRSStepBA g gradConj η_x η_u (z k) (w (k + 1)) (v k)
      (v (k + 1))) (k : ℕ) :
    (z (k + 1)).2 = proxReal (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)))
        η_u ((z k).2 + η_u • (w (k + 1)).1) ∧
      (w (k + 2)).1 = proxReal g η_x
        ((w (k + 1)).1 - η_x • ((2 : ℝ) • (z (k + 1)).2 - (z k).2)) := by
  let fConj : H₁ → EReal := TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal))
  have hfConj_prop : TauCeti.IsProper fConj :=
    TauCeti.isProper_iff.mpr ⟨fun y ↦ TauCeti.fenchelConjugate_coe_ne_bot f y, ⟨0, hfConj_dom 0⟩⟩
  have hfConj_conv : Convex ℝ {p : H₁ × ℝ | fConj p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal))
  have hfConj_lsc : LowerSemicontinuous fConj :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun x ↦ (f x : EReal))
  have hfConjReal_conv : ConvexOn ℝ univ (fun y ↦ (fConj y).toReal) := by
    have hraw := TauCeti.convexOn_toReal_fenchelConjugate_coe f
    have hdom_eq : {y : H₁ | fConj y ≠ ⊤} = univ := eq_univ_iff_forall.mpr hfConj_dom
    rwa [hdom_eq] at hraw
  obtain ⟨hzv_k, _, _, hwu_k1, hvnext_k⟩ := hdrs k
  obtain ⟨hzv_k1, hzu_k1, hgx_k1, _, _⟩ := hdrs (k + 1)
  have hzx_k : (z k).1 = (v k).1 := drs_smul_cancel hP hzv_k
  have hzx_k1 : (z (k + 1)).1 = (v (k + 1)).1 := drs_smul_cancel hP hzv_k1
  have hvx_k1 : (v (k + 1)).1 = (w (k + 1)).1 := by
    have h1 : (v (k + 1)).1 = (v k).1 + (w (k + 1)).1 - (z k).1 := by rw [hvnext_k]
    rw [h1, hzx_k]; abel
  have hvu_k1 : (v (k + 1)).2 = (z k).2 + η_u • (w (k + 1)).1 := by
    have h1 : (v (k + 1)).2 = (v k).2 + (w (k + 1)).2 - (z k).2 := by rw [hvnext_k]
    have h2 : (1 / η_u) • (v (k + 1)).2 = (1 / η_u) • (z k).2 + (w (k + 1)).1 := by
      have hwu : (1 / η_u) • (w (k + 1)).2 - (1 / η_u) • ((2 : ℝ) • (z k).2 - (v k).2) =
          (w (k + 1)).1 := by
        rw [← hwu_k1]; abel
      calc
        (1 / η_u) • (v (k + 1)).2
            = (1 / η_u) • (v k).2 + (1 / η_u) • (w (k + 1)).2 - (1 / η_u) • (z k).2 := by
              rw [h1, smul_sub, smul_add]
        _ = (1 / η_u) • (z k).2 +
              ((1 / η_u) • (w (k + 1)).2 - (1 / η_u) • ((2 : ℝ) • (z k).2 - (v k).2)) := by
            rw [smul_sub, smul_comm (1 / η_u) (2 : ℝ)]; module
        _ = (1 / η_u) • (z k).2 + (w (k + 1)).1 := by rw [hwu]
    have hmul := congr_arg (η_u • ·) h2
    simpa [smul_add, smul_smul, hη_u.ne'] using hmul
  have hz_sub : η_u⁻¹ • ((z k).2 + η_u • (w (k + 1)).1 - (z (k + 1)).2) ∈
      TauCeti.subdifferential (innerₗ H₁) fConj (z (k + 1)).2 := by
    have hgrad : η_u⁻¹ • ((z k).2 + η_u • (w (k + 1)).1 - (z (k + 1)).2) =
        gradConj (z (k + 1)).2 := by
      have h2 : gradConj (z (k + 1)).2 =
          (1 / η_u) • ((z k).2 + η_u • (w (k + 1)).1 - (z (k + 1)).2) := by
        calc
          gradConj (z (k + 1)).2 = ((1 / η_u) • (z (k + 1)).2 + gradConj (z (k + 1)).2) -
              (1 / η_u) • (z (k + 1)).2 := by abel
          _ = (1 / η_u) • ((z k).2 + η_u • (w (k + 1)).1) - (1 / η_u) • (z (k + 1)).2 := by
            rw [hzu_k1, hvu_k1]
          _ = _ := by rw [← smul_sub]
      rw [one_div] at h2
      exact h2.symm
    rw [hgrad]
    have hfConj_eq : fConj = fun z ↦ ((fConj z).toReal : EReal) := by
      ext z'; exact (TauCeti.coe_toReal_fenchelConjugate_coe (hfConj_dom z')).symm
    rw [hfConj_eq, TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hfConjReal_conv
      (hConj (z (k + 1)).2)]
  have hw_sub : η_x⁻¹ • ((w (k + 1)).1 - η_x • ((2 : ℝ) • (z (k + 1)).2 - (z k).2) -
      (w (k + 2)).1) ∈ TauCeti.subdifferential (innerₗ H₁) g (w (k + 2)).1 := by
    have hwu_k2 : (w (k + 2)).2 = (2 : ℝ) • (z (k + 1)).2 - (z k).2 +
        η_u • ((w (k + 2)).1 - (w (k + 1)).1) := by
      have hwu_k2' := (hdrs (k + 1)).2.2.2.1
      have h2 : (1 / η_u) • (w (k + 2)).2 =
          (1 / η_u) • ((2 : ℝ) • (z (k + 1)).2 - (v (k + 1)).2) + (w (k + 2)).1 := by
        rw [← hwu_k2']; abel
      have hmul := congr_arg (η_u • ·) h2
      have h3 : (w (k + 2)).2 = (2 : ℝ) • (z (k + 1)).2 - (v (k + 1)).2 +
          η_u • (w (k + 2)).1 := by
        simpa [smul_add, smul_smul, hη_u.ne'] using hmul
      rw [h3, hvu_k1]; module
    have hid : η_x⁻¹ • ((w (k + 1)).1 - η_x • ((2 : ℝ) • (z (k + 1)).2 - (z k).2) -
        (w (k + 2)).1) = (1 / η_x - η_u) • ((2 : ℝ) • (z (k + 1)).1 - (v (k + 1)).1 -
        (w (k + 2)).1) - (w (k + 2)).2 := by
      have hsx : ∀ u : H₁, η_x⁻¹ • (η_x • u) = u := fun u ↦ by
        rw [smul_smul, inv_mul_cancel₀ hη_x.ne', one_smul]
      rw [hzx_k1, hvx_k1, hwu_k2, one_div]
      simp only [sub_smul, smul_sub, hsx]
      module
    rw [hid]
    exact hgx_k1
  exact ⟨(eq_proxReal_iff_mem_subdifferential hfConj_prop hfConj_conv hfConj_lsc hη_u).mpr hz_sub,
    (eq_proxReal_iff_mem_subdifferential hg_prop hg_conv hg_lsc hη_x).mpr hw_sub⟩

omit [CompleteSpace H₁] in
private lemma fenchelConjugate_half_norm_sq_ne_top (y : H₁) :
    TauCeti.fenchelConjugate (innerₗ H₁) (fun x : H₁ ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) y ≠
      ⊤ := by
  rw [TauCeti.fenchelConjugate_half_mul_norm_sq one_pos y]
  exact EReal.coe_ne_top _

omit [CompleteSpace H₁] in
private lemma fenchelConjugate_half_norm_sq_hasFDerivAt (y : H₁) :
    HasFDerivAt
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁)
        (fun x : H₁ ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) z).toReal)
      (innerSL ℝ (id y)) y := by
  have hd : HasFDerivAt (fun z : H₁ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ (id y)) y := by
    simpa only [one_smul, id_eq] using
      (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := H₁) zero_le_one).hasFDerivAt y
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' ↦ ?_)
  dsimp only
  have hfc := TauCeti.fenchelConjugate_half_mul_norm_sq (H := H₁) one_pos z'
  rw [hfc, EReal.toReal_coe]
  norm_num

omit [CompleteSpace H₁] in
private lemma proxReal_fenchelConjugate_half_norm_sq {η_u : ℝ} (hη_u : 0 ≤ η_u) (c : H₁) :
    proxReal (TauCeti.fenchelConjugate (innerₗ H₁)
        (fun x : H₁ ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))) η_u c = (1 / (1 + η_u)) • c := by
  have hfun : TauCeti.fenchelConjugate (innerₗ H₁)
      (fun x : H₁ ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
      fun y : H₁ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext y
    have hfc := TauCeti.fenchelConjugate_half_mul_norm_sq (H := H₁) one_pos y
    rw [hfc]
    congr 1; ring
  rw [proxReal_def, hfun, TauCeti.proximalMap_half_norm_sq, Real.coe_toNNReal _ hη_u, one_div]

/-- For the unit quadratic `f(x) = ‖x‖² / 2` (`∇f*(u) = u`), matrix-scaled DRS with `(A, B)`
coincides with `APGD` (`apgdStep`). -/
theorem drs_AB_recovers_apgd_quadratic {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {η_x η_u : ℝ} (hη_x : 0 < η_x) (hη_u : 0 < η_u) (hP : 1 / η_x - η_u ≠ 0)
    (z w v : ℕ → H₁ × H₁)
    (hdrs : ∀ k : ℕ, IsDRSStepAB g id η_x η_u (z k) (w (k + 1)) (v k) (v (k + 1))) (k : ℕ) :
    ((z (k + 1)).1, (w (k + 2)).2) = apgdStep id g η_x η_u ((z k).1, (w (k + 1)).2) := by
  have hcp := drs_AB_recovers_cpFormI
    (f := fun x : H₁ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (gradConj := id)
    fenchelConjugate_half_norm_sq_ne_top fenchelConjugate_half_norm_sq_hasFDerivAt
    hg_prop hg_conv hg_lsc hη_x hη_u hP z w v hdrs k
  rcases hcp with ⟨hx, hw⟩
  rw [proxReal_fenchelConjugate_half_norm_sq hη_u.le] at hw
  simp only [Prod.ext_iff, apgdStep_fst, apgdStep_snd, id_eq]
  refine ⟨hx, ?_⟩
  rw [hw, ← hx, smul_add, smul_smul, one_div_mul_eq_div]

/-- For the unit quadratic `f(x) = ‖x‖² / 2` (`∇f*(u) = u`), swapped matrix-scaled DRS with
`(B, A)` coincides with `APGE` (`apgeStep`). -/
theorem drs_BA_recovers_apge_quadratic {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {η_x η_u : ℝ} (hη_x : 0 < η_x) (hη_u : 0 < η_u) (hP : 1 / η_x - η_u ≠ 0)
    (z w v : ℕ → H₁ × H₁)
    (hdrs : ∀ k : ℕ, IsDRSStepBA g id η_x η_u (z k) (w (k + 1)) (v k) (v (k + 1))) (k : ℕ) :
    ((w (k + 2)).1, (z (k + 1)).2) = apgeStep id g η_x η_u ((w (k + 1)).1, (z k).2) := by
  have hcp := drs_BA_recovers_cpFormII
    (f := fun x : H₁ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (gradConj := id)
    fenchelConjugate_half_norm_sq_ne_top fenchelConjugate_half_norm_sq_hasFDerivAt
    hg_prop hg_conv hg_lsc hη_x hη_u hP z w v hdrs k
  rcases hcp with ⟨hz, hw⟩
  rw [proxReal_fenchelConjugate_half_norm_sq hη_u.le] at hz
  have hz' : (z (k + 1)).2 =
      (1 / (1 + η_u)) • (z k).2 + (η_u / (1 + η_u)) • (w (k + 1)).1 := by
    rw [hz, smul_add, smul_smul, one_div_mul_eq_div]
  simp only [Prod.ext_iff, apgeStep_fst, apgeStep_snd, id_eq]
  refine ⟨?_, hz'⟩
  rw [hw, ← hz']

private def drsCounterSeq : ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => ((1, -1), (0, -2))
  | k + 1 =>
    let zk := (drsCounterSeq k).1
    let vk := (drsCounterSeq k).2
    let wx := zk.1 - zk.2
    let wu := (2 / 3 : ℝ) * (zk.2 + zk.1)
    let vx' := vk.1 + wx - zk.1
    let vu' := vk.2 + wu - zk.2
    (((vx' - vu') / 2, (vx' + vu') / 2), (vx', vu'))

/-- Counterexample for Section 4 Remark 2: when `f(x) = x²` on `ℝ` (`∇f*(u) = u / 2`),
`g = 0`, `η_x = 1 / 2`, `η_u = 1`, the matrix-scaled DRS dual update `w_u` differs from
`∇f(z_{APGD})`. -/
theorem not_drs_AB_eq_apgd_general :
    ∃ (z w v : ℕ → ℝ × ℝ),
      (∀ k : ℕ, IsDRSStepAB (0 : ℝ → EReal) (fun u ↦ u / 2) (1 / 2) 1
        (z k) (w (k + 1)) (v k) (v (k + 1))) ∧
      (z 0).1 = 1 ∧ (w 1).2 = 0 ∧
      (w 2).2 ≠ (2 : ℝ) • (apgdStep (fun z : ℝ ↦ (2 : ℝ) * z) (0 : ℝ → EReal) (1 / 2) 1
        ((z 0).1, (w 1).2 / 2)).2 := by
  let z : ℕ → ℝ × ℝ := fun k ↦ (drsCounterSeq k).1
  let v : ℕ → ℝ × ℝ := fun k ↦ (drsCounterSeq k).2
  let w : ℕ → ℝ × ℝ := fun k ↦ match k with
    | 0 => (0, 0)
    | k' + 1 => ((z k').1 - (z k').2, (2 / 3 : ℝ) * ((z k').2 + (z k').1))
  have hinv : ∀ k : ℕ, (v k).1 = (z k).1 + (z k).2 ∧ (v k).2 = (z k).2 - (z k).1 := by
    intro k
    induction k with
    | zero => dsimp [z, v, drsCounterSeq]; norm_num
    | succ k _ =>
      dsimp [z, v, drsCounterSeq]
      constructor <;> ring
  have h0_sub : ∀ x : ℝ, (0 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal) x := by
    intro x
    have h0_eq : (0 : ℝ → EReal) = fun y ↦ ((0 : ℝ → ℝ) y : EReal) := rfl
    rw [h0_eq, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ ℝ)
      (TauCeti.isProper_coe (0 : ℝ → ℝ))]
    intro _; exact le_rfl
  refine ⟨z, w, v, fun k ↦ ?_, rfl, ?_, ?_⟩
  · obtain ⟨hv1, hv2⟩ := hinv k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hid : (1 / (1 / 2 : ℝ) - 1) • ((v k).1 - (z k).1) - (z k).2 = 0 := by
        simp only [smul_eq_mul]; linarith
      rw [hid]
      exact h0_sub (z k).1
    · simp only [smul_eq_mul]; linarith
    · dsimp [w]; linarith
    · dsimp [w]; linarith
    · dsimp [v, drsCounterSeq, w]
  · dsimp [w, z, drsCounterSeq]; norm_num
  · have hprox : proxReal (0 : ℝ → EReal) (1 / 2) 1 = 1 := by
      have hp : TauCeti.IsProper (0 : ℝ → EReal) := by
        change TauCeti.IsProper (fun y : ℝ ↦ ((0 : ℝ → ℝ) y : EReal))
        exact TauCeti.isProper_coe (0 : ℝ → ℝ)
      have hc : Convex ℝ {p : ℝ × ℝ | (0 : ℝ → EReal) p.1 ≤ p.2} := by
        intro p hp1 q hq a b ha hb _
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp1 hq ⊢
        exact add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hq)
      have hl : LowerSemicontinuous (0 : ℝ → EReal) := continuous_const.lowerSemicontinuous
      have hτ : (0 : ℝ≥0) < Real.toNNReal (1 / 2) := Real.toNNReal_pos.mpr (by norm_num)
      rw [proxReal_def, TauCeti.proximalMap_eq_self_iff_forall_le hp hc hl hτ]
      intro _; exact le_rfl
    have hw2 : (w 2).2 = 2 / 3 := by dsimp [w, z, drsCounterSeq]; norm_num
    have hw1 : (w 1).2 = 0 := by dsimp [w, z, drsCounterSeq]; norm_num
    have hz0 : (z 0).1 = 1 := rfl
    rw [hw2, hw1, hz0]
    simp only [apgdStep_snd, apgdStep_fst, zero_div, mul_zero, sub_zero, hprox, smul_eq_mul]
    norm_num

end MatrixScaledDRS

/-! ### Section 4: PGD and FRB Ancestry of APGD and APGE -/

section PGDAndFRBAncestry

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- One step of Proximal Gradient Descent (`PGD`). -/
@[expose] noncomputable def pgdStep (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ) (x : H₁) : H₁ :=
  proxReal g η_x (x - η_x • gradf x)

/-- Sequence of iterates of `PGD`. -/
@[expose] noncomputable def pgdIter (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ) (x₀ : H₁) :
    ℕ → H₁
  | 0 => x₀
  | k + 1 => pgdStep gradf g η_x (pgdIter gradf g η_x x₀ k)

@[simp] theorem pgdIter_zero (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ) (x₀ : H₁) :
    pgdIter gradf g η_x x₀ 0 = x₀ := rfl

@[simp] theorem pgdIter_succ (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ) (x₀ : H₁) (k : ℕ) :
    pgdIter gradf g η_x x₀ (k + 1) = pgdStep gradf g η_x (pgdIter gradf g η_x x₀ k) := rfl

/-- When `z₀ = x₀` and `η_z = 1`, `APGD` reduces identically to `PGD` (`z^k = x^k` for all `k`). -/
theorem apgdIter_eq_pgdIter (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ) (x₀ : H₁) (k : ℕ) :
    (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).1 = pgdIter gradf g η_x x₀ k ∧
      (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).2 = (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihx, ihz⟩
    simp only [apgIter_succ, apgStep_apgd, apgdStep_snd, apgdStep_fst, pgdIter_succ, pgdStep]
    have hxz : (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).2 = pgdIter gradf g η_x x₀ k :=
      ihz.trans ihx
    have hx_eq : proxReal g η_x ((apgIter .apgd gradf g η_x 1 (x₀, x₀) k).1 -
        η_x • gradf (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).2) =
        proxReal g η_x (pgdIter gradf g η_x x₀ k - η_x • gradf (pgdIter gradf g η_x x₀ k)) := by
      rw [ihx, hxz]
    refine ⟨hx_eq, ?_⟩
    have half : (1 / (1 + (1 : ℝ))) • (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).2 +
        ((1 : ℝ) / (1 + 1)) • ((2 : ℝ) • proxReal g η_x
          ((apgIter .apgd gradf g η_x 1 (x₀, x₀) k).1 -
            η_x • gradf (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).2) -
          (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).1) =
        proxReal g η_x ((apgIter .apgd gradf g η_x 1 (x₀, x₀) k).1 -
          η_x • gradf (apgIter .apgd gradf g η_x 1 (x₀, x₀) k).2) := by
      rw [ihz]
      norm_num
      module
    exact half

/-- One step of Forward-Reflected-Backward (`FRB`) on state `(x^k, x^{k-1})`. -/
@[expose] noncomputable def frbStep (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ)
    (p : H₁ × H₁) : H₁ × H₁ :=
  (proxReal g η_x (p.1 - η_x • ((2 : ℝ) • gradf p.1 - gradf p.2)), p.1)

/-- Sequence of iterates `(x^k, x^{k-1})` of `FRB`. -/
@[expose] noncomputable def frbIter (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ)
    (p₀ : H₁ × H₁) : ℕ → H₁ × H₁
  | 0 => p₀
  | k + 1 => frbStep gradf g η_x (frbIter gradf g η_x p₀ k)

@[simp] theorem frbIter_zero (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ) (p₀ : H₁ × H₁) :
    frbIter gradf g η_x p₀ 0 = p₀ := rfl

@[simp] theorem frbIter_succ (gradf : H₁ → H₁) (g : H₁ → EReal) (η_x : ℝ) (p₀ : H₁ × H₁)
    (k : ℕ) :
    frbIter gradf g η_x p₀ (k + 1) = frbStep gradf g η_x (frbIter gradf g η_x p₀ k) := rfl

/-- Reparametrization identity for `η_z = 1 / (α_z - 1)` in `APGE`. -/
theorem apgeStep_snd_param_eq {gradf : H₁ → H₁} {g : H₁ → EReal} {η_x α_z : ℝ}
    (hα0 : α_z ≠ 0) (hα1 : α_z ≠ 1) (p : H₁ × H₁) :
    (apgeStep gradf g η_x (1 / (α_z - 1)) p).2 =
      (1 - 1 / α_z) • p.2 + (1 / α_z) • p.1 := by
  have h1 : α_z - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have c1 : 1 / (1 + 1 / (α_z - 1)) = 1 - 1 / α_z := by
    field_simp [hα0, h1]; ring
  have c2 : (1 / (α_z - 1)) / (1 + 1 / (α_z - 1)) = 1 / α_z := by
    field_simp [hα0, h1]; ring
  simp only [apgeStep_snd, c1, c2]

/-- **FRB formal limit of `APGE`**: setting `η_z = 1 / (α_z - 1)` with `z₀ = x^{-1}`, as
`α_z → 1⁺` the iterates of `APGE` converge at every step `k` to `(x^k, x^{k-1})` of `FRB`. -/
theorem tendsto_apgeIter_frbIter [CompleteSpace H₁] {gradf : H₁ → H₁} (hgrad : Continuous gradf)
    {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {η_x : ℝ} (hη_x : 0 < η_x) (x₀ xNeg1 : H₁) (k : ℕ) :
    Tendsto (fun α : ℝ ↦ apgIter .apge gradf g η_x (1 / (α - 1)) (x₀, xNeg1) k)
      (𝓝[>] (1 : ℝ)) (𝓝 (frbIter gradf g η_x (x₀, xNeg1) k)) := by
  have hprox : Continuous (proxReal g η_x) := continuous_proxReal hg_prop hg_conv hg_lsc hη_x
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have hx_lim : Tendsto (fun α : ℝ ↦ (apgIter .apge gradf g η_x (1 / (α - 1))
        (x₀, xNeg1) k).1) (𝓝[>] (1 : ℝ)) (𝓝 (frbIter gradf g η_x (x₀, xNeg1) k).1) :=
      continuousAt_fst.tendsto.comp ih
    have hz_lim : Tendsto (fun α : ℝ ↦ (apgIter .apge gradf g η_x (1 / (α - 1))
        (x₀, xNeg1) k).2) (𝓝[>] (1 : ℝ)) (𝓝 (frbIter gradf g η_x (x₀, xNeg1) k).2) :=
      continuousAt_snd.tendsto.comp ih
    have hcoeff1 : Tendsto (fun α : ℝ ↦ 1 / (1 + 1 / (α - 1))) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hev : (fun α : ℝ ↦ 1 / (1 + 1 / (α - 1))) =ᶠ[𝓝[>] (1 : ℝ)] fun α ↦ 1 - 1 / α := by
        filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
        have hα0 : α ≠ 0 := by linarith
        have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
        field_simp [hα0, hα1]; ring
      rw [tendsto_congr' hev]
      have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      have hinv : Tendsto (fun α : ℝ ↦ 1 / α) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        simpa [one_div] using hid.inv₀ one_ne_zero
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hcoeff2 : Tendsto (fun α : ℝ ↦ (1 / (α - 1)) / (1 + 1 / (α - 1)))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hev : (fun α : ℝ ↦ (1 / (α - 1)) / (1 + 1 / (α - 1))) =ᶠ[𝓝[>] (1 : ℝ)]
          fun α ↦ 1 / α := by
        filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
        have hα0 : α ≠ 0 := by linarith
        have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
        field_simp [hα0, hα1]; ring
      rw [tendsto_congr' hev]
      have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa [one_div] using hid.inv₀ one_ne_zero
    have hz_next : Tendsto (fun α : ℝ ↦
        (apgIter .apge gradf g η_x (1 / (α - 1)) (x₀, xNeg1) (k + 1)).2)
        (𝓝[>] (1 : ℝ)) (𝓝 (frbIter gradf g η_x (x₀, xNeg1) k).1) := by
      simpa [apgIter_succ, apgStep_apge, apgeStep_snd] using
        (hcoeff1.smul hz_lim).add (hcoeff2.smul hx_lim)
    have harg : Tendsto (fun α : ℝ ↦
        (apgIter .apge gradf g η_x (1 / (α - 1)) (x₀, xNeg1) k).1 -
          η_x • ((2 : ℝ) • gradf (apgIter .apge gradf g η_x (1 / (α - 1)) (x₀, xNeg1) (k + 1)).2 -
            gradf (apgIter .apge gradf g η_x (1 / (α - 1)) (x₀, xNeg1) k).2))
        (𝓝[>] (1 : ℝ))
        (𝓝 ((frbIter gradf g η_x (x₀, xNeg1) k).1 - η_x •
          ((2 : ℝ) • gradf (frbIter gradf g η_x (x₀, xNeg1) k).1 -
            gradf (frbIter gradf g η_x (x₀, xNeg1) k).2))) := by
      refine hx_lim.sub ((tendsto_const_nhds (x := η_x)).smul ?_)
      exact ((tendsto_const_nhds (x := (2 : ℝ))).smul
        (hgrad.continuousAt.tendsto.comp hz_next)).sub (hgrad.continuousAt.tendsto.comp hz_lim)
    have hx_next : Tendsto (fun α : ℝ ↦
        (apgIter .apge gradf g η_x (1 / (α - 1)) (x₀, xNeg1) (k + 1)).1)
        (𝓝[>] (1 : ℝ)) (𝓝 (frbIter gradf g η_x (x₀, xNeg1) (k + 1)).1) := by
      simp only [apgIter_succ, apgStep_apge, apgeStep_fst, frbIter_succ, frbStep] at harg ⊢
      exact hprox.continuousAt.tendsto.comp harg
    have hp := hx_next.prodMk hz_next
    rw [← nhds_prod_eq] at hp
    exact hp

end PGDAndFRBAncestry

/-! ### Section 5: Bregman-CP Derivations and CV / PDTR Ancestry -/

section Section5DerivationsAndAncestry

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Bregman Chambolle-Pock derivation of `ACV-I`**. -/
theorem bregmanCP_acvI_derivation {f : H₁ → ℝ} {gradf gradConj : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hdom : ∀ y : H₁, TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H₁,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y)
    (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) {η_x η_y η_z : ℝ} (hη_z : 0 < η_z)
    (x : H₁) (y : H₂) (u x' : H₁) (y' : H₂) (u' : H₁) :
    (x' = proxReal g η_x (x - η_x • ContinuousLinearMap.adjoint K y - η_x • u) ∧
        y' = proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y
          (y + η_y • K ((2 : ℝ) • x' - x)) ∧
        IsMinOn
          (fun v ↦ η_z * ((TauCeti.fenchelConjugate (innerₗ H₁)
              (fun z ↦ (f z : EReal)) v).toReal - ⟪v, (2 : ℝ) • x' - x⟫_ℝ) +
            bregmanDivergence
              (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun w ↦ (f w : EReal)) z).toReal)
              v u) univ u') ↔
      (x', y', gradConj u') = acvIStep gradf g h K η_x η_y η_z (x, y, gradConj u) := by
  have hinv := inverse_gradient_of_conjugate_function hf_conv hf_diff hdom hConj
  rw [bregman_z_step_iff hf_conv hf_diff hdom hConj hη_z u u' ((2 : ℝ) • x' - x)]
  simp only [Prod.ext_iff, acvIStep_fst, acvIStep_y, acvIStep_z, hinv.2 u]
  constructor
  · rintro ⟨rfl, rfl, hz'⟩; exact ⟨rfl, rfl, hz'⟩
  · rintro ⟨hx', hy', hz'⟩; subst hx'; exact ⟨rfl, hy', hz'⟩

/-- **Bregman Chambolle-Pock derivation of `APDTR-II`**. -/
theorem bregmanCP_apdtrII_derivation {f : H₁ → ℝ} {gradf gradConj : H₁ → H₁}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hdom : ∀ y : H₁, TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) y ≠ ⊤)
    (hConj : ∀ y : H₁,
      HasFDerivAt
        (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun x ↦ (f x : EReal)) z).toReal)
        (innerSL ℝ (gradConj y)) y)
    (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) {η_x η_y η_z : ℝ} (hη_z : 0 < η_z)
    (x : H₁) (y : H₂) (u x' : H₁) (y' : H₂) (u' : H₁) :
    (y' = proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y (y + η_y • K x) ∧
        IsMinOn
          (fun v ↦ η_z * ((TauCeti.fenchelConjugate (innerₗ H₁)
              (fun z ↦ (f z : EReal)) v).toReal - ⟪v, x⟫_ℝ) +
            bregmanDivergence
              (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H₁) (fun w ↦ (f w : EReal)) z).toReal)
              v u) univ u' ∧
        x' = proxReal g η_x
          (x - η_x • ContinuousLinearMap.adjoint K ((2 : ℝ) • y' - y) -
            η_x • ((2 : ℝ) • u' - u))) ↔
      (x', y', gradConj u') = apdtrIIStep gradf g h K η_x η_y η_z (x, y, gradConj u) := by
  have hinv := inverse_gradient_of_conjugate_function hf_conv hf_diff hdom hConj
  rw [bregman_z_step_iff hf_conv hf_diff hdom hConj hη_z u u' x]
  simp only [Prod.ext_iff, apdtrIIStep_fst, apdtrIIStep_y, apdtrIIStep_z, hinv.2 u]
  constructor
  · rintro ⟨hy', hz', hx'⟩
    refine ⟨?_, hy', hz'⟩
    rw [← hy', ← hz', hinv.2 u']
    exact hx'
  · rintro ⟨hx', hy', hz'⟩
    refine ⟨hy', hz', ?_⟩
    rwa [← hy', ← hz', hinv.2 u'] at hx'

/-- One step of Condat-Vũ Form I (`CV-I`). -/
@[expose] noncomputable def cvIStep (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s : H₁ × H₂) : H₁ × H₂ :=
  let xNext := proxReal g η_x
    (s.1 - η_x • ContinuousLinearMap.adjoint K s.2 - η_x • gradf s.1)
  let yNext := proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y
    (s.2 + η_y • K ((2 : ℝ) • xNext - s.1))
  (xNext, yNext)

/-- One step of Condat-Vũ Form II (`CV-II`). -/
@[expose] noncomputable def cvIIStep (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s : H₁ × H₂) : H₁ × H₂ :=
  let yNext := proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y (s.2 + η_y • K s.1)
  let xNext := proxReal g η_x
    (s.1 - η_x • ContinuousLinearMap.adjoint K ((2 : ℝ) • yNext - s.2) - η_x • gradf s.1)
  (xNext, yNext)

/-- Iterates of `CV-I`. -/
@[expose] noncomputable def cvIIter (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂) : ℕ → H₁ × H₂
  | 0 => s₀
  | k + 1 => cvIStep gradf g h K η_x η_y (cvIIter gradf g h K η_x η_y s₀ k)

/-- Iterates of `CV-II`. -/
@[expose] noncomputable def cvIIIter (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂) : ℕ → H₁ × H₂
  | 0 => s₀
  | k + 1 => cvIIStep gradf g h K η_x η_y (cvIIIter gradf g h K η_x η_y s₀ k)

@[simp] theorem cvIIter_zero (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂) :
    cvIIter gradf g h K η_x η_y s₀ 0 = s₀ := rfl

@[simp] theorem cvIIter_succ (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂) (k : ℕ) :
    cvIIter gradf g h K η_x η_y s₀ (k + 1) =
      cvIStep gradf g h K η_x η_y (cvIIter gradf g h K η_x η_y s₀ k) := rfl

@[simp] theorem cvIIIter_zero (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂) :
    cvIIIter gradf g h K η_x η_y s₀ 0 = s₀ := rfl

@[simp] theorem cvIIIter_succ (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂) (k : ℕ) :
    cvIIIter gradf g h K η_x η_y s₀ (k + 1) =
      cvIIStep gradf g h K η_x η_y (cvIIIter gradf g h K η_x η_y s₀ k) := rfl

/-- `cvIStep` agrees identically with `PaperLib`'s canonical `Optimization.condatVuStep`. -/
theorem cvIStep_eq_condatVuStep (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) {η_x η_y : ℝ} (hη_x : 0 ≤ η_x) (hη_y : 0 ≤ η_y) (s : H₁ × H₂) :
    Optimization.condatVuStep gradf g h K (Real.toNNReal η_x) (Real.toNNReal η_y)
        (WithLp.toLp 2 s) =
      WithLp.toLp 2 (cvIStep gradf g h K η_x η_y s) := by
  rw [Optimization.condatVuStep_def, Real.coe_toNNReal η_x hη_x, Real.coe_toNNReal η_y hη_y]
  dsimp only [cvIStep, proxReal_def]
  rw [smul_add, add_comm (η_x • gradf s.1), ← sub_sub]

/-- When `z₀ = x₀` and `η_z = 1`, `ACV-I` reduces identically to `CV-I` (`z^k = x^k`). -/
theorem acvI_eq_cvI (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂)
    (η_x η_y : ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) :
    let s := splittingIter .acvI gradf g h K η_x η_y 1 (x₀, y₀, x₀) k
    (s.1, s.2.1) = cvIIter gradf g h K η_x η_y (x₀, y₀) k ∧ s.2.2 = s.1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihxy, ihz⟩
    have ihx : (splittingIter .acvI gradf g h K η_x η_y 1 (x₀, y₀, x₀) k).1 =
        (cvIIter gradf g h K η_x η_y (x₀, y₀) k).1 := congrArg Prod.fst ihxy
    have ihy : (splittingIter .acvI gradf g h K η_x η_y 1 (x₀, y₀, x₀) k).2.1 =
        (cvIIter gradf g h K η_x η_y (x₀, y₀) k).2 := congrArg Prod.snd ihxy
    have ihzk : (splittingIter .acvI gradf g h K η_x η_y 1 (x₀, y₀, x₀) k).2.2 =
        (cvIIter gradf g h K η_x η_y (x₀, y₀) k).1 := ihz.trans ihx
    simp only [splittingIter_succ, splittingStep_acvI, acvIStep_z, acvIStep_y, acvIStep_fst,
      cvIIter_succ, cvIStep, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ihx, ihy, ihzk]
    · rw [ihx, ihy, ihzk]
    · rw [ihz]
      norm_num
      module

/-- When `z₀ = x₀` and `η_z = 1`, `ACV-II` reduces identically to `CV-II` (`z^k = x^k`). -/
theorem acvII_eq_cvII (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂)
    (η_x η_y : ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) :
    let s := splittingIter .acvII gradf g h K η_x η_y 1 (x₀, y₀, x₀) k
    (s.1, s.2.1) = cvIIIter gradf g h K η_x η_y (x₀, y₀) k ∧ s.2.2 = s.1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihxy, ihz⟩
    have ihx : (splittingIter .acvII gradf g h K η_x η_y 1 (x₀, y₀, x₀) k).1 =
        (cvIIIter gradf g h K η_x η_y (x₀, y₀) k).1 := congrArg Prod.fst ihxy
    have ihy : (splittingIter .acvII gradf g h K η_x η_y 1 (x₀, y₀, x₀) k).2.1 =
        (cvIIIter gradf g h K η_x η_y (x₀, y₀) k).2 := congrArg Prod.snd ihxy
    have ihzk : (splittingIter .acvII gradf g h K η_x η_y 1 (x₀, y₀, x₀) k).2.2 =
        (cvIIIter gradf g h K η_x η_y (x₀, y₀) k).1 := ihz.trans ihx
    simp only [splittingIter_succ, splittingStep_acvII, acvIIStep_z, acvIIStep_fst, acvIIStep_y,
      cvIIIter_succ, cvIIStep, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ihx, ihy, ihzk]
    · rw [ihx, ihy]
    · rw [ihz]
      norm_num
      module

/-- One step of `PDTR-I` on state `(x^k, y^k, x^{k-1})`. -/
@[expose] noncomputable def pdtrIStep (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s : H₁ × H₂ × H₁) : H₁ × H₂ × H₁ :=
  let xNext := proxReal g η_x (s.1 - η_x • ContinuousLinearMap.adjoint K s.2.1 -
    η_x • ((2 : ℝ) • gradf s.1 - gradf s.2.2))
  let yNext := proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y
    (s.2.1 + η_y • K ((2 : ℝ) • xNext - s.1))
  (xNext, yNext, s.1)

/-- One step of `PDTR-II` on state `(x^k, y^k, x^{k-1})`. -/
@[expose] noncomputable def pdtrIIStep (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s : H₁ × H₂ × H₁) : H₁ × H₂ × H₁ :=
  let yNext := proxReal (TauCeti.fenchelConjugate (innerₗ H₂) h) η_y (s.2.1 + η_y • K s.1)
  let xNext := proxReal g η_x (s.1 - η_x • ContinuousLinearMap.adjoint K ((2 : ℝ) • yNext - s.2.1) -
    η_x • ((2 : ℝ) • gradf s.1 - gradf s.2.2))
  (xNext, yNext, s.1)

/-- Iterates `(x^k, y^k, x^{k-1})` of `PDTR-I`. -/
@[expose] noncomputable def pdtrIIter (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂ × H₁) : ℕ → H₁ × H₂ × H₁
  | 0 => s₀
  | k + 1 => pdtrIStep gradf g h K η_x η_y (pdtrIIter gradf g h K η_x η_y s₀ k)

/-- Iterates `(x^k, y^k, x^{k-1})` of `PDTR-II`. -/
@[expose] noncomputable def pdtrIIIter (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂ × H₁) : ℕ → H₁ × H₂ × H₁
  | 0 => s₀
  | k + 1 => pdtrIIStep gradf g h K η_x η_y (pdtrIIIter gradf g h K η_x η_y s₀ k)

@[simp] theorem pdtrIIter_zero (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂ × H₁) :
    pdtrIIter gradf g h K η_x η_y s₀ 0 = s₀ := rfl

@[simp] theorem pdtrIIter_succ (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂ × H₁) (k : ℕ) :
    pdtrIIter gradf g h K η_x η_y s₀ (k + 1) =
      pdtrIStep gradf g h K η_x η_y (pdtrIIter gradf g h K η_x η_y s₀ k) := rfl

@[simp] theorem pdtrIIIter_zero (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂ × H₁) :
    pdtrIIIter gradf g h K η_x η_y s₀ 0 = s₀ := rfl

@[simp] theorem pdtrIIIter_succ (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (η_x η_y : ℝ) (s₀ : H₁ × H₂ × H₁) (k : ℕ) :
    pdtrIIIter gradf g h K η_x η_y s₀ (k + 1) =
      pdtrIIStep gradf g h K η_x η_y (pdtrIIIter gradf g h K η_x η_y s₀ k) := rfl

private lemma tendsto_coeffs_inv_sub :
    Tendsto (fun α : ℝ ↦ 1 / (1 + 1 / (α - 1))) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) ∧
      Tendsto (fun α : ℝ ↦ (1 / (α - 1)) / (1 + 1 / (α - 1))) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun α : ℝ ↦ 1 / α) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa [one_div] using hid.inv₀ one_ne_zero
  constructor
  · have hev : (fun α : ℝ ↦ 1 / (1 + 1 / (α - 1))) =ᶠ[𝓝[>] (1 : ℝ)] fun α ↦ 1 - 1 / α := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
      have hα0 : α ≠ 0 := by linarith
      have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
      field_simp [hα0, hα1]; ring
    rw [tendsto_congr' hev]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  · have hev : (fun α : ℝ ↦ (1 / (α - 1)) / (1 + 1 / (α - 1))) =ᶠ[𝓝[>] (1 : ℝ)]
        fun α ↦ 1 / α := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
      have hα0 : α ≠ 0 := by linarith
      have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
      field_simp [hα0, hα1]; ring
    rw [tendsto_congr' hev]
    exact hinv

/-- **PDTR-I formal limit of `APDTR-I`**: setting `η_z = 1 / (α_z - 1)` with `z₀ = x^{-1}`, as
`α_z → 1⁺` the iterates of `APDTR-I` converge at every step `k` to `(x^k, y^k, x^{k-1})` of
`PDTR-I`. -/
theorem tendsto_apdtrI_pdtrI {gradf : H₁ → H₁} (hgrad : Continuous gradf)
    {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {h : H₂ → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) {η_x η_y : ℝ} (hη_x : 0 < η_x) (hη_y : 0 < η_y)
    (x₀ : H₁) (y₀ : H₂) (xNeg1 : H₁) (k : ℕ) :
    Tendsto (fun α : ℝ ↦ splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1))
        (x₀, y₀, xNeg1) k) (𝓝[>] (1 : ℝ))
      (𝓝 (pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k)) := by
  have hproxg := continuous_proxReal hg_prop hg_conv hg_lsc hη_x
  have hproxh := continuous_proxReal
    (TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) h)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h) hη_y
  rcases tendsto_coeffs_inv_sub with ⟨hc1, hc2⟩
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have hx_lim := continuousAt_fst.tendsto.comp ih
    have hy_lim := (continuousAt_fst.comp continuousAt_snd).tendsto.comp ih
    have hz_lim := (continuousAt_snd.comp continuousAt_snd).tendsto.comp ih
    have hz_next : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) (k + 1)).2.2)
        (𝓝[>] (1 : ℝ)) (𝓝 (pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).1) := by
      simpa [splittingIter_succ, splittingStep_apdtrI, apdtrIStep_z] using
        (hc1.smul hz_lim).add (hc2.smul hx_lim)
    have harg_x : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) k).1 -
          η_x • ContinuousLinearMap.adjoint K
            (splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) k).2.1 -
          η_x • ((2 : ℝ) • gradf (splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1))
              (x₀, y₀, xNeg1) (k + 1)).2.2 -
            gradf (splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1))
              (x₀, y₀, xNeg1) k).2.2))
        (𝓝[>] (1 : ℝ))
        (𝓝 ((pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).1 -
          η_x • ContinuousLinearMap.adjoint K
            (pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).2.1 -
          η_x • ((2 : ℝ) • gradf (pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).1 -
            gradf (pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).2.2))) := by
      refine (hx_lim.sub ((tendsto_const_nhds (x := η_x)).smul
        ((ContinuousLinearMap.adjoint K).continuous.continuousAt.tendsto.comp hy_lim))).sub
        ((tendsto_const_nhds (x := η_x)).smul ?_)
      exact ((tendsto_const_nhds (x := (2 : ℝ))).smul
        (hgrad.continuousAt.tendsto.comp hz_next)).sub (hgrad.continuousAt.tendsto.comp hz_lim)
    have hx_next : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) (k + 1)).1)
        (𝓝[>] (1 : ℝ)) (𝓝 (pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) (k + 1)).1) := by
      simp only [splittingIter_succ, splittingStep_apdtrI, apdtrIStep_fst,
          pdtrIIter_succ, pdtrIStep] at harg_x ⊢
      exact hproxg.continuousAt.tendsto.comp harg_x
    have hy_next : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrI gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) (k + 1)).2.1)
        (𝓝[>] (1 : ℝ)) (𝓝 (pdtrIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) (k + 1)).2.1) := by
      have harg_y := hy_lim.add ((tendsto_const_nhds (x := η_y)).smul
        (K.continuous.continuousAt.tendsto.comp
          (((tendsto_const_nhds (x := (2 : ℝ))).smul hx_next).sub hx_lim)))
      simp only [splittingIter_succ, splittingStep_apdtrI, apdtrIStep_y,
          pdtrIIter_succ, pdtrIStep] at harg_y ⊢
      exact hproxh.continuousAt.tendsto.comp harg_y
    have hyz := hy_next.prodMk hz_next
    rw [← nhds_prod_eq] at hyz
    have hxyz := hx_next.prodMk hyz
    rw [← nhds_prod_eq] at hxyz
    exact hxyz

/-- **PDTR-II formal limit of `APDTR-II`**: setting `η_z = 1 / (α_z - 1)` with `z₀ = x^{-1}`, as
`α_z → 1⁺` the iterates of `APDTR-II` converge at every step `k` to `(x^k, y^k, x^{k-1})` of
`PDTR-II`. -/
theorem tendsto_apdtrII_pdtrII {gradf : H₁ → H₁} (hgrad : Continuous gradf)
    {g : H₁ → EReal} (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {h : H₂ → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) {η_x η_y : ℝ} (hη_x : 0 < η_x) (hη_y : 0 < η_y)
    (x₀ : H₁) (y₀ : H₂) (xNeg1 : H₁) (k : ℕ) :
    Tendsto (fun α : ℝ ↦ splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1))
        (x₀, y₀, xNeg1) k) (𝓝[>] (1 : ℝ))
      (𝓝 (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k)) := by
  have hproxg := continuous_proxReal hg_prop hg_conv hg_lsc hη_x
  have hproxh := continuous_proxReal
    (TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) h)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h) hη_y
  rcases tendsto_coeffs_inv_sub with ⟨hc1, hc2⟩
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have hx_lim := continuousAt_fst.tendsto.comp ih
    have hy_lim := (continuousAt_fst.comp continuousAt_snd).tendsto.comp ih
    have hz_lim := (continuousAt_snd.comp continuousAt_snd).tendsto.comp ih
    have hy_next : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) (k + 1)).2.1)
        (𝓝[>] (1 : ℝ)) (𝓝 (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) (k + 1)).2.1) := by
      have harg_y := hy_lim.add ((tendsto_const_nhds (x := η_y)).smul
        (K.continuous.continuousAt.tendsto.comp hx_lim))
      simp only [splittingIter_succ, splittingStep_apdtrII, apdtrIIStep_y,
          pdtrIIIter_succ, pdtrIIStep] at harg_y ⊢
      exact hproxh.continuousAt.tendsto.comp harg_y
    have hz_next : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) (k + 1)).2.2)
        (𝓝[>] (1 : ℝ)) (𝓝 (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).1) := by
      simpa [splittingIter_succ, splittingStep_apdtrII, apdtrIIStep_z] using
        (hc1.smul hz_lim).add (hc2.smul hx_lim)
    have harg_x : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) k).1 -
          η_x • ContinuousLinearMap.adjoint K ((2 : ℝ) •
            (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) (k + 1)).2.1 -
            (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) k).2.1) -
          η_x • ((2 : ℝ) • gradf (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1))
              (x₀, y₀, xNeg1) (k + 1)).2.2 -
            gradf (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1))
              (x₀, y₀, xNeg1) k).2.2))
        (𝓝[>] (1 : ℝ))
        (𝓝 ((pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).1 -
          η_x • ContinuousLinearMap.adjoint K ((2 : ℝ) •
            (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) (k + 1)).2.1 -
            (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).2.1) -
          η_x • ((2 : ℝ) • gradf (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).1 -
            gradf (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) k).2.2))) := by
      refine (hx_lim.sub ((tendsto_const_nhds (x := η_x)).smul
        ((ContinuousLinearMap.adjoint K).continuous.continuousAt.tendsto.comp
          (((tendsto_const_nhds (x := (2 : ℝ))).smul hy_next).sub hy_lim)))).sub
        ((tendsto_const_nhds (x := η_x)).smul ?_)
      exact ((tendsto_const_nhds (x := (2 : ℝ))).smul
        (hgrad.continuousAt.tendsto.comp hz_next)).sub (hgrad.continuousAt.tendsto.comp hz_lim)
    have hx_next : Tendsto (fun α : ℝ ↦
        (splittingIter .apdtrII gradf g h K η_x η_y (1 / (α - 1)) (x₀, y₀, xNeg1) (k + 1)).1)
        (𝓝[>] (1 : ℝ)) (𝓝 (pdtrIIIter gradf g h K η_x η_y (x₀, y₀, xNeg1) (k + 1)).1) := by
      simp only [splittingIter_succ, splittingStep_apdtrII, apdtrIIStep_fst,
          pdtrIIIter_succ, pdtrIIStep] at harg_x ⊢
      exact hproxg.continuousAt.tendsto.comp harg_x
    have hyz := hy_next.prodMk hz_next
    rw [← nhds_prod_eq] at hyz
    have hxyz := hx_next.prodMk hyz
    rw [← nhds_prod_eq] at hxyz
    exact hxyz

end Section5DerivationsAndAncestry

end Papers.arxiv_2605_26985
