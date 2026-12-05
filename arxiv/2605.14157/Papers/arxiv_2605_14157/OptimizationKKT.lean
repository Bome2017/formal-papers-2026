module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2605_14157.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Constrained Quadratic Optimization and KKT Stationarity (`arXiv:2605.14157v2`)

Fréchet-derivative (`fderiv ℝ`) KKT stationarity characterizations for equality-constrained
quadratic programs, block-arrow/block-tridiagonal saddle-point Lagrangians, PDE-constrained
optimization, and constrained weighted least squares from Susanne Bradley and Chen Greif
(`arXiv:2605.14157v2`, Sections 2.1.1–2.1.2 and 3.1–3.2), under standard Lean axioms.

## Main declarations

- **Classical & double saddle-point Lagrangians (§3.1–3.2)**:
  `qpLagrangian` (`qpLagrangian_apply`), `fderiv_qpLagrangian_eq_zero_iff`,
  `arrowLagrangian` (`arrowLagrangian_apply`), `fderiv_arrowLagrangian_eq_zero_iff`,
  `fderiv_unregArrowLagrangian_eq_zero_iff`, `tridiagLagrangian` (`tridiagLagrangian_apply`),
  `fderiv_tridiagLagrangian_eq_zero_iff`, `fderiv_tridiagLagrangian_eq_zero_tridiag_iff`,
  `fderiv_unregTridiagLagrangian_eq_zero_iff`.
- **Application KKT stationarity (§2.1.1–2.1.2)**:
  `pdecoLagrangian` (`pdecoLagrangian_apply`), `pdeco_system_iff`,
  `fderiv_pdecoLagrangian_eq_zero_iff`, `fderiv_pdecoLagrangian_eq_zero_tridiag_iff`,
  `constrainedWLSLagrangian` (`constrainedWLSLagrangian_apply`),
  `fderiv_constrainedWLS_eq_zero_iff`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`): Section 2.1.1
  (lines 223–250), Section 2.1.2 (lines 278–304), and Sections 3.1–3.2 (`\label{sec:class}`,
  `\label{eq:opt22}`, `\label{eq:opt}`, lines 580–753).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix

private def dotCLM {m : Type*} [Fintype m] (v : m → ℝ) : (m → ℝ) →L[ℝ] ℝ :=
  { toFun := (v ⬝ᵥ ·), map_add' := dotProduct_add v,
    map_smul' := fun _ _ ↦ by simp [dotProduct_smul],
    cont := continuous_const.dotProduct continuous_id }

@[simp]
private lemma dotCLM_apply {m : Type*} [Fintype m] (v w : m → ℝ) : dotCLM v w = v ⬝ᵥ w := by rfl

private def mulVecCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  { toFun := (M *ᵥ ·), map_add' := mulVec_add M, map_smul' := fun _ _ ↦ by simp [mulVec_smul],
    cont := continuous_const.matrix_mulVec continuous_id }

@[simp]
private lemma mulVecCLM_apply {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (x : n → ℝ) :
    mulVecCLM M x = M *ᵥ x := by rfl

private lemma hasFDerivAt_dotProduct {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {f g : E → m → ℝ} {f' g' : E →L[ℝ] m → ℝ} {p : E}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) :
    HasFDerivAt (fun q ↦ f q ⬝ᵥ g q) ((dotCLM (g p)).comp f' + (dotCLM (f p)).comp g') p := by
  convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      ((hasFDerivAt_apply i (f p)).comp p hf).mul ((hasFDerivAt_apply i (g p)).comp p hg) using 1
  · ext q; simp [dotProduct]
  · apply ContinuousLinearMap.ext; intro dq; simp [dotProduct, Finset.sum_add_distrib, add_comm]

private lemma hasFDerivAt_quadForm {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {M : Matrix m m ℝ} (hM : M.IsSymm) {f : E → m → ℝ} {f' : E →L[ℝ] m → ℝ} {p : E}
    (hf : HasFDerivAt f f' p) :
    HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * (f q ⬝ᵥ M *ᵥ f q)) ((dotCLM (M *ᵥ f p)).comp f') p := by
  convert (hasFDerivAt_dotProduct hf ((mulVecCLM M).hasFDerivAt.comp p hf)).const_mul
      (1 / 2 : ℝ) using 1
  · ext q; rfl
  · apply ContinuousLinearMap.ext; intro dq
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      ContinuousLinearMap.comp_apply, Function.comp_apply, dotCLM_apply, mulVecCLM_apply,
      smul_eq_mul]
    rw [dotProduct_mulVec_symm hM]; ring

private def linForm₂ {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] (g₁ : n₁ → ℝ) (g₂ : n₂ → ℝ) :
    ((n₁ → ℝ) × (n₂ → ℝ)) →L[ℝ] ℝ :=
  (dotCLM g₁).comp (ContinuousLinearMap.fst ℝ (n₁ → ℝ) (n₂ → ℝ)) +
    (dotCLM g₂).comp (ContinuousLinearMap.snd ℝ (n₁ → ℝ) (n₂ → ℝ))

private lemma linForm₂_eq_zero_iff {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {g₁ : n₁ → ℝ} {g₂ : n₂ → ℝ} : linForm₂ g₁ g₂ = 0 ↔ g₁ = 0 ∧ g₂ = 0 := by
  refine ⟨fun h ↦ ⟨dotProduct_self_eq_zero.mp ?_, dotProduct_self_eq_zero.mp ?_⟩, ?_⟩
  · simpa [linForm₂] using ContinuousLinearMap.ext_iff.mp h (g₁, 0)
  · simpa [linForm₂] using ContinuousLinearMap.ext_iff.mp h (0, g₂)
  · rintro ⟨rfl, rfl⟩; apply ContinuousLinearMap.ext; intro p; simp [linForm₂]

private def linForm₃ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (g₁ : n₁ → ℝ) (g₂ : n₂ → ℝ) (g₃ : n₃ → ℝ) : ((n₁ → ℝ) × (n₂ → ℝ) × (n₃ → ℝ)) →L[ℝ] ℝ :=
  (dotCLM g₁).comp (ContinuousLinearMap.fst ℝ (n₁ → ℝ) ((n₂ → ℝ) × (n₃ → ℝ))) +
    (dotCLM g₂).comp ((ContinuousLinearMap.fst ℝ (n₂ → ℝ) (n₃ → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (n₁ → ℝ) ((n₂ → ℝ) × (n₃ → ℝ)))) +
    (dotCLM g₃).comp ((ContinuousLinearMap.snd ℝ (n₂ → ℝ) (n₃ → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (n₁ → ℝ) ((n₂ → ℝ) × (n₃ → ℝ))))

private lemma linForm₃_eq_zero_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    {g₁ : n₁ → ℝ} {g₂ : n₂ → ℝ} {g₃ : n₃ → ℝ} :
    linForm₃ g₁ g₂ g₃ = 0 ↔ g₁ = 0 ∧ g₂ = 0 ∧ g₃ = 0 := by
  refine ⟨fun h ↦ ⟨dotProduct_self_eq_zero.mp ?_, dotProduct_self_eq_zero.mp ?_,
    dotProduct_self_eq_zero.mp ?_⟩, ?_⟩
  · simpa [linForm₃] using ContinuousLinearMap.ext_iff.mp h (g₁, 0, 0)
  · simpa [linForm₃] using ContinuousLinearMap.ext_iff.mp h (0, g₂, 0)
  · simpa [linForm₃] using ContinuousLinearMap.ext_iff.mp h (0, 0, g₃)
  · rintro ⟨rfl, rfl, rfl⟩; apply ContinuousLinearMap.ext; intro p; simp [linForm₃]

/-! ### Constrained Quadratic Optimization and KKT Stationarity (Section 3.1–3.2) -/

/-- Lagrangian $\mathcal{L}(x, \lambda) = \frac{1}{2} x^T H x - c^T x + \lambda^T (J x - d)$ for a
standard equality-constrained quadratic program. -/
noncomputable def qpLagrangian {n m : Type*} [Fintype n] [Fintype m] (H : Matrix n n ℝ)
    (c : n → ℝ) (J : Matrix m n ℝ) (d : m → ℝ) (p : (n → ℝ) × (m → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.1 ⬝ᵥ H *ᵥ p.1) - c ⬝ᵥ p.1 + p.2 ⬝ᵥ (J *ᵥ p.1 - d)

theorem qpLagrangian_apply {n m : Type*} [Fintype n] [Fintype m] (H : Matrix n n ℝ) (c : n → ℝ)
    (J : Matrix m n ℝ) (d : m → ℝ) (x : n → ℝ) (lam : m → ℝ) :
    qpLagrangian H c J d (x, lam) =
      (1 / 2 : ℝ) * (x ⬝ᵥ H *ᵥ x) - c ⬝ᵥ x + lam ⬝ᵥ (J *ᵥ x - d) := by rfl

/-- Stationarity (`fderiv ℝ = 0`) of the equality-constrained QP Lagrangian with symmetric Hessian
$H$ is equivalent to the classical $2 \times 2$ saddle-point KKT linear system. -/
theorem fderiv_qpLagrangian_eq_zero_iff {n m : Type*} [Fintype n] [Fintype m]
    {H : Matrix n n ℝ} (hH : H.IsSymm) (c : n → ℝ) (J : Matrix m n ℝ) (d : m → ℝ)
    (x : n → ℝ) (lam : m → ℝ) :
    fderiv ℝ (qpLagrangian H c J d) (x, lam) = 0 ↔
      Matrix.fromBlocks H Jᵀ J 0 *ᵥ Sum.elim x lam = Sum.elim c d := by
  have hp₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, lam))
  have hp₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := (x, lam))
  have h₃ := hasFDerivAt_dotProduct hp₂ (((mulVecCLM J).hasFDerivAt.comp (x, lam) hp₁).sub_const d)
  have htot : HasFDerivAt (qpLagrangian H c J d)
      (linForm₂ (H *ᵥ x + Jᵀ *ᵥ lam - c) (J *ᵥ x - d)) (x, lam) := by
    convert ((hasFDerivAt_quadForm hH hp₁).sub
      ((dotCLM c).hasFDerivAt.comp (x, lam) hp₁)).add h₃ using 1
    · ext q; rfl
    · apply ContinuousLinearMap.ext; intro p
      simp only [linForm₂, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        dotCLM_apply, mulVecCLM_apply, Function.comp_apply, dotProduct_mulVec, ← mulVec_transpose,
        add_dotProduct, sub_dotProduct]
      ring
  rw [htot.fderiv, linForm₂_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  refine ⟨fun ⟨hx, hlam⟩ ↦ ?_, fun hsys ↦ ⟨?_, ?_⟩⟩
  · ext idx; rcases idx with i | j <;> simp [fromBlocks_mulVec, hx, hlam]
  · ext i; simpa [fromBlocks_mulVec] using congr_fun hsys (Sum.inl i)
  · ext j; simpa [fromBlocks_mulVec] using congr_fun hsys (Sum.inr j)

/-- Regularized block-arrow saddle-point Lagrangian. -/
noncomputable def arrowLagrangian {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (H₁ : Matrix n₁ n₁ ℝ) (c₁ : n₁ → ℝ) (d₁ : n₂ → ℝ) (d₂ : n₃ → ℝ)
    (J₁ : Matrix n₂ n₁ ℝ) (J₂ : Matrix n₃ n₁ ℝ) (R₁ : Matrix n₂ n₂ ℝ) (R₂ : Matrix n₃ n₃ ℝ)
    (p : (n₁ → ℝ) × (n₂ → ℝ) × (n₃ → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.1 ⬝ᵥ H₁ *ᵥ p.1) - c₁ ⬝ᵥ p.1 +
    p.2.1 ⬝ᵥ (J₁ *ᵥ p.1 - d₁) + p.2.2 ⬝ᵥ (J₂ *ᵥ p.1 - d₂) -
    (1 / 2 : ℝ) * (p.2.1 ⬝ᵥ R₁ *ᵥ p.2.1) - (1 / 2 : ℝ) * (p.2.2 ⬝ᵥ R₂ *ᵥ p.2.2)

theorem arrowLagrangian_apply {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (H₁ : Matrix n₁ n₁ ℝ) (c₁ : n₁ → ℝ) (d₁ : n₂ → ℝ) (d₂ : n₃ → ℝ)
    (J₁ : Matrix n₂ n₁ ℝ) (J₂ : Matrix n₃ n₁ ℝ) (R₁ : Matrix n₂ n₂ ℝ) (R₂ : Matrix n₃ n₃ ℝ)
    (x₁ : n₁ → ℝ) (lam₁ : n₂ → ℝ) (lam₂ : n₃ → ℝ) :
    arrowLagrangian H₁ c₁ d₁ d₂ J₁ J₂ R₁ R₂ (x₁, lam₁, lam₂) =
      (1 / 2 : ℝ) * (x₁ ⬝ᵥ H₁ *ᵥ x₁) - c₁ ⬝ᵥ x₁ +
        lam₁ ⬝ᵥ (J₁ *ᵥ x₁ - d₁) + lam₂ ⬝ᵥ (J₂ *ᵥ x₁ - d₂) -
        (1 / 2 : ℝ) * (lam₁ ⬝ᵥ R₁ *ᵥ lam₁) - (1 / 2 : ℝ) * (lam₂ ⬝ᵥ R₂ *ᵥ lam₂) := by rfl

/-- Stationarity (`fderiv ℝ = 0`) of `arrowLagrangian` with symmetric blocks $H_1, R_1, R_2$ is
equivalent to `arrowMatrix H₁ R₁ R₂ J₁ J₂ *ᵥ Matrix.vec3 x₁ lam₁ lam₂ = Matrix.vec3 c₁ d₁ d₂`.
-/
theorem fderiv_arrowLagrangian_eq_zero_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    {H₁ : Matrix n₁ n₁ ℝ} {R₁ : Matrix n₂ n₂ ℝ} {R₂ : Matrix n₃ n₃ ℝ}
    (hH₁ : H₁.IsSymm) (hR₁ : R₁.IsSymm) (hR₂ : R₂.IsSymm) (c₁ : n₁ → ℝ) (d₁ : n₂ → ℝ)
    (d₂ : n₃ → ℝ) (J₁ : Matrix n₂ n₁ ℝ) (J₂ : Matrix n₃ n₁ ℝ)
    (x₁ : n₁ → ℝ) (lam₁ : n₂ → ℝ) (lam₂ : n₃ → ℝ) :
    fderiv ℝ (arrowLagrangian H₁ c₁ d₁ d₂ J₁ J₂ R₁ R₂) (x₁, lam₁, lam₂) = 0 ↔
      arrowMatrix H₁ R₁ R₂ J₁ J₂ *ᵥ Matrix.vec3 x₁ lam₁ lam₂ = Matrix.vec3 c₁ d₁ d₂ := by
  have hp₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (x₁, lam₁, lam₂))
  have hp₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x₁, lam₁, lam₂))).fst
  have hp₃ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x₁, lam₁, lam₂))).snd
  have hb₁ := hasFDerivAt_dotProduct hp₂
    (((mulVecCLM J₁).hasFDerivAt.comp (x₁, lam₁, lam₂) hp₁).sub_const d₁)
  have hb₂ := hasFDerivAt_dotProduct hp₃
    (((mulVecCLM J₂).hasFDerivAt.comp (x₁, lam₁, lam₂) hp₁).sub_const d₂)
  have htot : HasFDerivAt (arrowLagrangian H₁ c₁ d₁ d₂ J₁ J₂ R₁ R₂)
      (linForm₃ (H₁ *ᵥ x₁ + J₁ᵀ *ᵥ lam₁ + J₂ᵀ *ᵥ lam₂ - c₁)
        (J₁ *ᵥ x₁ - R₁ *ᵥ lam₁ - d₁) (J₂ *ᵥ x₁ - R₂ *ᵥ lam₂ - d₂)) (x₁, lam₁, lam₂) := by
    convert (((((hasFDerivAt_quadForm hH₁ hp₁).sub
      ((dotCLM c₁).hasFDerivAt.comp (x₁, lam₁, lam₂) hp₁)).add hb₁).add hb₂).sub
        (hasFDerivAt_quadForm hR₁ hp₂)).sub (hasFDerivAt_quadForm hR₂ hp₃) using 1
    · ext q; rfl
    · apply ContinuousLinearMap.ext; intro q
      simp only [linForm₃, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        dotCLM_apply, mulVecCLM_apply, Function.comp_apply, dotProduct_mulVec, ← mulVec_transpose,
        add_dotProduct, sub_dotProduct]
      ring
  rw [htot.fderiv, linForm₃_eq_zero_iff, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff, neg_mulVec,
    sub_eq_add_neg]

/-- Unregularized specialization (`R₁ = 0`, `R₂ = 0`): stationarity of the two-constraint QP
Lagrangian equals `unregArrowMatrix H₁ J₁ J₂ *ᵥ Matrix.vec3 x₁ lam₁ lam₂ = Matrix.vec3 c₁ d₁ d₂`.
-/
theorem fderiv_unregArrowLagrangian_eq_zero_iff {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] {H₁ : Matrix n₁ n₁ ℝ} (hH₁ : H₁.IsSymm)
    (c₁ : n₁ → ℝ) (d₁ : n₂ → ℝ) (d₂ : n₃ → ℝ) (J₁ : Matrix n₂ n₁ ℝ) (J₂ : Matrix n₃ n₁ ℝ)
    (x₁ : n₁ → ℝ) (lam₁ : n₂ → ℝ) (lam₂ : n₃ → ℝ) :
    fderiv ℝ (arrowLagrangian H₁ c₁ d₁ d₂ J₁ J₂ 0 0) (x₁, lam₁, lam₂) = 0 ↔
      unregArrowMatrix H₁ J₁ J₂ *ᵥ Matrix.vec3 x₁ lam₁ lam₂ = Matrix.vec3 c₁ d₁ d₂ := by
  rw [unregArrowMatrix_def]
  exact fderiv_arrowLagrangian_eq_zero_iff hH₁ isSymm_zero isSymm_zero c₁ d₁ d₂ J₁ J₂ x₁ lam₁ lam₂

/-- Regularized two-primal-block saddle-point Lagrangian. -/
noncomputable def tridiagLagrangian {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (H₁ : Matrix n₁ n₁ ℝ) (H₂ : Matrix n₂ n₂ ℝ) (c₁ : n₁ → ℝ) (c₂ : n₂ → ℝ) (d₁ : n₃ → ℝ)
    (J₁ : Matrix n₃ n₁ ℝ) (J₂ : Matrix n₃ n₂ ℝ) (R₁ : Matrix n₃ n₃ ℝ)
    (p : (n₁ → ℝ) × (n₂ → ℝ) × (n₃ → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.1 ⬝ᵥ H₁ *ᵥ p.1) + (1 / 2 : ℝ) * (p.2.1 ⬝ᵥ H₂ *ᵥ p.2.1) -
    c₁ ⬝ᵥ p.1 - c₂ ⬝ᵥ p.2.1 + p.2.2 ⬝ᵥ (J₁ *ᵥ p.1 + J₂ *ᵥ p.2.1 - d₁) -
    (1 / 2 : ℝ) * (p.2.2 ⬝ᵥ R₁ *ᵥ p.2.2)

theorem tridiagLagrangian_apply {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (H₁ : Matrix n₁ n₁ ℝ) (H₂ : Matrix n₂ n₂ ℝ) (c₁ : n₁ → ℝ) (c₂ : n₂ → ℝ) (d₁ : n₃ → ℝ)
    (J₁ : Matrix n₃ n₁ ℝ) (J₂ : Matrix n₃ n₂ ℝ) (R₁ : Matrix n₃ n₃ ℝ)
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (lam : n₃ → ℝ) :
    tridiagLagrangian H₁ H₂ c₁ c₂ d₁ J₁ J₂ R₁ (x₁, x₂, lam) =
      (1 / 2 : ℝ) * (x₁ ⬝ᵥ H₁ *ᵥ x₁) + (1 / 2 : ℝ) * (x₂ ⬝ᵥ H₂ *ᵥ x₂) -
        c₁ ⬝ᵥ x₁ - c₂ ⬝ᵥ x₂ + lam ⬝ᵥ (J₁ *ᵥ x₁ + J₂ *ᵥ x₂ - d₁) -
        (1 / 2 : ℝ) * (lam ⬝ᵥ R₁ *ᵥ lam) := by rfl

/-- Stationarity (`fderiv ℝ = 0`) of `tridiagLagrangian` with symmetric blocks $H_1, H_2, R_1$ is
equivalent to `kMatrix H₁ H₂ R₁ J₁ J₂ *ᵥ Matrix.vec3 x₁ x₂ lam = Matrix.vec3 c₁ c₂ d₁`. -/
theorem fderiv_tridiagLagrangian_eq_zero_iff {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    {H₁ : Matrix n₁ n₁ ℝ} {H₂ : Matrix n₂ n₂ ℝ} {R₁ : Matrix n₃ n₃ ℝ}
    (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) (hR₁ : R₁.IsSymm) (c₁ : n₁ → ℝ) (c₂ : n₂ → ℝ)
    (d₁ : n₃ → ℝ) (J₁ : Matrix n₃ n₁ ℝ) (J₂ : Matrix n₃ n₂ ℝ)
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (lam : n₃ → ℝ) :
    fderiv ℝ (tridiagLagrangian H₁ H₂ c₁ c₂ d₁ J₁ J₂ R₁) (x₁, x₂, lam) = 0 ↔
      kMatrix H₁ H₂ R₁ J₁ J₂ *ᵥ Matrix.vec3 x₁ x₂ lam = Matrix.vec3 c₁ c₂ d₁ := by
  have hp₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := (x₁, x₂, lam))
  have hp₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x₁, x₂, lam))).fst
  have hp₃ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x₁, x₂, lam))).snd
  have hb := hasFDerivAt_dotProduct hp₃
    ((((mulVecCLM J₁).hasFDerivAt.comp (x₁, x₂, lam) hp₁).add
      ((mulVecCLM J₂).hasFDerivAt.comp (x₁, x₂, lam) hp₂)).sub_const d₁)
  have htot : HasFDerivAt (tridiagLagrangian H₁ H₂ c₁ c₂ d₁ J₁ J₂ R₁)
      (linForm₃ (H₁ *ᵥ x₁ + J₁ᵀ *ᵥ lam - c₁) (H₂ *ᵥ x₂ + J₂ᵀ *ᵥ lam - c₂)
        (J₁ *ᵥ x₁ + J₂ *ᵥ x₂ - R₁ *ᵥ lam - d₁)) (x₁, x₂, lam) := by
    convert (((((hasFDerivAt_quadForm hH₁ hp₁).add (hasFDerivAt_quadForm hH₂ hp₂)).sub
      ((dotCLM c₁).hasFDerivAt.comp (x₁, x₂, lam) hp₁)).sub
        ((dotCLM c₂).hasFDerivAt.comp (x₁, x₂, lam) hp₂)).add hb).sub
          (hasFDerivAt_quadForm hR₁ hp₃) using 1
    · ext q; rfl
    · apply ContinuousLinearMap.ext; intro q
      simp only [linForm₃, FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        dotCLM_apply, mulVecCLM_apply, Function.comp_apply, dotProduct_add, dotProduct_mulVec,
        ← mulVec_transpose, add_dotProduct, sub_dotProduct]
      ring
  rw [htot.fderiv, linForm₃_eq_zero_iff, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [kMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.vec3_ext_iff, neg_mulVec,
    sub_eq_add_neg]

/-- Reordering blocks 2 and 3 identifies stationarity of `tridiagLagrangian` directly with
`tridiagMatrix H₁ R₁ H₂ J₁ J₂ᵀ *ᵥ Matrix.vec3 x₁ lam x₂ = Matrix.vec3 c₁ d₁ c₂`. -/
theorem fderiv_tridiagLagrangian_eq_zero_tridiag_iff {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    {H₁ : Matrix n₁ n₁ ℝ} {H₂ : Matrix n₂ n₂ ℝ} {R₁ : Matrix n₃ n₃ ℝ}
    (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) (hR₁ : R₁.IsSymm) (c₁ : n₁ → ℝ) (c₂ : n₂ → ℝ)
    (d₁ : n₃ → ℝ) (J₁ : Matrix n₃ n₁ ℝ) (J₂ : Matrix n₃ n₂ ℝ)
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (lam : n₃ → ℝ) :
    fderiv ℝ (tridiagLagrangian H₁ H₂ c₁ c₂ d₁ J₁ J₂ R₁) (x₁, x₂, lam) = 0 ↔
      tridiagMatrix H₁ R₁ H₂ J₁ J₂ᵀ *ᵥ Matrix.vec3 x₁ lam x₂ = Matrix.vec3 c₁ d₁ c₂ := by
  rw [fderiv_tridiagLagrangian_eq_zero_iff hH₁ hH₂ hR₁]
  simp only [kMatrix_def, tridiagMatrix_def, Matrix.fromBlocks3_mulVec_vec3, zero_mulVec,
    add_zero, zero_add, transpose_transpose, neg_mulVec, Matrix.vec3_ext_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, by rw [add_right_comm]; exact h₃, by rw [add_comm]; exact h₂⟩,
    fun ⟨h₁, h₃, h₂⟩ ↦ ⟨h₁, by rw [add_comm]; exact h₂, by rw [add_right_comm]; exact h₃⟩⟩

/-- Unregularized specialization (`R₁ = 0`): stationarity of the two-primal-block QP Lagrangian is
equivalent to `tridiagMatrix H₁ 0 H₂ J₁ J₂ᵀ *ᵥ Matrix.vec3 x₁ lam x₂ = Matrix.vec3 c₁ d₁ c₂`. -/
theorem fderiv_unregTridiagLagrangian_eq_zero_iff {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] {H₁ : Matrix n₁ n₁ ℝ} {H₂ : Matrix n₂ n₂ ℝ}
    (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) (c₁ : n₁ → ℝ) (c₂ : n₂ → ℝ) (d₁ : n₃ → ℝ)
    (J₁ : Matrix n₃ n₁ ℝ) (J₂ : Matrix n₃ n₂ ℝ) (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (lam : n₃ → ℝ) :
    fderiv ℝ (tridiagLagrangian H₁ H₂ c₁ c₂ d₁ J₁ J₂ 0) (x₁, x₂, lam) = 0 ↔
      tridiagMatrix H₁ 0 H₂ J₁ J₂ᵀ *ᵥ Matrix.vec3 x₁ lam x₂ = Matrix.vec3 c₁ d₁ c₂ :=
  fderiv_tridiagLagrangian_eq_zero_tridiag_iff hH₁ hH₂ isSymm_zero c₁ c₂ d₁ J₁ J₂ x₁ x₂ lam

/-! ### Application KKT Stationarity (Sections 2.1.1–2.1.2) -/

/-- PDE-constrained optimization Lagrangian $\mathcal{L}(y, u, \lambda) = \frac{1}{2} y^T C y -
y^T w + \frac{\beta}{2} u^T R u + \lambda^T (K y + L u - d)$ (§2.1.1, line 225). -/
noncomputable def pdecoLagrangian {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (C : Matrix n₁ n₁ ℝ) (R_reg : Matrix n₂ n₂ ℝ) (w : n₁ → ℝ) (K : Matrix n₃ n₁ ℝ)
    (L : Matrix n₃ n₂ ℝ) (d : n₃ → ℝ) (β : ℝ) (p : (n₁ → ℝ) × (n₂ → ℝ) × (n₃ → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.1 ⬝ᵥ C *ᵥ p.1) - p.1 ⬝ᵥ w +
    (β / 2 : ℝ) * (p.2.1 ⬝ᵥ R_reg *ᵥ p.2.1) + p.2.2 ⬝ᵥ (K *ᵥ p.1 + L *ᵥ p.2.1 - d)

theorem pdecoLagrangian_apply {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (C : Matrix n₁ n₁ ℝ) (R_reg : Matrix n₂ n₂ ℝ) (w : n₁ → ℝ) (K : Matrix n₃ n₁ ℝ)
    (L : Matrix n₃ n₂ ℝ) (d : n₃ → ℝ) (β : ℝ) (y : n₁ → ℝ) (u : n₂ → ℝ) (lam : n₃ → ℝ) :
    pdecoLagrangian C R_reg w K L d β (y, u, lam) =
      (1 / 2 : ℝ) * (y ⬝ᵥ C *ᵥ y) - y ⬝ᵥ w +
        (β / 2 : ℝ) * (u ⬝ᵥ R_reg *ᵥ u) + lam ⬝ᵥ (K *ᵥ y + L *ᵥ u - d) := by rfl

private lemma pdecoLagrangian_eq_tridiagLagrangian {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] (C : Matrix n₁ n₁ ℝ) (R_reg : Matrix n₂ n₂ ℝ) (w : n₁ → ℝ) (K : Matrix n₃ n₁ ℝ)
    (L : Matrix n₃ n₂ ℝ) (d : n₃ → ℝ) (β : ℝ) :
    pdecoLagrangian C R_reg w K L d β = tridiagLagrangian C (β • R_reg) w 0 d K L 0 := by
  ext ⟨y, u, lam⟩
  simp only [pdecoLagrangian_apply, tridiagLagrangian_apply, zero_dotProduct, sub_zero, zero_mulVec,
    dotProduct_zero, mul_zero, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm y w]
  ring

/-- Equivalence between the PDE-constrained optimization KKT linear system in `(y, u, λ)` ordering
and its canonical block-tridiagonal formulation in `(y, λ, u)` ordering. -/
theorem pdeco_system_iff {n₁ n₂ n₃ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃] [Ring R]
    (C : Matrix n₁ n₁ R) (R_reg : Matrix n₂ n₂ R) (K : Matrix n₃ n₁ R) (L : Matrix n₃ n₂ R)
    (β : R) (y w : n₁ → R) (u : n₂ → R) (lam d : n₃ → R) :
    Matrix.fromBlocks3 C 0 Kᵀ 0 (β • R_reg) Lᵀ K L 0 *ᵥ Matrix.vec3 y u lam =
        Matrix.vec3 w 0 d ↔
      tridiagMatrix C 0 (β • R_reg) K Lᵀ *ᵥ Matrix.vec3 y lam u = Matrix.vec3 w d 0 := by
  rw [tridiagMatrix_def]
  simp only [Matrix.fromBlocks3_mulVec_vec3, zero_mulVec, add_zero, zero_add, neg_zero,
    Matrix.vec3_ext_iff]
  rw [add_comm ((β • R_reg) *ᵥ u) (Lᵀ *ᵥ lam), and_congr_right_iff]; intro _; exact and_comm

/-- First-order optimality (`fderiv ℝ = 0`) of `pdecoLagrangian` is equivalent to the `(y, u, λ)`
KKT linear system (§2.1.1, lines 229–245). -/
theorem fderiv_pdecoLagrangian_eq_zero_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] {C : Matrix n₁ n₁ ℝ} {R_reg : Matrix n₂ n₂ ℝ} (hC : C.IsSymm)
    (hR : R_reg.IsSymm) (w : n₁ → ℝ) (K : Matrix n₃ n₁ ℝ) (L : Matrix n₃ n₂ ℝ) (d : n₃ → ℝ)
    (β : ℝ) (y : n₁ → ℝ) (u : n₂ → ℝ) (lam : n₃ → ℝ) :
    fderiv ℝ (pdecoLagrangian C R_reg w K L d β) (y, u, lam) = 0 ↔
      Matrix.fromBlocks3 C 0 Kᵀ 0 (β • R_reg) Lᵀ K L 0 *ᵥ Matrix.vec3 y u lam =
        Matrix.vec3 w 0 d := by
  rw [pdecoLagrangian_eq_tridiagLagrangian,
    fderiv_tridiagLagrangian_eq_zero_iff hC (hR.smul β) isSymm_zero, kMatrix_def, neg_zero]

/-- Reordering `(y, u, λ) ↦ (y, λ, u)` identifies `pdecoLagrangian` stationarity with Equation
`\label{eq:pdeco_gen_2sp}` (`tridiagMatrix C 0 (β • R_reg) K Lᵀ`). -/
theorem fderiv_pdecoLagrangian_eq_zero_tridiag_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] {C : Matrix n₁ n₁ ℝ} {R_reg : Matrix n₂ n₂ ℝ} (hC : C.IsSymm)
    (hR : R_reg.IsSymm) (w : n₁ → ℝ) (K : Matrix n₃ n₁ ℝ) (L : Matrix n₃ n₂ ℝ) (d : n₃ → ℝ)
    (β : ℝ) (y : n₁ → ℝ) (u : n₂ → ℝ) (lam : n₃ → ℝ) :
    fderiv ℝ (pdecoLagrangian C R_reg w K L d β) (y, u, lam) = 0 ↔
      tridiagMatrix C 0 (β • R_reg) K Lᵀ *ᵥ Matrix.vec3 y lam u = Matrix.vec3 w d 0 :=
  (fderiv_pdecoLagrangian_eq_zero_iff hC hR w K L d β y u lam).trans
    (pdeco_system_iff C R_reg K L β y w u lam d)

/-- Constrained weighted least-squares Lagrangian $\mathcal{L}(y, \lambda) =
\frac{1}{2}\|c - G y\|_2^2 + \lambda^T(E y - d)$ (§2.1.2, lines 278–304). -/
noncomputable def constrainedWLSLagrangian {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] (G : Matrix n₁ n₂ ℝ) (c : n₁ → ℝ) (E : Matrix n₃ n₂ ℝ) (d : n₃ → ℝ)
    (p : (n₂ → ℝ) × (n₃ → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ((c - G *ᵥ p.1) ⬝ᵥ (c - G *ᵥ p.1)) + p.2 ⬝ᵥ (E *ᵥ p.1 - d)

theorem constrainedWLSLagrangian_apply {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] (G : Matrix n₁ n₂ ℝ) (c : n₁ → ℝ) (E : Matrix n₃ n₂ ℝ) (d : n₃ → ℝ)
    (y : n₂ → ℝ) (lam : n₃ → ℝ) :
    constrainedWLSLagrangian G c E d (y, lam) =
      (1 / 2 : ℝ) * ((c - G *ᵥ y) ⬝ᵥ (c - G *ᵥ y)) + lam ⬝ᵥ (E *ᵥ y - d) := by rfl

/-- Introducing the residual $r = c - G y$, constrained weighted least-squares KKT stationarity
with multiplier `lam` is equivalent to the $3 \times 3$ block-tridiagonal system
`tridiagMatrix 1 0 0 Gᵀ E *ᵥ Matrix.vec3 r y (-lam) = Matrix.vec3 c 0 d` (§2.1.2, lines 288–304).
-/
theorem fderiv_constrainedWLS_eq_zero_iff {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [DecidableEq n₁] (G : Matrix n₁ n₂ ℝ) (c : n₁ → ℝ) (E : Matrix n₃ n₂ ℝ)
    (d : n₃ → ℝ) (r : n₁ → ℝ) (y : n₂ → ℝ) (lam : n₃ → ℝ) :
    (r = c - G *ᵥ y ∧ fderiv ℝ (constrainedWLSLagrangian G c E d) (y, lam) = 0) ↔
      tridiagMatrix 1 0 0 Gᵀ E *ᵥ Matrix.vec3 r y (-lam) = Matrix.vec3 c 0 d := by
  have hfn : constrainedWLSLagrangian G c E d =
      fun p ↦ (1 / 2 : ℝ) * (c ⬝ᵥ c) + qpLagrangian (Gᵀ * G) (Gᵀ *ᵥ c) E d p := by
    ext ⟨y', lam'⟩
    simp only [constrainedWLSLagrangian_apply, qpLagrangian_apply, sub_dotProduct, dotProduct_sub]
    have h1 : c ⬝ᵥ (G *ᵥ y') = (Gᵀ *ᵥ c) ⬝ᵥ y' := by
      rw [← dotProduct_transpose_mulVec_comm, dotProduct_comm]
    have h2 : (G *ᵥ y') ⬝ᵥ c = (Gᵀ *ᵥ c) ⬝ᵥ y' := by rw [dotProduct_comm, h1]
    have h3 : (G *ᵥ y') ⬝ᵥ (G *ᵥ y') = y' ⬝ᵥ ((Gᵀ * G) *ᵥ y') := by
      rw [← dotProduct_transpose_mulVec_comm, mulVec_mulVec]
    rw [h1, h2, h3]; ring
  have hGGs : (Gᵀ * G).IsSymm := by
    change (Gᵀ * G)ᵀ = Gᵀ * G; rw [transpose_mul, transpose_transpose]
  rw [hfn, fderiv_const_add,
    fderiv_qpLagrangian_eq_zero_iff hGGs (Gᵀ *ᵥ c) E d y lam, tridiagMatrix_def]
  simp only [Matrix.fromBlocks3_mulVec_vec3, Matrix.fromBlocks_mulVec, transpose_transpose,
    one_mulVec, zero_mulVec, neg_zero, add_zero, zero_add, mulVec_neg, Matrix.vec3_ext_iff]
  constructor
  · rintro ⟨hr, hsys⟩
    have h1 : (Gᵀ * G) *ᵥ y + Eᵀ *ᵥ lam = Gᵀ *ᵥ c := by
      ext i; simpa using congr_fun hsys (Sum.inl i)
    have h2 : E *ᵥ y = d := by
      ext j; simpa using congr_fun hsys (Sum.inr j)
    refine ⟨by rw [hr, sub_add_cancel], ?_, h2⟩
    rw [hr, mulVec_sub, mulVec_mulVec]
    calc Gᵀ *ᵥ c - (Gᵀ * G) *ᵥ y + -(Eᵀ *ᵥ lam)
        = (Gᵀ * G) *ᵥ y + Eᵀ *ᵥ lam - (Gᵀ * G) *ᵥ y + -(Eᵀ *ᵥ lam) := by rw [← h1]
      _ = 0 := by
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
  · rintro ⟨hr, hgrad, hEy⟩
    have hr' : r = c - G *ᵥ y := eq_sub_of_add_eq hr
    refine ⟨hr', ?_⟩
    ext idx; rcases idx with i | j
    · have hi := congr_fun hgrad i
      rw [hr', mulVec_sub, mulVec_mulVec] at hi
      simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    · simp [hEy]

end Papers.arxiv_2605_14157
