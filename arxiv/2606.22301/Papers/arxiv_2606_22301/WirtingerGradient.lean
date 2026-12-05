module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22301.WirtingerCalculus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# End-to-End CMI Differentiability and Stabilized Jitter Regularization

Formalization of Section II-B1 & II-B2 (`sec:krec_review`, equations `(2)`--`(3)` and shared
controllable factor fan-out AD aggregation), Section III-A (`sec:logdet_mi`, Remark 3
`rem:cholesky` global smoothness and zero-jitter convergence), Section III-B (`sec:wirtinger`),
and Appendix B `(20)` (`eq:entropy_gradient`) of Wadayama and Na (`arXiv:2606.22301v1`), proved
under standard Lean axioms.

## Main declarations
- `differentiableAt_kBlock`, `differentiableAt_blockExtract`, `differentiableAt_condCov`,
  `differentiableAt_condDiffEntropy`, `differentiableAt_condMutualInfo`,
  `DesignParamSpace`, `designParamEquiv`,
  `differentiableAt_parametricEdgeFactorization_condMutualInfo`.
- `FactorSpec`, `FactorChainSpec`, `FactorChainSpec.eval`, `FactorChainSpec.toChain`,
  `FactorChainSpec.toParametricEdgeFactorization`, `differentiableAt_factorChainSpec_eval`,
  `differentiableAt_factorChainSpec_condMutualInfo`.
- `differentiableAt_stabilizedCondCov`, `differentiableAt_stabilizedCondMutualInfo`,
  `tendsto_stabilizedCondMutualInfo`.
- `wirtingerConjDeriv_fanOut`, `wirtingerConjDeriv_relayOutgoingFanOut`,
  `wirtingerConjDeriv_condDiffEntropy_eq_logDetHPD`,
  `wirtingerConjDeriv_condMutualInfo_eq_condDiffEntropy_sub`.

## Source correspondence
- Section II-B1 & II-B2 (`eq:edge_factor`, `eq:design_param`, shared controllable factors),
  Section III-A (`rem:cholesky`), Section III-B (`sec:wirtinger`), and Appendix B `(20)`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_22301

open TauCeti
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius InnerProductSpace Topology

section MatrixAndDAGDifferentiability

theorem differentiableAt_matrix_iff {E p q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite p] [Finite q] {M : E → Matrix p q ℂ} {θ : E} :
    DifferentiableAt ℝ M θ ↔ ∀ i j, DifferentiableAt ℝ (fun x => M x i j) θ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  have hiff :
      DifferentiableAt ℝ M θ ↔
        DifferentiableAt ℝ ((matrixCurryCLE p q).symm ∘ M) θ := by
    have h1 := ((matrixCurryCLE p q).symm.comp_differentiableAt_iff (f := M) (x := θ)).symm
    convert h1; rfl
  refine hiff.trans ⟨fun h i j => ?_, fun h => differentiableAt_pi.mpr fun u => ?_⟩
  · have hi := differentiableAt_pi.mp h (i, j)
    simpa only [Function.comp_def, matrixCurryCLE_symm_apply] using hi
  · simpa only [Function.comp_def, matrixCurryCLE_symm_apply] using h u.1 u.2

theorem differentiableAt_matrix_add {E p q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite p] [Finite q] {A B : E → Matrix p q ℂ} {θ : E}
    (hA : DifferentiableAt ℝ A θ) (hB : DifferentiableAt ℝ B θ) :
    DifferentiableAt ℝ (fun x => A x + B x) θ := by
  rw [differentiableAt_matrix_iff] at hA hB ⊢
  exact fun i j => (hA i j).add (hB i j)

theorem differentiableAt_matrix_sub {E p q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite p] [Finite q] {A B : E → Matrix p q ℂ} {θ : E}
    (hA : DifferentiableAt ℝ A θ) (hB : DifferentiableAt ℝ B θ) :
    DifferentiableAt ℝ (fun x => A x - B x) θ := by
  rw [differentiableAt_matrix_iff] at hA hB ⊢
  exact fun i j => (hA i j).sub (hB i j)

theorem differentiableAt_matrix_mul {E p r q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite p] [Fintype r] [Finite q] {A : E → Matrix p r ℂ} {B : E → Matrix r q ℂ} {θ : E}
    (hA : DifferentiableAt ℝ A θ) (hB : DifferentiableAt ℝ B θ) :
    DifferentiableAt ℝ (fun x => A x * B x) θ := by
  rw [differentiableAt_matrix_iff] at hA hB ⊢
  intro i j; simp_rw [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hA i k).mul (hB k j)

theorem differentiableAt_matrix_conjTranspose {E p q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite p] [Finite q] {A : E → Matrix p q ℂ} {θ : E}
    (hA : DifferentiableAt ℝ A θ) :
    DifferentiableAt ℝ (fun x => (A x)ᴴ) θ := by
  rw [differentiableAt_matrix_iff] at hA ⊢
  exact fun i j => Complex.conjCLE.differentiableAt.comp θ (hA j i)

theorem differentiableAt_matrix_submatrix {E p q p' q' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite p] [Finite q] [Finite p'] [Finite q']
    {A : E → Matrix p q ℂ} {θ : E} (hA : DifferentiableAt ℝ A θ)
    (f : p' → p) (g : q' → q) :
    DifferentiableAt ℝ (fun x => (A x).submatrix f g) θ := by
  rw [differentiableAt_matrix_iff] at hA ⊢
  exact fun i j => hA (f i) (g j)

theorem differentiableAt_matrix_sum {E ι p q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite p] [Finite q] (s : Finset ι) {A : ι → E → Matrix p q ℂ} {θ : E}
    (hA : ∀ k ∈ s, DifferentiableAt ℝ (A k) θ) :
    DifferentiableAt ℝ (fun x => ∑ k ∈ s, A k x) θ := by
  rw [differentiableAt_matrix_iff]
  intro i j; simp_rw [Matrix.sum_apply]
  exact DifferentiableAt.fun_sum fun k hk => (differentiableAt_matrix_iff.mp (hA k hk)) i j

theorem differentiableAt_edgeFactorChain_eval_single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℕ} {M : E → Matrix (Fin p) (Fin q) ℂ} {θ : E}
    (hM : DifferentiableAt ℝ M θ) :
    DifferentiableAt ℝ (fun x => (EdgeFactorChain.single (M x)).eval) θ := by
  simpa using hM

theorem differentiableAt_edgeFactorChain_eval_cons {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p r q : ℕ} {M : E → Matrix (Fin p) (Fin r) ℂ}
    {rest : E → EdgeFactorChain r q} {θ : E}
    (hM : DifferentiableAt ℝ M θ)
    (hrest : DifferentiableAt ℝ (fun x => (rest x).eval) θ) :
    DifferentiableAt ℝ (fun x => (EdgeFactorChain.cons (M x) (rest x)).eval) θ := by
  simpa using differentiableAt_matrix_mul hM hrest

theorem differentiableAt_relayOutgoingFactorization_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p r q : ℕ} (H : Matrix (Fin p) (Fin r) ℂ)
    {F : E → Matrix (Fin r) (Fin q) ℂ} {θ : E} (hF : DifferentiableAt ℝ F θ) :
    DifferentiableAt ℝ (fun x => (relayOutgoingFactorization H (F x)).eval) θ := by
  simp only [relayOutgoingFactorization_eval]
  exact differentiableAt_matrix_mul (differentiableAt_const H) hF

theorem differentiableAt_schurComplement {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite m] [Fintype n] [DecidableEq n]
    {S_AA : E → Matrix m m ℂ} {S_AX : E → Matrix m n ℂ} {S_XX : E → Matrix n n ℂ} {θ₀ : E}
    (hAA : DifferentiableAt ℝ S_AA θ₀) (hAX : DifferentiableAt ℝ S_AX θ₀)
    (hXX : DifferentiableAt ℝ S_XX θ₀) (hpos : (S_XX θ₀).PosDef) :
    DifferentiableAt ℝ (fun θ => Matrix.schurComplement (S_AA θ) (S_AX θ) (S_XX θ)) θ₀ := by
  simp_rw [Matrix.schurComplement_def]
  have hinv : DifferentiableAt ℝ (fun θ => (S_XX θ)⁻¹) θ₀ :=
    (differentiableAt_inv_frobenius hpos.isUnit).comp θ₀ hXX
  exact differentiableAt_matrix_sub hAA
    (differentiableAt_matrix_mul (differentiableAt_matrix_mul hAX hinv)
      (differentiableAt_matrix_conjTranspose hAX))

/-- End-to-end differentiability of every `K`-recursion block `(G θ).kBlock j k` whenever
`parents` is fixed and `rootCov`, `noiseCov`, and `edgeMat` are differentiable at `θ₀`. -/
theorem differentiableAt_kBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M K : ℕ} {d : Fin M → ℕ} (G : E → LinearGaussianDAG M K d) {θ₀ : E}
    (hpar : ∀ θ, (G θ).parents = (G θ₀).parents)
    (hroot : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      DifferentiableAt ℝ (fun θ => (G θ).rootCov r r' hr hr') θ₀)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val),
      DifferentiableAt ℝ (fun θ => (G θ).noiseCov j hj) θ₀)
    (hedge : ∀ (j i : Fin M), DifferentiableAt ℝ (fun θ => (G θ).edgeMat j i) θ₀)
    (j k : Fin M) :
    DifferentiableAt ℝ (fun θ => (G θ).kBlock j k) θ₀ := by
  have hmain : ∀ n : ℕ, ∀ a b : Fin M, max a.val b.val ≤ n →
      DifferentiableAt ℝ (fun θ => (G θ).kBlock a b) θ₀ := by
    intro n; induction n with
    | zero =>
      intro a b hab
      have ha0 : a.val = 0 := by omega
      have hb0 : b.val = 0 := by omega
      by_cases haK : a.val < K
      · have hbK : b.val < K := by omega
        simpa [LinearGaussianDAG.kBlock_root (G _) haK hbK] using hroot a b haK hbK
      · have haK' : K ≤ a.val := Nat.not_lt.mp haK
        have hab_eq : a = b := Fin.ext (ha0.trans hb0.symm)
        subst hab_eq
        have hpar_empty : (G θ₀).parents a = ∅ := by
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hi; have hlt := (G θ₀).parents_lt haK' i hi; omega
        have hfun : (fun θ => (G θ).kBlock a a) = fun θ => (G θ).noiseCov a haK' := by
          funext θ
          rw [(G θ).kBlock_self haK', hpar θ, hpar_empty]
          simp
        rw [hfun]; exact hnoise a haK'
    | succ m ih =>
      have hgt : ∀ a b : Fin M, max a.val b.val ≤ m + 1 → b.val < a.val →
          DifferentiableAt ℝ (fun θ => (G θ).kBlock a b) θ₀ := by
        intro a b hab hba
        by_cases haK : a.val < K
        · have hbK : b.val < K := lt_trans hba haK
          simpa [LinearGaussianDAG.kBlock_root (G _) haK hbK] using hroot a b haK hbK
        · have haK' : K ≤ a.val := Nat.not_lt.mp haK
          have hfun : (fun θ => (G θ).kBlock a b) =
              fun θ => ∑ i ∈ (G θ₀).parents a, (G θ).edgeMat a i * (G θ).kBlock i b := by
            funext θ; rw [(G θ).kBlock_lt haK' hba, hpar θ]
          rw [hfun]
          refine differentiableAt_matrix_sum _ fun i hi => ?_
          have hia : i.val < a.val := (G θ₀).parents_lt haK' i hi
          have hmax : max i.val b.val ≤ m := by omega
          exact differentiableAt_matrix_mul (hedge a i) (ih i b hmax)
      have heq_case : ∀ a : Fin M, a.val ≤ m + 1 →
          DifferentiableAt ℝ (fun θ => (G θ).kBlock a a) θ₀ := by
        intro a ha
        by_cases haK : a.val < K
        · simpa [LinearGaussianDAG.kBlock_root (G _) haK haK] using hroot a a haK haK
        · have haK' : K ≤ a.val := Nat.not_lt.mp haK
          have hfun : (fun θ => (G θ).kBlock a a) =
              fun θ => (∑ i ∈ (G θ₀).parents a, ∑ i' ∈ (G θ₀).parents a,
                (G θ).edgeMat a i * (G θ).kBlock i i' * ((G θ).edgeMat a i')ᴴ) +
                (G θ).noiseCov a haK' := by
            funext θ; rw [(G θ).kBlock_self haK', hpar θ]
          rw [hfun]
          refine differentiableAt_matrix_add (differentiableAt_matrix_sum _ fun i hi =>
            differentiableAt_matrix_sum _ fun i' hi' => ?_) (hnoise a haK')
          have hi_lt : i.val < a.val := (G θ₀).parents_lt haK' i hi
          have hi'_lt : i'.val < a.val := (G θ₀).parents_lt haK' i' hi'
          exact differentiableAt_matrix_mul
            (differentiableAt_matrix_mul (hedge a i) (ih i i' (by omega)))
            (differentiableAt_matrix_conjTranspose (hedge a i'))
      intro a b hab
      rcases lt_trichotomy b.val a.val with hba | heq | hab_lt
      · exact hgt a b hab hba
      · obtain rfl : a = b := Fin.ext heq.symm; exact heq_case a (by omega)
      · have hfun : (fun θ => (G θ).kBlock a b) = fun θ => ((G θ).kBlock b a)ᴴ := by
          funext θ; exact ((G θ).kBlock_conjTranspose b a).symm
        rw [hfun]
        exact differentiableAt_matrix_conjTranspose (hgt b a (by omega) hab_lt)
  exact hmain (max j.val k.val) j k le_rfl

theorem differentiableAt_blockExtract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M K : ℕ} {d : Fin M → ℕ} (G : E → LinearGaussianDAG M K d) {θ₀ : E}
    (hpar : ∀ θ, (G θ).parents = (G θ₀).parents)
    (hroot : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      DifferentiableAt ℝ (fun θ => (G θ).rootCov r r' hr hr') θ₀)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val),
      DifferentiableAt ℝ (fun θ => (G θ).noiseCov j hj) θ₀)
    (hedge : ∀ (j i : Fin M), DifferentiableAt ℝ (fun θ => (G θ).edgeMat j i) θ₀)
    {α β : Type*} [Finite α] [Finite β] (eA : α → Fin M) (eB : β → Fin M) :
    DifferentiableAt ℝ (fun θ => (G θ).blockExtract eA eB) θ₀ := by
  have hfun : (fun θ => (G θ).blockExtract eA eB) =
      fun θ => Matrix.of fun u v => (G θ).kBlock (eA u.1) (eB v.1) u.2 v.2 := by
    funext θ; ext u v; exact (G θ).blockExtract_apply eA eB u v
  rw [hfun, differentiableAt_matrix_iff]
  intro ⟨a, i⟩ ⟨b, j⟩
  exact (differentiableAt_matrix_iff.mp
    (differentiableAt_kBlock G hpar hroot hnoise hedge (eA a) (eB b))) i j

theorem differentiableAt_condCov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M K : ℕ} {d : Fin M → ℕ} (G : E → LinearGaussianDAG M K d) {θ₀ : E}
    (hpar : ∀ θ, (G θ).parents = (G θ₀).parents)
    (hroot : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      DifferentiableAt ℝ (fun θ => (G θ).rootCov r r' hr hr') θ₀)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val),
      DifferentiableAt ℝ (fun θ => (G θ).noiseCov j hj) θ₀)
    (hedge : ∀ (j i : Fin M), DifferentiableAt ℝ (fun θ => (G θ).edgeMat j i) θ₀)
    {α ξ : Type*} [Finite α] [Fintype ξ] [DecidableEq ξ] {eA : α → Fin M} {eX : ξ → Fin M}
    (hAX : ((G θ₀).blockExtract (Sum.elim eA eX) (Sum.elim eA eX)).PosDef) :
    DifferentiableAt ℝ (fun θ => (G θ).condCov eA eX) θ₀ := by
  have hfun : (fun θ => (G θ).condCov eA eX) = fun θ =>
      Matrix.schurComplement ((G θ).blockExtract eA eA)
        ((G θ).blockExtract eA eX) ((G θ).blockExtract eX eX) := by
    funext θ; exact (G θ).condCov_eq_schurComplement eA eX
  rw [hfun]
  have hXX_pd : ((G θ₀).blockExtract eX eX).PosDef := by
    let eIdx : (Σ x : ξ, Fin (d (eX x))) →
        (Σ u : α ⊕ ξ, Fin (d (Sum.elim eA eX u))) := fun u => ⟨Sum.inr u.1, u.2⟩
    have hsub : (G θ₀).blockExtract eX eX =
        ((G θ₀).blockExtract (Sum.elim eA eX) (Sum.elim eA eX)).submatrix eIdx eIdx := by
      ext ⟨x, i⟩ ⟨y, j⟩
      simp only [Matrix.submatrix_apply, LinearGaussianDAG.blockExtract_apply, eIdx, Sum.elim_inr]
    rw [hsub]
    refine hAX.submatrix fun ⟨x, i⟩ ⟨y, j⟩ h => ?_
    have h1 := Sum.inr.inj (congrArg Sigma.fst h); subst h1; cases h; rfl
  exact differentiableAt_schurComplement
    (differentiableAt_blockExtract G hpar hroot hnoise hedge eA eA)
    (differentiableAt_blockExtract G hpar hroot hnoise hedge eA eX)
    (differentiableAt_blockExtract G hpar hroot hnoise hedge eX eX) hXX_pd

private theorem blockExtract_ac_posDef_local {M K : ℕ} {d : Fin M → ℕ}
    (G : LinearGaussianDAG M K d) {α β γ : Type*}
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    (G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).PosDef := by
  let eIdx : (Σ u : α ⊕ γ, Fin (d (Sum.elim eA eC u))) →
      (Σ v : α ⊕ (β ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) v))) := fun
    | ⟨Sum.inl a, i⟩ => ⟨Sum.inl a, i⟩
    | ⟨Sum.inr c, i⟩ => ⟨Sum.inr (Sum.inr c), i⟩
  have hsub : G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC) =
      (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
        (Sum.elim eA (Sum.elim eB eC))).submatrix eIdx eIdx := by
    ext ⟨a | c, i⟩ ⟨a' | c', j⟩ <;> simp [LinearGaussianDAG.blockExtract_apply, eIdx]
  rw [hsub]
  refine hABC.submatrix fun u v huv => ?_
  rcases u with ⟨a | c, i⟩ <;> rcases v with ⟨a' | c', j⟩ <;>
    dsimp [eIdx] at huv <;> cases huv <;> rfl

theorem differentiableAt_condDiffEntropy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M K : ℕ} {d : Fin M → ℕ} (G : E → LinearGaussianDAG M K d) {θ₀ : E}
    (hpar : ∀ θ, (G θ).parents = (G θ₀).parents)
    (hroot : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      DifferentiableAt ℝ (fun θ => (G θ).rootCov r r' hr hr') θ₀)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val),
      DifferentiableAt ℝ (fun θ => (G θ).noiseCov j hj) θ₀)
    (hedge : ∀ (j i : Fin M), DifferentiableAt ℝ (fun θ => (G θ).edgeMat j i) θ₀)
    {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {eA : α → Fin M} {eC : γ → Fin M}
    (hAC : ((G θ₀).blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).PosDef) :
    DifferentiableAt ℝ (fun θ => (G θ).condDiffEntropy eA eC) θ₀ := by
  have hfun : (fun θ => (G θ).condDiffEntropy eA eC) =
      fun θ => logDetHPD ((G θ).condCov eA eC) +
        (Fintype.card (Σ a : α, Fin (d (eA a))) : ℝ) * Real.log (Real.pi * Real.exp 1) := by
    funext θ; exact (G θ).condDiffEntropy_def eA eC
  rw [hfun]
  exact ((differentiableAt_logDetHPD ((G θ₀).condCov_posDef hAC)).comp θ₀
    (differentiableAt_condCov G hpar hroot hnoise hedge hAC)).add_const _

/-- End-to-end differentiability of `I(V_A; V_B | V_C)` on the positive-definite domain of
Proposition 1 (Section III-B). -/
theorem differentiableAt_condMutualInfo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M K : ℕ} {d : Fin M → ℕ} (G : E → LinearGaussianDAG M K d) {θ₀ : E}
    (hpar : ∀ θ, (G θ).parents = (G θ₀).parents)
    (hroot : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      DifferentiableAt ℝ (fun θ => (G θ).rootCov r r' hr hr') θ₀)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val),
      DifferentiableAt ℝ (fun θ => (G θ).noiseCov j hj) θ₀)
    (hedge : ∀ (j i : Fin M), DifferentiableAt ℝ (fun θ => (G θ).edgeMat j i) θ₀)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : ((G θ₀).blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    DifferentiableAt ℝ (fun θ => (G θ).condMutualInfo eA eB eC) θ₀ := by
  have hfun : (fun θ => (G θ).condMutualInfo eA eB eC) =
      fun θ => logDetHPD ((G θ).condCov eA eC) -
        logDetHPD ((G θ).condCov eA (Sum.elim eB eC)) := by
    funext θ; exact (G θ).condMutualInfo_def eA eB eC
  rw [hfun]
  have hAC : ((G θ₀).blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).PosDef :=
    blockExtract_ac_posDef_local (G θ₀) hABC
  exact ((differentiableAt_logDetHPD ((G θ₀).condCov_posDef hAC)).comp θ₀
    (differentiableAt_condCov G hpar hroot hnoise hedge hAC)).sub
    ((differentiableAt_logDetHPD ((G θ₀).condCov_posDef hABC)).comp θ₀
      (differentiableAt_condCov G hpar hroot hnoise hedge hABC))

/-- Hilbert `L²` parameter space `PiLp 2` over heterogeneous complex design matrices
`Θ_k ∈ ℂ^{rowDim k × colDim k}` (`eq:design_param`). -/
abbrev DesignParamSpace {ι : Type*} (rowDim colDim : ι → ℕ) :=
  PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)

/-- Canonical `ℝ`-linear homeomorphism between `DesignParamSpace` (`PiLp 2`) and
`DesignParams`. -/
noncomputable def designParamEquiv {ι : Type*} (rowDim colDim : ι → ℕ) :
    DesignParamSpace rowDim colDim ≃L[ℝ] DesignParams rowDim colDim :=
  PiLp.continuousLinearEquiv 2 ℝ (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)

/-- End-to-end CMI differentiability along a `ParametricEdgeFactorization` on
`DesignParamSpace rowDim colDim`. -/
theorem differentiableAt_parametricEdgeFactorization_condMutualInfo {M K : ℕ} {d : Fin M → ℕ}
    {G : LinearGaussianDAG M K d} {ι : Type*} [Finite ι] {rowDim colDim : ι → ℕ}
    (P : ParametricEdgeFactorization G rowDim colDim) {Θ₀ : DesignParamSpace rowDim colDim}
    (hedge : ∀ j i : Fin M, DifferentiableAt ℝ
      (fun Θ : DesignParamSpace rowDim colDim =>
        (P.factors j i (designParamEquiv rowDim colDim Θ)).eval) Θ₀)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : ((P.dagAt (designParamEquiv rowDim colDim Θ₀)).blockExtract
        (Sum.elim eA (Sum.elim eB eC)) (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    DifferentiableAt ℝ
      (fun Θ : DesignParamSpace rowDim colDim =>
        (P.dagAt (designParamEquiv rowDim colDim Θ)).condMutualInfo eA eB eC) Θ₀ := by
  have := Fintype.ofFinite ι
  convert differentiableAt_condMutualInfo (fun Θ => P.dagAt (designParamEquiv rowDim colDim Θ))
    (fun Θ => by simp only [ParametricEdgeFactorization.dagAt_parents])
    (fun r r' hr hr' => by
      simp only [ParametricEdgeFactorization.dagAt_rootCov]; exact differentiableAt_const _)
    (fun j hj => by
      simp only [ParametricEdgeFactorization.dagAt_noiseCov]; exact differentiableAt_const _)
    (fun j i => by
      simp only [ParametricEdgeFactorization.dagAt_edgeMat]; convert hedge j i; rfl)
    hABC; rfl

end MatrixAndDAGDifferentiability

section FactorSpecifications

/-- Single factor specification in an edge factorization `(2)`--`(3)`: either a fixed constant
matrix `C ∈ ℂ^{p × q}` or a controllable design parameter leaf `Θ_k` (`k : ι`). -/
inductive FactorSpec.{u} {ι : Type u} (rowDim colDim : ι → ℕ) : ℕ → ℕ → Type u
  /-- Fixed constant matrix factor `C ∈ ℂ^{p × q}`. -/
  | const {p q : ℕ} (C : Matrix (Fin p) (Fin q) ℂ) : FactorSpec rowDim colDim p q
  /-- Controllable parameter matrix `Θ_k ∈ ℂ^{rowDim k × colDim k}`. -/
  | param (k : ι) : FactorSpec rowDim colDim (rowDim k) (colDim k)

/-- Multiplicative factor chain specification `A_{ji}^{(1)} ⋯ A_{ji}^{(L_{ji})}` (`L_{ji} ≥ 1`)
with each factor tagged as either `const` or `param k` (Section II-B1, `(2)`--`(3)`). -/
inductive FactorChainSpec.{u} {ι : Type u} (rowDim colDim : ι → ℕ) : ℕ → ℕ → Type u
  /-- Single-factor chain specification (`L = 1`). -/
  | single {p q : ℕ} (f : FactorSpec rowDim colDim p q) : FactorChainSpec rowDim colDim p q
  /-- Prepending a factor specification `f` to a chain specification `rest`. -/
  | cons {p r q : ℕ} (f : FactorSpec rowDim colDim p r)
      (rest : FactorChainSpec rowDim colDim r q) : FactorChainSpec rowDim colDim p q

namespace FactorSpec

/-- Evaluates a single `FactorSpec` at design parameter `Θ : DesignParams rowDim colDim`. -/
def eval {ι : Type*} {rowDim colDim : ι → ℕ} :
    {p q : ℕ} → FactorSpec rowDim colDim p q → DesignParams rowDim colDim →
      Matrix (Fin p) (Fin q) ℂ
  | _, _, const C, _ => C
  | _, _, param k, Θ => Θ k

@[simp] theorem eval_const {ι : Type*} {rowDim colDim : ι → ℕ} {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℂ) (Θ : DesignParams rowDim colDim) :
    (const (rowDim := rowDim) (colDim := colDim) C).eval Θ = C := (rfl)

@[simp] theorem eval_param {ι : Type*} {rowDim colDim : ι → ℕ} (k : ι)
    (Θ : DesignParams rowDim colDim) :
    (param (rowDim := rowDim) (colDim := colDim) k).eval Θ = Θ k := (rfl)

end FactorSpec

namespace FactorChainSpec

/-- Evaluates the ordered matrix product of a `FactorChainSpec` at `Θ`. -/
def eval {ι : Type*} {rowDim colDim : ι → ℕ} :
    {p q : ℕ} → FactorChainSpec rowDim colDim p q → DesignParams rowDim colDim →
      Matrix (Fin p) (Fin q) ℂ
  | _, _, single f, Θ => f.eval Θ
  | _, _, cons f rest, Θ => f.eval Θ * rest.eval Θ

/-- Compiles a `FactorChainSpec` at `Θ` into a concrete `EdgeFactorChain`. -/
def toChain {ι : Type*} {rowDim colDim : ι → ℕ} :
    {p q : ℕ} → FactorChainSpec rowDim colDim p q → DesignParams rowDim colDim →
      EdgeFactorChain p q
  | _, _, single f, Θ => EdgeFactorChain.single (f.eval Θ)
  | _, _, cons f rest, Θ => EdgeFactorChain.cons (f.eval Θ) (rest.toChain Θ)

@[simp] theorem eval_single {ι : Type*} {rowDim colDim : ι → ℕ} {p q : ℕ}
    (f : FactorSpec rowDim colDim p q) (Θ : DesignParams rowDim colDim) :
    (single f).eval Θ = f.eval Θ := (rfl)

@[simp] theorem eval_cons {ι : Type*} {rowDim colDim : ι → ℕ} {p r q : ℕ}
    (f : FactorSpec rowDim colDim p r) (rest : FactorChainSpec rowDim colDim r q)
    (Θ : DesignParams rowDim colDim) :
    (cons f rest).eval Θ = f.eval Θ * rest.eval Θ := (rfl)

@[simp] theorem toChain_eval {ι : Type*} {rowDim colDim : ι → ℕ} :
    ∀ {p q : ℕ} (spec : FactorChainSpec rowDim colDim p q) (Θ : DesignParams rowDim colDim),
      (spec.toChain Θ).eval = spec.eval Θ
  | _, _, single f, Θ => EdgeFactorChain.eval_single (f.eval Θ)
  | _, _, cons f rest, Θ => by
    rw [toChain, EdgeFactorChain.eval_cons, toChain_eval rest Θ, eval_cons]

/-- Builds a `ParametricEdgeFactorization` directly from per-edge `FactorChainSpec`s. -/
def toParametricEdgeFactorization {M K : ℕ} {d : Fin M → ℕ}
    (G : LinearGaussianDAG M K d) {ι : Type*} {rowDim colDim : ι → ℕ}
    (specs : ∀ j i : Fin M, FactorChainSpec rowDim colDim (d j) (d i))
    (specs_zero : ∀ {j i : Fin M} (Θ : DesignParams rowDim colDim),
      i ∉ G.parents j → (specs j i).eval Θ = 0)
    (nominal : DesignParams rowDim colDim)
    (eval_nominal : ∀ j i : Fin M, (specs j i).eval nominal = G.edgeMat j i) :
    ParametricEdgeFactorization G rowDim colDim where
  factors j i Θ := (specs j i).toChain Θ
  eval_zero_of_not_mem Θ hij := by rw [toChain_eval]; exact specs_zero Θ hij
  nominal := nominal
  eval_nominal j i := by rw [toChain_eval]; exact eval_nominal j i

@[simp] theorem toParametricEdgeFactorization_factors {M K : ℕ} {d : Fin M → ℕ}
    (G : LinearGaussianDAG M K d) {ι : Type*} {rowDim colDim : ι → ℕ}
    (specs : ∀ j i : Fin M, FactorChainSpec rowDim colDim (d j) (d i))
    (specs_zero : ∀ {j i : Fin M} (Θ : DesignParams rowDim colDim),
      i ∉ G.parents j → (specs j i).eval Θ = 0)
    (nominal : DesignParams rowDim colDim)
    (eval_nominal : ∀ j i : Fin M, (specs j i).eval nominal = G.edgeMat j i)
    (j i : Fin M) (Θ : DesignParams rowDim colDim) :
    (toParametricEdgeFactorization G specs specs_zero nominal eval_nominal).factors j i Θ =
      (specs j i).toChain Θ := (rfl)

end FactorChainSpec

theorem differentiableAt_factorSpec_eval {ι : Type*} [Finite ι] {rowDim colDim : ι → ℕ} :
    ∀ {p q : ℕ} (f : FactorSpec rowDim colDim p q) (Θ₀ : DesignParamSpace rowDim colDim),
      DifferentiableAt ℝ
        (fun Θ : DesignParamSpace rowDim colDim =>
          f.eval (designParamEquiv rowDim colDim Θ)) Θ₀
  | _, _, FactorSpec.const C, _ => differentiableAt_const C
  | _, _, FactorSpec.param k, Θ₀ => by
    have := Fintype.ofFinite ι
    exact ((ContinuousLinearMap.proj k).comp
      (designParamEquiv rowDim colDim).toContinuousLinearMap).differentiableAt

/-- Automatic differentiability of any `FactorChainSpec.eval` on `DesignParamSpace` without
any external edge-differentiability hypothesis. -/
theorem differentiableAt_factorChainSpec_eval {ι : Type*} [Finite ι] {rowDim colDim : ι → ℕ} :
    ∀ {p q : ℕ} (spec : FactorChainSpec rowDim colDim p q)
      (Θ₀ : DesignParamSpace rowDim colDim),
      DifferentiableAt ℝ
        (fun Θ : DesignParamSpace rowDim colDim =>
          spec.eval (designParamEquiv rowDim colDim Θ)) Θ₀
  | _, _, FactorChainSpec.single f, Θ₀ => differentiableAt_factorSpec_eval f Θ₀
  | _, _, FactorChainSpec.cons f rest, Θ₀ => by
    have := Fintype.ofFinite ι
    exact differentiableAt_matrix_mul (differentiableAt_factorSpec_eval f Θ₀)
      (differentiableAt_factorChainSpec_eval rest Θ₀)

/-- End-to-end differentiability of `I(V_A; V_B | V_C)` on `DesignParamSpace` for any structured
`FactorChainSpec` edge parameterization, with no external `hedge` hypothesis (`sec02_prelim.tex`,
`sec03_cmi.tex`). -/
theorem differentiableAt_factorChainSpec_condMutualInfo {M K : ℕ} {d : Fin M → ℕ}
    {G : LinearGaussianDAG M K d} {ι : Type*} [Finite ι] {rowDim colDim : ι → ℕ}
    (specs : ∀ j i : Fin M, FactorChainSpec rowDim colDim (d j) (d i))
    (specs_zero : ∀ {j i : Fin M} (Θ : DesignParams rowDim colDim),
      i ∉ G.parents j → (specs j i).eval Θ = 0)
    (nominal : DesignParams rowDim colDim)
    (eval_nominal : ∀ j i : Fin M, (specs j i).eval nominal = G.edgeMat j i)
    {Θ₀ : DesignParamSpace rowDim colDim}
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC :
      (((FactorChainSpec.toParametricEdgeFactorization G specs specs_zero
          nominal eval_nominal).dagAt
          (designParamEquiv rowDim colDim Θ₀)).blockExtract
        (Sum.elim eA (Sum.elim eB eC)) (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    DifferentiableAt ℝ
      (fun Θ : DesignParamSpace rowDim colDim =>
        ((FactorChainSpec.toParametricEdgeFactorization G specs specs_zero nominal
            eval_nominal).dagAt
          (designParamEquiv rowDim colDim Θ)).condMutualInfo eA eB eC) Θ₀ := by
  refine differentiableAt_parametricEdgeFactorization_condMutualInfo
    (FactorChainSpec.toParametricEdgeFactorization G specs specs_zero nominal eval_nominal)
    (fun j i => ?_) hABC
  simp only [FactorChainSpec.toParametricEdgeFactorization_factors, FactorChainSpec.toChain_eval]
  exact differentiableAt_factorChainSpec_eval (specs j i) Θ₀

end FactorSpecifications

section StabilizedRegularization

private theorem differentiableAt_symmetrizeMat {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite n] {S : E → Matrix n n ℂ} {θ₀ : E}
    (hS : DifferentiableAt ℝ S θ₀) :
    DifferentiableAt ℝ (fun θ => symmetrizeMat (S θ)) θ₀ := by
  have hfun : (fun θ => symmetrizeMat (S θ)) =
      fun θ => (1 / 2 : ℝ) • (S θ + (S θ)ᴴ) := by
    funext θ; ext i j
    rw [symmetrizeMat_def]
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul]
    push_cast; rfl
  rw [hfun]
  have hadd := differentiableAt_matrix_add hS (differentiableAt_matrix_conjTranspose hS)
  rw [differentiableAt_matrix_iff] at hadd ⊢
  intro i j; exact (hadd i j).const_smul (1 / 2 : ℝ)

private theorem differentiableAt_jitterRegularize {E n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite n] [DecidableEq n] (ε : ℝ)
    {S : E → Matrix n n ℂ} {θ₀ : E} (hS : DifferentiableAt ℝ S θ₀) :
    DifferentiableAt ℝ (fun θ => jitterRegularize ε (S θ)) θ₀ := by
  simp_rw [jitterRegularize_def]
  exact differentiableAt_matrix_add (differentiableAt_symmetrizeMat hS) (differentiableAt_const _)

/-- Global differentiability of the two-point jitter-regularized conditional covariance
`stabilizedCondCov ε₁ ε₂ S_AA S_AX S_XX` whenever `ε₁ > 0` and `S_XX θ₀` is positive
semidefinite (`sec03_cmi.tex:236-238`, Remark 3). -/
theorem differentiableAt_stabilizedCondCov {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (ε₂ : ℝ)
    {S_AA : E → Matrix m m ℂ} {S_AX : E → Matrix m n ℂ} {S_XX : E → Matrix n n ℂ} {θ₀ : E}
    (hAA : DifferentiableAt ℝ S_AA θ₀) (hAX : DifferentiableAt ℝ S_AX θ₀)
    (hXX : DifferentiableAt ℝ S_XX θ₀) (hXX_psd : (S_XX θ₀).PosSemidef) :
    DifferentiableAt ℝ (fun θ => stabilizedCondCov ε₁ ε₂ (S_AA θ) (S_AX θ) (S_XX θ)) θ₀ := by
  simp_rw [stabilizedCondCov_def]
  exact differentiableAt_jitterRegularize ε₂
    (differentiableAt_schurComplement hAA hAX (differentiableAt_jitterRegularize ε₁ hXX)
      (jitterRegularize_posDef_of_posSemidef hXX_psd hε₁))

private theorem blockExtract_posSemidef_local {M K : ℕ} {d : Fin M → ℕ}
    (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {ξ : Type*} (eX : ξ → Fin M) :
    (G.blockExtract eX eX).PosSemidef := by
  have hglob : G.globalCov.PosSemidef :=
    G.globalCov_posSemidef (G.globalNoiseCov_posSemidef_of_blocks hroot hnoise)
  have hsub : G.blockExtract eX eX =
      G.globalCov.submatrix (fun u : Σ x : ξ, Fin (d (eX x)) => ⟨eX u.1, u.2⟩)
        (fun u : Σ x : ξ, Fin (d (eX x)) => ⟨eX u.1, u.2⟩) := by
    ext u v; rw [G.blockExtract_apply, Matrix.submatrix_apply, G.globalCov_apply]
  rw [hsub]
  exact hglob.submatrix (fun u : Σ x : ξ, Fin (d (eX x)) => ⟨eX u.1, u.2⟩)

private theorem blockExtract_fromBlocks_posSemidef_local {M K : ℕ} {d : Fin M → ℕ}
    (G : LinearGaussianDAG M K d)
    (hroot : G.stackedRootCov.PosSemidef)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val), (G.noiseCov j hj).PosSemidef)
    {α ξ : Type*} (eA : α → Fin M) (eX : ξ → Fin M) :
    (Matrix.fromBlocks (G.blockExtract eA eA) (G.blockExtract eA eX)
      (G.blockExtract eA eX)ᴴ (G.blockExtract eX eX)).PosSemidef := by
  rw [G.blockExtract_conjTranspose eA eX, ← G.blockExtract_sum_eq_fromBlocks eA eX]
  exact (blockExtract_posSemidef_local G hroot hnoise (Sum.elim eA eX)).submatrix _

/-- Global differentiability of the two-point jitter-regularized CMI surrogate
`I_{ε₁,ε₂}(V_A; V_B | V_C)` across the entire positive-semidefinite feasible set (`ε₁, ε₂ > 0`),
with no `PosDef` requirement (`sec03_cmi.tex:236-238`, Remark 3). -/
theorem differentiableAt_stabilizedCondMutualInfo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M K : ℕ} {d : Fin M → ℕ} (G : E → LinearGaussianDAG M K d) {θ₀ : E}
    (hpar : ∀ θ, (G θ).parents = (G θ₀).parents)
    (hroot : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      DifferentiableAt ℝ (fun θ => (G θ).rootCov r r' hr hr') θ₀)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val),
      DifferentiableAt ℝ (fun θ => (G θ).noiseCov j hj) θ₀)
    (hedge : ∀ (j i : Fin M), DifferentiableAt ℝ (fun θ => (G θ).edgeMat j i) θ₀)
    (hroot_psd : (G θ₀).stackedRootCov.PosSemidef)
    (hnoise_psd : ∀ (j : Fin M) (hj : K ≤ j.val), ((G θ₀).noiseCov j hj).PosSemidef)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M) :
    DifferentiableAt ℝ (fun θ => (G θ).stabilizedCondMutualInfo ε₁ ε₂ eA eB eC) θ₀ := by
  have hfun : (fun θ => (G θ).stabilizedCondMutualInfo ε₁ ε₂ eA eB eC) =
      fun θ =>
        logDetHPD (stabilizedCondCov ε₁ ε₂
          ((G θ).blockExtract eA eA) ((G θ).blockExtract eA eC) ((G θ).blockExtract eC eC)) -
        logDetHPD (stabilizedCondCov ε₁ ε₂
          ((G θ).blockExtract eA eA) ((G θ).blockExtract eA (Sum.elim eB eC))
          ((G θ).blockExtract (Sum.elim eB eC) (Sum.elim eB eC))) := by
    funext θ; exact (G θ).stabilizedCondMutualInfo_def ε₁ ε₂ eA eB eC
  rw [hfun]
  have hAC_pd : (stabilizedCondCov ε₁ ε₂ ((G θ₀).blockExtract eA eA)
      ((G θ₀).blockExtract eA eC) ((G θ₀).blockExtract eC eC)).PosDef :=
    stabilizedCondCov_posDef_of_posSemidef
      (blockExtract_fromBlocks_posSemidef_local (G θ₀) hroot_psd hnoise_psd eA eC) hε₁ hε₂
  have hABC_pd : (stabilizedCondCov ε₁ ε₂ ((G θ₀).blockExtract eA eA)
      ((G θ₀).blockExtract eA (Sum.elim eB eC))
      ((G θ₀).blockExtract (Sum.elim eB eC) (Sum.elim eB eC))).PosDef :=
    stabilizedCondCov_posDef_of_posSemidef
      (blockExtract_fromBlocks_posSemidef_local (G θ₀) hroot_psd hnoise_psd eA
        (Sum.elim eB eC)) hε₁ hε₂
  have hC_psd : ((G θ₀).blockExtract eC eC).PosSemidef :=
    blockExtract_posSemidef_local (G θ₀) hroot_psd hnoise_psd eC
  have hBC_psd : ((G θ₀).blockExtract (Sum.elim eB eC) (Sum.elim eB eC)).PosSemidef :=
    blockExtract_posSemidef_local (G θ₀) hroot_psd hnoise_psd (Sum.elim eB eC)
  have hdiff1 := (differentiableAt_logDetHPD hAC_pd).comp θ₀
    (differentiableAt_stabilizedCondCov hε₁ ε₂
      (differentiableAt_blockExtract G hpar hroot hnoise hedge eA eA)
      (differentiableAt_blockExtract G hpar hroot hnoise hedge eA eC)
      (differentiableAt_blockExtract G hpar hroot hnoise hedge eC eC) hC_psd)
  have hdiff2 := (differentiableAt_logDetHPD hABC_pd).comp θ₀
    (differentiableAt_stabilizedCondCov hε₁ ε₂
      (differentiableAt_blockExtract G hpar hroot hnoise hedge eA eA)
      (differentiableAt_blockExtract G hpar hroot hnoise hedge eA (Sum.elim eB eC))
      (differentiableAt_blockExtract G hpar hroot hnoise hedge (Sum.elim eB eC) (Sum.elim eB eC))
      hBC_psd)
  exact hdiff1.sub hdiff2

private theorem continuous_matrix_inv_at_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) :
    ContinuousAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) A :=
  (differentiableAt_inv_frobenius hA).continuousAt

private theorem continuousAt_logDetHPD {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.PosDef) :
    ContinuousAt (logDetHPD : Matrix n n ℂ → ℝ) S :=
  (differentiableAt_logDetHPD hS).continuousAt

private theorem tendsto_stabilizedCondCov_zero {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {S_AA : Matrix m m ℂ} {S_AX : Matrix m n ℂ} {S_XX : Matrix n n ℂ}
    (hAA : S_AA.IsHermitian) (hXX : S_XX.PosDef) :
    Filter.Tendsto (fun p : ℝ × ℝ => stabilizedCondCov p.1 p.2 S_AA S_AX S_XX)
      (nhds (0, 0)) (nhds (Matrix.schurComplement S_AA S_AX S_XX)) := by
  have := Fintype.ofFinite m
  have hjit1 : Filter.Tendsto (fun p : ℝ × ℝ => jitterRegularize p.1 S_XX)
      (nhds (0, 0)) (nhds S_XX) := by
    have hfun : (fun p : ℝ × ℝ => jitterRegularize p.1 S_XX) =
        fun p : ℝ × ℝ => S_XX + (p.1 : ℂ) • (1 : Matrix n n ℂ) := by
      funext p; rw [jitterRegularize_def, symmetrizeMat_eq_of_isHermitian hXX.isHermitian]
    rw [hfun]
    have hcont : Continuous (fun p : ℝ × ℝ => S_XX + (p.1 : ℂ) • (1 : Matrix n n ℂ)) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)
    have ht := hcont.continuousAt.tendsto (x := ((0 : ℝ), (0 : ℝ)))
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using ht
  have hinv : Filter.Tendsto (fun p : ℝ × ℝ => (jitterRegularize p.1 S_XX)⁻¹)
      (nhds (0, 0)) (nhds S_XX⁻¹) :=
    (continuous_matrix_inv_at_isUnit hXX.isUnit).tendsto.comp hjit1
  have hschur : Filter.Tendsto
      (fun p : ℝ × ℝ => Matrix.schurComplement S_AA S_AX (jitterRegularize p.1 S_XX))
      (nhds (0, 0)) (nhds (Matrix.schurComplement S_AA S_AX S_XX)) := by
    simp_rw [Matrix.schurComplement_def]
    have hmul_cont : Continuous (fun X : Matrix n n ℂ => S_AX * X * S_AXᴴ) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hmul := hmul_cont.continuousAt.tendsto.comp hinv
    exact tendsto_const_nhds.sub hmul
  have hfun : (fun p : ℝ × ℝ => stabilizedCondCov p.1 p.2 S_AA S_AX S_XX) =
      fun p : ℝ × ℝ =>
        (1 / 2 : ℂ) • (Matrix.schurComplement S_AA S_AX (jitterRegularize p.1 S_XX) +
          (Matrix.schurComplement S_AA S_AX (jitterRegularize p.1 S_XX))ᴴ) +
        (p.2 : ℂ) • (1 : Matrix m m ℂ) := by
    funext p; rw [stabilizedCondCov_def, jitterRegularize_def, symmetrizeMat_def]
  rw [hfun]
  have hsym : Filter.Tendsto
      (fun p : ℝ × ℝ =>
        (1 / 2 : ℂ) • (Matrix.schurComplement S_AA S_AX (jitterRegularize p.1 S_XX) +
          (Matrix.schurComplement S_AA S_AX (jitterRegularize p.1 S_XX))ᴴ))
      (nhds (0, 0)) (nhds (Matrix.schurComplement S_AA S_AX S_XX)) := by
    have hcont : Continuous (fun M : Matrix m m ℂ => (1 / 2 : ℂ) • (M + Mᴴ)) :=
      (continuous_id.add (Continuous.matrix_conjTranspose continuous_id)).const_smul (1 / 2 : ℂ)
    have h1 := hcont.continuousAt.tendsto.comp hschur
    have h2 : (1 / 2 : ℂ) • (Matrix.schurComplement S_AA S_AX S_XX +
        (Matrix.schurComplement S_AA S_AX S_XX)ᴴ) = Matrix.schurComplement S_AA S_AX S_XX := by
      have hsch := Matrix.isHermitian_schurComplement hAA S_AX hXX.isHermitian
      rw [← symmetrizeMat_def, symmetrizeMat_eq_of_isHermitian hsch]
    rwa [h2] at h1
  have hsmul : Filter.Tendsto (fun p : ℝ × ℝ => (p.2 : ℂ) • (1 : Matrix m m ℂ))
      (nhds (0, 0)) (nhds 0) := by
    have hcont : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) • (1 : Matrix m m ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_snd).smul continuous_const
    have ht := hcont.continuousAt.tendsto (x := ((0 : ℝ), (0 : ℝ)))
    simpa only [Complex.ofReal_zero, zero_smul] using ht
  simpa only [add_zero] using hsym.add hsmul

/-- Zero-jitter convergence (`(ε₁, ε₂) → (0, 0)`): on the positive-definite domain
`Σ_{ABC,ABC} ≻ 0`, the stabilized surrogate `G.stabilizedCondMutualInfo ε₁ ε₂ eA eB eC` converges
to the exact conditional mutual information `G.condMutualInfo eA eB eC` (Remark 3). -/
theorem tendsto_stabilizedCondMutualInfo {M K : ℕ} {d : Fin M → ℕ}
    (G : LinearGaussianDAG M K d) {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    Filter.Tendsto (fun p : ℝ × ℝ => G.stabilizedCondMutualInfo p.1 p.2 eA eB eC)
      (nhdsWithin (0, 0) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
      (nhds (G.condMutualInfo eA eB eC)) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hfun : (fun p : ℝ × ℝ => G.stabilizedCondMutualInfo p.1 p.2 eA eB eC) =
      fun p : ℝ × ℝ =>
        logDetHPD (stabilizedCondCov p.1 p.2
          (G.blockExtract eA eA) (G.blockExtract eA eC) (G.blockExtract eC eC)) -
        logDetHPD (stabilizedCondCov p.1 p.2
          (G.blockExtract eA eA) (G.blockExtract eA (Sum.elim eB eC))
          (G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC))) := by
    funext p; exact G.stabilizedCondMutualInfo_def p.1 p.2 eA eB eC
  rw [hfun, G.condMutualInfo_def]
  have hAC : (G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).PosDef :=
    blockExtract_ac_posDef_local G hABC
  have hAA_herm : (G.blockExtract eA eA).IsHermitian := by
    rw [Matrix.IsHermitian, G.blockExtract_conjTranspose]
  have hCC_pd : (G.blockExtract eC eC).PosDef := by
    let eIdx : (Σ c : γ, Fin (d (eC c))) →
        (Σ u : α ⊕ γ, Fin (d (Sum.elim eA eC u))) := fun u => ⟨Sum.inr u.1, u.2⟩
    have hsub : G.blockExtract eC eC =
        (G.blockExtract (Sum.elim eA eC) (Sum.elim eA eC)).submatrix eIdx eIdx := by
      ext ⟨c, i⟩ ⟨c', j⟩; simp [LinearGaussianDAG.blockExtract_apply, eIdx]
    rw [hsub]
    refine hAC.submatrix fun ⟨c, i⟩ ⟨c', j⟩ h => ?_
    have h1 := Sum.inr.inj (congrArg Sigma.fst h); subst h1; cases h; rfl
  have hBC_pd : (G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC)).PosDef := by
    let eIdx : (Σ u : β ⊕ γ, Fin (d (Sum.elim eB eC u))) →
        (Σ v : α ⊕ (β ⊕ γ), Fin (d (Sum.elim eA (Sum.elim eB eC) v))) :=
      fun u => ⟨Sum.inr u.1, u.2⟩
    have hsub : G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC) =
        (G.blockExtract (Sum.elim eA (Sum.elim eB eC))
          (Sum.elim eA (Sum.elim eB eC))).submatrix eIdx eIdx := by
      ext ⟨u, i⟩ ⟨v, j⟩; simp [LinearGaussianDAG.blockExtract_apply, eIdx]
    rw [hsub]
    refine hABC.submatrix fun ⟨u, i⟩ ⟨v, j⟩ h => ?_
    have h1 := Sum.inr.inj (congrArg Sigma.fst h); subst h1; cases h; rfl
  have ht1 : Filter.Tendsto (fun p : ℝ × ℝ => stabilizedCondCov p.1 p.2
      (G.blockExtract eA eA) (G.blockExtract eA eC) (G.blockExtract eC eC))
      (nhds (0, 0)) (nhds (G.condCov eA eC)) := by
    rw [G.condCov_eq_schurComplement]
    exact tendsto_stabilizedCondCov_zero hAA_herm hCC_pd
  have ht2 : Filter.Tendsto (fun p : ℝ × ℝ => stabilizedCondCov p.1 p.2
      (G.blockExtract eA eA) (G.blockExtract eA (Sum.elim eB eC))
      (G.blockExtract (Sum.elim eB eC) (Sum.elim eB eC)))
      (nhds (0, 0)) (nhds (G.condCov eA (Sum.elim eB eC))) := by
    rw [G.condCov_eq_schurComplement]
    exact tendsto_stabilizedCondCov_zero hAA_herm hBC_pd
  exact ((continuousAt_logDetHPD (G.condCov_posDef hAC)).tendsto.comp ht1).sub
    ((continuousAt_logDetHPD (G.condCov_posDef hABC)).tendsto.comp ht2)

end StabilizedRegularization

section FanOutAndAppendices

/-- Shared controllable factor fan-out gradient aggregation (Section II-B2): when a matrix `F`
is aliased across multiple positions `k : κ`, the Wirtinger gradient is the sum of partial
Wirtinger gradients arriving along all fan-out copies. -/
theorem wirtingerConjDeriv_fanOut {κ p q : Type*} [Fintype κ] [DecidableEq κ]
    [Finite p] [Finite q] [DecidableEq p] [DecidableEq q]
    (H : (κ → Matrix p q ℂ) → ℝ) (F : Matrix p q ℂ)
    (hH : DifferentiableAt ℝ H (fun _ => F)) :
    wirtingerConjDeriv (fun X => H (fun _ => X)) F =
      ∑ k : κ, wirtingerConjDeriv (fun X => H (Function.update (fun _ => F) k X)) F := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  let dupCLM : Matrix p q ℂ →L[ℝ] (κ → Matrix p q ℂ) :=
    { toFun := fun X _ => X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun _ => continuous_id }
  let updCLM : κ → Matrix p q ℂ →L[ℝ] (κ → Matrix p q ℂ) := fun k =>
    { toFun := fun X j => if j = k then X else 0
      map_add' := fun X Y => by ext j a b; by_cases hj : j = k <;> simp [hj]
      map_smul' := fun c X => by ext j a b; by_cases hj : j = k <;> simp [hj]
      cont := continuous_pi fun j => by
        by_cases hj : j = k
        · simp only [hj, ↓reduceIte]; exact continuous_id
        · simp only [hj, ↓reduceIte]; exact continuous_const }
  have hcomp : HasFDerivAt (fun X => H (fun _ => X)) ((fderiv ℝ H (fun _ => F)).comp dupCLM) F :=
    hH.hasFDerivAt.comp F dupCLM.hasFDerivAt
  have hupd_fderiv : ∀ k : κ, HasFDerivAt (fun X => H (Function.update (fun _ => F) k X))
      ((fderiv ℝ H (fun _ => F)).comp (updCLM k)) F := fun k => by
    have hlin : HasFDerivAt (fun X => Function.update (fun _ => F) k X) (updCLM k) F := by
      have hsub : (fun X => Function.update (fun _ => F) k X) =
          fun X => Function.update (fun _ => F) k 0 + updCLM k X := by
        funext X j; simp only [Pi.add_apply, updCLM, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, Function.update]
        split_ifs <;> simp
      rw [hsub]
      exact (updCLM k).hasFDerivAt.const_add (Function.update (fun _ => F) k 0)
    have hHk : HasFDerivAt H (fderiv ℝ H (fun _ => F)) (Function.update (fun _ => F) k F) := by
      rw [Function.update_eq_self]; exact hH.hasFDerivAt
    exact hHk.comp F hlin
  have hdup_sum : ∀ Δ : Matrix p q ℂ, dupCLM Δ = ∑ k : κ, updCLM k Δ := fun Δ => by
    funext j; simp [dupCLM, updCLM]
  have hl_sum : ∀ Δ : Matrix p q ℂ,
      (fderiv ℝ H (fun _ => F)) (dupCLM Δ) =
        ∑ k : κ, (fderiv ℝ H (fun _ => F)) (updCLM k Δ) := fun Δ => by
    rw [hdup_sum, map_sum (fderiv ℝ H (fun _ => F))]
  rw [wirtingerConjDeriv_eq_of_hasFDerivAt hcomp]
  ext i j
  rw [Matrix.sum_apply]
  simp only [wirtingerConjDeriv_eq_of_hasFDerivAt (hupd_fderiv _),
    ContinuousLinearMap.comp_apply, hl_sum, Complex.ofReal_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- Relay outgoing fan-out aggregation (`sec02_prelim.tex:89-103`): when a shared relay matrix
`F ∈ ℂ^{r × d_{i₀}}` enters all outgoing edges `(j, i₀)` via `relayOutgoingFactorization (H j) F`,
the Wirtinger gradient of `I(V_A; V_B | V_C)` with respect to `F` is the sum of the partial
Wirtinger gradients across all outgoing targets `j : Fin M`. -/
theorem wirtingerConjDeriv_relayOutgoingFanOut {M K r : ℕ} {d : Fin M → ℕ}
    (hK : K < M) (parents : Fin M → Finset (Fin M))
    (parents_root : ∀ {r' : Fin M}, r'.val < K → parents r' = ∅)
    (parents_lt : ∀ {j : Fin M}, K ≤ j.val → ∀ i ∈ parents j, i.val < j.val)
    (rootCov : ∀ (r₁ r₂ : Fin M), r₁.val < K → r₂.val < K → Matrix (Fin (d r₁)) (Fin (d r₂)) ℂ)
    (rootCov_herm : ∀ (r₁ r₂ : Fin M) (hr₁ : r₁.val < K) (hr₂ : r₂.val < K),
      (rootCov r₁ r₂ hr₁ hr₂)ᴴ = rootCov r₂ r₁ hr₂ hr₁)
    (noiseCov : ∀ (j : Fin M), K ≤ j.val → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (noiseCov_herm : ∀ (j : Fin M) (hj : K ≤ j.val), (noiseCov j hj).IsHermitian)
    (i₀ : Fin M) (H : ∀ j : Fin M, Matrix (Fin (d j)) (Fin r) ℂ)
    (hH_zero : ∀ j : Fin M, i₀ ∉ parents j → H j = 0)
    (baseEdge : ∀ j i : Fin M, Matrix (Fin (d j)) (Fin (d i)) ℂ)
    (hbase_zero : ∀ j i : Fin M, i ∉ parents j → baseEdge j i = 0)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (eA : α → Fin M) (eB : β → Fin M) (eC : γ → Fin M)
    (F : Matrix (Fin r) (Fin (d i₀)) ℂ)
    (hABC :
      (({ hK, parents, parents_root, parents_lt, rootCov, rootCov_herm, noiseCov, noiseCov_herm,
           edgeMat := fun j i =>
             if h : i = i₀ then h ▸ (relayOutgoingFactorization (H j) F).eval else baseEdge j i,
           edgeMat_eq_zero_of_not_mem := fun {j i} hij => by
             split_ifs with h
             · subst h; rw [relayOutgoingFactorization_eval, hH_zero j hij, Matrix.zero_mul]
             · exact hbase_zero j i hij } : LinearGaussianDAG M K d).blockExtract
        (Sum.elim eA (Sum.elim eB eC)) (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    let dagOf : (Fin M → Matrix (Fin r) (Fin (d i₀)) ℂ) → LinearGaussianDAG M K d := fun Fs =>
      { hK, parents, parents_root, parents_lt, rootCov, rootCov_herm, noiseCov, noiseCov_herm,
        edgeMat := fun j i =>
          if h : i = i₀ then h ▸ (relayOutgoingFactorization (H j) (Fs j)).eval else baseEdge j i,
        edgeMat_eq_zero_of_not_mem := fun {j i} hij => by
          split_ifs with h
          · subst h; rw [relayOutgoingFactorization_eval, hH_zero j hij, Matrix.zero_mul]
          · exact hbase_zero j i hij }
    wirtingerConjDeriv (fun X => (dagOf (fun _ => X)).condMutualInfo eA eB eC) F =
      ∑ j : Fin M,
        wirtingerConjDeriv
          (fun X => (dagOf (Function.update (fun _ => F) j X)).condMutualInfo eA eB eC) F := by
  intro dagOf
  refine wirtingerConjDeriv_fanOut
    (fun Fs => (dagOf Fs).condMutualInfo eA eB eC) F ?_
  refine differentiableAt_condMutualInfo dagOf (fun _ => rfl)
    (fun r₁ r₂ _ _ => differentiableAt_const (rootCov r₁ r₂ _ _))
    (fun j hj => differentiableAt_const (noiseCov j hj))
    (fun j i => ?_) hABC
  by_cases h : i = i₀
  · subst h
    have hfun : (fun Fs : Fin M → Matrix (Fin r) (Fin (d i)) ℂ =>
        (dagOf Fs).edgeMat j i) = fun Fs => H j * Fs j := by
      funext Fs; simp [dagOf, relayOutgoingFactorization_eval]
    rw [hfun]
    have hproj : DifferentiableAt ℝ (fun Fs : Fin M → Matrix (Fin r) (Fin (d i)) ℂ => Fs j)
        (fun _ => F) := differentiableAt_apply j (fun _ => F)
    exact differentiableAt_matrix_mul (differentiableAt_const (H j)) hproj
  · have hfun : (fun Fs : Fin M → Matrix (Fin r) (Fin (d i₀)) ℂ =>
        (dagOf Fs).edgeMat j i) = fun _ => baseEdge j i := by
      funext Fs; simp [dagOf, h]
    rw [hfun]; exact differentiableAt_const _

/-- Appendix B `(20)` (`eq:entropy_gradient`): since `d_A log(π e)` is constant in `Θ`, the
Wirtinger gradient of `h(V_A | V_C)` equals `∇_{Θ*} log det Σ_{A|C}`. -/
theorem wirtingerConjDeriv_condDiffEntropy_eq_logDetHPD {p q : Type*}
    [Finite p] [Finite q] [DecidableEq p] [DecidableEq q]
    {M K : ℕ} {d : Fin M → ℕ} (G : Matrix p q ℂ → LinearGaussianDAG M K d)
    {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (eA : α → Fin M) (eC : γ → Fin M) (Θ : Matrix p q ℂ) :
    wirtingerConjDeriv (fun X => (G X).condDiffEntropy eA eC) Θ =
      wirtingerConjDeriv (fun X => logDetHPD ((G X).condCov eA eC)) Θ := by
  have hfun : (fun X => (G X).condDiffEntropy eA eC) =
      fun X => logDetHPD ((G X).condCov eA eC) +
        (Fintype.card (Σ a : α, Fin (d (eA a))) : ℝ) * Real.log (Real.pi * Real.exp 1) := by
    funext X; exact (G X).condDiffEntropy_def eA eC
  rw [hfun]; exact wirtingerConjDeriv_add_const _ _ Θ

/-- Appendix B `(20)` chain rule: `∇_{Θ*} I(V_A; V_B | V_C) = ∇_{Θ*} h(V_A | V_C) -
∇_{Θ*} h(V_A | V_{BC})` under differentiability on the positive-definite domain. -/
theorem wirtingerConjDeriv_condMutualInfo_eq_condDiffEntropy_sub {p q : Type*}
    [Finite p] [Finite q] [DecidableEq p] [DecidableEq q]
    {M K : ℕ} {d : Fin M → ℕ} (G : Matrix p q ℂ → LinearGaussianDAG M K d) {Θ : Matrix p q ℂ}
    (hpar : ∀ X, (G X).parents = (G Θ).parents)
    (hroot : ∀ (r r' : Fin M) (hr : r.val < K) (hr' : r'.val < K),
      DifferentiableAt ℝ (fun X => (G X).rootCov r r' hr hr') Θ)
    (hnoise : ∀ (j : Fin M) (hj : K ≤ j.val),
      DifferentiableAt ℝ (fun X => (G X).noiseCov j hj) Θ)
    (hedge : ∀ (j i : Fin M), DifferentiableAt ℝ (fun X => (G X).edgeMat j i) Θ)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {eA : α → Fin M} {eB : β → Fin M} {eC : γ → Fin M}
    (hABC : ((G Θ).blockExtract (Sum.elim eA (Sum.elim eB eC))
              (Sum.elim eA (Sum.elim eB eC))).PosDef) :
    wirtingerConjDeriv (fun X => (G X).condMutualInfo eA eB eC) Θ =
      wirtingerConjDeriv (fun X => (G X).condDiffEntropy eA eC) Θ -
        wirtingerConjDeriv (fun X => (G X).condDiffEntropy eA (Sum.elim eB eC)) Θ := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  have hfun : (fun X => (G X).condMutualInfo eA eB eC) =
      fun X => (G X).condDiffEntropy eA eC - (G X).condDiffEntropy eA (Sum.elim eB eC) := by
    funext X; exact (G X).condMutualInfo_eq_condDiffEntropy_sub eA eB eC
  rw [hfun]
  exact wirtingerConjDeriv_sub
    (differentiableAt_condDiffEntropy G hpar hroot hnoise hedge
      (blockExtract_ac_posDef_local (G Θ) hABC))
    (differentiableAt_condDiffEntropy G hpar hroot hnoise hedge hABC)

end FanOutAndAppendices

end Papers.arxiv_2606_22301
