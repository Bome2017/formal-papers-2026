module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Immanuel Bomze, Chiara Faccio, Francesco
   Rinaldi, Giovanni Spisso, "The Maximum Clique Problem under Adversarial Uncertainty: a
   min-max approach", arXiv:2601.05644, https://arxiv.org/abs/2601.05644. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2601_05644.Calculus
public import Papers.arxiv_2601_05644.CommonCliques

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic

/-!
# Epigraphic QCQP KKT System and Common-Clique First-Order Optimality

Karush–Kuhn–Tucker theory for the smooth epigraphic QCQP reformulation and common-clique local and
global face optimality in Immanuel Bomze, Chiara Faccio, Francesco Rinaldi, and Giovanni Spisso,
*"The Maximum Clique Problem under Adversarial Uncertainty: a min-max approach"*
(`arXiv:2601.05644`, `v1`).

## Main declarations

- Epigraphic QCQP & KKT system: `epigraphicQCQP`, `epigraphicMult`, `avgGradX`, `avgGradY`,
  `IsKKTSystem`, `isFeasible_epigraphicQCQP_iff`, `isKKTPoint_epigraphicQCQP_iff`,
  `exists_isKKTPoint_epigraphicQCQP_iff`.
- KKT simplification, `Δ^0_ε` reduction & common-clique optimality: `kktlem`, `lemma1`,
  `objG_eq_of_mem_deltaZero`, `objG_charVec_indicatorVec_eq`, `foco`, `convex_faceSet`, `prop1_a`,
  `prop1_b`.

## Source correspondence

Corresponds to `template.tex` Section 2.1 (`\eqref{neg-formulation}`,
`\eqref{kkt-formulation}`, `\eqref{opt}`, `\eqref{feas}`, `\eqref{compl}`, Lemma `\ref{kktlem}`)
and Section 2.2 (Proposition `\ref{foco}`, Lemma `\ref{lemma1}`, `\eqref{pb_face}`, Proposition
`\ref{prop1}`(a)–(b)).

## Formalization Notes

None.
-/

public section

open Filter Set Finset
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05644

/-! ### 1. Smooth Epigraphic QCQP Formulation and Explicit KKT System -/

section MultiplierAndAvgY

variable {V : Type*}

/-- Bundled inequality multiplier on `𝒰 ⊕ V ⊕ V ⊕ V ⊕ V ⊕ V` assembling `(lamG, μ, ψ, θ, φ, δ)`. -/
def epigraphicMult (𝒰 : Finset (SimpleGraph V)) (lamG : SimpleGraph V → ℝ)
    (μ ψ θ φ δ : V → ℝ) : 𝒰 ⊕ V ⊕ V ⊕ V ⊕ V ⊕ V → ℝ
  | Sum.inl G => lamG G.1 | Sum.inr (Sum.inl i) => μ i | Sum.inr (Sum.inr (Sum.inl i)) => ψ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => θ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => φ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => δ i

/-- Definitional unfolding of `epigraphicMult`. -/
theorem epigraphicMult_def (𝒰 : Finset (SimpleGraph V)) (lamG : SimpleGraph V → ℝ)
    (μ ψ θ φ δ : V → ℝ) : epigraphicMult 𝒰 lamG μ ψ θ φ δ = fun
      | Sum.inl G => lamG G.1 | Sum.inr (Sum.inl i) => μ i | Sum.inr (Sum.inr (Sum.inl i)) => ψ i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => θ i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => φ i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => δ i := by
  unfold epigraphicMult; rfl

/-- `λ`-weighted `y`-gradient average `h^y(y | λ) = ∑_{U ∈ 𝒰} λ_U ∇_y g_U(x, y)`. -/
noncomputable def avgGradY (𝒰 : Finset (SimpleGraph V)) (γ : ℝ) (y : EuclideanSpace ℝ V)
    (lamG : SimpleGraph V → ℝ) : EuclideanSpace ℝ V := ∑ G ∈ 𝒰, lamG G • gradYG γ y

/-- Definitional unfolding of `avgGradY`. -/
theorem avgGradY_def (𝒰 : Finset (SimpleGraph V)) (γ : ℝ) (y : EuclideanSpace ℝ V)
    (lamG : SimpleGraph V → ℝ) : avgGradY 𝒰 γ y lamG = ∑ G ∈ 𝒰, lamG G • gradYG γ y := by
  unfold avgGradY; rfl

/-- Coordinate evaluation of `avgGradY`. -/
@[simp, grind =]
theorem avgGradY_apply (𝒰 : Finset (SimpleGraph V)) (γ : ℝ) (y : EuclideanSpace ℝ V)
    (lamG : SimpleGraph V → ℝ) (i : V) :
    avgGradY 𝒰 γ y lamG i = ∑ G ∈ 𝒰, lamG G * gradYG γ y i := by
  rw [avgGradY_def]; change (WithLp.ofLp (∑ G ∈ 𝒰, lamG G • gradYG γ y)) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]

end MultiplierAndAvgY

section EpigraphicKKT

variable {V : Type*} [Fintype V]

/-- Smooth epigraphic QCQP reformulation `\eqref{kkt-formulation}` on `StateVec V × ℝ`. -/
noncomputable def epigraphicQCQP (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ) :
    Optimization.NonlinearProgram (StateVec V × ℝ) Unit (𝒰 ⊕ V ⊕ V ⊕ V ⊕ V ⊕ V) where
  obj p := p.2
  eqCon _ p := (∑ i : V, p.1.fst i) - 1
  ineqCon
    | Sum.inl G, p => p.2 - gU β γ G.1 p.1 | Sum.inr (Sum.inl i), p => p.1.fst i
    | Sum.inr (Sum.inr (Sum.inl i)), p => p.1.snd i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), p => 1 - p.1.snd i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), p => p.1.fst i - ε * p.1.snd i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))), p => p.1.snd i - p.1.fst i

/-- Definitional unfolding of `epigraphicQCQP`. -/
theorem epigraphicQCQP_def (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ) :
    epigraphicQCQP 𝒰 β γ ε =
      { obj := fun p ↦ p.2, eqCon := fun _ p ↦ (∑ i : V, p.1.fst i) - 1
        ineqCon := fun
          | Sum.inl G, p => p.2 - gU β γ G.1 p.1 | Sum.inr (Sum.inl i), p => p.1.fst i
          | Sum.inr (Sum.inr (Sum.inl i)), p => p.1.snd i
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), p => 1 - p.1.snd i
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))), p => p.1.fst i - ε * p.1.snd i
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))), p => p.1.snd i - p.1.fst i } := by
  unfold epigraphicQCQP; rfl

/-- Feasibility characterization for `epigraphicQCQP`. -/
@[grind =]
theorem isFeasible_epigraphicQCQP_iff {𝒰 : Finset (SimpleGraph V)} {β γ ε : ℝ}
    {z : StateVec V} {ν : ℝ} :
    (epigraphicQCQP 𝒰 β γ ε).IsFeasible (z, ν) ↔
      z ∈ feasibleDomain V ε ∧ ∀ G ∈ 𝒰, gU β γ G z ≤ ν := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, mem_feasibleDomain_iff,
    Optimization.mem_stdSimplex_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ?_, fun ⟨⟨⟨hgx, hsum⟩, hxy, hy01⟩, hepi⟩ ↦ ?_⟩
  · simp only [epigraphicQCQP_def] at heq hineq
    exact ⟨⟨⟨fun i ↦ hineq (Sum.inr (Sum.inl i)), sub_eq_zero.1 (heq ())⟩,
      fun i ↦ ⟨sub_nonneg.1 (hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))),
        sub_nonneg.1 (hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))⟩,
      fun i ↦ ⟨hineq (Sum.inr (Sum.inr (Sum.inl i))),
        sub_nonneg.1 (hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))⟩⟩,
      fun G hG ↦ sub_nonneg.1 (hineq (Sum.inl ⟨G, hG⟩))⟩
  · simp only [epigraphicQCQP_def]; refine ⟨fun _ ↦ sub_eq_zero.2 hsum, fun j ↦ ?_⟩
    rcases j with ⟨G, hG⟩ | i | i | i | i | i
    exacts [sub_nonneg.2 (hepi G hG), hgx i, (hy01 i).1, sub_nonneg.2 (hy01 i).2,
      sub_nonneg.2 (hxy i).1, sub_nonneg.2 (hxy i).2]

/-- `λ`-weighted `x`-gradient average `h^x(x | λ) = ∑_{U ∈ 𝒰} λ_U ∇_x g_U(x, y)`. -/
noncomputable def avgGradX (𝒰 : Finset (SimpleGraph V)) (β : ℝ) (x : EuclideanSpace ℝ V)
    (lamG : SimpleGraph V → ℝ) : EuclideanSpace ℝ V := ∑ G ∈ 𝒰, lamG G • gradXG β G x

/-- Definitional unfolding of `avgGradX`. -/
theorem avgGradX_def (𝒰 : Finset (SimpleGraph V)) (β : ℝ) (x : EuclideanSpace ℝ V)
    (lamG : SimpleGraph V → ℝ) : avgGradX 𝒰 β x lamG = ∑ G ∈ 𝒰, lamG G • gradXG β G x := by
  unfold avgGradX; rfl

/-- Coordinate evaluation of `avgGradX`. -/
@[simp, grind =]
theorem avgGradX_apply (𝒰 : Finset (SimpleGraph V)) (β : ℝ) (x : EuclideanSpace ℝ V)
    (lamG : SimpleGraph V → ℝ) (i : V) :
    avgGradX 𝒰 β x lamG i = ∑ G ∈ 𝒰, lamG G * gradXG β G x i := by
  rw [avgGradX_def]; change (WithLp.ofLp (∑ G ∈ 𝒰, lamG G • gradXG β G x)) i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]

/-- Explicit Karush–Kuhn–Tucker system (`\eqref{opt}`, `\eqref{feas}`, `\eqref{compl}`) for
`\eqref{kkt-formulation}` at `(z, ν)` with multipliers `(lamG, μ, ψ, θ, φ, δ, σ)`. -/
structure IsKKTSystem (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ) (z : StateVec V) (ν : ℝ)
    (lamG : SimpleGraph V → ℝ) (μ ψ θ φ δ : V → ℝ) (σ : ℝ) : Prop where
  stat_nu : 1 - ∑ G ∈ 𝒰, lamG G = 0
  stat_x : ∀ i : V, (∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) - μ i - φ i + δ i - σ = 0
  stat_y : ∀ i : V, (∑ G ∈ 𝒰, lamG G * gradYG γ z.snd i) - ψ i + θ i + ε * φ i - δ i = 0
  feas_epi : ∀ G ∈ 𝒰, gU β γ G z ≤ ν
  feas_domain : z ∈ feasibleDomain V ε
  dual_lam : ∀ G ∈ 𝒰, 0 ≤ lamG G
  dual_vec : ∀ i : V, 0 ≤ μ i ∧ 0 ≤ φ i ∧ 0 ≤ δ i ∧ 0 ≤ ψ i ∧ 0 ≤ θ i
  compl_epi : ∀ G ∈ 𝒰, lamG G * (gU β γ G z - ν) = 0
  compl_mu : ∑ i : V, μ i * z.fst i = 0
  compl_psi : ∑ i : V, ψ i * z.snd i = 0
  compl_theta : ∑ i : V, θ i * (z.snd i - 1) = 0
  compl_phi : ∑ i : V, φ i * (z.fst i - ε * z.snd i) = 0
  compl_delta : ∑ i : V, δ i * (z.fst i - z.snd i) = 0

/-- Equivalence characterization for `IsKKTSystem`. -/
theorem isKKTSystem_iff {𝒰 : Finset (SimpleGraph V)} {β γ ε : ℝ} {z : StateVec V} {ν : ℝ}
    {lamG : SimpleGraph V → ℝ} {μ ψ θ φ δ : V → ℝ} {σ : ℝ} :
    IsKKTSystem 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ ↔
      (1 - ∑ G ∈ 𝒰, lamG G = 0) ∧
      (∀ i : V, (∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) - μ i - φ i + δ i - σ = 0) ∧
      (∀ i : V, (∑ G ∈ 𝒰, lamG G * gradYG γ z.snd i) - ψ i + θ i + ε * φ i - δ i = 0) ∧
      (∀ G ∈ 𝒰, gU β γ G z ≤ ν) ∧ z ∈ feasibleDomain V ε ∧ (∀ G ∈ 𝒰, 0 ≤ lamG G) ∧
      (∀ i : V, 0 ≤ μ i ∧ 0 ≤ φ i ∧ 0 ≤ δ i ∧ 0 ≤ ψ i ∧ 0 ≤ θ i) ∧
      (∀ G ∈ 𝒰, lamG G * (gU β γ G z - ν) = 0) ∧ (∑ i : V, μ i * z.fst i = 0) ∧
      (∑ i : V, ψ i * z.snd i = 0) ∧ (∑ i : V, θ i * (z.snd i - 1) = 0) ∧
      (∑ i : V, φ i * (z.fst i - ε * z.snd i) = 0) ∧ (∑ i : V, δ i * (z.fst i - z.snd i) = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩

private noncomputable def basisX (i : V) : StateVec V :=
  WithLp.toLp 2 (WithLp.toLp 2 fun j ↦ by classical exact if j = i then (1 : ℝ) else 0, 0)
private noncomputable def basisY (i : V) : StateVec V :=
  WithLp.toLp 2 (0, WithLp.toLp 2 fun j ↦ by classical exact if j = i then (1 : ℝ) else 0)
private noncomputable def coordXCLM (i : V) : StrongDual ℝ (StateVec V × ℝ) :=
  (innerSL ℝ (basisX i)).comp (ContinuousLinearMap.fst ℝ (StateVec V) ℝ)
private noncomputable def coordYCLM (i : V) : StrongDual ℝ (StateVec V × ℝ) :=
  (innerSL ℝ (basisY i)).comp (ContinuousLinearMap.fst ℝ (StateVec V) ℝ)

private lemma coordXCLM_apply (i : V) (p : StateVec V × ℝ) : coordXCLM i p = p.1.fst i := by
  classical
  change ⟪(basisX i).fst, p.1.fst⟫ + ⟪(0 : EuclideanSpace ℝ V), p.1.snd⟫ = p.1.fst i
  rw [inner_zero_left, add_zero, PiLp.inner_apply]
  simp [basisX, RCLike.inner_apply, Finset.sum_ite_eq']

private lemma coordYCLM_apply (i : V) (p : StateVec V × ℝ) : coordYCLM i p = p.1.snd i := by
  classical
  change ⟪(0 : EuclideanSpace ℝ V), p.1.fst⟫ + ⟪(basisY i).snd, p.1.snd⟫ = p.1.snd i
  rw [inner_zero_left, zero_add, PiLp.inner_apply]
  simp [basisY, RCLike.inner_apply, Finset.sum_ite_eq']

private lemma stationarity_epigraphicQCQP_eval (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ)
    (z : StateVec V) (ν : ℝ) (lamG : SimpleGraph V → ℝ) (μ ψ θ φ δ : V → ℝ) (σ : ℝ)
    (d : StateVec V) (ζ : ℝ) :
    (fderiv ℝ (epigraphicQCQP 𝒰 β γ ε).obj (z, ν) -
      (∑ u : Unit, (fun _ ↦ σ) u • fderiv ℝ ((epigraphicQCQP 𝒰 β γ ε).eqCon u) (z, ν)) -
      (∑ j : 𝒰 ⊕ V ⊕ V ⊕ V ⊕ V ⊕ V, epigraphicMult 𝒰 lamG μ ψ θ φ δ j •
        fderiv ℝ ((epigraphicQCQP 𝒰 β γ ε).ineqCon j) (z, ν))) (d, ζ) =
      (1 - ∑ G ∈ 𝒰, lamG G) * ζ +
        ∑ i : V, ((∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) - μ i - φ i + δ i - σ) * d.fst i +
        ∑ i : V, ((∑ G ∈ 𝒰, lamG G * gradYG γ z.snd i) - ψ i + θ i + ε * φ i - δ i) * d.snd i := by
  have hx (i : V) : HasFDerivAt (fun q : StateVec V × ℝ ↦ q.1.fst i) (coordXCLM i) (z, ν) :=
    funext (fun q ↦ (coordXCLM_apply i q).symm) ▸ (coordXCLM i).hasFDerivAt
  have hy (i : V) : HasFDerivAt (fun q : StateVec V × ℝ ↦ q.1.snd i) (coordYCLM i) (z, ν) :=
    funext (fun q ↦ (coordYCLM_apply i q).symm) ▸ (coordYCLM i).hasFDerivAt
  have hobj : fderiv ℝ (fun p : StateVec V × ℝ ↦ p.2) (z, ν) =
      ContinuousLinearMap.snd ℝ (StateVec V) ℝ := by
    exact (show HasFDerivAt (fun p : StateVec V × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ (StateVec V) ℝ) (z, ν) from
      (ContinuousLinearMap.snd ℝ (StateVec V) ℝ).hasFDerivAt).fderiv
  have hf1 (G : 𝒰) : fderiv ℝ (fun p : StateVec V × ℝ ↦ p.2 - gU β γ G.1 p.1) (z, ν) =
      ContinuousLinearMap.snd ℝ (StateVec V) ℝ -
        (innerSL ℝ (gradG β γ G.1 z)).comp (ContinuousLinearMap.fst ℝ (StateVec V) ℝ) := by
    have hd : HasFDerivAt (fun p : StateVec V × ℝ ↦ p.2 - gU β γ G.1 p.1)
        (ContinuousLinearMap.snd ℝ (StateVec V) ℝ -
          (innerSL ℝ (gradG β γ G.1 z)).comp (ContinuousLinearMap.fst ℝ (StateVec V) ℝ)) (z, ν) :=
      (ContinuousLinearMap.snd ℝ (StateVec V) ℝ).hasFDerivAt.fun_sub
        ((hasFDerivAt_gU β γ G.1 z).comp (z, ν)
          (ContinuousLinearMap.fst ℝ (StateVec V) ℝ).hasFDerivAt)
    exact hd.fderiv
  have hf4 (i : V) : fderiv ℝ (fun p : StateVec V × ℝ ↦ 1 - p.1.snd i) (z, ν) = -coordYCLM i := by
    simpa using ((hasFDerivAt_const (1 : ℝ) (z, ν)).fun_sub (hy i)).fderiv
  simp only [Fintype.sum_unique, Fintype.sum_sum_type, epigraphicMult_def, epigraphicQCQP_def,
    hobj, ((HasFDerivAt.fun_sum fun i _ ↦ hx i).sub_const (1 : ℝ)).fderiv, hf1,
    fun i ↦ (hx i).fderiv, fun i ↦ (hy i).fderiv, hf4,
    fun i ↦ ((hx i).fun_sub ((hy i).const_mul ε)).fderiv,
    fun i ↦ ((hy i).fun_sub (hx i)).fderiv, add_apply, sub_apply, neg_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    coordXCLM_apply, coordYCLM_apply, smul_eq_mul, innerSL_apply_apply]
  have hsumG : ∑ G : 𝒰, lamG G.1 * (ζ - ⟪gradG β γ G.1 z, d⟫) = (∑ G ∈ 𝒰, lamG G) * ζ -
      ∑ i : V, (∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) * d.fst i -
      ∑ i : V, (∑ G ∈ 𝒰, lamG G * gradYG γ z.snd i) * d.snd i := by
    rw [Finset.univ_eq_attach, Finset.sum_attach 𝒰 fun G ↦ lamG G * (ζ - ⟪gradG β γ G z, d⟫)]
    have hinn (G : SimpleGraph V) : ⟪gradG β γ G z, d⟫ =
        (∑ i : V, gradXG β G z.fst i * d.fst i) + ∑ i : V, gradYG γ z.snd i * d.snd i := by
      rw [WithLp.prod_inner_apply]
      change ⟪(gradG β γ G z).fst, d.fst⟫ + ⟪(gradG β γ G z).snd, d.snd⟫ = _
      rw [gradG_fst, gradG_snd, PiLp.inner_apply, PiLp.inner_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> simp [RCLike.inner_apply, mul_comm]
    simp_rw [hinn, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := 𝒰) (t := Finset.univ), sub_add_eq_sub_sub,
      Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
        show ∑ G ∈ 𝒰, lamG G * (gradXG β G z.fst i * d.fst i) =
          (∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) * d.fst i by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
        show (∑ G ∈ 𝒰, lamG G) * (gradYG γ z.snd i * d.snd i) =
          (∑ G ∈ 𝒰, lamG G) * gradYG γ z.snd i * d.snd i by ring]
  rw [hsumG, Finset.mul_sum]
  linarith [show ∑ i : V, ((∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) - μ i - φ i + δ i - σ) * d.fst i +
      ∑ i : V, ((∑ G ∈ 𝒰, lamG G * gradYG γ z.snd i) - ψ i + θ i + ε * φ i - δ i) * d.snd i =
      (∑ i : V, (∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) * d.fst i) +
      (∑ i : V, (∑ G ∈ 𝒰, lamG G * gradYG γ z.snd i) * d.snd i) - (∑ i : V, σ * d.fst i) -
      (∑ i : V, μ i * d.fst i) - (∑ i : V, ψ i * d.snd i) - (∑ i : V, θ i * -d.snd i) -
      (∑ i : V, φ i * (d.fst i - ε * d.snd i)) - (∑ i : V, δ i * (d.snd i - d.fst i)) by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]

/-- Bridge theorem connecting `Optimization.NonlinearProgram.IsKKTPoint` for `epigraphicQCQP`
with `IsKKTSystem` (`\eqref{opt}`, `\eqref{feas}`, `\eqref{compl}`). -/
theorem isKKTPoint_epigraphicQCQP_iff (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ)
    (z : StateVec V) (ν : ℝ) (lamG : SimpleGraph V → ℝ) (μ ψ θ φ δ : V → ℝ) (σ : ℝ) :
    (epigraphicQCQP 𝒰 β γ ε).IsKKTPoint (z, ν) (fun _ ↦ σ)
        (epigraphicMult 𝒰 lamG μ ψ θ φ δ) ↔
      IsKKTSystem 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, isFeasible_epigraphicQCQP_iff, isKKTSystem_iff]
  constructor
  · rintro ⟨⟨hz, hepi⟩, hdual, hcompl, hstat⟩
    have heval (d : StateVec V) (ζ : ℝ) :=
      (stationarity_epigraphicQCQP_eval 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ d ζ).symm.trans
        (DFunLike.congr_fun hstat (d, ζ))
    have hstatx (i : V) : (∑ G ∈ 𝒰, lamG G * gradXG β G z.fst i) - μ i - φ i + δ i - σ = 0 := by
      classical
      simpa [show ∀ j, (basisX i).fst j = if j = i then 1 else 0 from fun _ ↦ rfl,
        show ∀ j, (basisX i).snd j = 0 from fun _ ↦ rfl, Finset.sum_ite_eq'] using
        heval (basisX i) 0
    have hstaty (i : V) :
        (∑ G ∈ 𝒰, lamG G * gradYG γ z.snd i) - ψ i + θ i + ε * φ i - δ i = 0 := by
      classical
      simpa [show ∀ j, (basisY i).fst j = 0 from fun _ ↦ rfl,
        show ∀ j, (basisY i).snd j = if j = i then 1 else 0 from fun _ ↦ rfl,
        Finset.sum_ite_eq'] using heval (basisY i) 0
    simp only [epigraphicMult_def, epigraphicQCQP_def] at hdual hcompl
    exact ⟨by simpa using heval 0 1, hstatx, hstaty, hepi, hz, fun G hG ↦ hdual (Sum.inl ⟨G, hG⟩),
      fun i ↦ ⟨hdual (Sum.inr (Sum.inl i)),
        hdual (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))),
        hdual (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))),
        hdual (Sum.inr (Sum.inr (Sum.inl i))), hdual (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))⟩,
      fun G hG ↦ by linarith [hcompl (Sum.inl ⟨G, hG⟩)],
      Finset.sum_eq_zero fun i _ ↦ hcompl (Sum.inr (Sum.inl i)),
      Finset.sum_eq_zero fun i _ ↦ hcompl (Sum.inr (Sum.inr (Sum.inl i))),
      Finset.sum_eq_zero fun i _ ↦ by linarith [hcompl (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))],
      Finset.sum_eq_zero fun i _ ↦ hcompl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))),
      Finset.sum_eq_zero fun i _ ↦ by
        linarith [hcompl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))]⟩
  · rintro ⟨hnu, hstatx, hstaty, hepi, hz, hlam, hvec, hcepi, hcmu, hcpsi, hctheta, hcphi,
      hcdelta⟩
    have hz_m := mem_feasibleDomain_iff.1 hz
    have hx_nn := (Optimization.mem_stdSimplex_iff.1 hz_m.1).1
    have hzero_s {f : V → ℝ} (hf : ∀ j, 0 ≤ f j) (hs : ∑ j : V, f j = 0) (i : V) : f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf j).1 hs i (Finset.mem_univ i)
    have hctheta' : ∑ j : V, θ j * (1 - z.snd j) = 0 := by
      linarith [show ∑ j : V, θ j * (1 - z.snd j) + ∑ j : V, θ j * (z.snd j - 1) = 0 by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring]
    have hcdelta' : ∑ j : V, δ j * (z.snd j - z.fst j) = 0 := by
      linarith [show ∑ j : V, δ j * (z.snd j - z.fst j) + ∑ j : V, δ j * (z.fst j - z.snd j) = 0 by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring]
    refine ⟨⟨hz, hepi⟩, ?_, ?_, ContinuousLinearMap.ext fun ⟨d, ζ⟩ ↦ ?_⟩
    · simp only [epigraphicMult_def]; rintro (⟨G, hG⟩ | i | i | i | i | i)
      exacts [hlam G hG, (hvec i).1, (hvec i).2.2.2.1, (hvec i).2.2.2.2, (hvec i).2.1,
        (hvec i).2.2.1]
    · simp only [epigraphicMult_def, epigraphicQCQP_def]; rintro (⟨G, hG⟩ | i | i | i | i | i)
      exacts [by linarith [hcepi G hG],
        hzero_s (fun j ↦ mul_nonneg (hvec j).1 (hx_nn j)) hcmu i,
        hzero_s (fun j ↦ mul_nonneg (hvec j).2.2.2.1 (hz_m.2.2 j).1) hcpsi i,
        hzero_s (fun j ↦ mul_nonneg (hvec j).2.2.2.2 (sub_nonneg.2 (hz_m.2.2 j).2)) hctheta' i,
        hzero_s (fun j ↦ mul_nonneg (hvec j).2.1 (sub_nonneg.2 (hz_m.2.1 j).1)) hcphi i,
        hzero_s (fun j ↦ mul_nonneg (hvec j).2.2.1 (sub_nonneg.2 (hz_m.2.1 j).2)) hcdelta' i]
    · rw [stationarity_epigraphicQCQP_eval]
      simp only [hnu, hstatx, hstaty, zero_mul, Finset.sum_const_zero, add_zero]; rfl

/-- Existential KKT equivalence between `epigraphicQCQP.IsKKTPoint` and `IsKKTSystem`. -/
theorem exists_isKKTPoint_epigraphicQCQP_iff (𝒰 : Finset (SimpleGraph V)) (β γ ε : ℝ)
    (z : StateVec V) (ν : ℝ) :
    (∃ μEq lam, (epigraphicQCQP 𝒰 β γ ε).IsKKTPoint (z, ν) μEq lam) ↔
      ∃ lamG μ ψ θ φ δ σ, IsKKTSystem 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ := by
  classical
  refine ⟨?_, fun ⟨lamG, μ, ψ, θ, φ, δ, σ, hkkt⟩ ↦ ⟨fun _ ↦ σ, epigraphicMult 𝒰 lamG μ ψ θ φ δ,
    (isKKTPoint_epigraphicQCQP_iff 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ).2 hkkt⟩⟩
  rintro ⟨μEq, lam, hkkt⟩
  let lamG : SimpleGraph V → ℝ := fun G ↦ if hG : G ∈ 𝒰 then lam (Sum.inl ⟨G, hG⟩) else 0
  have hμEq : μEq = fun _ ↦ μEq () := funext fun u ↦ by cases u; rfl
  have hlam : lam = epigraphicMult 𝒰 lamG (fun i ↦ lam (Sum.inr (Sum.inl i)))
      (fun i ↦ lam (Sum.inr (Sum.inr (Sum.inl i))))
      (fun i ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      (fun i ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
      (fun i ↦ lam (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) := by
    funext j; rcases j with ⟨G, hG⟩ | i | i | i | i | i <;> simp [epigraphicMult_def, lamG, *]
  rw [hμEq, hlam, isKKTPoint_epigraphicQCQP_iff] at hkkt
  exact ⟨_, _, _, _, _, _, μEq (), hkkt⟩

end EpigraphicKKT

/-! ### 2. KKT Simplification and Euler Identity (Lemma `\ref{kktlem}`) -/

section KKTLemma

variable {V : Type*} [Fintype V]

/-- Lemma `\ref{kktlem}`: under `IsKKTSystem`, `λ` lies in the simplex over `𝒰`, the weighted
gradient averages `hX = avgGradX 𝒰 β z.fst lamG` and `hY = avgGradY 𝒰 γ z.snd lamG` satisfy
`hX - σ e + δ = μ + φ ≥ 0` and `hY + θ + ε φ = ψ + δ ≥ 0`, `σ = ⟪z.fst, hX⟫ + ⟪z.snd, hY⟫ + ∑ θ_i
= 2 ν + ∑ θ_i = 2 G(x, y) + ∑ θ_i`, and `G(x, y) = ν`. -/
theorem kktlem {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) {β γ ε : ℝ}
    {z : StateVec V} {ν : ℝ} {lamG : SimpleGraph V → ℝ} {μ ψ θ φ δ : V → ℝ} {σ : ℝ}
    (hkkt : IsKKTSystem 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ) :
    let hX := avgGradX 𝒰 β z.fst lamG
    let hY := avgGradY 𝒰 γ z.snd lamG
    (∑ G ∈ 𝒰, lamG G = 1 ∧ ∀ G ∈ 𝒰, 0 ≤ lamG G) ∧
      (∀ i : V, hX i - σ + δ i = μ i + φ i ∧ 0 ≤ μ i + φ i) ∧
      (∀ i : V, hY i + θ i + ε * φ i = ψ i + δ i ∧ 0 ≤ ψ i + δ i) ∧
      σ = ⟪z.fst, hX⟫ + ⟪z.snd, hY⟫ + ∑ i : V, θ i ∧ σ = 2 * ν + ∑ i : V, θ i ∧
      σ = 2 * objG 𝒰 h𝒰 β γ z + ∑ i : V, θ i ∧ objG 𝒰 h𝒰 β γ z = ν := by
  dsimp only
  have hsum_lam : ∑ G ∈ 𝒰, lamG G = 1 := by linarith [hkkt.stat_nu]
  have hx_eq (i : V) : avgGradX 𝒰 β z.fst lamG i - σ + δ i = μ i + φ i := by
    rw [avgGradX_apply]; linarith [hkkt.stat_x i]
  have hy_eq (i : V) : avgGradY 𝒰 γ z.snd lamG i + θ i + ε * φ i = ψ i + δ i := by
    rw [avgGradY_apply]; linarith [hkkt.stat_y i]
  have hsum_x := (Optimization.mem_stdSimplex_iff.1 (mem_feasibleDomain_iff.1 hkkt.feas_domain).1).2
  have hsigma1 : σ = ⟪z.fst, avgGradX 𝒰 β z.fst lamG⟫ + ⟪z.snd, avgGradY 𝒰 γ z.snd lamG⟫ +
      ∑ i : V, θ i := by
    rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hcomb : ∑ i : V, (avgGradX 𝒰 β z.fst lamG i * z.fst i +
        avgGradY 𝒰 γ z.snd lamG i * z.snd i + θ i - σ * z.fst i) =
        (∑ i : V, μ i * z.fst i) + (∑ i : V, ψ i * z.snd i) - (∑ i : V, θ i * (z.snd i - 1)) +
        (∑ i : V, φ i * (z.fst i - ε * z.snd i)) - (∑ i : V, δ i * (z.fst i - z.snd i)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        linear_combination z.fst i * (hx_eq i) + z.snd i * (hy_eq i)
    rw [hkkt.compl_mu, hkkt.compl_psi, hkkt.compl_theta, hkkt.compl_phi, hkkt.compl_delta] at hcomb
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_x,
      mul_one] at hcomb; linarith
  have heuler : ⟪z.fst, avgGradX 𝒰 β z.fst lamG⟫ + ⟪z.snd, avgGradY 𝒰 γ z.snd lamG⟫ = 2 * ν := by
    rw [avgGradX_def, avgGradY_def, inner_sum, inner_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun G hG ↦ show (⟪z.fst, lamG G • gradXG β G z.fst⟫ +
          ⟪z.snd, lamG G • gradYG γ z.snd⟫) = 2 * (lamG G * ν) by
        rw [inner_smul_right, inner_smul_right, ← mul_add]
        have hs := inner_gradG_self β γ G z; rw [real_inner_comm, WithLp.prod_inner_apply] at hs
        rw [show ⟪z.fst, gradXG β G z.fst⟫ + ⟪z.snd, gradYG γ z.snd⟫ = 2 * gU β γ G z by
          simpa [gradG_fst, gradG_snd] using hs]; linear_combination 2 * hkkt.compl_epi G hG),
      ← Finset.mul_sum, ← Finset.sum_mul, hsum_lam, one_mul]
  have hG_eq : objG 𝒰 h𝒰 β γ z = ν := by
    refine le_antisymm ((objG_le_iff h𝒰 β γ).2 hkkt.feas_epi) (by_contra fun hlt ↦ ?_)
    push Not at hlt
    linarith [Finset.sum_eq_zero fun G hG ↦ (mul_eq_zero.1 (hkkt.compl_epi G hG)).resolve_right
      (by linarith [gU_le_objG h𝒰 β γ hG z])]
  exact ⟨⟨hsum_lam, hkkt.dual_lam⟩,
    fun i ↦ ⟨hx_eq i, add_nonneg (hkkt.dual_vec i).1 (hkkt.dual_vec i).2.1⟩,
    fun i ↦ ⟨hy_eq i, add_nonneg (hkkt.dual_vec i).2.2.2.1 (hkkt.dual_vec i).2.2.1⟩,
    hsigma1, by linarith, by linarith, hG_eq⟩

end KKTLemma

/-! ### 3. Objective Reduction on `Δ^0_ε` (`\ref{lemma1}`) and Maximal-Clique KKT (`\ref{foco}`) -/

section Lemma1AndFoco

variable {V : Type*} [Fintype V]

/-- Lemma `\ref{lemma1}`: for every `z ∈ deltaZero V 𝒰 ε` and `G ∈ 𝒰`, the non-edge penalty
vanishes and `g_U(x, y) = - xᵀ U x - (1 / (2 γ)) ‖y‖² = (1 / 2) ‖x‖² - 1 - (1 / (2 γ)) ‖y‖²
= G(x, y)`. -/
theorem lemma1 {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ) {ε : ℝ}
    {z : StateVec V} (hz : z ∈ deltaZero V 𝒰 ε) {G : SimpleGraph V} (hG : G ∈ 𝒰) :
    gU β γ G z = - quadForm (regAdj G) z.fst - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 ∧
      - quadForm (regAdj G) z.fst - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 =
        (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 - 1 - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 - 1 - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 = objG 𝒰 h𝒰 β γ z := by
  have hmem := mem_deltaZero_iff.1 hz
  have hx_simp := (mem_feasibleDomain_iff.1 hmem.1).1
  have hcl_x : IsCommonClique 𝒰 (supp z.fst : Set V) := hmem.2.1 ▸ hmem.2.2
  have hzero_for : ∀ H ∈ 𝒰, quadForm (denseRegAdj V - regAdj H) z.fst = 0 := fun H hH ↦ by
    rw [quadForm_denseRegAdj_sub_regAdj_eq_zero_iff H (Optimization.mem_stdSimplex_iff.1 hx_simp).1,
      show {i : V | z.fst i ≠ 0} = (supp z.fst : Set V) by ext i; simp [mem_supp_iff]]
    exact (isCommonClique_iff.1 hcl_x) H hH
  have hgH : ∀ H ∈ 𝒰, gU β γ H z =
      (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 - 1 - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 := fun H hH ↦ by
    rw [gU_eq_of_mem_stdSimplex β γ H hx_simp, hzero_for H hH]; ring
  have heq1 : gU β γ G z = - quadForm (regAdj G) z.fst - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 := by
    rw [gU_def, fU_def, hzero_for G hG]; ring
  refine ⟨heq1, by rw [← heq1, hgH G hG], le_antisymm ?_
    ((objG_le_iff h𝒰 β γ).2 fun H hH ↦ (hgH H hH).le)⟩
  rw [← hgH G hG]; exact gU_le_objG h𝒰 β γ hG z

/-- Separable quadratic formula for `objG` on `deltaZero V 𝒰 ε`. -/
theorem objG_eq_of_mem_deltaZero {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε : ℝ} {z : StateVec V} (hz : z ∈ deltaZero V 𝒰 ε) :
    objG 𝒰 h𝒰 β γ z = (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 - 1 - (1 / (2 * γ)) * ‖z.snd‖ ^ 2 := by
  have ⟨G, hG⟩ := h𝒰; exact (lemma1 h𝒰 β γ hz hG).2.2.symm

/-- Value of `objG` at `(charVec C, indicatorVec C)` for any nonempty common clique `C`. -/
theorem objG_charVec_indicatorVec_eq {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β γ : ℝ)
    {ε : ℝ} (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) {C : Finset V}
    (hC : IsCommonClique 𝒰 (C : Set V)) (hC_ne : C.Nonempty) :
    objG 𝒰 h𝒰 β γ (WithLp.toLp 2 (charVec C, indicatorVec C)) =
      1 / (2 * (C.card : ℝ)) - 1 - (1 / (2 * γ)) * (C.card : ℝ) := by
  rw [objG_eq_of_mem_deltaZero h𝒰 β γ (mem_deltaZero_iff.2
    ⟨charVec_indicatorVec_mem_feasibleDomain hC_ne hεle,
      by change supp (charVec C) = supp (indicatorVec C); rw [supp_charVec, supp_indicatorVec],
      by change IsCommonClique 𝒰 (supp (indicatorVec C) : Set V); rwa [supp_indicatorVec]⟩)]
  change (1 / 2 : ℝ) * ‖charVec C‖ ^ 2 - 1 - (1 / (2 * γ)) * ‖indicatorVec C‖ ^ 2 = _
  rw [norm_sq_charVec hC_ne, norm_sq_indicatorVec]; ring

private lemma gradXG_charVec_mem_clique (β : ℝ) {G : SimpleGraph V} {C : Finset V}
    (hC_cl : G.IsClique (C : Set V)) {i : V} (hi : i ∈ C) :
    gradXG β G (charVec C) i = 1 / (C.card : ℝ) - 2 := by
  classical
  have hC_ne : C.Nonempty := ⟨i, hi⟩
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.2 hC_ne.card_pos
  rw [gradXG_eq_Hux β G (charVec_mem_stdSimplex hC_ne) i, charVec_apply]; simp only [hi, ↓reduceIte]
  have hmul : (regAdj G *ᵥ WithLp.ofLp (charVec C)) i = 1 - 1 / (2 * (C.card : ℝ)) := by
    rw [Matrix.mulVec, dotProduct]; simp_rw [charVec_apply]
    rw [← Finset.sum_subset (Finset.subset_univ C) fun j _ hj ↦ by simp [hj],
      ← Finset.sum_erase_add _ _ hi, Finset.sum_congr rfl fun j hj ↦
        show regAdj G i j * (if j ∈ C then 1 / (C.card : ℝ) else 0) = 1 / (C.card : ℝ) by
          obtain ⟨hji, hjC⟩ := Finset.mem_erase.1 hj
          simp [regAdj_apply, hji.symm, hC_cl hi hjC hji.symm, hjC],
      Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hC_ne.card_pos,
      Nat.cast_one]
    simp only [hi, ↓reduceIte, regAdj_apply]; field_simp [hC_pos.ne']; ring
  rw [hmul]; field_simp [hC_pos.ne']; ring

private lemma gradXG_charVec_notMem_sub_sigma (β : ℝ) (G : SimpleGraph V) {C : Finset V}
    (hC_ne : C.Nonempty) {i : V} (hi : i ∉ C) : by
    classical exact gradXG β G (charVec C) i - (1 / (C.card : ℝ) - 2) =
      (2 * (1 + β) * ((C.card : ℝ) - ((C.filter (G.Adj i)).card : ℝ)) - 1) / (C.card : ℝ) := by
  classical
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.2 hC_ne.card_pos
  rw [gradXG_eq_Hux β G (charVec_mem_stdSimplex hC_ne) i, charVec_apply]
  simp only [hi, ↓reduceIte, sub_zero]
  have hmul : (regAdj G *ᵥ WithLp.ofLp (charVec C)) i =
      ((C.filter (G.Adj i)).card : ℝ) / (C.card : ℝ) := by
    rw [Matrix.mulVec, dotProduct]; simp_rw [charVec_apply]
    rw [← Finset.sum_subset (Finset.subset_univ C) fun j _ hj ↦ by simp [hj],
      Finset.sum_congr rfl fun j hj ↦
        show regAdj G i j * (if j ∈ C then 1 / (C.card : ℝ) else 0) =
          if G.Adj i j then 1 / (C.card : ℝ) else 0 by
          have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          by_cases hadj : G.Adj i j <;> simp [regAdj_apply, hij, hj, hadj],
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hmul]; field_simp [hC_pos.ne']; ring

/-- Proposition `\ref{foco}`: for any maximal common clique `C`, binary vector `y ∈ {0, 1}^V`
with `(charVec C, y) ∈ feasibleDomain V ε` (`0 < ε`, `0 < γ`), `ν = G(charVec C, y)`, and
`(|𝒰| / 2 - 1) ≤ β`, `(charVec C, y, ν)` satisfies `IsKKTSystem` and `epigraphicQCQP.IsKKTPoint`.
-/
theorem foco {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) {β γ ε : ℝ}
    (hεpos : 0 < ε) (hγ : 0 < γ) {C : Finset V}
    (hCmax : IsMaximalCommonClique 𝒰 (C : Set V)) {y : EuclideanSpace ℝ V}
    (hz : WithLp.toLp 2 (charVec C, y) ∈ feasibleDomain V ε)
    (hy01 : ∀ i, y i = 0 ∨ y i = 1) {ν : ℝ}
    (hν : ν = objG 𝒰 h𝒰 β γ (WithLp.toLp 2 (charVec C, y)))
    (hβ : (𝒰.card : ℝ) / 2 - 1 ≤ β) :
    (∃ lamG μ ψ θ φ δ σ,
      IsKKTSystem 𝒰 β γ ε (WithLp.toLp 2 (charVec C, y)) ν lamG μ ψ θ φ δ σ) ∧
    (∃ μEq lam,
      (epigraphicQCQP 𝒰 β γ ε).IsKKTPoint (WithLp.toLp 2 (charVec C, y), ν) μEq lam) := by
  classical
  suffices hkkt_ex : ∃ lamG μ ψ θ φ δ σ,
      IsKKTSystem 𝒰 β γ ε (WithLp.toLp 2 (charVec C, y)) ν lamG μ ψ θ φ δ σ from
    ⟨hkkt_ex, (exists_isKKTPoint_epigraphicQCQP_iff 𝒰 β γ ε _ ν).2 hkkt_ex⟩
  let z : StateVec V := WithLp.toLp 2 (charVec C, y)
  obtain ⟨hC_cl, hnot_ext⟩ := isMaximalCommonClique_finset_iff.1 hCmax
  have hz_mem := mem_feasibleDomain_iff.1 hz
  have hC_ne : C.Nonempty := supp_charVec C ▸ supp_nonempty_of_mem_stdSimplex hz_mem.1
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.2 hC_ne.card_pos
  have h𝒰_pos : (0 : ℝ) < 𝒰.card := Nat.cast_pos.2 h𝒰.card_pos
  have hsupp_eq : supp (charVec C) = supp y :=
    supp_fst_eq_supp_snd_of_mem_feasibleDomain hεpos hz
  have hz_d0 : z ∈ deltaZero V 𝒰 ε := mem_deltaZero_iff.2 ⟨hz, hsupp_eq, by
    change IsCommonClique 𝒰 (supp y : Set V); rwa [← hsupp_eq, supp_charVec]⟩
  have hgU_eq : ∀ G ∈ 𝒰, gU β γ G z = ν := fun G hG ↦ by
    have hl := lemma1 h𝒰 β γ hz_d0 hG; linarith [hl.1, hl.2.1, hl.2.2, hν]
  let lamG : SimpleGraph V → ℝ := fun G ↦ if G ∈ 𝒰 then 1 / (𝒰.card : ℝ) else 0
  let σ : ℝ := 1 / (C.card : ℝ) - 2
  let θ : V → ℝ := fun i ↦ (1 / γ) * y i
  let μ : V → ℝ := fun i ↦ (∑ G ∈ 𝒰, lamG G * gradXG β G (charVec C) i) - σ
  have hsum_lam : ∑ G ∈ 𝒰, lamG G = 1 := by
    rw [Finset.sum_congr rfl fun G hG ↦ show lamG G = 1 / (𝒰.card : ℝ) by simp [lamG, hG],
      Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel h𝒰_pos.ne']
  have hμ_in : ∀ i ∈ C, μ i = 0 := fun i hi ↦ by
    simp only [μ]
    rw [Finset.sum_congr rfl fun G hG ↦ show lamG G * gradXG β G (charVec C) i = lamG G * σ by
      rw [gradXG_charVec_mem_clique β ((isCommonClique_iff.1 hC_cl) G hG) hi],
      ← Finset.sum_mul, hsum_lam, one_mul, sub_self]
  have hμ_nn : ∀ i : V, 0 ≤ μ i := fun i ↦ by
    by_cases hi : i ∈ C
    · rw [hμ_in i hi]
    · have hnot_all := isCommonClique_iff.not.1 (hnot_ext i hi); push Not at hnot_all
      obtain ⟨G₀, hG₀, hnot_cl⟩ := hnot_all
      have ⟨j₀, hj₀C, hnadj₀⟩ : ∃ j ∈ C, ¬ G₀.Adj i j := by
        by_contra hall; push Not at hall; refine hnot_cl fun u hu v hv huv ↦ ?_
        simp only [Finset.coe_insert, Set.mem_insert_iff, SetLike.mem_coe] at hu hv
        rcases hu with rfl | huC <;> rcases hv with rfl | hvC
        exacts [absurd rfl huv, hall v hvC, (hall u huC).symm,
          (isCommonClique_iff.1 hC_cl) G₀ hG₀ huC hvC huv]
      have hcard_lt : (C.filter (G₀.Adj i)).card < C.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          hnadj₀ (Finset.mem_filter.1 (hsub hj₀C)).2⟩
      have hcard_le : ((C.filter (G₀.Adj i)).card : ℝ) + 1 ≤ C.card := by
        exact_mod_cast Nat.add_one_le_iff.2 hcard_lt
      have hsum_diff : (1 : ℝ) ≤ ∑ G ∈ 𝒰, ((C.card : ℝ) - ((C.filter (G.Adj i)).card : ℝ)) :=
        le_trans (by linarith) (Finset.single_le_sum (fun G _ ↦ sub_nonneg.2
          (by exact_mod_cast Finset.card_filter_le C (G.Adj i))) hG₀)
      have h1b_nn : 0 ≤ 2 * (1 + β) := by
        linarith [show (1 : ℝ) ≤ 𝒰.card by exact_mod_cast h𝒰.card_pos]
      have hμ_eq : μ i = (1 / (𝒰.card : ℝ)) *
          ((∑ G ∈ 𝒰, (2 * (1 + β) * ((C.card : ℝ) - ((C.filter (G.Adj i)).card : ℝ)) - 1)) /
            (C.card : ℝ)) := by
        rw [show μ i = ∑ G ∈ 𝒰, lamG G * (gradXG β G (charVec C) i - σ) by
          simp only [μ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_lam, one_mul],
          Finset.sum_congr rfl fun G hG ↦
            show lamG G * (gradXG β G (charVec C) i - σ) =
              (1 / (𝒰.card : ℝ)) *
                ((2 * (1 + β) * ((C.card : ℝ) - ((C.filter (G.Adj i)).card : ℝ)) - 1) /
                  (C.card : ℝ)) by
              simp only [lamG, hG, ↓reduceIte, σ, gradXG_charVec_notMem_sub_sigma β G hC_ne hi],
          ← Finset.mul_sum, ← Finset.sum_div]
      rw [hμ_eq]; refine mul_nonneg (by positivity) (div_nonneg ?_ hC_pos.le)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith [mul_le_mul_of_nonneg_left hsum_diff h1b_nn]
  refine ⟨lamG, μ, 0, θ, 0, 0, σ, by linarith, fun i ↦ ?_, fun i ↦ ?_,
    fun G hG ↦ (hgU_eq G hG).le, hz, fun G hG ↦ by simp [lamG, hG],
    fun i ↦ ⟨hμ_nn i, le_rfl, le_rfl, le_rfl, mul_nonneg (by positivity) (hz_mem.2.2 i).1⟩,
    fun G hG ↦ by rw [hgU_eq G hG, sub_self, mul_zero], ?_, by simp, ?_, by simp, by simp⟩
  · change (∑ G ∈ 𝒰, lamG G * gradXG β G (charVec C) i) - μ i - 0 + 0 - σ = 0; simp only [μ]; ring
  · change (∑ G ∈ 𝒰, lamG G * gradYG γ y i) - 0 + θ i + ε * 0 - 0 = 0
    simp only [gradYG_apply, ← Finset.sum_mul, hsum_lam, θ]; ring
  · refine Finset.sum_eq_zero fun i _ ↦ ?_; change μ i * charVec C i = 0
    by_cases hi : i ∈ C <;> [rw [hμ_in i hi, zero_mul]; simp [charVec_apply, hi]]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_; change (1 / γ) * y i * (y i - 1) = 0
    rcases hy01 i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> ring

end Lemma1AndFoco

/-! ### 4. Common-Clique Face Optimality and KKT Uniqueness (Proposition `\ref{prop1}`) -/

section Prop1

variable {V : Type*} [Fintype V]

/-- Convexity of the restricted face `faceSet V ε S`. -/
theorem convex_faceSet (ε : ℝ) (S : Finset V) : Convex ℝ (faceSet V ε S) := by
  classical
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hz₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simpa using hz₁
  rw [mem_faceSet_iff] at hz₁ hz₂ ⊢
  have hsupp_comb {u₁ u₂ : EuclideanSpace ℝ V} (hu₁ : ∀ i, 0 ≤ u₁ i) (hu₂ : ∀ i, 0 ≤ u₂ i) :
      supp (a • u₁ + b • u₂) = supp u₁ ∪ supp u₂ := by
    ext i; simp only [Finset.mem_union, mem_supp_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← not_iff_not, not_or, not_not, not_not, not_not,
      add_eq_zero_iff_of_nonneg (mul_nonneg ha (hu₁ i)) (mul_nonneg hb (hu₂ i))]
    simp [ha_pos.ne', hb_pos.ne']
  have hsf := hsupp_comb (Optimization.mem_stdSimplex_iff.1 (mem_feasibleDomain_iff.1 hz₁.1).1).1
    (Optimization.mem_stdSimplex_iff.1 (mem_feasibleDomain_iff.1 hz₂.1).1).1
  have hss := hsupp_comb (fun i ↦ ((mem_feasibleDomain_iff.1 hz₁.1).2.2 i).1)
    (fun i ↦ ((mem_feasibleDomain_iff.1 hz₂.1).2.2 i).1)
  refine ⟨convex_feasibleDomain ε hz₁.1 hz₂.1 ha hb hab, ?_, ?_⟩
  · rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
      WithLp.smul_snd, hsf, hss, hz₁.2.1, hz₂.2.1]
  · rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd, hss]
    exact Finset.union_subset hz₁.2.2 hz₂.2.2

private lemma inner_sub_charVec_eq_neg_norm_sq {C : Finset V} (hC_ne : C.Nonempty)
    {x : EuclideanSpace ℝ V} (hx : x ∈ Optimization.stdSimplex V) (hsupp : supp x ⊆ C) :
    ⟪x, charVec C - x⟫ = - ‖charVec C - x‖ ^ 2 := by
  have hcx := inner_charVec_eq_inv_card hx hsupp
  have hnsq := norm_sub_sq_real (charVec C) x
  rw [norm_sq_charVec hC_ne, hcx] at hnsq
  rw [inner_sub_right, real_inner_comm (charVec C) x, real_inner_self_eq_norm_sq, hcx]; linarith

/-- Proposition `\ref{prop1}(a)`: for any nonempty common clique `C`, `zStar = (charVec C,
indicatorVec C)` lies in `faceSet V ε C`, is the strict global minimizer of `objG` on
`faceSet V ε C`, and is the unique local minimizer of `objG` on `faceSet V ε C`. -/
theorem prop1_a {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) (β : ℝ) {γ ε : ℝ}
    (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ)
    {C : Finset V} (hC : IsCommonClique 𝒰 (C : Set V)) (hC_ne : C.Nonempty) :
    let zStar : StateVec V := WithLp.toLp 2 (charVec C, indicatorVec C)
    zStar ∈ faceSet V ε C ∧
      (∀ z ∈ faceSet V ε C, z ≠ zStar → objG 𝒰 h𝒰 β γ zStar < objG 𝒰 h𝒰 β γ z) ∧
      (∀ z ∈ faceSet V ε C, IsLocalMinOn (objG 𝒰 h𝒰 β γ) (faceSet V ε C) z ↔ z = zStar) := by
  dsimp only
  let zStar : StateVec V := WithLp.toLp 2 (charVec C, indicatorVec C)
  have hzStar_face : zStar ∈ faceSet V ε C := mem_faceSet_iff.2
    ⟨charVec_indicatorVec_mem_feasibleDomain hC_ne hεle,
      by change supp (charVec C) = supp (indicatorVec C); rw [supp_charVec, supp_indicatorVec],
      by change supp (indicatorVec C) ⊆ C; rw [supp_indicatorVec]⟩
  have hface_d0 : ∀ w ∈ faceSet V ε C, w ∈ deltaZero V 𝒰 ε := fun w hw ↦
    mem_deltaZero_iff.2 ⟨(mem_faceSet_iff.1 hw).1, (mem_faceSet_iff.1 hw).2.1,
      hC.subset (mem_faceSet_iff.1 hw).2.2⟩
  have hseg_lt : ∀ z ∈ faceSet V ε C, z ≠ zStar → ∀ t : ℝ, 0 < t → t ≤ 1 →
      objG 𝒰 h𝒰 β γ ((1 - t) • z + t • zStar) < objG 𝒰 h𝒰 β γ z := by
    intro z hz hne t ht0 ht1
    let zt := (1 - t) • z + t • zStar
    rw [objG_eq_of_mem_deltaZero h𝒰 β γ
        (hface_d0 zt (convex_faceSet ε C hz hzStar_face (by linarith) ht0.le (by ring))),
      objG_eq_of_mem_deltaZero h𝒰 β γ (hface_d0 z hz)]
    have hz_f := mem_faceSet_iff.1 hz; have hz_d := mem_feasibleDomain_iff.1 hz_f.1
    let dx := charVec C - z.fst; let dy := indicatorVec C - z.snd
    have hx_diff : ‖zt.fst‖ ^ 2 - ‖z.fst‖ ^ 2 = - t * (2 - t) * ‖dx‖ ^ 2 := by
      rw [show zt.fst = z.fst + t • dx by
        ext i; change (1 - t) * z.fst i + t * charVec C i = z.fst i + t * (charVec C i - z.fst i)
        ring, norm_add_sq_real, inner_smul_right,
        inner_sub_charVec_eq_neg_norm_sq hC_ne hz_d.1 (hz_f.2.1 ▸ hz_f.2.2), norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hinn_y : 0 ≤ ⟪z.snd, dy⟫ := by
      rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, dy, PiLp.sub_apply]
      by_cases hi : i ∈ C
      · simp only [indicatorVec_apply, hi, ↓reduceIte]
        exact mul_nonneg (sub_nonneg.2 (hz_d.2.2 i).2) (hz_d.2.2 i).1
      · simp [indicatorVec_apply, hi, not_not.1 fun h0 ↦ hi (hz_f.2.2 (mem_supp_iff.2 h0))]
    have hy_diff : t ^ 2 * ‖dy‖ ^ 2 ≤ ‖zt.snd‖ ^ 2 - ‖z.snd‖ ^ 2 := by
      rw [show zt.snd = z.snd + t • dy by
        ext i
        change (1 - t) * z.snd i + t * indicatorVec C i = z.snd i + t * (indicatorVec C i - z.snd i)
        ring, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith
    have hpos_d : 0 < ‖dx‖ ^ 2 + ‖dy‖ ^ 2 := by
      have hsq : 0 < ‖zStar - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))
      rwa [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd] at hsq
    have hterm_y := mul_le_mul_of_nonneg_left hy_diff (by positivity : 0 ≤ 1 / (2 * γ))
    rcases eq_or_lt_of_le (sq_nonneg ‖dx‖) with hdx0 | hdx_pos
    · rw [← hdx0, mul_zero] at hx_diff
      have hdy_pos : 0 < ‖dy‖ ^ 2 := by linarith
      linarith [show 0 < (1 / (2 * γ)) * (t ^ 2 * ‖dy‖ ^ 2) by positivity]
    · have ht2 : 0 < t * (2 - t) := mul_pos ht0 (by linarith)
      have hx_neg : (1 / 2 : ℝ) * (‖zt.fst‖ ^ 2 - ‖z.fst‖ ^ 2) < 0 := by
        rw [hx_diff]; nlinarith [mul_pos ht2 hdx_pos]
      have hy_nn : 0 ≤ (1 / (2 * γ)) * (t ^ 2 * ‖dy‖ ^ 2) := by positivity
      linarith
  have hglob : ∀ z ∈ faceSet V ε C, z ≠ zStar → objG 𝒰 h𝒰 β γ zStar < objG 𝒰 h𝒰 β γ z :=
    fun z hz hne ↦ by simpa using hseg_lt z hz hne 1 zero_lt_one le_rfl
  refine ⟨hzStar_face, hglob, fun z hz ↦ ⟨fun hloc ↦ by_contra fun hne ↦ ?_, fun heq ↦ ?_⟩⟩
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc
    have hcont : Continuous fun t : ℝ ↦ (1 - t) • z + t • zStar := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ (1 - t) • z + t • zStar) (𝓝 0) (𝓝 z) := by
      simpa using hcont.tendsto 0
    obtain ⟨t, ht_ge, ht_Ioc⟩ := (((h0.mono_left nhdsWithin_le_nhds).eventually hloc).and
      (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    exact (hseg_lt z hz hne t ht_Ioc.1 ht_Ioc.2).not_ge
      (ht_ge (convex_faceSet ε C hz hzStar_face (by linarith [ht_Ioc.2]) ht_Ioc.1.le (by ring)))
  · subst heq; rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun w hw ↦
      if hw_eq : w = zStar then by subst hw_eq; exact le_rfl else (hglob w hw hw_eq).le

private lemma kkt_variational_ineq {𝒰 : Finset (SimpleGraph V)} {β γ ε : ℝ}
    {z w : StateVec V} {ν : ℝ} {lamG : SimpleGraph V → ℝ} {μ ψ θ φ δ : V → ℝ} {σ : ℝ}
    (hkkt : IsKKTSystem 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ) (hw : w ∈ feasibleDomain V ε) :
    0 ≤ ⟪avgGradX 𝒰 β z.fst lamG, w.fst - z.fst⟫ +
      ⟪avgGradY 𝒰 γ z.snd lamG, w.snd - z.snd⟫ := by
  have hz_d := mem_feasibleDomain_iff.1 hkkt.feas_domain
  have hw_d := mem_feasibleDomain_iff.1 hw
  have hx_w := Optimization.mem_stdSimplex_iff.1 hw_d.1
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show ∑ i : V, ((w.fst - z.fst) i * avgGradX 𝒰 β z.fst lamG i +
        (w.snd - z.snd) i * avgGradY 𝒰 γ z.snd lamG i) =
      σ * ((∑ i : V, w.fst i) - ∑ i : V, z.fst i) - (∑ i : V, μ i * z.fst i) -
      (∑ i : V, ψ i * z.snd i) + (∑ i : V, θ i * (z.snd i - 1)) -
      (∑ i : V, φ i * (z.fst i - ε * z.snd i)) + (∑ i : V, δ i * (z.fst i - z.snd i)) +
      ∑ i : V, (μ i * w.fst i + ψ i * w.snd i + θ i * (1 - w.snd i) +
        φ i * (w.fst i - ε * w.snd i) + δ i * (w.snd i - w.fst i)) by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, avgGradX_apply, avgGradY_apply]
      linear_combination (w.fst i - z.fst i) * (hkkt.stat_x i) +
        (w.snd i - z.snd i) * (hkkt.stat_y i),
    hx_w.2, (Optimization.mem_stdSimplex_iff.1 hz_d.1).2, sub_self, mul_zero, hkkt.compl_mu,
    hkkt.compl_psi, hkkt.compl_theta, hkkt.compl_phi, hkkt.compl_delta]
  simp only [sub_zero, add_zero, zero_add]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hv := hkkt.dual_vec i
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hv.1 (hx_w.1 i))
    (mul_nonneg hv.2.2.2.1 (hw_d.2.2 i).1))
    (mul_nonneg hv.2.2.2.2 (sub_nonneg.2 (hw_d.2.2 i).2)))
    (mul_nonneg hv.2.1 (sub_nonneg.2 (hw_d.2.1 i).1)))
    (mul_nonneg hv.2.2.1 (sub_nonneg.2 (hw_d.2.1 i).2))

private lemma inner_gradG_sub_of_commonClique (β γ : ℝ) {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsClique (D : Set V)) {z w : StateVec V}
    (hz_x : z.fst ∈ Optimization.stdSimplex V) (hw_x : w.fst ∈ Optimization.stdSimplex V)
    (hsupp_z : supp z.fst ⊆ D) (hsupp_w : supp w.fst ⊆ D) :
    ⟪gradG β γ G z, w - z⟫ = ⟪z.fst, w.fst - z.fst⟫ - (1 / γ) * ⟪z.snd, w.snd - z.snd⟫ := by
  classical
  have hg_on : ∀ v : StateVec V, (∀ i, i ∉ D → v.fst i = 0) →
      gU β γ G v = (1 / 2 : ℝ) * ‖v.fst‖ ^ 2 - (∑ i : V, v.fst i) ^ 2 -
        (1 / (2 * γ)) * ‖v.snd‖ ^ 2 := fun v hv ↦ by
    rw [gU_eq β γ G v, show quadForm (denseRegAdj V - regAdj G) v.fst = 0 by
      rw [quadForm_eq_sum]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [denseRegAdj_sub_regAdj_apply]; split_ifs with h
      · by_cases hiD : i ∈ D <;> by_cases hjD : j ∈ D
        exacts [absurd (hD hiD hjD h.1) h.2, by simp [hv j hjD], by simp [hv i hiD],
          by simp [hv i hiD]]
      · simp, quadForm_denseRegAdj]; ring
  have hout {u : EuclideanSpace ℝ V} (hu : supp u ⊆ D) (i : V) (hi : i ∉ D) : u i = 0 :=
    not_not.1 fun h0 ↦ hi (hu (mem_supp_iff.2 h0))
  have hexp := gU_add_eq β γ G z (w - z)
  rw [add_sub_cancel, hg_on w (hout hsupp_w), hg_on z (hout hsupp_z),
    hg_on (w - z) (fun i hi ↦ by
      rw [WithLp.sub_fst, PiLp.sub_apply, hout hsupp_w i hi, hout hsupp_z i hi, sub_zero]),
    (Optimization.mem_stdSimplex_iff.1 hw_x).2, (Optimization.mem_stdSimplex_iff.1 hz_x).2,
    show ∑ i : V, (w - z).fst i = 0 by
      simp_rw [WithLp.sub_fst, PiLp.sub_apply, Finset.sum_sub_distrib,
        (Optimization.mem_stdSimplex_iff.1 hw_x).2, (Optimization.mem_stdSimplex_iff.1 hz_x).2,
        sub_self],
    WithLp.sub_fst, WithLp.sub_snd,
    show ‖w.fst‖ ^ 2 = ‖z.fst‖ ^ 2 + 2 * ⟪z.fst, w.fst - z.fst⟫ + ‖w.fst - z.fst‖ ^ 2 by
      simpa [add_sub_cancel] using norm_add_sq_real z.fst (w.fst - z.fst),
    show ‖w.snd‖ ^ 2 = ‖z.snd‖ ^ 2 + 2 * ⟪z.snd, w.snd - z.snd⟫ + ‖w.snd - z.snd‖ ^ 2 by
      simpa [add_sub_cancel] using norm_add_sq_real z.snd (w.snd - z.snd)] at hexp
  linarith [show (1 / (2 * γ)) * (2 * ⟪z.snd, w.snd - z.snd⟫) =
    (1 / γ) * ⟪z.snd, w.snd - z.snd⟫ by ring]

/-- Proposition `\ref{prop1}(b)`: any KKT point `(z, ν)` of `epigraphicQCQP` whose support
`supp z.fst = supp z.snd = C` is a common clique across `𝒰` satisfies `z.fst = charVec C`,
`z.snd = indicatorVec C`, `ν = objG 𝒰 h𝒰 β γ z = 1 / (2 |C|) - 1 - (1 / (2 γ)) |C|`, and
`IsMaximalCommonClique 𝒰 C`. -/
theorem prop1_b {𝒰 : Finset (SimpleGraph V)} (h𝒰 : 𝒰.Nonempty) {β γ ε : ℝ}
    (hεle : ε ≤ 1 / (Fintype.card V : ℝ)) (hγ : 0 < γ)
    {z : StateVec V} {ν : ℝ} {lamG : SimpleGraph V → ℝ} {μ ψ θ φ δ : V → ℝ} {σ : ℝ}
    (hkkt : IsKKTSystem 𝒰 β γ ε z ν lamG μ ψ θ φ δ σ)
    {C : Finset V} (hsupp_x : supp z.fst = C) (hsupp_y : supp z.snd = C)
    (hC : IsCommonClique 𝒰 (C : Set V)) :
    z.fst = charVec C ∧ z.snd = indicatorVec C ∧ ν = objG 𝒰 h𝒰 β γ z ∧
      objG 𝒰 h𝒰 β γ z = 1 / (2 * (C.card : ℝ)) - 1 - (1 / (2 * γ)) * (C.card : ℝ) ∧
      IsMaximalCommonClique 𝒰 (C : Set V) := by
  classical
  have hz_d := mem_feasibleDomain_iff.1 hkkt.feas_domain
  have hC_ne : C.Nonempty := hsupp_x ▸ supp_nonempty_of_mem_stdSimplex hz_d.1
  have hlem := kktlem h𝒰 hkkt
  have havg_dir : ∀ {D : Finset V} (hD : IsCommonClique 𝒰 (D : Set V)) {w : StateVec V}
      (hw : w ∈ feasibleDomain V ε) (hCD : C ⊆ D) (hwD : supp w.fst ⊆ D),
      0 ≤ ⟪z.fst, w.fst - z.fst⟫ - (1 / γ) * ⟪z.snd, w.snd - z.snd⟫ :=
    fun {D} hD {w} hw hCD hwD ↦ by
      have hvi := kkt_variational_ineq hkkt hw
      rw [avgGradX_def, avgGradY_def, sum_inner, sum_inner, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun G hG ↦ show (⟪lamG G • gradXG β G z.fst, w.fst - z.fst⟫ +
            ⟪lamG G • gradYG γ z.snd, w.snd - z.snd⟫) =
            lamG G * (⟪z.fst, w.fst - z.fst⟫ - (1 / γ) * ⟪z.snd, w.snd - z.snd⟫) by
          rw [inner_smul_left, inner_smul_left, conj_trivial, ← mul_add,
            ← show ⟪gradG β γ G z, w - z⟫ =
              ⟪gradXG β G z.fst, w.fst - z.fst⟫ + ⟪gradYG γ z.snd, w.snd - z.snd⟫ by
              rw [WithLp.prod_inner_apply]
              change ⟪(gradG β γ G z).fst, (w - z).fst⟫ + ⟪(gradG β γ G z).snd, (w - z).snd⟫ = _
              rw [gradG_fst, gradG_snd, WithLp.sub_fst, WithLp.sub_snd],
            inner_gradG_sub_of_commonClique β γ ((isCommonClique_iff.1 hD) G hG) hz_d.1
              (mem_feasibleDomain_iff.1 hw).1 (hsupp_x ▸ hCD) hwD]),
        ← Finset.sum_mul, hlem.1.1, one_mul] at hvi
      exact hvi
  let w₁ : StateVec V := WithLp.toLp 2 (charVec C, indicatorVec C)
  have htest1 := havg_dir hC (charVec_indicatorVec_mem_feasibleDomain hC_ne hεle)
    Finset.Subset.rfl (by change supp (charVec C) ⊆ C; rw [supp_charVec])
  change 0 ≤ ⟪z.fst, charVec C - z.fst⟫ - (1 / γ) * ⟪z.snd, indicatorVec C - z.snd⟫ at htest1
  have hy_sum : ⟪z.snd, indicatorVec C - z.snd⟫ = ∑ i ∈ C, z.snd i * (1 - z.snd i) := by
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ C) fun i _ hi ↦ by
      simp [PiLp.sub_apply, indicatorVec_apply, hi,
        not_not.1 fun h0 ↦ hi (hsupp_y ▸ mem_supp_iff.2 h0)]]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [RCLike.inner_apply, PiLp.sub_apply, indicatorVec_apply, hi, mul_comm]
  have hy_nn : 0 ≤ ∑ i ∈ C, z.snd i * (1 - z.snd i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz_d.2.2 i).1 (sub_nonneg.2 (hz_d.2.2 i).2)
  rw [inner_sub_charVec_eq_neg_norm_sq hC_ne hz_d.1 hsupp_x.le, hy_sum] at htest1
  have h1g_pos : 0 < 1 / γ := one_div_pos.2 hγ
  have hx_eq : z.fst = charVec C :=
    (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      (by nlinarith [sq_nonneg ‖charVec C - z.fst‖, mul_nonneg h1g_pos.le hy_nn])))).symm
  have hy_eq : z.snd = indicatorVec C := by
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hz_d.2.2 i).1 (sub_nonneg.2 (hz_d.2.2 i).2)).1
      (le_antisymm (nonpos_of_mul_nonpos_right
        (by nlinarith [sq_nonneg ‖charVec C - z.fst‖]) h1g_pos) hy_nn)
    ext i; rw [indicatorVec_apply]; split_ifs with hi
    · exact (mul_eq_zero.1 (hterm0 i hi)).elim
        (fun h0 ↦ absurd h0 (mem_supp_iff.1 (hsupp_y.symm ▸ hi))) fun h1 ↦ by linarith
    · exact not_not.1 fun h0 ↦ hi (hsupp_y ▸ mem_supp_iff.2 h0)
  have hobj_val : objG 𝒰 h𝒰 β γ z =
      1 / (2 * (C.card : ℝ)) - 1 - (1 / (2 * γ)) * (C.card : ℝ) := by
    rw [show z = w₁ from WithLp.ofLp_injective 2 (Prod.ext hx_eq hy_eq)]
    exact objG_charVec_indicatorVec_eq h𝒰 β γ hεle hC hC_ne
  have hmax : IsMaximalCommonClique 𝒰 (C : Set V) := by
    rw [isMaximalCommonClique_finset_iff]; refine ⟨hC, fun i hi hD_cl ↦ ?_⟩
    let D := insert i C
    have htest2 := havg_dir hD_cl
      (charVec_indicatorVec_mem_feasibleDomain (Finset.insert_nonempty i C) hεle)
      (Finset.subset_insert i C) (by change supp (charVec D) ⊆ D; rw [supp_charVec])
    change 0 ≤ ⟪z.fst, charVec D - z.fst⟫ - (1 / γ) * ⟪z.snd, indicatorVec D - z.snd⟫ at htest2
    rw [hx_eq, hy_eq, show ⟪indicatorVec C, indicatorVec D - indicatorVec C⟫ = 0 by
      rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, indicatorVec_apply]
      by_cases hj : j ∈ C <;> simp [hj, D], mul_zero, sub_zero] at htest2
    have hix_lt : ⟪charVec C, charVec D - charVec C⟫ < 0 := by
      rw [inner_sub_right, real_inner_comm (charVec D) (charVec C),
        inner_charVec_eq_inv_card (charVec_mem_stdSimplex hC_ne)
          (by rw [supp_charVec]; exact Finset.subset_insert i C),
        real_inner_self_eq_norm_sq, norm_sq_charVec hC_ne,
        show (D.card : ℝ) = (C.card : ℝ) + 1 by
          dsimp only [D]; rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]]
      linarith [one_div_lt_one_div_of_lt (Nat.cast_pos.2 hC_ne.card_pos)
        (by linarith : (C.card : ℝ) < (C.card : ℝ) + 1)]
    linarith
  exact ⟨hx_eq, hy_eq, hlem.2.2.2.2.2.2.symm, hobj_val, hmax⟩

end Prop1

end Papers.arxiv_2601_05644
