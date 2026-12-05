module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.CoordChange

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Variable Elimination Maps, Implicit Existence, and Taylor Identities

Core definitions, implicit-function existence, and Appendix A.2 Jacobian and higher-order Taylor
claims for Section 3.5 (*Eliminating variables*, Proposition `\label{prop:elimination}`) of Murad
Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), inside `namespace Papers.arxiv_2609_07265`, under standard
Lean axioms.

## Main declarations
- `elimReduced`, `elimGraph`, `elimTriangular`, `elimReducedFst`, `elimBlockEquiv`: reduced,
  graph, and triangularised maps $f$, $g$, $F = (f, g)$, symmetric first-component reduction,
  and invertible upper-triangular prefactor $M$.
- `exists_implicit_elimination`, `exists_implicit_elimination_fst`: existence and $C^k$
  regularity of local implicit variable-elimination maps via the Banach-space implicit function
  theorem.
- `elimination_stateJac_phi`, `elimination_stateJac_triangular_apply`,
  `elimination_stateJac_triangular_eq_mul`, `elimination_mem_ker_iff`, `elimination_range_mul_iff`,
  `elimination_range_triangular_iff`: Appendix A.2 Jacobian factorization $J = M \hat{J}$ and
  kernel/range equivalences (including Claim 5).
- `elimination_quadForm_triangular`, `elimination_quadForm_eq_mul`,
  `elimination_paramPartial_triangular`, `elimination_paramPartial_eq_mul`,
  `elimination_cuspDiff_triangular`, `elimination_cuspDiff_eq_mul`,
  `elimination_dirParamDeriv_triangular`, `elimination_dirParamDeriv_eq_mul`,
  `elimination_cuspTransversality_triangular`, `elimination_cuspTransversality_triangular_fst`,
  `elimination_cuspTransversality_eq_mul`: Appendix A.2 Claims 1–4 and 7–10 Taylor identities.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.5 (lines
  378–401) and Appendix A.2 (lines 1262–1310).

## Formalization Notes
None (in Appendix A.2 line 1299, the prose note writes $h_2 = B^{(\phi)}(q_1, q_1) + \phi_x h_1$
whereas $g(x, y, \beta) = y - \phi(x, \beta)$ gives $h_2 = \phi_x h_1 - B^{(\phi)}(q_1, q_1)$;
this cancels identically in $C^{(\hat{F})}(q, q, q) - 3 B^{(\hat{F})}(q, h)$ and affects no claim
or theorem statement).
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Set Topology
open scoped ContDiff

/-! ### Part 1: Elimination Map Definitions and Implicit Function Existence -/

section EliminationDefs

variable {E₁ E₂ : Type*} {m : ℕ}

/-- The reduced map $f(x, \beta) = \hat{f}((x, \phi(x, \beta)), \beta)$ obtained by eliminating
the second state variable via $y = \phi(x, \beta)$. -/
def elimReduced (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁) (φ : E₁ × (Fin m → ℝ) → E₂)
    (q : E₁ × (Fin m → ℝ)) : E₁ :=
  f_hat ((q.1, φ q), q.2)

theorem elimReduced_def (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁) (φ : E₁ × (Fin m → ℝ) → E₂) :
    elimReduced f_hat φ = fun q ↦ f_hat ((q.1, φ q), q.2) := by
  ext q; rw [elimReduced]

@[simp, grind =]
theorem elimReduced_apply (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁) (φ : E₁ × (Fin m → ℝ) → E₂)
    (q : E₁ × (Fin m → ℝ)) :
    elimReduced f_hat φ q = f_hat ((q.1, φ q), q.2) := by
  rw [elimReduced]

/-- The graph-equation map $g((x, y), \beta) = y - \phi(x, \beta)$ associated with $y = \phi$. -/
def elimGraph [Sub E₂] (φ : E₁ × (Fin m → ℝ) → E₂) (p : (E₁ × E₂) × (Fin m → ℝ)) : E₂ :=
  p.1.2 - φ (p.1.1, p.2)

theorem elimGraph_def [Sub E₂] (φ : E₁ × (Fin m → ℝ) → E₂) :
    elimGraph φ = fun p ↦ p.1.2 - φ (p.1.1, p.2) := by
  ext p; rw [elimGraph]

@[simp, grind =]
theorem elimGraph_apply [Sub E₂] (φ : E₁ × (Fin m → ℝ) → E₂) (p : (E₁ × E₂) × (Fin m → ℝ)) :
    elimGraph φ p = p.1.2 - φ (p.1.1, p.2) := by
  rw [elimGraph]

/-- The triangularised map $F((x, y), \beta) = (f(x, \beta), y - \phi(x, \beta))$. -/
def elimTriangular [Sub E₂] (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁) (φ : E₁ × (Fin m → ℝ) → E₂)
    (p : (E₁ × E₂) × (Fin m → ℝ)) : E₁ × E₂ :=
  (elimReduced f_hat φ (p.1.1, p.2), elimGraph φ p)

theorem elimTriangular_def [Sub E₂] (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁)
    (φ : E₁ × (Fin m → ℝ) → E₂) :
    elimTriangular f_hat φ = fun p ↦ (elimReduced f_hat φ (p.1.1, p.2), elimGraph φ p) := by
  ext p <;> rw [elimTriangular]

@[simp, grind =]
theorem elimTriangular_apply [Sub E₂] (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁)
    (φ : E₁ × (Fin m → ℝ) → E₂) (p : (E₁ × E₂) × (Fin m → ℝ)) :
    elimTriangular f_hat φ p = (elimReduced f_hat φ (p.1.1, p.2), elimGraph φ p) := by
  rw [elimTriangular]

/-- The reduced map $g(y, \beta) = \hat{g}((\phi(y, \beta), y), \beta)$ obtained by eliminating
the first state variable via $x = \phi(y, \beta)$. -/
def elimReducedFst (g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂) (φ : E₂ × (Fin m → ℝ) → E₁)
    (q : E₂ × (Fin m → ℝ)) : E₂ :=
  g_hat ((φ q, q.1), q.2)

theorem elimReducedFst_def (g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂) (φ : E₂ × (Fin m → ℝ) → E₁) :
    elimReducedFst g_hat φ = fun q ↦ g_hat ((φ q, q.1), q.2) := by
  ext q; rw [elimReducedFst]

@[simp, grind =]
theorem elimReducedFst_apply (g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂) (φ : E₂ × (Fin m → ℝ) → E₁)
    (q : E₂ × (Fin m → ℝ)) :
    elimReducedFst g_hat φ q = g_hat ((φ q, q.1), q.2) := by
  rw [elimReducedFst]

/-- The invertible upper-block operator
$M = \begin{pmatrix} I & -\hat{f}_y \hat{g}_y^{-1} \\ 0 & \hat{g}_y^{-1} \end{pmatrix}$ on
$E_1 \times E_2$ appearing in Appendix A.2 (`J = M \hat{J}`). -/
noncomputable def elimBlockEquiv [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁) (p₀ : (E₁ × E₂) × (Fin m → ℝ))
    (e_gy : E₂ ≃L[ℝ] E₂) : (E₁ × E₂) ≃L[ℝ] (E₁ × E₂) :=
  let fy : E₂ →L[ℝ] E₁ := (stateJac f_hat p₀).comp (.inr ℝ E₁ E₂)
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E₁ E₂ -
        fy.comp (e_gy.symm.toContinuousLinearMap.comp (.snd ℝ E₁ E₂))).prod
      (e_gy.symm.toContinuousLinearMap.comp (.snd ℝ E₁ E₂)))
    ((ContinuousLinearMap.fst ℝ E₁ E₂ + fy.comp (.snd ℝ E₁ E₂)).prod
      (e_gy.toContinuousLinearMap.comp (.snd ℝ E₁ E₂)))
    (fun ⟨w₁, w₂⟩ ↦ by ext <;> simp [fy])
    (fun ⟨z₁, z₂⟩ ↦ by ext <;> simp [fy])

@[simp, grind =]
theorem elimBlockEquiv_apply [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁) (p₀ : (E₁ × E₂) × (Fin m → ℝ))
    (e_gy : E₂ ≃L[ℝ] E₂) (w : E₁ × E₂) :
    elimBlockEquiv f_hat p₀ e_gy w =
      (w.1 - stateJac f_hat p₀ (0, e_gy.symm w.2), e_gy.symm w.2) := by
  simp [elimBlockEquiv]

@[simp, grind =]
theorem elimBlockEquiv_symm_apply [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁) (p₀ : (E₁ × E₂) × (Fin m → ℝ))
    (e_gy : E₂ ≃L[ℝ] E₂) (z : E₁ × E₂) :
    (elimBlockEquiv f_hat p₀ e_gy).symm z =
      (z.1 + stateJac f_hat p₀ (0, z.2), e_gy z.2) := by
  simp [elimBlockEquiv]

end EliminationDefs

section ImplicitExistence

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] {m : ℕ}

/-- Local implicit-function existence for eliminating the second state variable $y \in E_2$ from
$\hat{g}((x, y), \beta) = 0$ around $((x_0, y_0), \beta_0)$ when $\hat{g}_y(p_0)$ is invertible. -/
theorem exists_implicit_elimination {k : ℕ∞ω} (hk : k ≠ 0)
    {g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂} {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ}
    (hg_hat : ContDiffAt ℝ k g_hat ((x₀, y₀), β₀)) (hg0 : g_hat ((x₀, y₀), β₀) = 0)
    (e_gy : E₂ ≃L[ℝ] E₂)
    (he_gy : e_gy.toContinuousLinearMap = fderiv ℝ (fun y ↦ g_hat ((x₀, y), β₀)) y₀) :
    ∃ φ : E₁ × (Fin m → ℝ) → E₂,
      φ (x₀, β₀) = y₀ ∧ ContDiffAt ℝ k φ (x₀, β₀) ∧
        ∀ᶠ q in 𝓝 (x₀, β₀), g_hat ((q.1, φ q), q.2) = 0 := by
  let G : (E₁ × (Fin m → ℝ)) × E₂ → E₂ := fun r ↦ g_hat ((r.1.1, r.2), r.1.2)
  have hrearr : ContDiffAt ℝ k
      (fun r : (E₁ × (Fin m → ℝ)) × E₂ ↦ ((r.1.1, r.2), r.1.2)) ((x₀, β₀), y₀) :=
    (contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd
  have hG : ContDiffAt ℝ k G ((x₀, β₀), y₀) := hg_hat.comp ((x₀, β₀), y₀) hrearr
  have hG_inr : fderiv ℝ G ((x₀, β₀), y₀) ∘L .inr ℝ (E₁ × (Fin m → ℝ)) E₂ =
      e_gy.toContinuousLinearMap := by
    have hcomp := (hG.differentiableAt hk).hasFDerivAt.comp y₀
      (hasFDerivAt_prodMk_right (x₀, β₀) y₀)
    exact hcomp.fderiv.symm.trans he_gy.symm
  have hinv : (fderiv ℝ G ((x₀, β₀), y₀) ∘L .inr ℝ (E₁ × (Fin m → ℝ)) E₂).IsInvertible :=
    hG_inr ▸ ⟨e_gy, rfl⟩
  refine ⟨hG.implicitFunction hk hinv, hG.implicitFunction_apply_self hk hinv,
    hG.contDiffAt_implicitFunction hk hinv, ?_⟩
  exact (hG.eventually_apply_implicitFunction hk hinv).mono fun q hq ↦ by simpa [G, hg0] using hq

/-- Symmetric local implicit-function existence for eliminating the first state variable
$x \in E_1$ from $\hat{f}((x, y), \beta) = 0$ around $((x_0, y_0), \beta_0)$ when
$\hat{f}_x(p_0)$ is invertible. -/
theorem exists_implicit_elimination_fst {k : ℕ∞ω} (hk : k ≠ 0)
    {f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁} {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ}
    (hf_hat : ContDiffAt ℝ k f_hat ((x₀, y₀), β₀)) (hf0 : f_hat ((x₀, y₀), β₀) = 0)
    (e_fx : E₁ ≃L[ℝ] E₁)
    (he_fx : e_fx.toContinuousLinearMap = fderiv ℝ (fun x ↦ f_hat ((x, y₀), β₀)) x₀) :
    ∃ φ : E₂ × (Fin m → ℝ) → E₁,
      φ (y₀, β₀) = x₀ ∧ ContDiffAt ℝ k φ (y₀, β₀) ∧
        ∀ᶠ q in 𝓝 (y₀, β₀), f_hat ((φ q, q.1), q.2) = 0 := by
  let swap := ContinuousLinearEquiv.prodComm ℝ E₂ E₁
  have hsw : ContDiffAt ℝ k (fun p : (E₂ × E₁) × (Fin m → ℝ) ↦ f_hat (swap p.1, p.2))
      ((y₀, x₀), β₀) :=
    hf_hat.comp ((y₀, x₀), β₀) ((swap.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk
      contDiffAt_snd)
  exact exists_implicit_elimination hk hsw hf0 e_fx he_fx

end ImplicitExistence

/-! ### Part 2: Product, Graph, and Composite Taylor Calculus Helpers -/

section EliminationCalculus

private lemma contDiffAt_stateJac_local {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {k : ℕ∞ω} {f : X × (Fin m → ℝ) → G} {p₀ : X × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ (k + 1) f p₀) : ContDiffAt ℝ k (stateJac f) p₀ := by
  have hev : stateJac f =ᶠ[𝓝 p₀] fun z ↦ (fderiv ℝ f z).comp (.inl ℝ X (Fin m → ℝ)) := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp)] with z hz
    exact stateJac_eq_fderiv_comp_inl (hz.differentiableAt one_ne_zero)
  exact ((hf.fderiv_right le_rfl).clm_comp contDiffAt_const).congr_of_eventuallyEq hev

private lemma fderiv_stateJac_apply_local {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {f : X × (Fin m → ℝ) → G} {p₀ : X × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 2 f p₀) (q u : X) (v : Fin m → ℝ) :
    DifferentiableAt ℝ (fun z ↦ stateJac f z q) p₀ ∧
      fderiv ℝ (fun z ↦ stateJac f z q) p₀ (u, v) =
        quadForm f p₀ u q + fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 v := by
  have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
  have hdiff : DifferentiableAt ℝ (fun z ↦ stateJac f z q) p₀ :=
    ((contDiffAt_stateJac_local (k := 1) (h2 ▸ hf)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const q)
  refine ⟨hdiff, ?_⟩
  rw [show (u, v) = (u, 0) + (0, v) by simp, map_add]
  have hinl : fderiv ℝ (fun z ↦ stateJac f z q) p₀ (u, 0) =
      fderiv ℝ (fun y ↦ stateJac f (y, p₀.2) q) p₀.1 u := by
    have hcomp := (hdiff.hasFDerivAt.comp p₀.1
      (hasFDerivAt_prodMk_left p₀.1 p₀.2 : HasFDerivAt _ (.inl ℝ X (Fin m → ℝ)) p₀.1)).fderiv
    exact (DFunLike.congr_fun hcomp u).symm
  have hinr : fderiv ℝ (fun z ↦ stateJac f z q) p₀ (0, v) =
      fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 v := by
    have hcomp := (hdiff.hasFDerivAt.comp p₀.2
      (hasFDerivAt_prodMk_right p₀.1 p₀.2 : HasFDerivAt _ (.inr ℝ X (Fin m → ℝ)) p₀.2)).fderiv
    exact (DFunLike.congr_fun hcomp v).symm
  have hy_cd : ContDiffAt ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1 :=
    hf.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hy_eq : fderiv ℝ (fun y ↦ stateJac f (y, p₀.2) q) p₀.1 u = quadForm f p₀ u q := by
    have hfun : (fun y ↦ stateJac f (y, p₀.2) q) = fun y ↦ fderiv ℝ (fun y' ↦ f (y', p₀.2)) y q :=
      funext fun y ↦ stateJac_apply f (y, p₀.2) q
    rw [hfun, (hy_cd.hasFDerivAt_fderiv_apply le_rfl q).fderiv, ContinuousLinearMap.flip_apply,
      quadForm_eq_fderiv_fderiv]
  rw [hinl, hinr, hy_eq]

private lemma iteratedDeriv_three_comp_local {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {γ : ℝ → X} (hg : ContDiffAt ℝ 3 g (γ 0)) (hγ : ContDiffAt ℝ 3 γ 0) :
    iteratedDeriv 3 (g ∘ γ) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ 0) (_root_.deriv γ 0) (_root_.deriv γ 0)
          (_root_.deriv γ 0) +
        3 • fderiv ℝ (fderiv ℝ g) (γ 0) (_root_.deriv γ 0) (iteratedDeriv 2 γ 0) +
        fderiv ℝ g (γ 0) (iteratedDeriv 3 γ 0) := by
  have hev2 : iteratedDeriv 2 (g ∘ γ) =ᶠ[𝓝 0] fun t ↦
      fderiv ℝ (fderiv ℝ g) (γ t) (_root_.deriv γ t) (_root_.deriv γ t) +
        fderiv ℝ g (γ t) (iteratedDeriv 2 γ t) := by
    filter_upwards [hγ.continuousAt.eventually
        ((hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)),
      (hγ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)] with t hgt hγt
    exact TauCeti.iteratedDeriv_two_comp hgt hγt
  have hγ_d0 : HasDerivAt γ (_root_.deriv γ 0) 0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd1_cd : ContDiffAt ℝ 2 (_root_.deriv γ) 0 :=
    (hγ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hd1_has : HasDerivAt (_root_.deriv γ) (iteratedDeriv 2 γ 0) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd1_cd.differentiableAt (by norm_num)).hasDerivAt
  have hd2_eq : iteratedDeriv 2 γ = fun t ↦ fderiv ℝ (_root_.deriv γ) t 1 := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
  have hd2_has : HasDerivAt (iteratedDeriv 2 γ) (iteratedDeriv 3 γ 0) 0 := by
    have hcd : ContDiffAt ℝ 1 (iteratedDeriv 2 γ) 0 := by
      rw [hd2_eq]; exact (hd1_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have h0 := (hcd.differentiableAt one_ne_zero).hasDerivAt
    rwa [← iteratedDeriv_succ] at h0
  have hDg : HasDerivAt (fun t ↦ fderiv ℝ g (γ t))
      (fderiv ℝ (fderiv ℝ g) (γ 0) (_root_.deriv γ 0)) 0 :=
    (hg.hasFDerivAt_fderiv (by norm_num)).comp_hasDerivAt 0 hγ_d0
  have hD2g : HasDerivAt (fun t ↦ fderiv ℝ (fderiv ℝ g) (γ t))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (γ 0) (_root_.deriv γ 0)) 0 :=
    ((hg.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv le_rfl).comp_hasDerivAt 0 hγ_d0
  have htot := ((hD2g.clm_apply hd1_has).clm_apply hd1_has).fun_add (hDg.clm_apply hd2_has)
  have hsymm : fderiv ℝ (fderiv ℝ g) (γ 0) (iteratedDeriv 2 γ 0) (_root_.deriv γ 0) =
      fderiv ℝ (fderiv ℝ g) (γ 0) (_root_.deriv γ 0) (iteratedDeriv 2 γ 0) :=
    ((hg.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).isSymmSndFDerivAt (by simp)).eq _ _
  rw [iteratedDeriv_succ, hev2.deriv_eq, htot.deriv, add_apply, hsymm,
    show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]; abel

section ProdDerivatives

variable {X G₁ G₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  {m : ℕ} {P₁ : X × (Fin m → ℝ) → G₁} {P₂ : X × (Fin m → ℝ) → G₂} {p₀ : X × (Fin m → ℝ)}

private lemma prodMk_stateJac (h₁ : ContDiffAt ℝ 1 P₁ p₀) (h₂ : ContDiffAt ℝ 1 P₂ p₀) :
    stateJac (fun p ↦ (P₁ p, P₂ p)) p₀ = (stateJac P₁ p₀).prod (stateJac P₂ p₀) := by
  have hd₁ : DifferentiableAt ℝ (fun y ↦ P₁ (y, p₀.2)) p₀.1 :=
    (h₁.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hd₂ : DifferentiableAt ℝ (fun y ↦ P₂ (y, p₀.2)) p₀.1 :=
    (h₂.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  rw [stateJac_def, stateJac_def, stateJac_def, hd₁.fderiv_prodMk hd₂]

private lemma prodMk_paramDeriv (h₁ : ContDiffAt ℝ 1 P₁ p₀) (h₂ : ContDiffAt ℝ 1 P₂ p₀) :
    paramDeriv (fun p ↦ (P₁ p, P₂ p)) p₀ = (paramDeriv P₁ p₀).prod (paramDeriv P₂ p₀) := by
  have hd₁ : DifferentiableAt ℝ (fun β ↦ P₁ (p₀.1, β)) p₀.2 :=
    (h₁.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hd₂ : DifferentiableAt ℝ (fun β ↦ P₂ (p₀.1, β)) p₀.2 :=
    (h₂.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  rw [paramDeriv_def, paramDeriv_def, paramDeriv_def, hd₁.fderiv_prodMk hd₂]

private lemma prodMk_paramPartial (h₁ : ContDiffAt ℝ 1 P₁ p₀) (h₂ : ContDiffAt ℝ 1 P₂ p₀)
    (i : Fin m) :
    paramPartial (fun p ↦ (P₁ p, P₂ p)) p₀ i = (paramPartial P₁ p₀ i, paramPartial P₂ p₀ i) := by
  rw [paramPartial_def, paramPartial_def, paramPartial_def, prodMk_paramDeriv h₁ h₂]; rfl

private lemma prodMk_quadForm (h₁ : ContDiffAt ℝ 2 P₁ p₀) (h₂ : ContDiffAt ℝ 2 P₂ p₀)
    (u v : X) :
    quadForm (fun p ↦ (P₁ p, P₂ p)) p₀ u v = (quadForm P₁ p₀ u v, quadForm P₂ p₀ u v) := by
  have hsl₁ : ContDiffAt ℝ 2 (fun y ↦ P₁ (y, p₀.2)) p₀.1 :=
    h₁.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hsl₂ : ContDiffAt ℝ 2 (fun y ↦ P₂ (y, p₀.2)) p₀.1 :=
    h₂.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hsl := hsl₁.prodMk hsl₂
  simp only [quadForm_def]
  refine Prod.ext ?_ ?_
  · have hcomp := (ContinuousLinearMap.fst ℝ G₁ G₂).iteratedFDeriv_comp_left hsl (i := 2) le_rfl
    exact (DFunLike.congr_fun hcomp ![u, v]).symm
  · have hcomp := (ContinuousLinearMap.snd ℝ G₁ G₂).iteratedFDeriv_comp_left hsl (i := 2) le_rfl
    exact (DFunLike.congr_fun hcomp ![u, v]).symm

private lemma prodMk_cubicForm (h₁ : ContDiffAt ℝ 3 P₁ p₀) (h₂ : ContDiffAt ℝ 3 P₂ p₀)
    (u₁ u₂ u₃ : X) :
    cubicForm (fun p ↦ (P₁ p, P₂ p)) p₀ u₁ u₂ u₃ =
      (cubicForm P₁ p₀ u₁ u₂ u₃, cubicForm P₂ p₀ u₁ u₂ u₃) := by
  have hsl₁ : ContDiffAt ℝ 3 (fun y ↦ P₁ (y, p₀.2)) p₀.1 :=
    h₁.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hsl₂ : ContDiffAt ℝ 3 (fun y ↦ P₂ (y, p₀.2)) p₀.1 :=
    h₂.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hsl := hsl₁.prodMk hsl₂
  simp only [cubicForm_def]
  refine Prod.ext ?_ ?_
  · have hcomp := (ContinuousLinearMap.fst ℝ G₁ G₂).iteratedFDeriv_comp_left hsl (i := 3) le_rfl
    exact (DFunLike.congr_fun hcomp ![u₁, u₂, u₃]).symm
  · have hcomp := (ContinuousLinearMap.snd ℝ G₁ G₂).iteratedFDeriv_comp_left hsl (i := 3) le_rfl
    exact (DFunLike.congr_fun hcomp ![u₁, u₂, u₃]).symm

private lemma prodMk_dirParamStateJac (h₁ : ContDiffAt ℝ 2 P₁ p₀) (h₂ : ContDiffAt ℝ 2 P₂ p₀)
    (i j : Fin m) (K₁ K₂ : ℝ) (q : X) :
    dirParamStateJac (fun p ↦ (P₁ p, P₂ p)) p₀ i j K₁ K₂ q =
      (dirParamStateJac P₁ p₀ i j K₁ K₂ q, dirParamStateJac P₂ p₀ i j K₁ K₂ q) := by
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := mem_nhds_prod_iff.mp
    ((h₁.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
  obtain ⟨U₂, hU₂, V₂, hV₂, hUV₂⟩ := mem_nhds_prod_iff.mp
    ((h₂.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
  have hev : (fun β ↦ stateJac (fun p ↦ (P₁ p, P₂ p)) (p₀.1, β) q) =ᶠ[𝓝 p₀.2]
      fun β ↦ (stateJac P₁ (p₀.1, β) q, stateJac P₂ (p₀.1, β) q) := by
    filter_upwards [hV₁, hV₂] with β hβ₁ hβ₂
    rw [prodMk_stateJac (hUV₁ (mk_mem_prod (mem_of_mem_nhds hU₁) hβ₁))
      (hUV₂ (mk_mem_prod (mem_of_mem_nhds hU₂) hβ₂))]
    rfl
  have hd₁ : DifferentiableAt ℝ (fun β ↦ stateJac P₁ (p₀.1, β) q) p₀.2 :=
    ((fderiv_stateJac_apply_local h₁ q 0 0).1).comp (f := fun β ↦ (p₀.1, β)) p₀.2
      ((differentiableAt_const p₀.1).prodMk differentiableAt_id)
  have hd₂ : DifferentiableAt ℝ (fun β ↦ stateJac P₂ (p₀.1, β) q) p₀.2 :=
    ((fderiv_stateJac_apply_local h₂ q 0 0).1).comp (f := fun β ↦ (p₀.1, β)) p₀.2
      ((differentiableAt_const p₀.1).prodMk differentiableAt_id)
  rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv,
    hev.fderiv_eq, hd₁.fderiv_prodMk hd₂]
  rfl

end ProdDerivatives

section GraphAndCompositeDerivatives

variable {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : ℕ} {φ : E₁ × (Fin m → ℝ) → E₂} {H : (E₁ × E₂) × (Fin m → ℝ) → G}
  {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ}

private lemma contDiffAt_elimGraph {k : ℕ∞ω} (hφ : ContDiffAt ℝ k φ (x₀, β₀)) :
    ContDiffAt ℝ k (elimGraph φ) ((x₀, y₀), β₀) := by
  rw [elimGraph_def]
  exact contDiffAt_fst.snd.sub (hφ.comp ((x₀, y₀), β₀) (contDiffAt_fst.fst.prodMk contDiffAt_snd))

private lemma elimGraph_stateJac_apply (hφ : ContDiffAt ℝ 1 φ (x₀, β₀)) (u : E₁ × E₂) :
    stateJac (elimGraph φ) ((x₀, y₀), β₀) u = u.2 - stateJac φ (x₀, β₀) u.1 := by
  have hφ_sl : DifferentiableAt ℝ (fun x ↦ φ (x, β₀)) x₀ :=
    (hφ.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun z : E₁ × E₂ ↦ z.2 - φ (z.1, β₀))
      (ContinuousLinearMap.snd ℝ E₁ E₂ - (stateJac φ (x₀, β₀)).comp (.fst ℝ E₁ E₂)) (x₀, y₀) := by
    refine (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.sub ?_
    rw [stateJac_def]
    exact hφ_sl.hasFDerivAt.comp (x₀, y₀) (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt
  rw [stateJac_apply, elimGraph_def, hd.fderiv]; rfl

private lemma elimGraph_paramPartial (hφ : ContDiffAt ℝ 1 φ (x₀, β₀)) (i : Fin m) :
    paramPartial (elimGraph φ) ((x₀, y₀), β₀) i = -paramPartial φ (x₀, β₀) i := by
  have hφ_β : DifferentiableAt ℝ (fun β ↦ φ (x₀, β)) β₀ :=
    (hφ.comp β₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun β ↦ y₀ - φ (x₀, β)) (-paramDeriv φ (x₀, β₀)) β₀ := by
    rw [paramDeriv_def]
    have h := (hasFDerivAt_const y₀ β₀).fun_sub hφ_β.hasFDerivAt
    rwa [zero_sub] at h
  rw [paramPartial_def, paramPartial_def, paramDeriv_def, elimGraph_def, hd.fderiv]; rfl

private lemma elimGraph_quadForm (hφ : ContDiffAt ℝ 2 φ (x₀, β₀)) (u v : E₁ × E₂) :
    quadForm (elimGraph φ) ((x₀, y₀), β₀) u v = -quadForm φ (x₀, β₀) u.1 v.1 := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
  have hev : fderiv ℝ (fun z : E₁ × E₂ ↦ elimGraph φ (z, β₀)) =ᶠ[𝓝 (x₀, y₀)]
      fun z ↦ ContinuousLinearMap.snd ℝ E₁ E₂ -
        (fderiv ℝ (fun x ↦ φ (x, β₀)) z.1).comp (.fst ℝ E₁ E₂) := by
    filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (x₀, y₀)).eventually hU] with z hz
    have hcd : ContDiffAt ℝ 1 φ (z.1, β₀) := hUV (mk_mem_prod hz (mem_of_mem_nhds hV))
    exact ContinuousLinearMap.ext fun w ↦ by
      simpa [stateJac_def] using elimGraph_stateJac_apply hcd w
  have hφ_sl : ContDiffAt ℝ 2 (fun x ↦ φ (x, β₀)) x₀ :=
    hφ.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hcomp_d : HasFDerivAt
      (fun z : E₁ × E₂ ↦ fderiv ℝ (fun x ↦ φ (x, β₀)) z.1 v.1)
      (((fderiv ℝ (fderiv ℝ fun x ↦ φ (x, β₀)) x₀).flip v.1).comp (.fst ℝ E₁ E₂)) (x₀, y₀) :=
    (hφ_sl.hasFDerivAt_fderiv_apply le_rfl v.1).comp (f := Prod.fst) (x₀, y₀)
      (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt
  have hev_v : (fun z : E₁ × E₂ ↦ fderiv ℝ (fun z' ↦ elimGraph φ (z', β₀)) z v) =ᶠ[𝓝 (x₀, y₀)]
      fun z ↦ v.2 - fderiv ℝ (fun x ↦ φ (x, β₀)) z.1 v.1 :=
    hev.mono fun z hz ↦ DFunLike.congr_fun hz v
  have hd_g : DifferentiableAt ℝ (fderiv ℝ fun z : E₁ × E₂ ↦ elimGraph φ (z, β₀)) (x₀, y₀) := by
    have hg2 : ContDiffAt ℝ 2 (fun z : E₁ × E₂ ↦ elimGraph φ (z, β₀)) (x₀, y₀) :=
      (contDiffAt_elimGraph hφ).comp (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)
    exact (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [quadForm_eq_fderiv_fderiv, quadForm_eq_fderiv_fderiv]
  have happ : fderiv ℝ (fderiv ℝ fun z : E₁ × E₂ ↦ elimGraph φ (z, β₀)) (x₀, y₀) u v =
      fderiv ℝ (fun z : E₁ × E₂ ↦ fderiv ℝ (fun z' ↦ elimGraph φ (z', β₀)) z v) (x₀, y₀) u := by
    rw [fderiv_clm_apply hd_g (differentiableAt_const v)]; simp
  rw [happ, hev_v.fderiv_eq, ((hasFDerivAt_const v.2 (x₀, y₀)).fun_sub hcomp_d).fderiv]
  simp

private lemma elimGraph_cubicForm_diag (hφ : ContDiffAt ℝ 3 φ (x₀, β₀)) (q : E₁ × E₂) :
    cubicForm (elimGraph φ) ((x₀, y₀), β₀) q q q = -cubicForm φ (x₀, β₀) q.1 q.1 q.1 := by
  have hg_sl : ContDiffAt ℝ 3 (fun z : E₁ × E₂ ↦ elimGraph φ (z, β₀)) (x₀, y₀) :=
    (contDiffAt_elimGraph hφ).comp (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)
  have hφ_sl : ContDiffAt ℝ 3 (fun x ↦ φ (x, β₀)) x₀ :=
    hφ.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  rw [cubicForm_diag_eq_iteratedDeriv_three hg_sl q,
    cubicForm_diag_eq_iteratedDeriv_three hφ_sl q.1]
  let l : ℝ → E₂ := fun t ↦ y₀ + t • q.2
  let r : ℝ → E₂ := fun t ↦ φ (x₀ + t • q.1, β₀)
  have hl1 : _root_.deriv l = fun _ ↦ q.2 := by
    ext t; simpa [l] using (((hasDerivAt_id t).smul_const q.2).const_add y₀).deriv
  have hl3 : iteratedDeriv 3 l 0 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one, hl1]
    simp
  have hl_cd : ContDiffAt ℝ 3 l 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hr_cd : ContDiffAt ℝ 3 r 0 :=
    (show ContDiffAt ℝ 3 (fun x ↦ φ (x, β₀)) (x₀ + (0 : ℝ) • q.1) by simpa using hφ_sl).comp
      (f := fun t : ℝ ↦ x₀ + t • q.1) 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hfun : (fun t : ℝ ↦ elimGraph φ ((x₀, y₀) + t • q, β₀)) = l - r := by
    ext t; simp [elimGraph_apply, l, r]
  have hsub : iteratedDeriv 3 (l - r) 0 = iteratedDeriv 3 l 0 - iteratedDeriv 3 r 0 := by
    have h1 : _root_.deriv (l - r) =ᶠ[𝓝 0] _root_.deriv l - _root_.deriv r := by
      filter_upwards [(hl_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp),
        (hr_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)] with t hlt hrt
      exact deriv_sub (hlt.differentiableAt one_ne_zero) (hrt.differentiableAt one_ne_zero)
    have hdl_cd : ContDiffAt ℝ 2 (_root_.deriv l) 0 := by rw [hl1]; exact contDiffAt_const
    have hdr_cd : ContDiffAt ℝ 2 (_root_.deriv r) 0 :=
      (hr_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have h2 : iteratedDeriv 2 (l - r) =ᶠ[𝓝 0] iteratedDeriv 2 l - iteratedDeriv 2 r := by
      have hev := h1.deriv
      filter_upwards [hev, (hdl_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp),
        (hdr_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with t ht hdlt hdrt
      rw [iteratedDeriv_succ, iteratedDeriv_one, ht,
        deriv_sub (hdlt.differentiableAt one_ne_zero) (hdrt.differentiableAt one_ne_zero),
        Pi.sub_apply, ← iteratedDeriv_one (f := l), ← iteratedDeriv_one (f := r),
        ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    have hd2l : DifferentiableAt ℝ (iteratedDeriv 2 l) 0 := by
      have : iteratedDeriv 2 l = fun _ ↦ 0 := by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hl1]; simp
      rw [this]; exact differentiableAt_const 0
    have hd2r : DifferentiableAt ℝ (iteratedDeriv 2 r) 0 := by
      have : iteratedDeriv 2 r = fun t ↦ fderiv ℝ (_root_.deriv r) t 1 := by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
      rw [this]
      exact ((hdr_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
        |>.differentiableAt one_ne_zero
    rw [iteratedDeriv_succ, h2.deriv_eq, deriv_sub hd2l hd2r, ← iteratedDeriv_succ,
      ← iteratedDeriv_succ]
  rw [hfun, hsub, hl3, zero_sub]

private lemma elimGraph_dirParamStateJac (hφ : ContDiffAt ℝ 2 φ (x₀, β₀))
    (i j : Fin m) (K₁ K₂ : ℝ) (q : E₁ × E₂) :
    dirParamStateJac (elimGraph φ) ((x₀, y₀), β₀) i j K₁ K₂ q =
      -dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
  have hev : (fun β ↦ stateJac (elimGraph φ) ((x₀, y₀), β) q) =ᶠ[𝓝 β₀]
      fun β ↦ q.2 - stateJac φ (x₀, β) q.1 :=
    Filter.mem_of_superset hV fun β hβ ↦
      elimGraph_stateJac_apply (hUV (mk_mem_prod (mem_of_mem_nhds hU) hβ)) q
  have hd : DifferentiableAt ℝ (fun β ↦ stateJac φ (x₀, β) q.1) β₀ :=
    (fderiv_stateJac_apply_local hφ q.1 0 0).1.comp (f := fun β ↦ (x₀, β)) β₀
      ((differentiableAt_const x₀).prodMk differentiableAt_id)
  rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv, hev.fderiv_eq,
    ((hasFDerivAt_const q.2 β₀).fun_sub hd.hasFDerivAt).fderiv]
  simp

private lemma compPhi_contDiffAt {k : ℕ∞ω}
    (hH : ContDiffAt ℝ k H ((x₀, y₀), β₀)) (hφ : ContDiffAt ℝ k φ (x₀, β₀))
    (hφ0 : φ (x₀, β₀) = y₀) :
    ContDiffAt ℝ k (fun q : E₁ × (Fin m → ℝ) ↦ H ((q.1, φ q), q.2)) (x₀, β₀) := by
  have hpt : ((x₀, φ (x₀, β₀)), β₀) = ((x₀, y₀), β₀) := by rw [hφ0]
  exact (hpt.symm ▸ hH).comp (x₀, β₀) ((contDiffAt_fst.prodMk hφ).prodMk contDiffAt_snd)

private lemma compPhi_stateJac_apply (hH : ContDiffAt ℝ 1 H ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 1 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀) (u₁ : E₁) :
    stateJac (fun q : E₁ × (Fin m → ℝ) ↦ H ((q.1, φ q), q.2)) (x₀, β₀) u₁ =
      stateJac H ((x₀, y₀), β₀) (u₁, stateJac φ (x₀, β₀) u₁) := by
  have hH_sl : DifferentiableAt ℝ (fun z : E₁ × E₂ ↦ H (z, β₀)) (x₀, φ (x₀, β₀)) := by
    rw [hφ0]
    exact (hH.comp (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hφ_sl : HasFDerivAt (fun x ↦ φ (x, β₀)) (stateJac φ (x₀, β₀)) x₀ := by
    rw [stateJac_def]
    exact ((hφ.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hinner : HasFDerivAt (fun x ↦ (x, φ (x, β₀)))
      ((ContinuousLinearMap.id ℝ E₁).prod (stateJac φ (x₀, β₀))) x₀ :=
    (hasFDerivAt_id x₀).prodMk hφ_sl
  have hcomp := hH_sl.hasFDerivAt.comp (f := fun x ↦ (x, φ (x, β₀))) x₀ hinner
  rw [stateJac_apply]
  change fderiv ℝ ((fun z : E₁ × E₂ ↦ H (z, β₀)) ∘ fun x ↦ (x, φ (x, β₀))) x₀ u₁ = _
  rw [hcomp.fderiv, hφ0]; simp [stateJac_apply]

private lemma compPhi_paramPartial (hH : ContDiffAt ℝ 1 H ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 1 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀) (i : Fin m) :
    paramPartial (fun q : E₁ × (Fin m → ℝ) ↦ H ((q.1, φ q), q.2)) (x₀, β₀) i =
      paramPartial H ((x₀, y₀), β₀) i +
        stateJac H ((x₀, y₀), β₀) (0, paramPartial φ (x₀, β₀) i) := by
  have hH_d : DifferentiableAt ℝ H ((x₀, φ (x₀, β₀)), β₀) := by
    rw [hφ0]; exact hH.differentiableAt one_ne_zero
  have hφ_β : HasFDerivAt (fun β ↦ φ (x₀, β)) (paramDeriv φ (x₀, β₀)) β₀ := by
    rw [paramDeriv_def]
    exact ((hφ.comp β₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hinner : HasFDerivAt (fun β ↦ ((x₀, φ (x₀, β)), β))
      (((0 : (Fin m → ℝ) →L[ℝ] E₁).prod (paramDeriv φ (x₀, β₀))).prod
        (ContinuousLinearMap.id ℝ (Fin m → ℝ))) β₀ :=
    ((hasFDerivAt_const x₀ β₀).prodMk hφ_β).prodMk (hasFDerivAt_id β₀)
  have hcomp := hH_d.hasFDerivAt.comp (f := fun β ↦ ((x₀, φ (x₀, β)), β)) β₀ hinner
  rw [paramPartial_def, paramDeriv_def]
  change fderiv ℝ (H ∘ fun β ↦ ((x₀, φ (x₀, β)), β)) β₀ (Pi.single i 1) = _
  rw [hcomp.fderiv, hφ0, fderiv_eq_coprod_stateJac_paramDeriv (hH.differentiableAt one_ne_zero)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coprod_apply, zero_apply, ContinuousLinearMap.id_apply, ← paramPartial_def]
  abel

private lemma compPhi_quadForm (hH : ContDiffAt ℝ 2 H ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 2 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀) (u₁ v₁ : E₁) :
    quadForm (fun q : E₁ × (Fin m → ℝ) ↦ H ((q.1, φ q), q.2)) (x₀, β₀) u₁ v₁ =
      quadForm H ((x₀, y₀), β₀) (u₁, stateJac φ (x₀, β₀) u₁) (v₁, stateJac φ (x₀, β₀) v₁) +
        stateJac H ((x₀, y₀), β₀) (0, quadForm φ (x₀, β₀) u₁ v₁) := by
  let ψ : E₁ → E₁ × E₂ := fun x ↦ (x, φ (x, β₀))
  let g : E₁ × E₂ → G := fun z ↦ H (z, β₀)
  have hφ_sl : ContDiffAt ℝ 2 (fun x ↦ φ (x, β₀)) x₀ :=
    hφ.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  have hψ : ContDiffAt ℝ 2 ψ x₀ := contDiffAt_id.prodMk hφ_sl
  have hpt : ψ x₀ = (x₀, y₀) := Prod.ext rfl hφ0
  have hg : ContDiffAt ℝ 2 g (ψ x₀) := by
    rw [hpt]; exact hH.comp (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)
  have hdψ : ∀ x, ContDiffAt ℝ 1 (fun x' ↦ φ (x', β₀)) x →
      fderiv ℝ ψ x = (ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ (fun x' ↦ φ (x', β₀)) x) :=
    fun x hx ↦ by
      simpa [ψ] using differentiableAt_id.fderiv_prodMk (hx.differentiableAt one_ne_zero)
  have hdψ_ev : fderiv ℝ ψ =ᶠ[𝓝 x₀]
      fun x ↦ (ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ (fun x' ↦ φ (x', β₀)) x) :=
    ((hφ_sl.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono hdψ
  have hd2ψ : fderiv ℝ (fderiv ℝ ψ) x₀ u₁ v₁ = (0, quadForm φ (x₀, β₀) u₁ v₁) := by
    have hd_psi : DifferentiableAt ℝ (fderiv ℝ ψ) x₀ :=
      (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have happ : fderiv ℝ (fderiv ℝ ψ) x₀ u₁ v₁ = fderiv ℝ (fun x ↦ fderiv ℝ ψ x v₁) x₀ u₁ := by
      rw [fderiv_clm_apply hd_psi (differentiableAt_const v₁)]; simp
    have hev_v : (fun x ↦ fderiv ℝ ψ x v₁) =ᶠ[𝓝 x₀]
        fun x ↦ (v₁, fderiv ℝ (fun x' ↦ φ (x', β₀)) x v₁) :=
      hdψ_ev.mono fun x hx ↦ DFunLike.congr_fun hx v₁
    rw [happ, hev_v.fderiv_eq,
      ((hasFDerivAt_const v₁ x₀).prodMk (hφ_sl.hasFDerivAt_fderiv_apply le_rfl v₁)).fderiv]
    simp [quadForm_eq_fderiv_fderiv]
  rw [quadForm_eq_fderiv_fderiv]
  change fderiv ℝ (fderiv ℝ (g ∘ ψ)) x₀ u₁ v₁ = _
  rw [TauCeti.fderiv_fderiv_comp_apply hg hψ, hd2ψ, hdψ_ev.self_of_nhds, hpt]
  simp [g, quadForm_eq_fderiv_fderiv, stateJac_def]

private lemma compPhi_cubicForm_diag (hH : ContDiffAt ℝ 3 H ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 3 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀) (q₁ : E₁) :
    cubicForm (fun q : E₁ × (Fin m → ℝ) ↦ H ((q.1, φ q), q.2)) (x₀, β₀) q₁ q₁ q₁ =
      cubicForm H ((x₀, y₀), β₀) (q₁, stateJac φ (x₀, β₀) q₁) (q₁, stateJac φ (x₀, β₀) q₁)
          (q₁, stateJac φ (x₀, β₀) q₁) +
        3 • quadForm H ((x₀, y₀), β₀) (q₁, stateJac φ (x₀, β₀) q₁)
          (0, quadForm φ (x₀, β₀) q₁ q₁) +
        stateJac H ((x₀, y₀), β₀) (0, cubicForm φ (x₀, β₀) q₁ q₁ q₁) := by
  have hHφ_sl : ContDiffAt ℝ 3 (fun x ↦ H ((x, φ (x, β₀)), β₀)) x₀ :=
    (compPhi_contDiffAt hH hφ hφ0).comp (f := fun x ↦ (x, β₀)) x₀
      (contDiffAt_id.prodMk contDiffAt_const)
  have hφ_sl : ContDiffAt ℝ 3 (fun x ↦ φ (x, β₀)) x₀ :=
    hφ.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  let γ₁ : ℝ → E₁ := fun t ↦ x₀ + t • q₁
  let γ₂ : ℝ → E₂ := fun t ↦ φ (x₀ + t • q₁, β₀)
  let γ : ℝ → E₁ × E₂ := fun t ↦ (γ₁ t, γ₂ t)
  let g : E₁ × E₂ → G := fun z ↦ H (z, β₀)
  have hγ₁_cd : ContDiffAt ℝ 3 γ₁ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hγ₂_cd : ContDiffAt ℝ 3 γ₂ 0 :=
    (show ContDiffAt ℝ 3 (fun x ↦ φ (x, β₀)) (γ₁ 0) by simpa [γ₁] using hφ_sl).comp 0 hγ₁_cd
  have hγ_cd : ContDiffAt ℝ 3 γ 0 := hγ₁_cd.prodMk hγ₂_cd
  have hγ0 : γ 0 = (x₀, y₀) := Prod.ext (by simp [γ, γ₁]) (by simp [γ, γ₂, hφ0])
  have hg_sl : ContDiffAt ℝ 3 (fun z : E₁ × E₂ ↦ H (z, β₀)) (x₀, y₀) :=
    hH.comp (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)
  have hg_cd : ContDiffAt ℝ 3 g (γ 0) := hγ0 ▸ hg_sl
  have hd1γ : _root_.deriv γ 0 = (q₁, stateJac φ (x₀, β₀) q₁) := by
    have h1 : HasDerivAt γ₁ q₁ 0 := by
      simpa [γ₁] using ((hasDerivAt_id (0 : ℝ)).smul_const q₁).const_add x₀
    have h2 : HasDerivAt γ₂ (stateJac φ (x₀, β₀) q₁) 0 := by
      have hφd : HasFDerivAt (fun x ↦ φ (x, β₀)) (stateJac φ (x₀, β₀)) (γ₁ 0) := by
        simpa [γ₁, stateJac_def] using (hφ_sl.differentiableAt (by norm_num)).hasFDerivAt
      exact hφd.comp_hasDerivAt 0 h1
    exact (h1.prodMk h2).deriv
  have hd_ev : _root_.deriv γ =ᶠ[𝓝 0] fun t ↦ (q₁, _root_.deriv γ₂ t) := by
    filter_upwards [(hγ₂_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)] with t ht
    have h1 : HasDerivAt γ₁ q₁ t := by
      simpa [γ₁] using ((hasDerivAt_id t).smul_const q₁).const_add x₀
    exact (h1.prodMk (ht.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hd2γ_ev : iteratedDeriv 2 γ =ᶠ[𝓝 0] fun t ↦ (0, iteratedDeriv 2 γ₂ t) := by
    have hdγ₂_cd : ContDiffAt ℝ 2 (_root_.deriv γ₂) 0 :=
      (hγ₂_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    filter_upwards [hd_ev.deriv,
      (hdγ₂_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with t ht hdt
    rw [iteratedDeriv_succ, iteratedDeriv_one, ht,
      ((hasDerivAt_const t q₁).prodMk (hdt.differentiableAt one_ne_zero).hasDerivAt).deriv,
      iteratedDeriv_succ, iteratedDeriv_one]
  have hd2γ : iteratedDeriv 2 γ 0 = (0, quadForm φ (x₀, β₀) q₁ q₁) := by
    rw [hd2γ_ev.self_of_nhds,
      quadForm_diag_eq_iteratedDeriv_two (f := φ) (p₀ := (x₀, β₀)) (hφ_sl.of_le (by norm_num)) q₁]
  have hd3γ : iteratedDeriv 3 γ 0 = (0, cubicForm φ (x₀, β₀) q₁ q₁ q₁) := by
    have hd2_diff : DifferentiableAt ℝ (iteratedDeriv 2 γ₂) 0 := by
      have : iteratedDeriv 2 γ₂ = fun t ↦ fderiv ℝ (_root_.deriv γ₂) t 1 := by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
      rw [this]
      exact (((hγ₂_cd.fderiv_right (m := 2) (by norm_num)).clm_apply
        contDiffAt_const).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        |>.differentiableAt one_ne_zero
    have h3 : iteratedDeriv 3 γ₂ 0 = cubicForm φ (x₀, β₀) q₁ q₁ q₁ :=
      (cubicForm_diag_eq_iteratedDeriv_three (f := φ) (p₀ := (x₀, β₀)) hφ_sl q₁).symm
    rw [iteratedDeriv_succ, hd2γ_ev.deriv_eq,
      ((hasDerivAt_const (0 : ℝ) (0 : E₁)).prodMk hd2_diff.hasDerivAt).deriv,
      ← iteratedDeriv_succ, h3]
  have hcomp := iteratedDeriv_three_comp_local hg_cd hγ_cd
  rw [hγ0, hd1γ, hd2γ, hd3γ] at hcomp
  rw [cubicForm_diag_eq_iteratedDeriv_three
    (f := fun q : E₁ × (Fin m → ℝ) ↦ H ((q.1, φ q), q.2)) (p₀ := (x₀, β₀)) hHφ_sl q₁]
  change iteratedDeriv 3 (g ∘ γ) 0 = _
  rw [hcomp,
    ← cubicForm_eq_fderiv_fderiv_fderiv (f := H) (p₀ := ((x₀, y₀), β₀)) hg_sl,
    ← quadForm_eq_fderiv_fderiv H ((x₀, y₀), β₀),
    ← stateJac_apply H ((x₀, y₀), β₀)]

private lemma compPhi_dirParamStateJac (hH : ContDiffAt ℝ 2 H ((x₀, y₀), β₀))
    (hφ : ContDiffAt ℝ 2 φ (x₀, β₀)) (hφ0 : φ (x₀, β₀) = y₀)
    (i j : Fin m) (K₁ K₂ : ℝ) (q₁ : E₁) :
    dirParamStateJac (fun q : E₁ × (Fin m → ℝ) ↦ H ((q.1, φ q), q.2)) (x₀, β₀) i j K₁ K₂ q₁ =
      dirParamStateJac H ((x₀, y₀), β₀) i j K₁ K₂ (q₁, stateJac φ (x₀, β₀) q₁) +
        quadForm H ((x₀, y₀), β₀) (q₁, stateJac φ (x₀, β₀) q₁)
          (0, dirParamDeriv φ (x₀, β₀) i j K₁ K₂) +
        stateJac H ((x₀, y₀), β₀) (0, dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q₁) := by
  let H_φ : E₁ × (Fin m → ℝ) → G := fun q ↦ H ((q.1, φ q), q.2)
  let σ : (Fin m → ℝ) → (E₁ × E₂) × (Fin m → ℝ) := fun β ↦ ((x₀, φ (x₀, β)), β)
  have hσ_cd : ContDiffAt ℝ 2 σ β₀ :=
    ((contDiffAt_const.prodMk (hφ.comp β₀ (contDiffAt_const.prodMk contDiffAt_id))).prodMk
      contDiffAt_id)
  have hσ0 : σ β₀ = ((x₀, y₀), β₀) := by simp [σ, hφ0]
  obtain ⟨Uφ, hUφ, Vφ, hVφ, hUVφ⟩ := mem_nhds_prod_iff.mp
    ((hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
  have hH_ev : ∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 H (σ β) :=
    hσ_cd.continuousAt.eventually
      (hσ0.symm ▸ (hH.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
  have hev : (fun β ↦ stateJac H_φ (x₀, β) q₁) =ᶠ[𝓝 β₀]
      fun β ↦ stateJac H (σ β) (q₁, stateJac φ (x₀, β) q₁) := by
    filter_upwards [hVφ, hH_ev] with β hβφ hHβ
    exact compPhi_stateJac_apply hHβ (hUVφ (mk_mem_prod (mem_of_mem_nhds hUφ) hβφ)) rfl q₁
  have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
  have hSJ_H_cd : ContDiffAt ℝ 1 (stateJac H) ((x₀, y₀), β₀) :=
    contDiffAt_stateJac_local (k := 1) (h2 ▸ hH)
  have hφ_β : HasFDerivAt (fun β ↦ φ (x₀, β)) (paramDeriv φ (x₀, β₀)) β₀ := by
    rw [paramDeriv_def]
    exact ((hφ.comp β₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hσ_d : HasFDerivAt σ
      (((0 : (Fin m → ℝ) →L[ℝ] E₁).prod (paramDeriv φ (x₀, β₀))).prod
        (ContinuousLinearMap.id ℝ (Fin m → ℝ))) β₀ :=
    ((hasFDerivAt_const x₀ β₀).prodMk hφ_β).prodMk (hasFDerivAt_id β₀)
  have hL_d : HasFDerivAt (fun β ↦ stateJac H (σ β))
      ((fderiv ℝ (stateJac H) ((x₀, y₀), β₀)).comp
        (((0 : (Fin m → ℝ) →L[ℝ] E₁).prod (paramDeriv φ (x₀, β₀))).prod
          (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) β₀ :=
    (show HasFDerivAt (stateJac H) (fderiv ℝ (stateJac H) ((x₀, y₀), β₀)) (σ β₀) by
      rw [hσ0]; exact (hSJ_H_cd.differentiableAt one_ne_zero).hasFDerivAt).comp β₀ hσ_d
  have hu_d : HasFDerivAt (fun β ↦ (q₁, stateJac φ (x₀, β) q₁))
      ((0 : (Fin m → ℝ) →L[ℝ] E₁).prod
        (fderiv ℝ (fun β ↦ stateJac φ (x₀, β) q₁) β₀)) β₀ :=
    (hasFDerivAt_const q₁ β₀).prodMk
      (((fderiv_stateJac_apply_local hφ q₁ 0 0).1.comp (f := fun β ↦ (x₀, β)) β₀
        ((differentiableAt_const x₀).prodMk differentiableAt_id)).hasFDerivAt)
  let v : Fin m → ℝ := K₁ • Pi.single i 1 + K₂ • Pi.single j 1
  let q : E₁ × E₂ := (q₁, stateJac φ (x₀, β₀) q₁)
  have happ := DFunLike.congr_fun (hev.fderiv_eq.trans (hL_d.clm_apply hu_d).fderiv) v
  have hSJ_eval : fderiv ℝ (stateJac H) ((x₀, y₀), β₀)
      ((0, dirParamDeriv φ (x₀, β₀) i j K₁ K₂), v) q =
      quadForm H ((x₀, y₀), β₀) (0, dirParamDeriv φ (x₀, β₀) i j K₁ K₂) q +
        dirParamStateJac H ((x₀, y₀), β₀) i j K₁ K₂ q := by
    have hq_ev : fderiv ℝ (fun z ↦ stateJac H z q) ((x₀, y₀), β₀)
        ((0, dirParamDeriv φ (x₀, β₀) i j K₁ K₂), v) =
        fderiv ℝ (stateJac H) ((x₀, y₀), β₀)
          ((0, dirParamDeriv φ (x₀, β₀) i j K₁ K₂), v) q := by
      rw [((hSJ_H_cd.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const q ((x₀, y₀), β₀))).fderiv]; simp
    rw [← hq_ev, (fderiv_stateJac_apply_local hH q _ v).2, ← dirParamStateJac_eq_fderiv]
  have hH_sl2 : ContDiffAt ℝ 2 (fun z : E₁ × E₂ ↦ H (z, β₀)) (x₀, y₀) :=
    hH.comp (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)
  rw [dirParamStateJac_eq_fderiv]
  change fderiv ℝ (fun β ↦ stateJac H_φ (x₀, β) q₁) β₀ v = _
  rw [happ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, hσ0,
    show paramDeriv φ (x₀, β₀) v = dirParamDeriv φ (x₀, β₀) i j K₁ K₂ from
      (dirParamDeriv_eq_paramDeriv φ (x₀, β₀) i j K₁ K₂).symm,
    show fderiv ℝ (fun β ↦ stateJac φ (x₀, β) q₁) β₀ v =
      dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q₁ from
      (dirParamStateJac_eq_fderiv φ (x₀, β₀) i j K₁ K₂ q₁).symm]
  rw [hSJ_eval, quadForm_comm hH_sl2]; dsimp only [q]; abel

end GraphAndCompositeDerivatives

end EliminationCalculus

/-! ### Part 3: Appendix A.2 Factorization, Kernel/Range, and Claims 1–4 & 7–10 -/

section EliminationClaims

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}
  {f_hat : (E₁ × E₂) × (Fin m → ℝ) → E₁} {g_hat : (E₁ × E₂) × (Fin m → ℝ) → E₂}
  {φ : E₁ × (Fin m → ℝ) → E₂} {x₀ : E₁} {y₀ : E₂} {β₀ : Fin m → ℝ} {e_gy : E₂ ≃L[ℝ] E₂}
  (hf_hat : ContDiffAt ℝ 3 f_hat ((x₀, y₀), β₀))
  (hg_hat : ContDiffAt ℝ 3 g_hat ((x₀, y₀), β₀))
  (hφ : ContDiffAt ℝ 3 φ (x₀, β₀))
  (hφ0 : φ (x₀, β₀) = y₀)
  (hg_phi : ∀ᶠ q in 𝓝 (x₀, β₀), g_hat ((q.1, φ q), q.2) = 0)
  (he_gy : e_gy.toContinuousLinearMap = fderiv ℝ (fun y ↦ g_hat ((x₀, y), β₀)) y₀)

include hg_hat he_gy in
private lemma stateJac_g_hat_inr (u₂ : E₂) :
    stateJac g_hat ((x₀, y₀), β₀) (0, u₂) = e_gy u₂ := by
  have hg_sl : DifferentiableAt ℝ (fun z : E₁ × E₂ ↦ g_hat (z, β₀)) (x₀, y₀) :=
    (hg_hat.comp (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hcomp := hg_sl.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
  have heq : fderiv ℝ (fun y ↦ g_hat ((x₀, y), β₀)) y₀ =
      (stateJac g_hat ((x₀, y₀), β₀)).comp (.inr ℝ E₁ E₂) := by
    rw [stateJac_def]; exact hcomp.fderiv
  exact (DFunLike.congr_fun (he_gy.trans heq) u₂).symm

include hf_hat hφ hφ0 in
private lemma contDiffAt_elimReduced_and_Triangular :
    ContDiffAt ℝ 3 (elimReduced f_hat φ) (x₀, β₀) ∧
      ContDiffAt ℝ 3 (elimTriangular f_hat φ) ((x₀, y₀), β₀) := by
  have hred : ContDiffAt ℝ 3 (elimReduced f_hat φ) (x₀, β₀) :=
    compPhi_contDiffAt hf_hat hφ hφ0
  refine ⟨hred, ?_⟩
  rw [elimTriangular_def]
  exact (hred.comp (f := fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ (p.1.1, p.2)) ((x₀, y₀), β₀)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk (contDiffAt_elimGraph hφ)

include hg_hat hφ hφ0 hg_phi he_gy in
/-- Implicit differentiation formula $\phi_x(p_0') u_1 = -\hat{g}_y(p_0)^{-1} \hat{g}_x(p_0) u_1$
from Appendix A.2. -/
theorem elimination_stateJac_phi (u₁ : E₁) :
    stateJac φ (x₀, β₀) u₁ = -e_gy.symm (stateJac g_hat ((x₀, y₀), β₀) (u₁, 0)) := by
  have hzero : stateJac (fun q : E₁ × (Fin m → ℝ) ↦ g_hat ((q.1, φ q), q.2)) (x₀, β₀) u₁ = 0 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hg_phi
    have hsl : (fun x ↦ g_hat ((x, φ (x, β₀)), β₀)) =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
      Filter.mem_of_superset hU fun x hx ↦ hUV (mk_mem_prod hx (mem_of_mem_nhds hV))
    rw [stateJac_apply, hsl.fderiv_eq]; simp
  rw [compPhi_stateJac_apply (hg_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 u₁,
    show (u₁, stateJac φ (x₀, β₀) u₁) = (u₁, 0) + (0, stateJac φ (x₀, β₀) u₁) by simp,
    map_add, stateJac_g_hat_inr hg_hat he_gy] at hzero
  apply e_gy.injective
  rw [map_neg, e_gy.apply_symm_apply, eq_neg_iff_add_eq_zero, add_comm]
  exact hzero

include hf_hat hφ hφ0 in
/-- Explicit action of the triangularised Jacobian
$J(u_1, u_2) = (J^{(f)} u_1, u_2 - \phi_x u_1)$. -/
theorem elimination_stateJac_triangular_apply (u : E₁ × E₂) :
    stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) u =
      (stateJac (elimReduced f_hat φ) (x₀, β₀) u.1, u.2 - stateJac φ (x₀, β₀) u.1) := by
  have hred : ContDiffAt ℝ 1 (elimReduced f_hat φ) (x₀, β₀) :=
    (contDiffAt_elimReduced_and_Triangular hf_hat hφ hφ0).1.of_le (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
      ((x₀, y₀), β₀) :=
    hred.comp (f := fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ (p.1.1, p.2)) ((x₀, y₀), β₀)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h2 : ContDiffAt ℝ 1 (elimGraph φ) ((x₀, y₀), β₀) :=
    (contDiffAt_elimGraph hφ).of_le (by norm_num)
  rw [elimTriangular_def, prodMk_stateJac h1 h2]
  refine Prod.ext ?_ (elimGraph_stateJac_apply (hφ.of_le (by norm_num)) u)
  have hred_sl : HasFDerivAt (fun x ↦ elimReduced f_hat φ (x, β₀))
      (stateJac (elimReduced f_hat φ) (x₀, β₀)) x₀ := by
    rw [stateJac_def]
    exact ((hred.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcomp := hred_sl.comp (x₀, y₀) (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt
  change stateJac (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
    ((x₀, y₀), β₀) u = _
  have hfun : (fun y : E₁ × E₂ ↦ elimReduced f_hat φ (y.1, β₀)) =
      (fun x ↦ elimReduced f_hat φ (x, β₀)) ∘ ContinuousLinearMap.fst ℝ E₁ E₂ := rfl
  rw [stateJac_apply]; dsimp only
  rw [hfun, hcomp.fderiv]; rfl

include hf_hat hg_hat hφ hφ0 hg_phi he_gy

/-- **Appendix A.2 Jacobian Factorization**: $J(p_0) = M \hat{J}(p_0)$, where
$M = \mathrm{elimBlockEquiv}$. -/
theorem elimination_stateJac_triangular_eq_mul :
    stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) =
      (elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy).toContinuousLinearMap.comp
        (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀)) := by
  refine ContinuousLinearMap.ext fun u ↦ Prod.ext ?_ ?_
  · have htri := congrArg Prod.fst (elimination_stateJac_triangular_apply hf_hat hφ hφ0 u)
    have hprod := DFunLike.congr_fun
      (prodMk_stateJac (hf_hat.of_le (by norm_num)) (hg_hat.of_le (by norm_num))) u
    change (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) u).1 =
      (elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
        (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) u)).1
    rw [htri, hprod, elimBlockEquiv_apply]
    simp only [ContinuousLinearMap.prod_apply]
    have hu_decomp : u = (u.1, 0) + (0, u.2) := by ext <;> simp
    have hgh : e_gy.symm (stateJac g_hat ((x₀, y₀), β₀) u) =
        u.2 - stateJac φ (x₀, β₀) u.1 := by
      conv_lhs => rw [hu_decomp, map_add, stateJac_g_hat_inr hg_hat he_gy]
      rw [map_add, e_gy.symm_apply_apply, elimination_stateJac_phi hg_hat hφ hφ0 hg_phi he_gy u.1]
      abel
    rw [hgh, elimReduced_def,
      compPhi_stateJac_apply (hf_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 u.1]
    have h1 : stateJac f_hat ((x₀, y₀), β₀) (u.1, stateJac φ (x₀, β₀) u.1) =
        stateJac f_hat ((x₀, y₀), β₀) (u.1, 0) +
          stateJac f_hat ((x₀, y₀), β₀) (0, stateJac φ (x₀, β₀) u.1) := by
      rw [← map_add]; exact congrArg (stateJac f_hat ((x₀, y₀), β₀)) (by ext <;> simp)
    have h2 : stateJac f_hat ((x₀, y₀), β₀) u =
        stateJac f_hat ((x₀, y₀), β₀) (u.1, 0) + stateJac f_hat ((x₀, y₀), β₀) (0, u.2) := by
      rw [← map_add]; exact congrArg (stateJac f_hat ((x₀, y₀), β₀)) (by ext <;> simp)
    have h3 : stateJac f_hat ((x₀, y₀), β₀) (0, u.2 - stateJac φ (x₀, β₀) u.1) =
        stateJac f_hat ((x₀, y₀), β₀) (0, u.2) -
          stateJac f_hat ((x₀, y₀), β₀) (0, stateJac φ (x₀, β₀) u.1) := by
      rw [← map_sub]; exact congrArg (stateJac f_hat ((x₀, y₀), β₀)) (by ext <;> simp)
    rw [h1, h2, h3]; abel
  · have htri := congrArg Prod.snd (elimination_stateJac_triangular_apply hf_hat hφ hφ0 u)
    have hprod := DFunLike.congr_fun
      (prodMk_stateJac (hf_hat.of_le (by norm_num)) (hg_hat.of_le (by norm_num))) u
    change (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) u).2 =
      (elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
        (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) u)).2
    rw [htri, hprod, elimBlockEquiv_apply]
    simp only [ContinuousLinearMap.prod_apply]
    have hu_decomp : u = (u.1, 0) + (0, u.2) := by ext <;> simp
    conv_rhs => rw [hu_decomp, map_add, stateJac_g_hat_inr hg_hat he_gy]
    rw [map_add, e_gy.symm_apply_apply, elimination_stateJac_phi hg_hat hφ hφ0 hg_phi he_gy u.1]
    abel

/-- Kernel characterization across $\hat{F}$, $F$, and $f$:
$q \in \ker \hat{J} \leftrightarrow q \in \ker J \leftrightarrow
(q_1 \in \ker J^{(f)} \wedge q_2 = \phi_x q_1)$. -/
theorem elimination_mem_ker_iff (q : E₁ × E₂) :
    (q ∈ LinearMap.ker (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀)).toLinearMap ↔
        q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap) ∧
      (q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap ↔
        q.1 ∈ LinearMap.ker (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap ∧
          q.2 = stateJac φ (x₀, β₀) q.1) := by
  refine ⟨?_, ?_⟩
  · change stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) q = 0 ↔
      stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) q = 0
    rw [elimination_stateJac_triangular_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy]
    exact (elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy).map_eq_zero_iff.symm
  · change stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) q = 0 ↔
      stateJac (elimReduced f_hat φ) (x₀, β₀) q.1 = 0 ∧ q.2 = stateJac φ (x₀, β₀) q.1
    rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 q, Prod.mk_eq_zero, sub_eq_zero]

/-- Range transport under the invertible upper-block prefactor $M$:
$M w \in \mathrm{im}\,J(p_0)$ if and only if $w \in \mathrm{im}\,\hat{J}(p_0)$. -/
theorem elimination_range_mul_iff (w : E₁ × E₂) :
    elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy w ∈
        LinearMap.range (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap ↔
      w ∈ LinearMap.range (stateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀)).toLinearMap := by
  let M := elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
  rw [elimination_stateJac_triangular_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, M.injective hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, congrArg M hu⟩⟩

omit hg_hat hg_phi he_gy in
/-- **Appendix A.2 Claim 5**: $(v_1, v_2) \in \mathrm{im}\,J(p_0)$ if and only if
$v_1 \in \mathrm{im}\,J^{(f)}(p_0')$. -/
theorem elimination_range_triangular_iff (v : E₁ × E₂) :
    v ∈ LinearMap.range (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap ↔
      v.1 ∈ LinearMap.range (stateJac (elimReduced f_hat φ) (x₀, β₀)).toLinearMap := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, ?_⟩, fun ⟨u₁, hu₁⟩ ↦ ⟨(u₁, v.2 + stateJac φ (x₀, β₀) u₁), ?_⟩⟩
  · have hu' : stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) u = v := hu
    rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 u] at hu'
    exact congrArg Prod.fst hu'
  · change stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) (u₁, v.2 + stateJac φ (x₀, β₀) u₁) = v
    rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0]
    exact Prod.ext hu₁ (add_sub_cancel_right v.2 _)

omit hg_hat hg_phi he_gy in
/-- **Appendix A.2 Claim 7 formula**:
$B^{(F)}(u, v) = (B^{(f)}(u_1, v_1), -B^{(\phi)}(u_1, v_1))$. -/
theorem elimination_quadForm_triangular (u v : E₁ × E₂) :
    quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) u v =
      (quadForm (elimReduced f_hat φ) (x₀, β₀) u.1 v.1, -quadForm φ (x₀, β₀) u.1 v.1) := by
  have hred2 : ContDiffAt ℝ 2 (elimReduced f_hat φ) (x₀, β₀) :=
    (contDiffAt_elimReduced_and_Triangular hf_hat hφ hφ0).1.of_le (by norm_num)
  have h1 : ContDiffAt ℝ 2 (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
      ((x₀, y₀), β₀) :=
    hred2.comp (f := fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ (p.1.1, p.2)) ((x₀, y₀), β₀)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h2 : ContDiffAt ℝ 2 (elimGraph φ) ((x₀, y₀), β₀) :=
    (contDiffAt_elimGraph hφ).of_le (by norm_num)
  rw [elimTriangular_def, prodMk_quadForm h1 h2]
  refine Prod.ext ?_ (elimGraph_quadForm (hφ.of_le (by norm_num)) u v)
  have hsl_fst : ContDiffAt ℝ 2 (fun x ↦ elimReduced f_hat φ (x, β₀)) x₀ :=
    hred2.comp (f := fun x ↦ (x, β₀)) x₀ (contDiffAt_id.prodMk contDiffAt_const)
  rw [quadForm_eq_fderiv_fderiv (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
    ((x₀, y₀), β₀) u v]
  change fderiv ℝ (fderiv ℝ ((fun x ↦ elimReduced f_hat φ (x, β₀)) ∘ Prod.fst)) (x₀, y₀) u v = _
  rw [TauCeti.fderiv_fderiv_comp_apply hsl_fst (contDiffAt_fst : ContDiffAt ℝ 2 Prod.fst (x₀, y₀))]
  have hdfst : fderiv ℝ (Prod.fst : E₁ × E₂ → E₁) = fun _ ↦ ContinuousLinearMap.fst ℝ E₁ E₂ :=
    funext fun z ↦ (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.fderiv
  rw [hdfst, fderiv_const_apply]
  simp only [zero_apply, ContinuousLinearMap.coe_fst', map_zero, add_zero]
  exact (quadForm_eq_fderiv_fderiv (elimReduced f_hat φ) (x₀, β₀) u.1 v.1).symm

/-- **Appendix A.2 Claim 1**: for any $q \in \ker J(p_0)$,
$B^{(F)}(q, q) = M B^{(\hat{F})}(q, q)$. -/
theorem elimination_quadForm_eq_mul {q : E₁ × E₂}
    (hq : q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap) :
    quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q q =
      elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
        (quadForm (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) q q) := by
  have hq2 : q.2 = stateJac φ (x₀, β₀) q.1 :=
    ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mp hq).2
  have hq_eq : (q.1, stateJac φ (x₀, β₀) q.1) = q := Prod.ext rfl hq2.symm
  have hg_zero : quadForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
      (x₀, β₀) q.1 q.1 = 0 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hg_phi
    have hsl : (fun x ↦ g_hat ((x, φ (x, β₀)), β₀)) =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
      Filter.mem_of_superset hU fun x hx ↦ hUV (mk_mem_prod hx (mem_of_mem_nhds hV))
    rw [quadForm_def, (hsl.iteratedFDeriv ℝ 2).self_of_nhds, iteratedFDeriv_const_of_ne (by decide)]
    rfl
  rw [compPhi_quadForm (hg_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 q.1 q.1,
    hq_eq, stateJac_g_hat_inr hg_hat he_gy] at hg_zero
  have hBφ : -quadForm φ (x₀, β₀) q.1 q.1 = e_gy.symm (quadForm g_hat ((x₀, y₀), β₀) q q) := by
    apply e_gy.injective
    rw [map_neg, e_gy.apply_symm_apply, neg_eq_iff_add_eq_zero, add_comm]
    exact hg_zero
  have hBf : quadForm (elimReduced f_hat φ) (x₀, β₀) q.1 q.1 =
      quadForm f_hat ((x₀, y₀), β₀) q q -
        stateJac f_hat ((x₀, y₀), β₀) (0, e_gy.symm (quadForm g_hat ((x₀, y₀), β₀) q q)) := by
    rw [elimReduced_def,
      compPhi_quadForm (hf_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 q.1 q.1,
      hq_eq, ← hBφ, show ((0 : E₁), -quadForm φ (x₀, β₀) q.1 q.1) =
        -(0, quadForm φ (x₀, β₀) q.1 q.1) by simp, map_neg, sub_neg_eq_add]
  rw [elimination_quadForm_triangular hf_hat hφ hφ0 q q,
    prodMk_quadForm (hf_hat.of_le (by norm_num)) (hg_hat.of_le (by norm_num)) q q,
    elimBlockEquiv_apply, hBf, hBφ]

omit hg_hat hg_phi he_gy in
/-- **Appendix A.2 Claim 8 formula**:
$F_{\beta_i}(p_0) = (f_{\beta_i}(p_0'), -\phi_{\beta_i}(p_0'))$. -/
theorem elimination_paramPartial_triangular (i : Fin m) :
    paramPartial (elimTriangular f_hat φ) ((x₀, y₀), β₀) i =
      (paramPartial (elimReduced f_hat φ) (x₀, β₀) i, -paramPartial φ (x₀, β₀) i) := by
  have hred1 : ContDiffAt ℝ 1 (elimReduced f_hat φ) (x₀, β₀) :=
    (contDiffAt_elimReduced_and_Triangular hf_hat hφ hφ0).1.of_le (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
      ((x₀, y₀), β₀) :=
    hred1.comp (f := fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ (p.1.1, p.2)) ((x₀, y₀), β₀)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h2 : ContDiffAt ℝ 1 (elimGraph φ) ((x₀, y₀), β₀) :=
    (contDiffAt_elimGraph hφ).of_le (by norm_num)
  rw [elimTriangular_def, prodMk_paramPartial h1 h2,
    elimGraph_paramPartial (hφ.of_le (by norm_num))]
  simp only [paramPartial_def, paramDeriv_def]

/-- **Appendix A.2 Claim 2**: $F_{\beta_i}(p_0) = M \hat{F}_{\beta_i}(p_0)$. -/
theorem elimination_paramPartial_eq_mul (i : Fin m) :
    paramPartial (elimTriangular f_hat φ) ((x₀, y₀), β₀) i =
      elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
        (paramPartial (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i) := by
  have hg_zero : paramPartial (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
      (x₀, β₀) i = 0 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hg_phi
    have hsl : (fun β ↦ g_hat ((x₀, φ (x₀, β)), β)) =ᶠ[𝓝 β₀] fun _ ↦ 0 :=
      Filter.mem_of_superset hV fun β hβ ↦ hUV (mk_mem_prod (mem_of_mem_nhds hU) hβ)
    rw [paramPartial_def, paramDeriv_def, hsl.fderiv_eq]; simp
  rw [compPhi_paramPartial (hg_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 i,
    stateJac_g_hat_inr hg_hat he_gy] at hg_zero
  have hφ_i : -paramPartial φ (x₀, β₀) i =
      e_gy.symm (paramPartial g_hat ((x₀, y₀), β₀) i) := by
    apply e_gy.injective
    rw [map_neg, e_gy.apply_symm_apply, neg_eq_iff_add_eq_zero, add_comm]
    exact hg_zero
  have hf_i : paramPartial (elimReduced f_hat φ) (x₀, β₀) i =
      paramPartial f_hat ((x₀, y₀), β₀) i -
        stateJac f_hat ((x₀, y₀), β₀) (0, e_gy.symm (paramPartial g_hat ((x₀, y₀), β₀) i)) := by
    rw [elimReduced_def,
      compPhi_paramPartial (hf_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 i,
      ← hφ_i, show ((0 : E₁), -paramPartial φ (x₀, β₀) i) =
        -(0, paramPartial φ (x₀, β₀) i) by simp, map_neg, sub_neg_eq_add]
  rw [elimination_paramPartial_triangular hf_hat hφ hφ0 i,
    prodMk_paramPartial (hf_hat.of_le (by norm_num)) (hg_hat.of_le (by norm_num)) i,
    elimBlockEquiv_apply, hf_i, hφ_i]

omit hg_hat hg_phi he_gy in
/-- **Appendix A.2 Claim 9 formula**: componentwise decomposition of
$C^{(F)}(q, q, q) - 3 B^{(F)}(q, h)$ for any $q, h \in E_1 \times E_2$. -/
theorem elimination_cuspDiff_triangular (q h : E₁ × E₂) :
    cubicForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q q q -
        3 • quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q h =
      (cubicForm (elimReduced f_hat φ) (x₀, β₀) q.1 q.1 q.1 -
          3 • quadForm (elimReduced f_hat φ) (x₀, β₀) q.1 h.1,
        -(cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1)) := by
  have hred3 : ContDiffAt ℝ 3 (elimReduced f_hat φ) (x₀, β₀) :=
    (contDiffAt_elimReduced_and_Triangular hf_hat hφ hφ0).1
  have h1 : ContDiffAt ℝ 3 (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
      ((x₀, y₀), β₀) :=
    hred3.comp (f := fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ (p.1.1, p.2)) ((x₀, y₀), β₀)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h2 : ContDiffAt ℝ 3 (elimGraph φ) ((x₀, y₀), β₀) := contDiffAt_elimGraph hφ
  have hcub_f : cubicForm (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
      ((x₀, y₀), β₀) q q q = cubicForm (elimReduced f_hat φ) (x₀, β₀) q.1 q.1 q.1 := by
    have h1_sl : ContDiffAt ℝ 3 (fun z : E₁ × E₂ ↦ elimReduced f_hat φ (z.1, β₀)) (x₀, y₀) :=
      h1.comp (f := fun z : E₁ × E₂ ↦ (z, β₀)) (x₀, y₀) (contDiffAt_id.prodMk contDiffAt_const)
    have hred_sl : ContDiffAt ℝ 3 (fun x ↦ elimReduced f_hat φ (x, β₀)) x₀ :=
      hred3.comp (f := fun x ↦ (x, β₀)) x₀ (contDiffAt_id.prodMk contDiffAt_const)
    rw [cubicForm_diag_eq_iteratedDeriv_three h1_sl q,
      cubicForm_diag_eq_iteratedDeriv_three hred_sl q.1]
    rfl
  rw [elimTriangular_def, prodMk_cubicForm h1 h2 q q q, hcub_f, elimGraph_cubicForm_diag hφ q,
    ← elimTriangular_def, elimination_quadForm_triangular hf_hat hφ hφ0 q h]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]; abel

/-- **Appendix A.2 Claim 3**: for $q \in \ker J(p_0)$ and $J(p_0) h = B^{(F)}(q, q)$,
$C^{(F)}(q, q, q) - 3 B^{(F)}(q, h) = M [C^{(\hat{F})}(q, q, q) - 3 B^{(\hat{F})}(q, h)]$. -/
theorem elimination_cuspDiff_eq_mul {q h : E₁ × E₂}
    (hq : q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap)
    (hh : stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) h =
      quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q q) :
    cubicForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q q q -
        3 • quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q h =
      elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
        (cubicForm (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) q q q -
          3 • quadForm (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) q h) := by
  have hq2 : q.2 = stateJac φ (x₀, β₀) q.1 :=
    ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mp hq).2
  have hq_eq : (q.1, stateJac φ (x₀, β₀) q.1) = q := Prod.ext rfl hq2.symm
  have hh2 : h.2 - stateJac φ (x₀, β₀) h.1 = -quadForm φ (x₀, β₀) q.1 q.1 := by
    have hh' := hh
    rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 h,
      elimination_quadForm_triangular hf_hat hφ hφ0 q q] at hh'
    exact congrArg Prod.snd hh'
  have hh_diff : (h.1, stateJac φ (x₀, β₀) h.1) - (0, quadForm φ (x₀, β₀) q.1 q.1) = h := by
    have hh2' : stateJac φ (x₀, β₀) h.1 - quadForm φ (x₀, β₀) q.1 q.1 = h.2 := by
      rw [sub_eq_add_neg, ← hh2]; abel
    ext <;> simp [hh2']
  have hcomp_f : cubicForm (fun r : E₁ × (Fin m → ℝ) ↦ f_hat ((r.1, φ r), r.2))
        (x₀, β₀) q.1 q.1 q.1 -
      3 • quadForm (fun r : E₁ × (Fin m → ℝ) ↦ f_hat ((r.1, φ r), r.2)) (x₀, β₀) q.1 h.1 =
      cubicForm f_hat ((x₀, y₀), β₀) q q q - 3 • quadForm f_hat ((x₀, y₀), β₀) q h +
        stateJac f_hat ((x₀, y₀), β₀)
          (0, cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1) := by
    rw [compPhi_cubicForm_diag hf_hat hφ hφ0 q.1,
      compPhi_quadForm (hf_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 q.1 h.1, hq_eq]
    have hh_sub : (h.1, stateJac φ (x₀, β₀) h.1) = h + (0, quadForm φ (x₀, β₀) q.1 q.1) :=
      eq_add_of_sub_eq hh_diff
    rw [hh_sub, quadForm_add_right,
      show ((0 : E₁), cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1) =
        (0, cubicForm φ (x₀, β₀) q.1 q.1 q.1) - 3 • (0, quadForm φ (x₀, β₀) q.1 h.1) by
        ext <;> simp, map_sub, map_nsmul, smul_add, smul_add]
    abel
  have hcomp_g : cubicForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) q.1 q.1 q.1 -
      3 • quadForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2)) (x₀, β₀) q.1 h.1 =
      cubicForm g_hat ((x₀, y₀), β₀) q q q - 3 • quadForm g_hat ((x₀, y₀), β₀) q h +
        stateJac g_hat ((x₀, y₀), β₀)
          (0, cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1) := by
    rw [compPhi_cubicForm_diag hg_hat hφ hφ0 q.1,
      compPhi_quadForm (hg_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 q.1 h.1, hq_eq]
    have hh_sub : (h.1, stateJac φ (x₀, β₀) h.1) = h + (0, quadForm φ (x₀, β₀) q.1 q.1) :=
      eq_add_of_sub_eq hh_diff
    rw [hh_sub, quadForm_add_right,
      show ((0 : E₁), cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1) =
        (0, cubicForm φ (x₀, β₀) q.1 q.1 q.1) - 3 • (0, quadForm φ (x₀, β₀) q.1 h.1) by
        ext <;> simp, map_sub, map_nsmul, smul_add, smul_add]
    abel
  have hg_zero : cubicForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) q.1 q.1 q.1 -
      3 • quadForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2)) (x₀, β₀) q.1 h.1 = 0 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hg_phi
    have hsl : (fun x ↦ g_hat ((x, φ (x, β₀)), β₀)) =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
      Filter.mem_of_superset hU fun x hx ↦ hUV (mk_mem_prod hx (mem_of_mem_nhds hV))
    have hc0 : cubicForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) q.1 q.1 q.1 = 0 := by
      rw [cubicForm_def, (hsl.iteratedFDeriv ℝ 3).self_of_nhds,
        iteratedFDeriv_const_of_ne (by decide)]; rfl
    have hq0 : quadForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) q.1 h.1 = 0 := by
      rw [quadForm_def, (hsl.iteratedFDeriv ℝ 2).self_of_nhds,
        iteratedFDeriv_const_of_ne (by decide)]; rfl
    rw [hc0, hq0, smul_zero, sub_zero]
  have hg_eq : cubicForm g_hat ((x₀, y₀), β₀) q q q - 3 • quadForm g_hat ((x₀, y₀), β₀) q h +
      e_gy (cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1) = 0 := by
    rw [← stateJac_g_hat_inr hg_hat he_gy, ← hcomp_g]; exact hg_zero
  have hφ_cusp : -(cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1) =
      e_gy.symm (cubicForm g_hat ((x₀, y₀), β₀) q q q -
        3 • quadForm g_hat ((x₀, y₀), β₀) q h) := by
    apply e_gy.injective
    rw [map_neg, e_gy.apply_symm_apply, neg_eq_iff_add_eq_zero, add_comm]
    exact hg_eq
  have hf_cusp : cubicForm (elimReduced f_hat φ) (x₀, β₀) q.1 q.1 q.1 -
        3 • quadForm (elimReduced f_hat φ) (x₀, β₀) q.1 h.1 =
      (cubicForm f_hat ((x₀, y₀), β₀) q q q - 3 • quadForm f_hat ((x₀, y₀), β₀) q h) -
        stateJac f_hat ((x₀, y₀), β₀)
          (0, e_gy.symm (cubicForm g_hat ((x₀, y₀), β₀) q q q -
            3 • quadForm g_hat ((x₀, y₀), β₀) q h)) := by
    rw [elimReduced_def, hcomp_f, ← hφ_cusp,
      show ((0 : E₁), -(cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1)) =
        -(0, cubicForm φ (x₀, β₀) q.1 q.1 q.1 - 3 • quadForm φ (x₀, β₀) q.1 h.1) by simp,
      map_neg, sub_neg_eq_add]
  rw [elimination_cuspDiff_triangular hf_hat hφ hφ0 q h,
    prodMk_cubicForm hf_hat hg_hat q q q,
    prodMk_quadForm (hf_hat.of_le (by norm_num)) (hg_hat.of_le (by norm_num)) q h,
    show (cubicForm f_hat ((x₀, y₀), β₀) q q q, cubicForm g_hat ((x₀, y₀), β₀) q q q) -
        3 • (quadForm f_hat ((x₀, y₀), β₀) q h, quadForm g_hat ((x₀, y₀), β₀) q h) =
      (cubicForm f_hat ((x₀, y₀), β₀) q q q - 3 • quadForm f_hat ((x₀, y₀), β₀) q h,
        cubicForm g_hat ((x₀, y₀), β₀) q q q - 3 • quadForm g_hat ((x₀, y₀), β₀) q h) by
      ext <;> rfl,
    elimBlockEquiv_apply, hf_cusp, hφ_cusp]

omit hg_hat hg_phi he_gy in
/-- **Appendix A.2 Claim 10(i) formula**:
$\mathcal{D}F(p_0) = (\mathcal{D}f(p_0'), -\mathcal{D}\phi(p_0'))$. -/
theorem elimination_dirParamDeriv_triangular (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ =
      (dirParamDeriv (elimReduced f_hat φ) (x₀, β₀) i j K₁ K₂,
        -dirParamDeriv φ (x₀, β₀) i j K₁ K₂) := by
  simp only [dirParamDeriv_def, elimination_paramPartial_triangular hf_hat hφ hφ0]
  ext <;> simp; abel

/-- **Appendix A.2 Claim 4(i)**: $\mathcal{D}F(p_0) = M \mathcal{D}\hat{F}(p_0)$. -/
theorem elimination_dirParamDeriv_eq_mul (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ =
      elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
        (dirParamDeriv (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j K₁ K₂) := by
  rw [dirParamDeriv_def, dirParamDeriv_def,
    elimination_paramPartial_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy i,
    elimination_paramPartial_eq_mul hf_hat hg_hat hφ hφ0 hg_phi he_gy j,
    map_add, map_smul, map_smul]

omit hg_hat hg_phi he_gy in
/-- **Appendix A.2 Claim 10(ii)**: componentwise decomposition of
$\mathcal{D}[\partial_{(x,y)}F] q - B^{(F)}(q, \tilde{h})$. -/
theorem elimination_cuspTransversality_triangular (i j : Fin m) (K₁ K₂ : ℝ)
    (q h_tilde : E₁ × E₂) :
    dirParamStateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q h_tilde =
      (dirParamStateJac (elimReduced f_hat φ) (x₀, β₀) i j K₁ K₂ q.1 -
          quadForm (elimReduced f_hat φ) (x₀, β₀) q.1 h_tilde.1,
        -(dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
          quadForm φ (x₀, β₀) q.1 h_tilde.1)) := by
  have hred2 : ContDiffAt ℝ 2 (elimReduced f_hat φ) (x₀, β₀) :=
    (contDiffAt_elimReduced_and_Triangular hf_hat hφ hφ0).1.of_le (by norm_num)
  have h1 : ContDiffAt ℝ 2 (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
      ((x₀, y₀), β₀) :=
    hred2.comp (f := fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ (p.1.1, p.2)) ((x₀, y₀), β₀)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h2 : ContDiffAt ℝ 2 (elimGraph φ) ((x₀, y₀), β₀) :=
    (contDiffAt_elimGraph hφ).of_le (by norm_num)
  have hdir1 : dirParamStateJac
      (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
      ((x₀, y₀), β₀) i j K₁ K₂ q =
      dirParamStateJac (elimReduced f_hat φ) (x₀, β₀) i j K₁ K₂ q.1 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
      ((hred2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
    have hev : (fun β ↦ stateJac
        (fun p : (E₁ × E₂) × (Fin m → ℝ) ↦ elimReduced f_hat φ (p.1.1, p.2))
        ((x₀, y₀), β) q) =ᶠ[𝓝 β₀]
        fun β ↦ stateJac (elimReduced f_hat φ) (x₀, β) q.1 := by
      filter_upwards [hV] with β hβ
      have hcd : ContDiffAt ℝ 1 (elimReduced f_hat φ) (x₀, β) :=
        hUV (mk_mem_prod (mem_of_mem_nhds hU) hβ)
      have hsl : HasFDerivAt (fun x ↦ elimReduced f_hat φ (x, β))
          (stateJac (elimReduced f_hat φ) (x₀, β)) x₀ := by
        rw [stateJac_def]
        exact ((hcd.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hfun : (fun z : E₁ × E₂ ↦ elimReduced f_hat φ (z.1, β)) =
          (fun x ↦ elimReduced f_hat φ (x, β)) ∘ ContinuousLinearMap.fst ℝ E₁ E₂ := rfl
      rw [stateJac_apply]; dsimp only
      rw [hfun, (hsl.comp (x₀, y₀) (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt).fderiv]; rfl
    rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv, hev.fderiv_eq]
  rw [elimTriangular_def, prodMk_dirParamStateJac h1 h2 i j K₁ K₂ q, hdir1,
    elimGraph_dirParamStateJac (hφ.of_le (by norm_num)) i j K₁ K₂ q, ← elimTriangular_def,
    elimination_quadForm_triangular hf_hat hφ hφ0 q h_tilde]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub]; abel

omit hg_hat hg_phi he_gy in
/-- First-component projection of **Appendix A.2 Claim 10(ii)**. -/
theorem elimination_cuspTransversality_triangular_fst (i j : Fin m) (K₁ K₂ : ℝ)
    (q h_tilde : E₁ × E₂) :
    (dirParamStateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q h_tilde).1 =
      dirParamStateJac (elimReduced f_hat φ) (x₀, β₀) i j K₁ K₂ q.1 -
        quadForm (elimReduced f_hat φ) (x₀, β₀) q.1 h_tilde.1 := by
  rw [elimination_cuspTransversality_triangular hf_hat hφ hφ0]

/-- **Appendix A.2 Claim 4(ii)**: for $q \in \ker J(p_0)$ and $J(p_0) \tilde{h} = \mathcal{D}F$,
$\mathcal{D}[\partial_{(x,y)}F] q - B^{(F)}(q, \tilde{h}) =
M [\mathcal{D}[\partial_{(x,y)}\hat{F}] q - B^{(\hat{F})}(q, \tilde{h})]$. -/
theorem elimination_cuspTransversality_eq_mul (i j : Fin m) (K₁ K₂ : ℝ) {q h_tilde : E₁ × E₂}
    (hq : q ∈ LinearMap.ker (stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀)).toLinearMap)
    (hh : stateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) h_tilde =
      dirParamDeriv (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂) :
    dirParamStateJac (elimTriangular f_hat φ) ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm (elimTriangular f_hat φ) ((x₀, y₀), β₀) q h_tilde =
      elimBlockEquiv f_hat ((x₀, y₀), β₀) e_gy
        (dirParamStateJac (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) i j K₁ K₂ q -
          quadForm (fun p ↦ (f_hat p, g_hat p)) ((x₀, y₀), β₀) q h_tilde) := by
  have hq2 : q.2 = stateJac φ (x₀, β₀) q.1 :=
    ((elimination_mem_ker_iff hf_hat hg_hat hφ hφ0 hg_phi he_gy q).2.mp hq).2
  have hq_eq : (q.1, stateJac φ (x₀, β₀) q.1) = q := Prod.ext rfl hq2.symm
  have hh2 : h_tilde.2 - stateJac φ (x₀, β₀) h_tilde.1 = -dirParamDeriv φ (x₀, β₀) i j K₁ K₂ := by
    have hh' := hh
    rw [elimination_stateJac_triangular_apply hf_hat hφ hφ0 h_tilde,
      elimination_dirParamDeriv_triangular hf_hat hφ hφ0] at hh'
    exact congrArg Prod.snd hh'
  have hh_diff : (0, dirParamDeriv φ (x₀, β₀) i j K₁ K₂) =
      (h_tilde.1, stateJac φ (x₀, β₀) h_tilde.1) - h_tilde := by
    have hh2' : dirParamDeriv φ (x₀, β₀) i j K₁ K₂ =
        stateJac φ (x₀, β₀) h_tilde.1 - h_tilde.2 := by
      rw [← neg_neg (dirParamDeriv φ (x₀, β₀) i j K₁ K₂), ← hh2]; abel
    ext <;> simp [hh2']
  have hcomp_f : dirParamStateJac (fun r : E₁ × (Fin m → ℝ) ↦ f_hat ((r.1, φ r), r.2))
        (x₀, β₀) i j K₁ K₂ q.1 -
      quadForm (fun r : E₁ × (Fin m → ℝ) ↦ f_hat ((r.1, φ r), r.2)) (x₀, β₀) q.1 h_tilde.1 =
      dirParamStateJac f_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm f_hat ((x₀, y₀), β₀) q h_tilde +
        stateJac f_hat ((x₀, y₀), β₀)
          (0, dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
            quadForm φ (x₀, β₀) q.1 h_tilde.1) := by
    rw [compPhi_dirParamStateJac (hf_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0
        i j K₁ K₂ q.1,
      compPhi_quadForm (hf_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 q.1 h_tilde.1,
      hq_eq, hh_diff, quadForm_sub_right,
      show ((0 : E₁), dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
        quadForm φ (x₀, β₀) q.1 h_tilde.1) =
        (0, dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1) -
          (0, quadForm φ (x₀, β₀) q.1 h_tilde.1) by ext <;> simp, map_sub]
    abel
  have hcomp_g : dirParamStateJac (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) i j K₁ K₂ q.1 -
      quadForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2)) (x₀, β₀) q.1 h_tilde.1 =
      dirParamStateJac g_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm g_hat ((x₀, y₀), β₀) q h_tilde +
        stateJac g_hat ((x₀, y₀), β₀)
          (0, dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
            quadForm φ (x₀, β₀) q.1 h_tilde.1) := by
    rw [compPhi_dirParamStateJac (hg_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0
        i j K₁ K₂ q.1,
      compPhi_quadForm (hg_hat.of_le (by norm_num)) (hφ.of_le (by norm_num)) hφ0 q.1 h_tilde.1,
      hq_eq, hh_diff, quadForm_sub_right,
      show ((0 : E₁), dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
        quadForm φ (x₀, β₀) q.1 h_tilde.1) =
        (0, dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1) -
          (0, quadForm φ (x₀, β₀) q.1 h_tilde.1) by ext <;> simp, map_sub]
    abel
  have hg_zero : dirParamStateJac (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) i j K₁ K₂ q.1 -
      quadForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) q.1 h_tilde.1 = 0 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hg_phi
    have hev_β : (fun β ↦ stateJac (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β) q.1) =ᶠ[𝓝 β₀] fun _ ↦ 0 := by
      filter_upwards [hV] with β hβ
      have hsl : (fun x ↦ g_hat ((x, φ (x, β)), β)) =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
        Filter.mem_of_superset hU fun x hx ↦ hUV (mk_mem_prod hx hβ)
      rw [stateJac_apply, hsl.fderiv_eq]; simp
    have hd0 : dirParamStateJac (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) i j K₁ K₂ q.1 = 0 := by
      rw [dirParamStateJac_eq_fderiv, hev_β.fderiv_eq]; simp
    have hsl0 : (fun x ↦ g_hat ((x, φ (x, β₀)), β₀)) =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
      Filter.mem_of_superset hU fun x hx ↦ hUV (mk_mem_prod hx (mem_of_mem_nhds hV))
    have hq0 : quadForm (fun r : E₁ × (Fin m → ℝ) ↦ g_hat ((r.1, φ r), r.2))
        (x₀, β₀) q.1 h_tilde.1 = 0 := by
      rw [quadForm_def, (hsl0.iteratedFDeriv ℝ 2).self_of_nhds,
        iteratedFDeriv_const_of_ne (by decide)]; rfl
    rw [hd0, hq0, sub_zero]
  have hg_eq : dirParamStateJac g_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm g_hat ((x₀, y₀), β₀) q h_tilde +
      e_gy (dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
        quadForm φ (x₀, β₀) q.1 h_tilde.1) = 0 := by
    rw [← stateJac_g_hat_inr hg_hat he_gy, ← hcomp_g]; exact hg_zero
  have hφ_tr : -(dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
        quadForm φ (x₀, β₀) q.1 h_tilde.1) =
      e_gy.symm (dirParamStateJac g_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm g_hat ((x₀, y₀), β₀) q h_tilde) := by
    apply e_gy.injective
    rw [map_neg, e_gy.apply_symm_apply, neg_eq_iff_add_eq_zero, add_comm]
    exact hg_eq
  have hf_tr : dirParamStateJac (elimReduced f_hat φ) (x₀, β₀) i j K₁ K₂ q.1 -
        quadForm (elimReduced f_hat φ) (x₀, β₀) q.1 h_tilde.1 =
      (dirParamStateJac f_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
        quadForm f_hat ((x₀, y₀), β₀) q h_tilde) -
        stateJac f_hat ((x₀, y₀), β₀)
          (0, e_gy.symm (dirParamStateJac g_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
            quadForm g_hat ((x₀, y₀), β₀) q h_tilde)) := by
    rw [elimReduced_def, hcomp_f, ← hφ_tr,
      show ((0 : E₁), -(dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
        quadForm φ (x₀, β₀) q.1 h_tilde.1)) =
        -(0, dirParamStateJac φ (x₀, β₀) i j K₁ K₂ q.1 -
          quadForm φ (x₀, β₀) q.1 h_tilde.1) by simp,
      map_neg, sub_neg_eq_add]
  rw [elimination_cuspTransversality_triangular hf_hat hφ hφ0 i j K₁ K₂ q h_tilde,
    prodMk_dirParamStateJac (hf_hat.of_le (by norm_num)) (hg_hat.of_le (by norm_num)) i j K₁ K₂ q,
    prodMk_quadForm (hf_hat.of_le (by norm_num)) (hg_hat.of_le (by norm_num)) q h_tilde,
    show (dirParamStateJac f_hat ((x₀, y₀), β₀) i j K₁ K₂ q,
          dirParamStateJac g_hat ((x₀, y₀), β₀) i j K₁ K₂ q) -
        (quadForm f_hat ((x₀, y₀), β₀) q h_tilde, quadForm g_hat ((x₀, y₀), β₀) q h_tilde) =
      (dirParamStateJac f_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
          quadForm f_hat ((x₀, y₀), β₀) q h_tilde,
        dirParamStateJac g_hat ((x₀, y₀), β₀) i j K₁ K₂ q -
          quadForm g_hat ((x₀, y₀), β₀) q h_tilde) by ext <;> rfl,
    elimBlockEquiv_apply, hf_tr, hφ_tr]

end EliminationClaims

end Papers.arxiv_2609_07265
