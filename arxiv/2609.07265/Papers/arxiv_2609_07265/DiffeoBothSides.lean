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

public import Papers.arxiv_2609_07265.BifurcationConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Papers.arxiv_2609_07265.LinearPrefactor
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Applying a Diffeomorphism to Both Sides of Equations

Formalization of Section 3.5 (*Applying a diffeomorphism to both sides of equations*, Proposition
`\label{prop:power}`) and Appendix A.4 (*Applying a diffeomorphism to both sides of equations*,
Claims 1–4) of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action
networks via dual equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `diffeoBothSides_stateJac`, `diffeoBothSides_quadForm_diag`, `diffeoBothSides_paramPartial`,
  `diffeoBothSides_quadForm_right`, `diffeoBothSides_cubicForm_diag`, `diffeoBothSides_cuspDiff`,
  `diffeoBothSides_dirParamDeriv`, `diffeoBothSides_cuspTransversality`: Taylor transport formulas
  when applying a local diffeomorphism $\Psi(\cdot, \beta)$ to both sides of
  $F(y, \beta) = G(y, \beta)$.
- `diffeoBothSides_satisfiesB0`–`diffeoBothSides_satisfiesB5`, `diffeoBothSides_fold_cusp`:
  invariance of Conditions B0, B2–B5 and of unfolded fold and cusp bifurcations.
- `diffeoBothSides_claim3_subidentities_counterexample`: smooth quadratic example witnessing the
  second-order $\Psi_{yy}$ cross-terms in the individual cubic and mixed-quadratic terms and their
  exact cancellation in the cusp nondegeneracy combination.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.5, Proposition
  `\label{prop:power}` (lines 422–443), and Appendix A.4 (lines 1332–1350).

## Formalization Notes
- In Appendix A.4, Claim 3 (line 1343), the proof sketch writes the two intermediate
  sub-identities $C^{(\hat{f})}(q, q, q) = M_0 C^{(f)}(q, q, q)$ and
  $B^{(\hat{f})}(q, h) = M_0 B^{(f)}(q, h)$ separately. Differentiating
  $\hat{f}(y, \beta) = \Psi(F(y, \beta), \beta) - \Psi(G(y, \beta), \beta)$ for
  $q \in \ker J^{(f)}$ gives the additional second-order terms
  $C^{(\hat{f})}(q, q, q) = M_0 C^{(f)}(q, q, q) + 3 B^{(\Psi)}(F_y q, B^{(f)}(q, q))$ and
  $B^{(\hat{f})}(q, h) = M_0 B^{(f)}(q, h) + B^{(\Psi)}(F_y q, J^{(f)} h)$
  (`diffeoBothSides_cubicForm_diag`, `diffeoBothSides_quadForm_right`), as witnessed on a smooth
  quadratic system in `diffeoBothSides_claim3_subidentities_counterexample`. When
  $J^{(f)} h = B^{(f)}(q, q)$, these two $B^{(\Psi)}$ terms cancel identically in
  $C^{(\hat{f})}(q, q, q) - 3 B^{(\hat{f})}(q, h) = M_0 [C^{(f)}(q, q, q) - 3 B^{(f)}(q, h)]$
  (`diffeoBothSides_cuspDiff`), so `\label{prop:power}` holds without modification.
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Polynomial Set Topology
open scoped ContDiff

section DiffeoBothSides

private lemma iteratedDeriv_three_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : ℝ → G) (t : ℝ) :
    iteratedDeriv 3 u t = _root_.deriv (_root_.deriv (_root_.deriv u)) t := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_three_congr {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u v : ℝ → G} {t : ℝ} (h : u =ᶠ[𝓝 t] v) :
    iteratedDeriv 3 u t = iteratedDeriv 3 v t := by
  rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, h.deriv.deriv.deriv_eq]

private lemma iteratedDeriv_three_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u v : ℝ → G} (hu : ContDiffAt ℝ 3 u 0) (hv : ContDiffAt ℝ 3 v 0) :
    iteratedDeriv 3 (fun t ↦ u t - v t) 0 = iteratedDeriv 3 u 0 - iteratedDeriv 3 v 0 := by
  have hd1 : _root_.deriv (fun t ↦ u t - v t) =ᶠ[𝓝 0]
      fun t ↦ _root_.deriv u t - _root_.deriv v t := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with t htu htv
    exact deriv_fun_sub (htu.differentiableAt (by norm_num)) (htv.differentiableAt (by norm_num))
  have hd2 : _root_.deriv (_root_.deriv (fun t ↦ u t - v t)) =ᶠ[𝓝 0]
      fun t ↦ _root_.deriv (_root_.deriv u) t - _root_.deriv (_root_.deriv v) t := by
    refine hd1.deriv.trans ?_
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with t htu htv
    exact deriv_fun_sub
      ((contDiffAt_deriv htu (r := 2) (by norm_num)).differentiableAt (by norm_num))
      ((contDiffAt_deriv htv (r := 2) (by norm_num)).differentiableAt (by norm_num))
  rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, iteratedDeriv_three_eq, hd2.deriv_eq,
    deriv_fun_sub
      ((contDiffAt_deriv (contDiffAt_deriv hu (r := 2) (by norm_num)) (r := 1)
        (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_deriv (contDiffAt_deriv hv (r := 2) (by norm_num)) (r := 1)
        (by norm_num)).differentiableAt one_ne_zero)]

private lemma iteratedDeriv_three_comp_curve {E₂ E₃ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {m : ℕ}
    {Ψ : E₂ × (Fin m → ℝ) → E₃} {β₀ : Fin m → ℝ}
    {γ : ℝ → E₂} (hΨ : ContDiffAt ℝ 3 Ψ (γ 0, β₀)) (hγ : ContDiffAt ℝ 3 γ 0) :
    iteratedDeriv 3 (fun t ↦ Ψ (γ t, β₀)) 0 =
      cubicForm Ψ (γ 0, β₀) (_root_.deriv γ 0) (_root_.deriv γ 0) (_root_.deriv γ 0) +
        3 • quadForm Ψ (γ 0, β₀) (_root_.deriv γ 0) (iteratedDeriv 2 γ 0) +
        stateJac Ψ (γ 0, β₀) (iteratedDeriv 3 γ 0) := by
  let ψ : E₂ → E₃ := fun z ↦ Ψ (z, β₀)
  have hψ : ContDiffAt ℝ 3 ψ (γ 0) := contDiffAt_fst_slice hΨ
  have hψ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 ψ (γ t) :=
    hγ.continuousAt.eventually (hψ.eventually (by simp))
  have hd1 : _root_.deriv (fun t ↦ ψ (γ t)) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ ψ (γ t) (_root_.deriv γ t) := by
    filter_upwards [hψ_ev, hγ.eventually (by simp)] with t htψ htγ
    exact ((htψ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (htγ.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2 : _root_.deriv (_root_.deriv (fun t ↦ ψ (γ t))) =ᶠ[𝓝 0]
      fun t ↦ fderiv ℝ (fderiv ℝ ψ) (γ t) (_root_.deriv γ t) (_root_.deriv γ t) +
        fderiv ℝ ψ (γ t) (_root_.deriv (_root_.deriv γ) t) := by
    refine hd1.deriv.trans ?_
    filter_upwards [hψ_ev, hγ.eventually (by simp)] with t htψ htγ
    exact (((htψ.hasFDerivAt_fderiv (by norm_num)).comp_hasDerivAt t
      (htγ.differentiableAt (by norm_num)).hasDerivAt).clm_apply
        ((contDiffAt_deriv htγ (r := 2) (by norm_num)).differentiableAt
          (by norm_num)).hasDerivAt).deriv
  have hD2_0 := (((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
      (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hD1_0 := (hψ.hasFDerivAt_fderiv (by norm_num)).comp_hasDerivAt 0
    (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hγ1_0 := ((contDiffAt_deriv hγ (r := 2) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hγ2_0 := ((contDiffAt_deriv (contDiffAt_deriv hγ (r := 2) (by norm_num)) (r := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv (_root_.deriv γ) 0) (_root_.deriv γ 0) =
      fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv γ 0) (_root_.deriv (_root_.deriv γ) 0) :=
    ((hψ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).isSymmSndFDerivAt (by simp)).eq _ _
  have hall : HasDerivAt
      (fun t ↦ fderiv ℝ (fderiv ℝ ψ) (γ t) (_root_.deriv γ t) (_root_.deriv γ t) +
        fderiv ℝ ψ (γ t) (_root_.deriv (_root_.deriv γ) t))
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) (γ 0) (_root_.deriv γ 0) (_root_.deriv γ 0) +
          fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv (_root_.deriv γ) 0)) (_root_.deriv γ 0) +
        fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv γ 0) (_root_.deriv (_root_.deriv γ) 0)) +
        (fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv γ 0) (_root_.deriv (_root_.deriv γ) 0) +
          fderiv ℝ ψ (γ 0) (_root_.deriv (_root_.deriv (_root_.deriv γ)) 0))) 0 :=
    ((hD2_0.clm_apply hγ1_0).clm_apply hγ1_0).fun_add (hD1_0.clm_apply hγ2_0)
  rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, iteratedDeriv_succ, iteratedDeriv_one,
    hd2.deriv_eq, hall.deriv, add_apply, hsymm, cubicForm_eq_fderiv_fderiv_fderiv hψ,
    quadForm_eq_fderiv_fderiv, stateJac_apply]
  change _ = _ + 3 • fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv γ 0)
    (_root_.deriv (_root_.deriv γ) 0) + _
  rw [show (3 : ℕ) • fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv γ 0)
      (_root_.deriv (_root_.deriv γ) 0) =
    (2 : ℕ) • fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv γ 0) (_root_.deriv (_root_.deriv γ) 0) +
      fderiv ℝ (fderiv ℝ ψ) (γ 0) (_root_.deriv γ 0) (_root_.deriv (_root_.deriv γ) 0)
    from succ_nsmul _ 2, two_nsmul]
  abel

section DiffeoGeneral

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {m : ℕ}
  {F G f : E₁ × (Fin m → ℝ) → E₂} {f_hat : E₁ × (Fin m → ℝ) → E₃}
  {Ψ : E₂ × (Fin m → ℝ) → E₃} {p₀ : E₁ × (Fin m → ℝ)} {eM : E₂ ≃L[ℝ] E₃}

private lemma contDiffAt_comp_with_param {H : E₁ × (Fin m → ℝ) → E₂} {n : ℕ∞ω}
    (hH : ContDiffAt ℝ n H p₀) (hΨ : ContDiffAt ℝ n Ψ (H p₀, p₀.2)) :
    ContDiffAt ℝ n (fun p ↦ Ψ (H p, p.2)) p₀ :=
  hΨ.comp p₀ (hH.prodMk contDiffAt_snd)

private lemma stateJac_comp_with_param {H : E₁ × (Fin m → ℝ) → E₂}
    (hH : ContDiffAt ℝ 1 H p₀) (hΨ : ContDiffAt ℝ 1 Ψ (H p₀, p₀.2)) :
    stateJac (fun p ↦ Ψ (H p, p.2)) p₀ = (stateJac Ψ (H p₀, p₀.2)).comp (stateJac H p₀) := by
  rw [stateJac_def, stateJac_def, stateJac_def]
  exact (((contDiffAt_fst_slice hΨ).differentiableAt one_ne_zero).hasFDerivAt.comp p₀.1
    ((contDiffAt_fst_slice hH).differentiableAt one_ne_zero).hasFDerivAt).fderiv

private lemma paramDeriv_comp_with_param {H : E₁ × (Fin m → ℝ) → E₂}
    (hH : ContDiffAt ℝ 1 H p₀) (hΨ : ContDiffAt ℝ 1 Ψ (H p₀, p₀.2)) :
    paramDeriv (fun p ↦ Ψ (H p, p.2)) p₀ =
      (stateJac Ψ (H p₀, p₀.2)).comp (paramDeriv H p₀) + paramDeriv Ψ (H p₀, p₀.2) := by
  have hΨ_d := hΨ.differentiableAt one_ne_zero
  have hpair : HasFDerivAt (fun β ↦ (H (p₀.1, β), β))
      ((paramDeriv H p₀).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ))) p₀.2 := by
    rw [paramDeriv_def]
    exact ((contDiffAt_snd_slice hH).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hasFDerivAt_id p₀.2)
  have hcomp : HasFDerivAt (fun β ↦ Ψ (H (p₀.1, β), β))
      ((fderiv ℝ Ψ (H p₀, p₀.2)).comp
        ((paramDeriv H p₀).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) p₀.2 :=
    HasFDerivAt.comp (f := fun β ↦ (H (p₀.1, β), β)) (g := Ψ) p₀.2
      (by simpa [Prod.mk.eta] using hΨ_d.hasFDerivAt) hpair
  ext v; rw [paramDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_eq_coprod_stateJac_paramDeriv hΨ_d]; simp

private lemma stateJac_f_eq_sub (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hF : ContDiffAt ℝ 1 F p₀) (hG : ContDiffAt ℝ 1 G p₀) :
    stateJac f p₀ = stateJac F p₀ - stateJac G p₀ := by
  rw [stateJac_def, stateJac_def, stateJac_def, (prod_slices_eventuallyEq hf_eq).1.fderiv_eq,
    fderiv_fun_sub ((contDiffAt_fst_slice hF).differentiableAt one_ne_zero)
      ((contDiffAt_fst_slice hG).differentiableAt one_ne_zero)]

private lemma paramDeriv_f_eq_sub (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hF : ContDiffAt ℝ 1 F p₀) (hG : ContDiffAt ℝ 1 G p₀) :
    paramDeriv f p₀ = paramDeriv F p₀ - paramDeriv G p₀ := by
  rw [paramDeriv_def, paramDeriv_def, paramDeriv_def,
    (prod_slices_eventuallyEq hf_eq).2.2.fderiv_eq,
    fderiv_fun_sub ((contDiffAt_snd_slice hF).differentiableAt one_ne_zero)
      ((contDiffAt_snd_slice hG).differentiableAt one_ne_zero)]

private lemma quadForm_f_eq_sub (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hF : ContDiffAt ℝ 2 F p₀) (hG : ContDiffAt ℝ 2 G p₀) (u v : E₁) :
    quadForm f p₀ u v = quadForm F p₀ u v - quadForm G p₀ u v := by
  have hFy := contDiffAt_fst_slice hF; have hGy := contDiffAt_fst_slice hG
  have h1 : fderiv ℝ (fun y ↦ f (y, p₀.2)) =ᶠ[𝓝 p₀.1]
      fun y ↦ fderiv ℝ (fun y' ↦ F (y', p₀.2)) y - fderiv ℝ (fun y' ↦ G (y', p₀.2)) y := by
    obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp (prod_slices_eventuallyEq hf_eq).1
    filter_upwards [hU_open.mem_nhds hpU, hFy.eventually (by simp), hGy.eventually (by simp)]
      with y hyU hyF hyG
    have hy_eq : (fun y' ↦ f (y', p₀.2)) =ᶠ[𝓝 y] fun y' ↦ F (y', p₀.2) - G (y', p₀.2) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hyU) fun _ hz ↦ hU_sub hz
    rw [hy_eq.fderiv_eq,
      fderiv_fun_sub (hyF.differentiableAt (by norm_num)) (hyG.differentiableAt (by norm_num))]
  rw [quadForm_eq_fderiv_fderiv, quadForm_eq_fderiv_fderiv, quadForm_eq_fderiv_fderiv,
    h1.fderiv_eq, fderiv_fun_sub
      ((hFy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hGy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]; simp

private lemma quadForm_comp_with_param {H : E₁ × (Fin m → ℝ) → E₂}
    (hH : ContDiffAt ℝ 2 H p₀) (hΨ : ContDiffAt ℝ 2 Ψ (H p₀, p₀.2)) (u v : E₁) :
    quadForm (fun p ↦ Ψ (H p, p.2)) p₀ u v =
      quadForm Ψ (H p₀, p₀.2) (stateJac H p₀ u) (stateJac H p₀ v) +
        stateJac Ψ (H p₀, p₀.2) (quadForm H p₀ u v) := by
  rw [quadForm_eq_fderiv_fderiv, quadForm_eq_fderiv_fderiv, quadForm_eq_fderiv_fderiv,
    stateJac_apply, stateJac_apply, stateJac_apply]
  exact TauCeti.fderiv_fderiv_comp_apply (f := fun z ↦ Ψ (z, p₀.2)) (φ := fun y ↦ H (y, p₀.2))
    (contDiffAt_fst_slice hΨ) (contDiffAt_fst_slice hH) u v

private lemma stateJac_G_eq_F_of_ker (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hF : ContDiffAt ℝ 1 F p₀) (hG : ContDiffAt ℝ 1 G p₀) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) :
    stateJac G p₀ q = stateJac F p₀ q := by
  have h0 : stateJac f p₀ q = 0 := hq
  rw [stateJac_f_eq_sub hf_eq hF hG, sub_apply, sub_eq_zero] at h0; exact h0.symm

/-- State Jacobian transport when applying $\Psi(\cdot, \beta)$ to both sides of $F = G$:
$J^{(\hat{f})}(p_0) = M_0 J^{(f)}(p_0)$ where $M_0 = \Psi_y(F(p_0), \beta_0)$. -/
theorem diffeoBothSides_stateJac (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 1 F p₀)
    (hG : ContDiffAt ℝ 1 G p₀) (hΨ : ContDiffAt ℝ 1 Ψ (F p₀, p₀.2)) :
    stateJac f_hat p₀ = eM.toContinuousLinearMap.comp (stateJac f p₀) := by
  have hΨG : ContDiffAt ℝ 1 Ψ (G p₀, p₀.2) := hFG.symm ▸ hΨ
  rw [stateJac_f_eq_sub hhat_eq (contDiffAt_comp_with_param hF hΨ)
      (contDiffAt_comp_with_param hG hΨG),
    stateJac_comp_with_param hF hΨ, stateJac_comp_with_param hG hΨG, hFG, ← heM,
    stateJac_f_eq_sub hf_eq hF hG, ContinuousLinearMap.comp_sub]

/-- Equivalence of Condition B0 under applying a local diffeomorphism to both sides. -/
theorem diffeoBothSides_satisfiesB0 (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 1 F p₀)
    (hG : ContDiffAt ℝ 1 G p₀) (hΨ : ContDiffAt ℝ 1 Ψ (F p₀, p₀.2)) :
    SatisfiesB0 f_hat p₀ ↔ SatisfiesB0 f p₀ :=
  satisfiesB0_iff_of_stateJac_comp eM (diffeoBothSides_stateJac hf_eq hhat_eq hFG heM hF hG hΨ)

/-- Corrected mixed quadratic Taylor identity for $q \in \ker J^{(f)}(p_0)$ and arbitrary $h$:
$B^{(\hat{f})}(q, h) = M_0 B^{(f)}(q, h) + B^{(\Psi)}(F_y q, J^{(f)} h)$. -/
theorem diffeoBothSides_quadForm_right (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 2 F p₀)
    (hG : ContDiffAt ℝ 2 G p₀) (hΨ : ContDiffAt ℝ 2 Ψ (F p₀, p₀.2)) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (h : E₁) :
    quadForm f_hat p₀ q h =
      eM (quadForm f p₀ q h) + quadForm Ψ (F p₀, p₀.2) (stateJac F p₀ q) (stateJac f p₀ h) := by
  have hF1 := hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hG1 := hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hΨG : ContDiffAt ℝ 2 Ψ (G p₀, p₀.2) := hFG.symm ▸ hΨ
  rw [quadForm_f_eq_sub hhat_eq (contDiffAt_comp_with_param hF hΨ)
      (contDiffAt_comp_with_param hG hΨG),
    quadForm_comp_with_param hF hΨ q h, quadForm_comp_with_param hG hΨG q h, hFG,
    stateJac_G_eq_F_of_ker hf_eq hF1 hG1 hq, quadForm_f_eq_sub hf_eq hF hG q h,
    stateJac_f_eq_sub hf_eq hF1 hG1, sub_apply, quadForm_sub_right, ← heM,
    ContinuousLinearEquiv.coe_coe, map_sub]; abel

/-- Diagonal quadratic Taylor transport: for $q \in \ker J^{(f)}(p_0)$,
$B^{(\hat{f})}(q, q) = M_0 B^{(f)}(q, q)$. -/
theorem diffeoBothSides_quadForm_diag (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 2 F p₀)
    (hG : ContDiffAt ℝ 2 G p₀) (hΨ : ContDiffAt ℝ 2 Ψ (F p₀, p₀.2)) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) :
    quadForm f_hat p₀ q q = eM (quadForm f p₀ q q) := by
  have hq0 : stateJac f p₀ q = 0 := hq
  rw [diffeoBothSides_quadForm_right hf_eq hhat_eq hFG heM hF hG hΨ hq q,
    hq0, quadForm_zero_right, add_zero]

/-- Equivalence of Condition B2 under applying a local diffeomorphism to both sides. -/
theorem diffeoBothSides_satisfiesB2 (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 2 F p₀)
    (hG : ContDiffAt ℝ 2 G p₀) (hΨ : ContDiffAt ℝ 2 Ψ (F p₀, p₀.2)) :
    SatisfiesB2 f_hat p₀ ↔ SatisfiesB2 f p₀ :=
  satisfiesB2_iff_of_stateJac_comp eM
    (diffeoBothSides_stateJac hf_eq hhat_eq hFG heM (hF.of_le (by norm_num))
      (hG.of_le (by norm_num)) (hΨ.of_le (by norm_num)))
    fun _ hq ↦ diffeoBothSides_quadForm_diag hf_eq hhat_eq hFG heM hF hG hΨ hq

/-- Parameter partial derivative transport: $\hat{f}_{\beta_i}(p_0) = M_0 f_{\beta_i}(p_0)$. -/
theorem diffeoBothSides_paramPartial (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 1 F p₀)
    (hG : ContDiffAt ℝ 1 G p₀) (hΨ : ContDiffAt ℝ 1 Ψ (F p₀, p₀.2)) (i : Fin m) :
    paramPartial f_hat p₀ i = eM (paramPartial f p₀ i) := by
  have hΨG : ContDiffAt ℝ 1 Ψ (G p₀, p₀.2) := hFG.symm ▸ hΨ
  rw [paramPartial_def, paramPartial_def,
    paramDeriv_f_eq_sub hhat_eq (contDiffAt_comp_with_param hF hΨ)
      (contDiffAt_comp_with_param hG hΨG),
    paramDeriv_comp_with_param hF hΨ, paramDeriv_comp_with_param hG hΨG, hFG, ← heM,
    paramDeriv_f_eq_sub hf_eq hF hG, add_sub_add_right_eq_sub]
  simp [map_sub]

/-- Equivalence of `SatisfiesB3By` under applying a local diffeomorphism to both sides. -/
theorem diffeoBothSides_satisfiesB3By (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 1 F p₀)
    (hG : ContDiffAt ℝ 1 G p₀) (hΨ : ContDiffAt ℝ 1 Ψ (F p₀, p₀.2)) (i : Fin m) :
    SatisfiesB3By f_hat p₀ i ↔ SatisfiesB3By f p₀ i :=
  satisfiesB3By_iff_of_stateJac_comp eM (diffeoBothSides_stateJac hf_eq hhat_eq hFG heM hF hG hΨ)
    (diffeoBothSides_paramPartial hf_eq hhat_eq hFG heM hF hG hΨ i)

/-- Equivalence of Condition B3 under applying a local diffeomorphism to both sides. -/
theorem diffeoBothSides_satisfiesB3 (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 1 F p₀)
    (hG : ContDiffAt ℝ 1 G p₀) (hΨ : ContDiffAt ℝ 1 Ψ (F p₀, p₀.2)) :
    SatisfiesB3 f_hat p₀ ↔ SatisfiesB3 f p₀ := by
  rw [satisfiesB3_iff, satisfiesB3_iff]
  exact exists_congr fun i ↦ diffeoBothSides_satisfiesB3By hf_eq hhat_eq hFG heM hF hG hΨ i

/-- Corrected diagonal cubic Taylor identity for $q \in \ker J^{(f)}(p_0)$:
$C^{(\hat{f})}(q, q, q) = M_0 C^{(f)}(q, q, q) + 3 B^{(\Psi)}(F_y q, B^{(f)}(q, q))$. -/
theorem diffeoBothSides_cubicForm_diag (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 3 F p₀)
    (hG : ContDiffAt ℝ 3 G p₀) (hΨ : ContDiffAt ℝ 3 Ψ (F p₀, p₀.2)) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) :
    cubicForm f_hat p₀ q q q =
      eM (cubicForm f p₀ q q q) +
        3 • quadForm Ψ (F p₀, p₀.2) (stateJac F p₀ q) (quadForm f p₀ q q) := by
  have hΨG : ContDiffAt ℝ 3 Ψ (G p₀, p₀.2) := hFG.symm ▸ hΨ
  have hf_cd : ContDiffAt ℝ 3 f p₀ := (hF.sub hG).congr_of_eventuallyEq hf_eq
  have hhat_cd : ContDiffAt ℝ 3 f_hat p₀ :=
    ((contDiffAt_comp_with_param hF hΨ).sub
      (contDiffAt_comp_with_param hG hΨG)).congr_of_eventuallyEq hhat_eq
  have hline : ContinuousAt (fun t : ℝ ↦ p₀.1 + t • q) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hγF := contDiffAt_fst_line hF q; have hγG := contDiffAt_fst_line hG q
  have hγF0 : F (p₀.1 + (0 : ℝ) • q, p₀.2) = F p₀ := by simp
  have hγG0 : G (p₀.1 + (0 : ℝ) • q, p₀.2) = F p₀ := by simp [hFG]
  have hdγG : _root_.deriv (fun t : ℝ ↦ G (p₀.1 + t • q, p₀.2)) 0 = stateJac F p₀ q := by
    rw [deriv_fst_line_zero (hG.of_le (by norm_num)) q]
    exact stateJac_G_eq_F_of_ker hf_eq (hF.of_le (by norm_num)) (hG.of_le (by norm_num)) hq
  have hcompF : ContDiffAt ℝ 3 (fun t : ℝ ↦ Ψ (F (p₀.1 + t • q, p₀.2), p₀.2)) 0 :=
    (show ContDiffAt ℝ 3 Ψ (F (p₀.1 + (0 : ℝ) • q, p₀.2), p₀.2) from hγF0.symm ▸ hΨ).comp 0
      (hγF.prodMk contDiffAt_const)
  have hcompG : ContDiffAt ℝ 3 (fun t : ℝ ↦ Ψ (G (p₀.1 + t • q, p₀.2), p₀.2)) 0 :=
    (show ContDiffAt ℝ 3 Ψ (G (p₀.1 + (0 : ℝ) • q, p₀.2), p₀.2) from hγG0.symm ▸ hΨ).comp 0
      (hγG.prodMk contDiffAt_const)
  have hev_hat : (fun t : ℝ ↦ f_hat (p₀.1 + t • q, p₀.2)) =ᶠ[𝓝 0]
      fun t ↦ Ψ (F (p₀.1 + t • q, p₀.2), p₀.2) - Ψ (G (p₀.1 + t • q, p₀.2), p₀.2) :=
    (prod_slices_eventuallyEq hhat_eq).1.comp_tendsto (by simpa using hline.tendsto)
  have hev_f : (fun t : ℝ ↦ f (p₀.1 + t • q, p₀.2)) =ᶠ[𝓝 0]
      fun t ↦ F (p₀.1 + t • q, p₀.2) - G (p₀.1 + t • q, p₀.2) :=
    (prod_slices_eventuallyEq hf_eq).1.comp_tendsto (by simpa using hline.tendsto)
  have hC_sub : cubicForm f p₀ q q q =
      iteratedDeriv 3 (fun t : ℝ ↦ F (p₀.1 + t • q, p₀.2)) 0 -
        iteratedDeriv 3 (fun t : ℝ ↦ G (p₀.1 + t • q, p₀.2)) 0 := by
    rw [cubicForm_diag_eq_iteratedDeriv_three (contDiffAt_fst_slice hf_cd) q,
      iteratedDeriv_three_congr hev_f, iteratedDeriv_three_sub hγF hγG]
  have hB_sub : quadForm f p₀ q q =
      iteratedDeriv 2 (fun t : ℝ ↦ F (p₀.1 + t • q, p₀.2)) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦ G (p₀.1 + t • q, p₀.2)) 0 := by
    rw [quadForm_f_eq_sub hf_eq (hF.of_le (by norm_num)) (hG.of_le (by norm_num)),
      quadForm_diag_eq_iteratedDeriv_two ((contDiffAt_fst_slice hF).of_le (by norm_num)) q,
      quadForm_diag_eq_iteratedDeriv_two ((contDiffAt_fst_slice hG).of_le (by norm_num)) q]
  rw [cubicForm_diag_eq_iteratedDeriv_three (contDiffAt_fst_slice hhat_cd) q,
    iteratedDeriv_three_congr hev_hat, iteratedDeriv_three_sub hcompF hcompG,
    iteratedDeriv_three_comp_curve (hγF0.symm ▸ hΨ) hγF,
    iteratedDeriv_three_comp_curve (hγG0.symm ▸ hΨ) hγG,
    hγF0, hγG0, deriv_fst_line_zero (hF.of_le (by norm_num)) q, hdγG, hC_sub, hB_sub,
    quadForm_sub_right, ← heM, ContinuousLinearEquiv.coe_coe, map_sub, smul_sub]; abel

/-- Exact cancellation of the second-order $B^{(\Psi)}$ cross-terms in the cusp nondegeneracy
combination when $q \in \ker J^{(f)}(p_0)$ and $J^{(f)}(p_0) h = B^{(f)}(q, q)$. -/
theorem diffeoBothSides_cuspDiff (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 3 F p₀)
    (hG : ContDiffAt ℝ 3 G p₀) (hΨ : ContDiffAt ℝ 3 Ψ (F p₀, p₀.2)) {q h : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap)
    (hh : stateJac f p₀ h = quadForm f p₀ q q) :
    cubicForm f_hat p₀ q q q - 3 • quadForm f_hat p₀ q h =
      eM (cubicForm f p₀ q q q - 3 • quadForm f p₀ q h) := by
  rw [diffeoBothSides_cubicForm_diag hf_eq hhat_eq hFG heM hF hG hΨ hq,
    diffeoBothSides_quadForm_right hf_eq hhat_eq hFG heM (hF.of_le (by norm_num))
      (hG.of_le (by norm_num)) (hΨ.of_le (by norm_num)) hq h,
    hh, smul_add, map_sub, map_nsmul]; abel

/-- Equivalence of Condition B4 under applying a local diffeomorphism to both sides. -/
theorem diffeoBothSides_satisfiesB4 (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 3 F p₀)
    (hG : ContDiffAt ℝ 3 G p₀) (hΨ : ContDiffAt ℝ 3 Ψ (F p₀, p₀.2)) :
    SatisfiesB4 f_hat p₀ ↔ SatisfiesB4 f p₀ :=
  satisfiesB4_iff_of_stateJac_comp eM
    (diffeoBothSides_stateJac hf_eq hhat_eq hFG heM (hF.of_le (by norm_num))
      (hG.of_le (by norm_num)) (hΨ.of_le (by norm_num)))
    (fun _ hq ↦ diffeoBothSides_quadForm_diag hf_eq hhat_eq hFG heM (hF.of_le (by norm_num))
      (hG.of_le (by norm_num)) (hΨ.of_le (by norm_num)) hq)
    fun _ hq _ hh ↦ diffeoBothSides_cuspDiff hf_eq hhat_eq hFG heM hF hG hΨ hq hh

/-- Directional parameter derivative transport:
$\mathcal{D}\hat{f}(p_0) = M_0 \mathcal{D}f(p_0)$. -/
theorem diffeoBothSides_dirParamDeriv (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 1 F p₀)
    (hG : ContDiffAt ℝ 1 G p₀) (hΨ : ContDiffAt ℝ 1 Ψ (F p₀, p₀.2))
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv f_hat p₀ i j K₁ K₂ = eM (dirParamDeriv f p₀ i j K₁ K₂) := by
  rw [dirParamDeriv_def, dirParamDeriv_def,
    diffeoBothSides_paramPartial hf_eq hhat_eq hFG heM hF hG hΨ i,
    diffeoBothSides_paramPartial hf_eq hhat_eq hFG heM hF hG hΨ j, map_add, map_smul, map_smul]

private lemma fderiv_stateJac_comp_param_snd {H : E₁ × (Fin m → ℝ) → E₂}
    (hH : ContDiffAt ℝ 2 H p₀) (hΨ : ContDiffAt ℝ 2 Ψ (H p₀, p₀.2)) (q : E₁) (v : Fin m → ℝ) :
    fderiv ℝ (fun β ↦ stateJac (fun p ↦ Ψ (H p, p.2)) (p₀.1, β) q) p₀.2 v =
      stateJac Ψ (H p₀, p₀.2) (fderiv ℝ (fun β ↦ stateJac H (p₀.1, β) q) p₀.2 v) +
        quadForm Ψ (H p₀, p₀.2) (paramDeriv H p₀ v) (stateJac H p₀ q) +
        fderiv ℝ (fun β ↦ stateJac Ψ (H p₀, β) (stateJac H p₀ q)) p₀.2 v := by
  have hev : (fun β ↦ stateJac (fun p ↦ Ψ (H p, p.2)) (p₀.1, β) q) =ᶠ[𝓝 p₀.2]
      fun β ↦ stateJac Ψ (H (p₀.1, β), β) (stateJac H (p₀.1, β) q) := by
    have hcont : ContinuousAt (fun β : Fin m → ℝ ↦ (H (p₀.1, β), β)) p₀.2 :=
      (contDiffAt_snd_slice hH).continuousAt.prodMk continuousAt_id
    filter_upwards [((continuousAt_const.prodMk continuousAt_id).eventually
        (hH.eventually (by simp))), hcont.eventually (hΨ.eventually (by simp))] with β hβH hβΨ
    exact congrArg (fun L : E₁ →L[ℝ] E₃ ↦ L q)
      (stateJac_comp_with_param (hβH.of_le (by norm_num)) (hβΨ.of_le (by norm_num)))
  have hJΨ_cd : ContDiffAt ℝ 1 (stateJac Ψ) (H p₀, p₀.2) := contDiffAt_stateJac hΨ le_rfl
  have hpair : HasFDerivAt (fun β ↦ (H (p₀.1, β), β))
      ((paramDeriv H p₀).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ))) p₀.2 := by
    rw [paramDeriv_def]
    exact ((contDiffAt_snd_slice hH).differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (hasFDerivAt_id p₀.2)
  have hcomp : HasFDerivAt (fun β ↦ stateJac Ψ (H (p₀.1, β), β))
      ((fderiv ℝ (stateJac Ψ) (H p₀, p₀.2)).comp
        ((paramDeriv H p₀).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) p₀.2 :=
    HasFDerivAt.comp (f := fun β ↦ (H (p₀.1, β), β)) (g := stateJac Ψ) p₀.2
      (by simpa [Prod.mk.eta] using (hJΨ_cd.differentiableAt one_ne_zero).hasFDerivAt) hpair
  have hA_val : fderiv ℝ (fun β ↦ stateJac Ψ (H (p₀.1, β), β)) p₀.2 v (stateJac H p₀ q) =
      quadForm Ψ (H p₀, p₀.2) (paramDeriv H p₀ v) (stateJac H p₀ q) +
        fderiv ℝ (fun β ↦ stateJac Ψ (H p₀, β) (stateJac H p₀ q)) p₀.2 v := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_eq_coprod_stateJac_paramDeriv (hJΨ_cd.differentiableAt one_ne_zero)]
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, add_apply]
    congr 1
    · rw [stateJac_apply, quadForm_eq_fderiv_fderiv,
        show fderiv ℝ (fun y ↦ stateJac Ψ (y, p₀.2)) (H p₀) =
          fderiv ℝ (fderiv ℝ (fun y ↦ Ψ (y, p₀.2))) (H p₀) from by
          congr 1; ext y; rw [stateJac_def]]
    · rw [paramDeriv_apply, fderiv_clm_apply
        ((contDiffAt_snd_slice hJΨ_cd).differentiableAt one_ne_zero) (differentiableAt_const _)]
      simp
  rw [hev.fderiv_eq, fderiv_clm_apply hcomp.differentiableAt (diffAt_stateJac_snd_apply hH q)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Prod.mk.eta, hA_val]; abel

private lemma fderiv_stateJac_sub_snd {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {g A B : E₁ × (Fin m → ℝ) → G'} (hg : ∀ᶠ p in 𝓝 p₀, g p = A p - B p)
    (hA : ContDiffAt ℝ 2 A p₀) (hB : ContDiffAt ℝ 2 B p₀) (q : E₁) (v : Fin m → ℝ) :
    fderiv ℝ (fun β ↦ stateJac g (p₀.1, β) q) p₀.2 v =
      fderiv ℝ (fun β ↦ stateJac A (p₀.1, β) q) p₀.2 v -
        fderiv ℝ (fun β ↦ stateJac B (p₀.1, β) q) p₀.2 v := by
  have hcont : ContinuousAt (fun β : Fin m → ℝ ↦ (p₀.1, β)) p₀.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hev : (fun β ↦ stateJac g (p₀.1, β) q) =ᶠ[𝓝 p₀.2]
      fun β ↦ stateJac A (p₀.1, β) q - stateJac B (p₀.1, β) q := by
    filter_upwards [(prod_slices_eventuallyEq hg).2.1, hcont.eventually (hA.eventually (by simp)),
      hcont.eventually (hB.eventually (by simp))] with β hβ hβA hβB
    rw [stateJac_apply, hβ, fderiv_fun_sub
      ((contDiffAt_fst_slice hβA).differentiableAt (by norm_num))
      ((contDiffAt_fst_slice hβB).differentiableAt (by norm_num))]
    simp [stateJac_apply]
  rw [hev.fderiv_eq, fderiv_fun_sub (diffAt_stateJac_snd_apply hA q)
    (diffAt_stateJac_snd_apply hB q)]; simp

/-- Exact cancellation of the second-order $B^{(\Psi)}$ and $\mathcal{D}[\Psi_y]$ terms in the
cusp transversality combination when $q \in \ker J^{(f)}(p_0)$ and
$J^{(f)}(p_0) h = \mathcal{D}f(p_0)$. -/
theorem diffeoBothSides_cuspTransversality (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 2 F p₀)
    (hG : ContDiffAt ℝ 2 G p₀) (hΨ : ContDiffAt ℝ 2 Ψ (F p₀, p₀.2))
    (i j : Fin m) (K₁ K₂ : ℝ) {q h : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap)
    (hh : stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂) :
    dirParamStateJac f_hat p₀ i j K₁ K₂ q - quadForm f_hat p₀ q h =
      eM (dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h) := by
  have hF1 := hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hG1 := hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hΨG : ContDiffAt ℝ 2 Ψ (G p₀, p₀.2) := hFG.symm ▸ hΨ
  let v : Fin m → ℝ := K₁ • Pi.single i 1 + K₂ • Pi.single j 1
  have hDJ : dirParamStateJac f_hat p₀ i j K₁ K₂ q =
      eM (dirParamStateJac f p₀ i j K₁ K₂ q) +
        quadForm Ψ (F p₀, p₀.2) (dirParamDeriv f p₀ i j K₁ K₂) (stateJac F p₀ q) := by
    rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv,
      fderiv_stateJac_sub_snd hhat_eq (contDiffAt_comp_with_param hF hΨ)
        (contDiffAt_comp_with_param hG hΨG) q v,
      fderiv_stateJac_comp_param_snd hF hΨ q v, fderiv_stateJac_comp_param_snd hG hΨG q v,
      hFG, stateJac_G_eq_F_of_ker hf_eq hF1 hG1 hq, fderiv_stateJac_sub_snd hf_eq hF hG q v,
      dirParamDeriv_eq_paramDeriv, paramDeriv_f_eq_sub hf_eq hF1 hG1, sub_apply,
      quadForm_sub_left, ← heM, ContinuousLinearEquiv.coe_coe, map_sub]; abel
  rw [hDJ, quadForm_comm (contDiffAt_fst_slice hΨ) (dirParamDeriv f p₀ i j K₁ K₂)
      (stateJac F p₀ q),
    diffeoBothSides_quadForm_right hf_eq hhat_eq hFG heM hF hG hΨ hq h, hh, map_sub]; abel

/-- Equivalence of `SatisfiesB5By` under applying a local diffeomorphism to both sides. -/
theorem diffeoBothSides_satisfiesB5By (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 2 F p₀)
    (hG : ContDiffAt ℝ 2 G p₀) (hΨ : ContDiffAt ℝ 2 Ψ (F p₀, p₀.2)) (i j : Fin m) :
    SatisfiesB5By f_hat p₀ i j ↔ SatisfiesB5By f p₀ i j :=
  satisfiesB5By_iff_of_stateJac_comp eM
    (diffeoBothSides_stateJac hf_eq hhat_eq hFG heM (hF.of_le (by norm_num))
      (hG.of_le (by norm_num)) (hΨ.of_le (by norm_num)))
    (fun K₁ K₂ ↦ diffeoBothSides_dirParamDeriv hf_eq hhat_eq hFG heM (hF.of_le (by norm_num))
      (hG.of_le (by norm_num)) (hΨ.of_le (by norm_num)) i j K₁ K₂)
    fun K₁ K₂ _ hq _ hh ↦
      diffeoBothSides_cuspTransversality hf_eq hhat_eq hFG heM hF hG hΨ i j K₁ K₂ hq hh

/-- Equivalence of Condition B5 under applying a local diffeomorphism to both sides. -/
theorem diffeoBothSides_satisfiesB5 (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 2 F p₀)
    (hG : ContDiffAt ℝ 2 G p₀) (hΨ : ContDiffAt ℝ 2 Ψ (F p₀, p₀.2)) :
    SatisfiesB5 f_hat p₀ ↔ SatisfiesB5 f p₀ := by
  rw [satisfiesB5_iff, satisfiesB5_iff]
  exact exists_congr fun i ↦ exists_congr fun j ↦
    diffeoBothSides_satisfiesB5By hf_eq hhat_eq hFG heM hF hG hΨ i j

end DiffeoGeneral

section DiffeoEndomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
  {F G f f_hat Ψ : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} {eM : E ≃L[ℝ] E}

/-- Full diffeomorphism-to-both-sides proposition: equivalence of Conditions B0, B2–B5 and,
assuming simple degeneracy (Condition B1) at $p_0$ for both $f$ and $\hat{f}$, equivalence of
witnessed and general unfolded fold and cusp bifurcations. -/
theorem diffeoBothSides_fold_cusp (hf_eq : ∀ᶠ p in 𝓝 p₀, f p = F p - G p)
    (hhat_eq : ∀ᶠ p in 𝓝 p₀, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) (hFG : G p₀ = F p₀)
    (heM : eM.toContinuousLinearMap = stateJac Ψ (F p₀, p₀.2)) (hF : ContDiffAt ℝ 3 F p₀)
    (hG : ContDiffAt ℝ 3 G p₀) (hΨ : ContDiffAt ℝ 3 Ψ (F p₀, p₀.2))
    (hB1_f : SatisfiesB1 f p₀) (hB1_hat : SatisfiesB1 f_hat p₀) :
    (SatisfiesB0 f_hat p₀ ↔ SatisfiesB0 f p₀) ∧
    (SatisfiesB2 f_hat p₀ ↔ SatisfiesB2 f p₀) ∧
    (SatisfiesB3 f_hat p₀ ↔ SatisfiesB3 f p₀) ∧
    (SatisfiesB4 f_hat p₀ ↔ SatisfiesB4 f p₀) ∧
    (SatisfiesB5 f_hat p₀ ↔ SatisfiesB5 f p₀) ∧
    (∀ i : Fin m, HasUnfoldedFoldByAt f_hat p₀ i ↔ HasUnfoldedFoldByAt f p₀ i) ∧
    (HasUnfoldedFoldAt f_hat p₀ ↔ HasUnfoldedFoldAt f p₀) ∧
    (∀ i j : Fin m, HasUnfoldedCuspByAt f_hat p₀ i j ↔ HasUnfoldedCuspByAt f p₀ i j) ∧
    (HasUnfoldedCuspAt f_hat p₀ ↔ HasUnfoldedCuspAt f p₀) := by
  have hf0 : f p₀ = 0 := by simpa [hFG] using hf_eq.self_of_nhds
  have hf_hat0 : f_hat p₀ = 0 := by simpa [hFG] using hhat_eq.self_of_nhds
  have hF1 := hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hF2 := hF.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hG1 := hG.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hG2 := hG.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hΨ1 := hΨ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hΨ2 := hΨ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hB2 := diffeoBothSides_satisfiesB2 hf_eq hhat_eq hFG heM hF2 hG2 hΨ2
  have hB3By := fun i ↦ diffeoBothSides_satisfiesB3By hf_eq hhat_eq hFG heM hF1 hG1 hΨ1 i
  have hB3 := diffeoBothSides_satisfiesB3 hf_eq hhat_eq hFG heM hF1 hG1 hΨ1
  have hB4 := diffeoBothSides_satisfiesB4 hf_eq hhat_eq hFG heM hF hG hΨ
  have hB5By := fun i j ↦ diffeoBothSides_satisfiesB5By hf_eq hhat_eq hFG heM hF2 hG2 hΨ2 i j
  have hB5 := diffeoBothSides_satisfiesB5 hf_eq hhat_eq hFG heM hF2 hG2 hΨ2
  exact ⟨diffeoBothSides_satisfiesB0 hf_eq hhat_eq hFG heM hF1 hG1 hΨ1, hB2, hB3, hB4, hB5,
    fun i ↦ by simp only [hasUnfoldedFoldByAt_iff, hasNondegenerateFoldAt_iff, hf0, hf_hat0,
      hB1_f, hB1_hat, hB2, hB3By i],
    by simp only [hasUnfoldedFoldAt_iff, hasNondegenerateFoldAt_iff, hf0, hf_hat0, hB1_f,
      hB1_hat, hB2, hB3],
    fun i j ↦ by simp only [hasUnfoldedCuspByAt_iff, hasNondegenerateCuspAt_iff,
      isPotentialCuspPointAt_iff, hf0, hf_hat0, hB1_f, hB1_hat, hB2, hB4, hB5By i j],
    by simp only [hasUnfoldedCuspAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff,
      hf0, hf_hat0, hB1_f, hB1_hat, hB2, hB4, hB5]⟩

end DiffeoEndomorphism

/-! ### Smooth Counterexample to the Individual Claim 3 Sub-Identities -/

section Claim3Counterexample

private def proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private def ceF (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Fin 2 → ℝ :=
  ![p.1 0 + p.1 1 + p.1 0 ^ 2, -p.1 0 ^ 2]
private def ceG (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Fin 2 → ℝ := ![p.1 0, p.1 1]
private def cef (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Fin 2 → ℝ := ceF p - ceG p
private def ceΨ (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Fin 2 → ℝ := ![p.1 0 + p.1 0 ^ 2, p.1 1]
private def cefHat (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : Fin 2 → ℝ :=
  ceΨ (ceF p, p.2) - ceΨ (ceG p, p.2)

private lemma contDiff_ceF_ceG_ceΨ :
    ContDiff ℝ (⊤ : ℕ∞) ceF ∧ ContDiff ℝ (⊤ : ℕ∞) ceG ∧ ContDiff ℝ (⊤ : ℕ∞) ceΨ := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
    ((proj2 0).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 1) :=
    ((proj2 1).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).contDiff
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_⟩
  · fin_cases i
    · exact (h0.add h1).add (h0.pow 2)
    · exact (h0.pow 2).neg
  · fin_cases i
    · exact h0
    · exact h1
  · fin_cases i
    · exact h0.add (h0.pow 2)
    · exact h1

private def ceJ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![proj2 1, -proj2 1]

private lemma stateJac_ce_zero :
    stateJac ceΨ (0, 0) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) ∧
    stateJac cef (0, 0) = ceJ ∧
    stateJac ceF (0, 0) = ContinuousLinearMap.pi ![proj2 0 + proj2 1, 0] := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun y : Fin 2 → ℝ ↦ y i) (proj2 i) 0 :=
    fun i ↦ (proj2 i).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [stateJac_def, show ContinuousLinearMap.id ℝ (Fin 2 → ℝ) = ContinuousLinearMap.pi proj2
      from by ext; simp [proj2]]
    refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
    fin_cases i
    · simpa [ceΨ] using (hp 0).fun_add ((hp 0).pow 2)
    · exact hp 1
  · rw [stateJac_def]; refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
    fin_cases i
    · change HasFDerivAt (fun y : Fin 2 → ℝ ↦ cef (y, (0 : Fin 1 → ℝ)) 0) (proj2 1) 0
      rw [show (fun y : Fin 2 → ℝ ↦ cef (y, (0 : Fin 1 → ℝ)) 0) = fun y ↦ y 1 + y 0 ^ 2 from by
        ext y; simp [cef, ceF, ceG]; ring]
      simpa using (hp 1).fun_add ((hp 0).pow 2)
    · change HasFDerivAt (fun y : Fin 2 → ℝ ↦ cef (y, (0 : Fin 1 → ℝ)) 1) (-proj2 1) 0
      rw [show (fun y : Fin 2 → ℝ ↦ cef (y, (0 : Fin 1 → ℝ)) 1) = fun y ↦ -(y 0 ^ 2) - y 1 from by
        ext y; simp [cef, ceF, ceG]]
      simpa using ((hp 0).pow 2).fun_neg.fun_sub (hp 1)
  · rw [stateJac_def]; refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
    fin_cases i
    · simpa [ceF] using ((hp 0).fun_add (hp 1)).fun_add ((hp 0).pow 2)
    · simpa [ceF] using ((hp 0).pow 2).fun_neg

private lemma satisfiesB1_cef_zero : SatisfiesB1 cef (0, 0) := by
  have hchar : ceJ.toLinearMap.charpoly = X * (X + 1) := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if j = 1 then (if i = 0 then 1 else -1) else 0
    rw [show ceJ.toLinearMap = M.mulVecLin from by
        ext v i; fin_cases i <;> simp [ceJ, proj2, M, Matrix.mulVec, dotProduct],
      Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
    simp only [M, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply]; norm_num; ring
  rw [satisfiesB1_iff, stateJac_ce_zero.2.1]
  refine ⟨by rw [rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative, hchar]
             simp [Polynomial.derivative_mul], fun w hw h0 ↦ ?_⟩
  rw [hchar] at h0; simp only [map_mul, map_add, aeval_X, map_one, mul_eq_zero] at h0
  rcases h0 with (hI | hw0) | h2
  · exact Complex.I_ne_zero hI
  · exact hw (Complex.ofReal_eq_zero.mp hw0)
  · have hre := congrArg Complex.re h2; simp at hre

/-- Smooth counterexample on $\mathbb{R}^2$ demonstrating that the two individual sub-identities
in the diffeomorphism-to-both-sides cubic proof ($C^{(\hat{f})}(q, q, q) = M_0 C^{(f)}(q, q, q)$
and $B^{(\hat{f})}(q, h) = M_0 B^{(f)}(q, h)$) both fail in general under all standing hypotheses
(smoothness, $f = F - G$, $F(p_0) = G(p_0)$, invertible $M_0 = \Psi_y = \mathrm{id}$, Conditions
B1 and B2, $0 \ne q \in \ker J^{(f)}$, and $J^{(f)} h = B^{(f)}(q, q)$), while their cusp
combination $C^{(\hat{f})}(q, q, q) - 3 B^{(\hat{f})}(q, h) = M_0 [C^{(f)}(q, q, q) -
3 B^{(f)}(q, h)]$ holds identically. -/
theorem diffeoBothSides_claim3_subidentities_counterexample :
    ∃ (F G f f_hat Ψ : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (p₀ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) (q h : Fin 2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiff ℝ (⊤ : ℕ∞) G ∧ ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
      (∀ p, f p = F p - G p) ∧ (∀ p, f_hat p = Ψ (F p, p.2) - Ψ (G p, p.2)) ∧
      F p₀ = G p₀ ∧ f p₀ = 0 ∧
      stateJac Ψ (F p₀, p₀.2) = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) ∧
      SatisfiesB1 f p₀ ∧ SatisfiesB1 f_hat p₀ ∧ SatisfiesB2 f p₀ ∧
      q ∈ LinearMap.ker (stateJac f p₀).toLinearMap ∧ q ≠ 0 ∧
      stateJac f p₀ h = quadForm f p₀ q q ∧
      cubicForm f_hat p₀ q q q ≠ stateJac Ψ (F p₀, p₀.2) (cubicForm f p₀ q q q) ∧
      quadForm f_hat p₀ q h ≠ stateJac Ψ (F p₀, p₀.2) (quadForm f p₀ q h) ∧
      cubicForm f_hat p₀ q q q - 3 • quadForm f_hat p₀ q h =
        stateJac Ψ (F p₀, p₀.2) (cubicForm f p₀ q q q - 3 • quadForm f p₀ q h) := by
  let q : Fin 2 → ℝ := ![1, 0]; let h : Fin 2 → ℝ := ![0, 2]
  have hF0 : ceF (0, 0) = 0 := by ext i; fin_cases i <;> simp [ceF]
  have hG0 : ceG (0, 0) = 0 := by ext i; fin_cases i <;> simp [ceG]
  have hFG : ceG (0, 0) = ceF (0, 0) := hG0.trans hF0.symm
  have hf0 : cef (0, 0) = 0 := by simp [cef, hF0, hG0]
  have hΨJ : stateJac ceΨ (ceF (0, 0), (0 : Fin 1 → ℝ)) =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by rw [hF0]; exact stateJac_ce_zero.1
  have h3le : (3 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by norm_cast
  have hF3 : ContDiffAt ℝ 3 ceF (0, 0) := contDiff_ceF_ceG_ceΨ.1.contDiffAt.of_le h3le
  have hG3 : ContDiffAt ℝ 3 ceG (0, 0) := contDiff_ceF_ceG_ceΨ.2.1.contDiffAt.of_le h3le
  have hcef2 : ContDiffAt ℝ 2 cef (0, 0) := (hF3.sub hG3).of_le (by norm_num)
  have hΨ3 : ContDiffAt ℝ 3 ceΨ (ceF (0, 0), (0 : Fin 1 → ℝ)) :=
    contDiff_ceF_ceG_ceΨ.2.2.contDiffAt.of_le h3le
  have hJhat : stateJac cefHat (0, 0) = stateJac cef (0, 0) := by
    simpa using diffeoBothSides_stateJac (eM := ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))
      (F := ceF) (G := ceG) (f := cef) (f_hat := cefHat) (Ψ := ceΨ) (p₀ := (0, 0))
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
      hFG hΨJ.symm (hF3.of_le (by norm_num)) (hG3.of_le (by norm_num)) (hΨ3.of_le (by norm_num))
  have hq_ker : q ∈ LinearMap.ker (stateJac cef (0, 0)).toLinearMap := by
    rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [stateJac_ce_zero.2.1, ceJ, proj2, q]
  have hq_ne : q ≠ 0 := fun h0 ↦ by simpa [q] using congrFun h0 0
  have hBqq : quadForm cef (0, 0) q q = ![2, -2] := by
    have hd1 : _root_.deriv (fun t : ℝ ↦ (![t ^ 2, -(t ^ 2)] : Fin 2 → ℝ)) =
        fun t ↦ ![2 * t, -(2 * t)] := funext fun t ↦ (hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · simpa using hasDerivAt_pow 2 t
      · simpa using (hasDerivAt_pow 2 t).fun_neg).deriv
    have hd2 : _root_.deriv (fun t : ℝ ↦ (![2 * t, -(2 * t)] : Fin 2 → ℝ)) 0 = ![2, -2] :=
      (hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
        · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).fun_neg).deriv
    rw [quadForm_diag_eq_iteratedDeriv_two (contDiffAt_fst_slice hcef2) q,
      show (fun t : ℝ ↦ cef ((0 : Fin 2 → ℝ) + t • q, 0)) = fun t ↦ ![t ^ 2, -(t ^ 2)] from by
        ext t i; fin_cases i <;> simp [cef, ceF, ceG, q],
      iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  have hh_eq : stateJac cef (0, 0) h = quadForm cef (0, 0) q q := by
    rw [hBqq]; ext i; fin_cases i <;> simp [stateJac_ce_zero.2.1, ceJ, proj2, h]
  have hFq : stateJac ceF (0, 0) q = ![1, 0] := by
    ext i; fin_cases i <;> simp [stateJac_ce_zero.2.2, proj2, q]
  have hBΨ : quadForm ceΨ (ceF (0, 0), (0 : Fin 1 → ℝ)) (stateJac ceF (0, 0) q)
      (quadForm cef (0, 0) q q) = ![4, 0] := by
    rw [hF0, hFq, hBqq]
    have hd1 : (fun t : ℝ ↦ _root_.deriv
        (fun t' : ℝ ↦ ceΨ ((0 : Fin 2 → ℝ) + t' • ![2, -2] + t • ![1, 0], 0)) 0) =
        fun t ↦ ![2 + 4 * t, -2] := funext fun t ↦ by
      rw [show (fun t' : ℝ ↦ ceΨ ((0 : Fin 2 → ℝ) + t' • ![2, -2] + t • ![1, 0], 0)) =
          fun t' ↦ ![(2 * t' + t) + (2 * t' + t) ^ 2, -2 * t'] from by
        ext t' i; fin_cases i <;> (simp [ceΨ]; ring)]
      refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
      fin_cases i
      · have hl : HasDerivAt (fun t' : ℝ ↦ 2 * t' + t) 2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).add_const t
        have hsum : HasDerivAt (fun t' : ℝ ↦ (2 * t' + t) + (2 * t' + t) ^ 2) (2 + 4 * t) 0 := by
          convert hl.fun_add (hl.pow 2) using 1; ring
        simpa using hsum
      · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
    have hd2 : _root_.deriv (fun t : ℝ ↦ (![2 + 4 * t, -2] : Fin 2 → ℝ)) 0 = ![4, 0] :=
      (hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)).const_add (2 : ℝ)
        · exact hasDerivAt_const (0 : ℝ) (-2 : ℝ)).deriv
    rw [quadForm_eq_deriv_deriv (contDiffAt_fst_slice (hF0 ▸ hΨ3.of_le (by norm_num)))
      ![1, 0] ![2, -2], hd1, hd2]
  have hC_hat := diffeoBothSides_cubicForm_diag (eM := ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))
    (F := ceF) (G := ceG) (f := cef) (f_hat := cefHat) (Ψ := ceΨ) (p₀ := (0, 0))
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    hFG hΨJ.symm hF3 hG3 hΨ3 hq_ker
  have hB_hat := diffeoBothSides_quadForm_right (eM := ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))
    (F := ceF) (G := ceG) (f := cef) (f_hat := cefHat) (Ψ := ceΨ) (p₀ := (0, 0))
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    hFG hΨJ.symm (hF3.of_le (by norm_num)) (hG3.of_le (by norm_num))
    (hΨ3.of_le (by norm_num)) hq_ker h
  have hDiff := diffeoBothSides_cuspDiff (eM := ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))
    (F := ceF) (G := ceG) (f := cef) (f_hat := cefHat) (Ψ := ceΨ) (p₀ := (0, 0))
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    hFG hΨJ.symm hF3 hG3 hΨ3 hq_ker hh_eq
  refine ⟨ceF, ceG, cef, cefHat, ceΨ, (0, 0), q, h, contDiff_ceF_ceG_ceΨ.1,
    contDiff_ceF_ceG_ceΨ.2.1, contDiff_ceF_ceG_ceΨ.2.2, fun _ ↦ rfl, fun _ ↦ rfl, hFG.symm, hf0,
    hΨJ, satisfiesB1_cef_zero,
    by rw [satisfiesB1_iff, hJhat, ← satisfiesB1_iff]; exact satisfiesB1_cef_zero,
    (satisfiesB2_iff_of_ne_zero satisfiesB1_cef_zero.satisfiesB0 hq_ker hq_ne).mpr ⟨h, hh_eq⟩,
    hq_ker, hq_ne, hh_eq, ?_, ?_, by simpa [hΨJ] using hDiff⟩
  · rw [hC_hat, hBΨ, hΨJ]; intro heq; have h0 := congrFun heq 0; simp at h0
  · rw [hB_hat, hh_eq, hBΨ, hΨJ]; intro heq; have h0 := congrFun heq 0; simp at h0

end Claim3Counterexample

end DiffeoBothSides

end Papers.arxiv_2609_07265
