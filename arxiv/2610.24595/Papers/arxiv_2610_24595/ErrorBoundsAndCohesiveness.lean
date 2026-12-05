module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Bačić, Carsten Hartmann, Philipp C.
   Böttcher, David Gross, Andrea Benigni, Dirk Witthaut, "Linear Approximations Provide Rigorous
   Conditions for Phase Locking in Oscillator Networks and Power Grids", arXiv:2610.24595 (v1),
   https://arxiv.org/abs/2610.24595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24595.ConvexFormulation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A Posteriori Error Bounds and Phase-Cohesiveness Certificates

Formalizes Sections 4, 5, and 6 of *Linear Approximations Provide Rigorous Conditions for Phase
Locking in Oscillator Networks and Power Grids* (`arXiv:2610.24595v1`):

- **Lemma 1** (`aposteriori_error_inequality`, Eq. 18): $\|\boldsymbol{\xi}\|_K^2 \le
  \boldsymbol{g}(\boldsymbol{f}^\circ)^\top \boldsymbol{\xi}$ for any feasible approximation
  $\boldsymbol{f}^\circ$ with $\boldsymbol{E}\boldsymbol{f}^\circ = \boldsymbol{p}$ and error
  $\boldsymbol{\xi} = \boldsymbol{f}^\circ - \boldsymbol{f}^*$.
- **Corollary 1** (`global_error_bound`, Eq. 19): global $K$-norm error bound
  $\|\boldsymbol{\xi}\|_K^2 \le
  \|\boldsymbol{\Pi}_l\boldsymbol{K}\boldsymbol{g}(\boldsymbol{f}^\circ)\|_K^2$.
- **Theorem 2** (`edgewise_error_bound`, Eq. 20–29): edge-wise region of trust
  $-\chi_e \le \xi_e - \kappa_e \le \chi_e$ via the constrained quadratic error minimizer
  $\boldsymbol{\zeta}^*$, with $\kappa_e = \chi_e = 0$ on bridges.
- **Corollaries 2 and 3** (`sufficient_phaseCohesive_of_dc`, `necessary_phaseCohesive_of_dc`,
  `tree_sufficient_phaseCohesive`): sufficient and necessary conditions for zero-winding
  phase-cohesive equilibria from the DC approximation $\boldsymbol{f}^{\mathrm{DC}}$, specialization
  to trees, and the cohesiveness bound $\sin\gamma \le \Psi$
  (`sin_maxPhaseDiff_le_dcCohesivenessBound`, Eq. 32).
- **Non-vacuity witness** (`triangleNetwork_phaseCohesive_witness`): explicit instantiation on the
  meshed triangle network $K_3$ with non-bridge cycle edges and balanced injections.

## Main declarations
- `aposteriori_error_inequality`, `global_error_bound`: Lemma 1 and Corollary 1.
- `trustRegionCenter`, `trustRegionRadius`, `constrainedErrorOptVector`, `edgewise_error_bound`,
  `flow_mem_trustRegion`: Theorem 2 and edge-wise trust interval.
- `sufficient_phaseCohesive_of_dc`, `tree_sufficient_phaseCohesive`,
  `necessary_phaseCohesive_of_dc`, `dcCohesivenessBound`,
  `sin_maxPhaseDiff_le_dcCohesivenessBound`: Corollaries 2–3 and Eq. (32).
- `triangleGraph`, `triangleNetwork_phaseCohesive_witness`: non-vacuity on $K_3$.

## Source correspondence
Compiled TeX `main.tex` (`arXiv:2610.24595v1`):
- `\label{lem:error-inequality}` (Eq. 18): `aposteriori_error_inequality`.
- Corollary 1 (Eq. 19): `global_error_bound`.
- `\label{thm:xi-a}` (Eqs. 20–30): `edgewise_error_bound`, `flow_mem_trustRegion`.
- `\label{cor:psi-lin-psi-rp}`, `\label{cor:psi-lin-necessary}`, `\label{eq:Psi-def}`:
  `sufficient_phaseCohesive_of_dc`, `necessary_phaseCohesive_of_dc`,
  `sin_maxPhaseDiff_le_dcCohesivenessBound`.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2610_24595

open scoped BigOperators Matrix InnerProductSpace

section GlobalAndEdgewiseBounds

variable {V : Type*} [Fintype V]

/-- **Lemma 1** (`lem:error-inequality`, Eq. 18): let $\boldsymbol{f}^*$ be the feasible minimizer
of $\mathcal{F}$ on $\{\boldsymbol{f}' \mid \boldsymbol{E}\boldsymbol{f}' = \boldsymbol{p}\}$ and
let $\boldsymbol{f}^\circ$ satisfy $\boldsymbol{E}\boldsymbol{f}^\circ = \boldsymbol{p}$. Then
$\boldsymbol{\xi} := \boldsymbol{f}^\circ - \boldsymbol{f}^*$ satisfies
$\|\boldsymbol{\xi}\|_K^2 \le \boldsymbol{g}(\boldsymbol{f}^\circ)^\top \boldsymbol{\xi}$. -/
theorem aposteriori_error_inequality {G : SimpleGraph V} [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} {f_star f₀ : G.edgeSet → ℝ}
    (hf_star : incidenceMatrix G src tgt *ᵥ f_star = p)
    (hmin : IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f_star)
    (hf₀ : incidenceMatrix G src tgt *ᵥ f₀ = p) :
    kNormSq K (f₀ - f_star) ≤ networkGradient K f₀ ⬝ᵥ (f₀ - f_star) := by
  have hker : incidenceMatrix G src tgt *ᵥ (f₀ - f_star) = 0 := by
    rw [Matrix.mulVec_sub, hf₀, hf_star, sub_self]
  have horth : ∑ e : G.edgeSet, networkGradient K f_star e * (f₀ - f_star) e = 0 :=
    (isMinOn_feasible_iff_grad_orth_ker src tgt hK hf_star).mp hmin (f₀ - f_star) hker
  simp only [Pi.sub_apply] at horth
  have h1 := networkObjective_strong_convex_ineq hK f_star f₀
  rw [horth, add_zero] at h1
  have h2 := networkObjective_strong_convex_ineq hK f₀ f_star
  have hneg : ∑ e : G.edgeSet, networkGradient K f₀ e * (f_star e - f₀ e) =
      -(networkGradient K f₀ ⬝ᵥ (f₀ - f_star)) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  have hkn_symm : kNormSq K (f_star - f₀) = kNormSq K (f₀ - f_star) := by
    simp only [kNormSq_def, kInner_def, Pi.sub_apply]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hneg, hkn_symm] at h2
  linarith

/-- Inner-product representation of $\boldsymbol{g}^\top \boldsymbol{\xi}$ on
$\ker(\boldsymbol{E})$: if $\boldsymbol{E}\boldsymbol{\xi} = \boldsymbol{0}$, then
$\boldsymbol{g}^\top \boldsymbol{\xi} =
\langle \boldsymbol{\xi}, \boldsymbol{\Pi}_l\boldsymbol{K}\boldsymbol{g} \rangle_K$. -/
theorem dotProduct_grad_eq_kInner_cycleProjector {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (src tgt : G.edgeSet → V) {K : G.edgeSet → ℝ}
    (hK : ∀ e : G.edgeSet, 0 < K e) (g : G.edgeSet → ℝ) {ξ : G.edgeSet → ℝ}
    (hξ : incidenceMatrix G src tgt *ᵥ ξ = 0) :
    g ⬝ᵥ ξ = kInner K ξ (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)) := by
  have hfix : cycleProjector G src tgt K *ᵥ ξ = ξ :=
    cycleProjector_mulVec_eq_self_of_ker G src tgt K hξ
  rw [← kInner_cycleProjector_left src tgt hK, hfix, kInner_eq_dotProduct]
  have hcancel : invCouplingMatrix K * couplingMatrix K = 1 := by
    ext e e'
    simp only [invCouplingMatrix_def, couplingMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : e = e'
    · subst h
      rw [Finset.sum_eq_single e]
      · simp [inv_mul_cancel₀ (ne_of_gt (hK e))]
      · intro b _ hb; simp [hb.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro b _
        by_cases hb : e = b
        · subst hb; simp [h]
        · simp [hb]
  rw [Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec, dotProduct_comm]

/-- Quadratic identity
$\boldsymbol{g}^\top \boldsymbol{\Pi}_l \boldsymbol{K} \boldsymbol{g} =
\|\boldsymbol{\Pi}_l \boldsymbol{K} \boldsymbol{g}\|_K^2 \ge 0$. -/
theorem dotProduct_grad_cycleProjector_coupling_eq_kNormSq
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) (g : G.edgeSet → ℝ) :
    g ⬝ᵥ (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)) =
      kNormSq K (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)) := by
  have hker : incidenceMatrix G src tgt *ᵥ
      (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)) = 0 :=
    incidenceMatrix_mulVec_cycleProjector_mulVec hG h_edge hK _
  rw [dotProduct_grad_eq_kInner_cycleProjector src tgt hK g hker, kNormSq_def]

/-- **Corollary 1** (Eq. 19): global $K$-norm error bound
$\|\boldsymbol{\xi}\|_K^2 \le
\|\boldsymbol{\Pi}_l\boldsymbol{K}\boldsymbol{g}(\boldsymbol{f}^\circ)\|_K^2$. -/
theorem global_error_bound {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} {f_star f₀ : G.edgeSet → ℝ}
    (hf_star : incidenceMatrix G src tgt *ᵥ f_star = p)
    (hmin : IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f_star)
    (hf₀ : incidenceMatrix G src tgt *ᵥ f₀ = p) :
    kNormSq K (f₀ - f_star) ≤
      kNormSq K (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ networkGradient K f₀)) := by
  let ξ := f₀ - f_star
  let u := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ networkGradient K f₀)
  have hker : incidenceMatrix G src tgt *ᵥ ξ = 0 := by
    rw [Matrix.mulVec_sub, hf₀, hf_star, sub_self]
  have hlem := aposteriori_error_inequality src tgt hK hf_star hmin hf₀
  rw [dotProduct_grad_eq_kInner_cycleProjector src tgt hK (networkGradient K f₀) hker] at hlem
  have hcs := kInner_sq_le_mul_kNormSq hK ξ u
  by_cases hξ0 : kNormSq K ξ = 0
  · rw [hξ0]; exact kNormSq_nonneg hK u
  · have hpos : 0 < kNormSq K ξ := lt_of_le_of_ne (kNormSq_nonneg hK ξ) (Ne.symm hξ0)
    have hsq : (kNormSq K ξ) ^ 2 ≤ (kInner K ξ u) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hpos) hlem 2
    have hmul : kNormSq K ξ * kNormSq K ξ ≤ kNormSq K ξ * kNormSq K u := by
      linarith [show (kNormSq K ξ) ^ 2 = kNormSq K ξ * kNormSq K ξ by ring]
    exact le_of_mul_le_mul_left hmul hpos

/-- Edge-wise trust-region center $\kappa_e = \frac{1}{2}\boldsymbol{w}_e^\top\boldsymbol{\Pi}_l
\boldsymbol{K}\boldsymbol{g}(\boldsymbol{f}^\circ)$ in Eq. (21). -/
noncomputable def trustRegionCenter {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (f₀ : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ :=
  (1 / 2) * (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ networkGradient K f₀)) e

/-- Definitional unfolding of `trustRegionCenter`. -/
lemma trustRegionCenter_def {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (f₀ : G.edgeSet → ℝ) (e : G.edgeSet) :
    trustRegionCenter src tgt K f₀ e =
      (1 / 2) * (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ networkGradient K f₀)) e :=
  rfl

/-- Edge-wise trust-region radius
$\chi_e = \frac{1}{2}\sqrt{K_e \Pi_{e,e}\,
\boldsymbol{g}(\boldsymbol{f}^\circ)^\top \boldsymbol{\Pi}_l\boldsymbol{K}
\boldsymbol{g}(\boldsymbol{f}^\circ)}$ in Eq. (21). -/
noncomputable def trustRegionRadius {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (f₀ : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ :=
  (1 / 2) * Real.sqrt (K e * cycleProjector G src tgt K e e *
    (networkGradient K f₀ ⬝ᵥ
      (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ networkGradient K f₀))))

/-- Definitional unfolding of `trustRegionRadius`. -/
lemma trustRegionRadius_def {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (f₀ : G.edgeSet → ℝ) (e : G.edgeSet) :
    trustRegionRadius src tgt K f₀ e =
      (1 / 2) * Real.sqrt (K e * cycleProjector G src tgt K e e *
        (networkGradient K f₀ ⬝ᵥ
          (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ networkGradient K f₀)))) := rfl

/-- Nonnegativity of the trust-region radius $\chi_e \ge 0$. -/
theorem trustRegionRadius_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (f₀ : G.edgeSet → ℝ) (e : G.edgeSet) :
    0 ≤ trustRegionRadius src tgt K f₀ e := by
  rw [trustRegionRadius_def]
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- On every bridge edge $e$, $\kappa_e = 0$. -/
theorem trustRegionCenter_eq_zero_of_isBridge {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f₀ : G.edgeSet → ℝ) {e : G.edgeSet} (he : G.IsBridge e.1) :
    trustRegionCenter src tgt K f₀ e = 0 := by
  rw [trustRegionCenter_def]
  have hker := incidenceMatrix_mulVec_cycleProjector_mulVec hG h_edge hK
    (couplingMatrix K *ᵥ networkGradient K f₀)
  rw [isBridge_imp_ker_incidence_eq_zero h_edge he hker, mul_zero]

/-- On every bridge edge $e$, $\chi_e = 0$. -/
theorem trustRegionRadius_eq_zero_of_isBridge {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f₀ : G.edgeSet → ℝ) {e : G.edgeSet} (he : G.IsBridge e.1) :
    trustRegionRadius src tgt K f₀ e = 0 := by
  rw [trustRegionRadius_def, isBridge_imp_cycleProjector_diag_eq_zero hG h_edge hK he]
  simp

/-- Constrained quadratic error minimizer $\boldsymbol{\zeta}^*(\xi_e)$ of Eq. (27):
$\boldsymbol{\zeta}^* =
\frac{1}{2}\boldsymbol{\Pi}_l\boldsymbol{K}(\boldsymbol{g} - \mu\boldsymbol{w}_e)$ with
$\mu =
(\boldsymbol{w}_e^\top\boldsymbol{\Pi}_l\boldsymbol{K}\boldsymbol{g} - 2\xi_e) / (K_e\Pi_{e,e})$. -/
noncomputable def constrainedErrorOptVector {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (f₀ : G.edgeSet → ℝ)
    (e : G.edgeSet) (ξe : ℝ) : G.edgeSet → ℝ :=
  let g := networkGradient K f₀
  let u := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)
  let μ := (u e - 2 * ξe) / (K e * cycleProjector G src tgt K e e)
  (1 / 2 : ℝ) • (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ (g - μ • Pi.single e 1)))

private lemma cycleProjector_coupling_single_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (e : G.edgeSet) :
    (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) e =
      K e * cycleProjector G src tgt K e e := by
  simp only [couplingMatrix_def, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
  rw [Finset.sum_eq_single e]
  · simp [mul_comm]
  · intro b _ hb
    have hb' : b ≠ e := hb
    simp [hb']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ e))

private lemma constrainedErrorOptVector_mem_ker {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f₀ : G.edgeSet → ℝ) (e : G.edgeSet) (ξe : ℝ) :
    incidenceMatrix G src tgt *ᵥ constrainedErrorOptVector src tgt K f₀ e ξe = 0 := by
  dsimp only [constrainedErrorOptVector]
  rw [Matrix.mulVec_smul, incidenceMatrix_mulVec_cycleProjector_mulVec hG h_edge hK, smul_zero]

private lemma constrainedErrorOptVector_apply_self {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f₀ : G.edgeSet → ℝ) {e : G.edgeSet} (he : ¬ G.IsBridge e.1) (ξe : ℝ) :
    constrainedErrorOptVector src tgt K f₀ e ξe e = ξe := by
  dsimp only [constrainedErrorOptVector]
  set g := networkGradient K f₀
  set u := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)
  set d := K e * cycleProjector G src tgt K e e
  have hd_pos : 0 < d := not_isBridge_imp_cycleProjector_diag_pos h_edge hK he
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply]
  rw [cycleProjector_coupling_single_apply]
  change (1 / 2) * (u e - ((u e - 2 * ξe) / d) * d) = ξe
  rw [div_mul_cancel₀ _ (ne_of_gt hd_pos)]
  ring

private lemma constrainedErrorOptVector_optimality {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f₀ : G.edgeSet → ℝ) {e : G.edgeSet} (he : ¬ G.IsBridge e.1)
    {ζ : G.edgeSet → ℝ} (hζ_ker : incidenceMatrix G src tgt *ᵥ ζ = 0) :
    let ζ_star := constrainedErrorOptVector src tgt K f₀ e (ζ e)
    kNormSq K ζ_star - networkGradient K f₀ ⬝ᵥ ζ_star ≤
      kNormSq K ζ - networkGradient K f₀ ⬝ᵥ ζ := by
  intro ζ_star
  let δ := ζ - ζ_star
  have hδ_ker : incidenceMatrix G src tgt *ᵥ δ = 0 := by
    rw [Matrix.mulVec_sub, hζ_ker,
      constrainedErrorOptVector_mem_ker hG h_edge hK f₀ e (ζ e), sub_zero]
  have hδ_e : δ e = 0 := by
    dsimp only [δ, ζ_star, Pi.sub_apply]
    rw [constrainedErrorOptVector_apply_self h_edge hK f₀ he (ζ e), sub_self]
  let g := networkGradient K f₀
  let u := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)
  let d := K e * cycleProjector G src tgt K e e
  let μ := (u e - 2 * ζ e) / d
  have horth : 2 * kInner K ζ_star δ = g ⬝ᵥ δ := by
    have hζ_def : ζ_star =
        (1 / 2 : ℝ) •
          (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ (g - μ • Pi.single e 1))) :=
      rfl
    rw [hζ_def, kInner_smul_left, kInner_cycleProjector_left src tgt hK,
      cycleProjector_mulVec_eq_self_of_ker G src tgt K hδ_ker, kInner_def]
    have hsum_eq : ∑ i : G.edgeSet,
        (K i)⁻¹ * (couplingMatrix K *ᵥ (g - μ • Pi.single e 1)) i * δ i =
        (g - μ • Pi.single e 1) ⬝ᵥ δ := by
      simp only [couplingMatrix_def, Matrix.mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hK i)), one_mul]
    rw [hsum_eq]
    have hdot_single : (g - μ • Pi.single e 1) ⬝ᵥ δ = g ⬝ᵥ δ := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
      rw [Finset.sum_sub_distrib]
      have hsingle_sum : ∑ i : G.edgeSet, μ * (Pi.single e 1 : G.edgeSet → ℝ) i * δ i = 0 := by
        rw [Finset.sum_eq_single e]
        · simp [hδ_e]
        · intro b _ hb; simp [hb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
      rw [hsingle_sum, sub_zero]
    rw [hdot_single]
    ring
  have hζ_eq : ζ = ζ_star + δ := by ext i; simp [δ]
  have hnorm_exp : kNormSq K ζ = kNormSq K ζ_star + 2 * kInner K ζ_star δ + kNormSq K δ := by
    rw [hζ_eq, kNormSq_def, kInner_add_left, kInner_add_right, kInner_add_right,
      kInner_comm K δ ζ_star, ← kNormSq_def, ← kNormSq_def]
    ring
  have hdot_exp : g ⬝ᵥ ζ = g ⬝ᵥ ζ_star + g ⬝ᵥ δ := by
    rw [hζ_eq, dotProduct_add]
  have hnn : 0 ≤ kNormSq K δ := kNormSq_nonneg hK δ
  linarith

private lemma constrainedErrorOptVector_value {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f₀ : G.edgeSet → ℝ) {e : G.edgeSet} (he : ¬ G.IsBridge e.1) (ξe : ℝ) :
    let ζ_star := constrainedErrorOptVector src tgt K f₀ e ξe
    let g := networkGradient K f₀
    let u := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)
    let d := K e * cycleProjector G src tgt K e e
    let μ := (u e - 2 * ξe) / d
    kNormSq K ζ_star - g ⬝ᵥ ζ_star = (1 / 4) * (-(g ⬝ᵥ u) + μ ^ 2 * d) := by
  intro ζ_star g u d μ
  let v := g - μ • Pi.single e 1
  let w := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ v)
  have hζ_eq : ζ_star = (1 / 2 : ℝ) • w := rfl
  have hw_ker : incidenceMatrix G src tgt *ᵥ w = 0 :=
    incidenceMatrix_mulVec_cycleProjector_mulVec hG h_edge hK _
  have hw_norm : kNormSq K w = v ⬝ᵥ w := by
    rw [dotProduct_grad_eq_kInner_cycleProjector src tgt hK v hw_ker, kNormSq_def]
  have hgw : g ⬝ᵥ w = v ⬝ᵥ w + μ * (2 * ξe) := by
    have hv_eq : g = v + μ • Pi.single e 1 := by ext i; simp [v]
    rw [hv_eq, add_dotProduct]
    have hsingle : (μ • Pi.single e (1 : ℝ)) ⬝ᵥ w = μ * w e := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
    have hwe : (1 / 2) * w e = ξe :=
      constrainedErrorOptVector_apply_self h_edge hK f₀ he ξe
    rw [hsingle]
    linarith [show μ * (2 * ξe) = 2 * μ * ((1 / 2) * w e) by rw [hwe]; ring,
      show μ * w e = 2 * μ * ((1 / 2) * w e) by ring]
  have hvw_expand : v ⬝ᵥ w = g ⬝ᵥ u - 2 * μ * u e + μ ^ 2 * d := by
    have hw_split : w = u -
        μ • (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) := by
      dsimp only [w, v, u]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hw_split, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hv_sub1 : v ⬝ᵥ u = g ⬝ᵥ u - μ * u e := by
      dsimp only [v]
      rw [sub_dotProduct]
      have h1 : (μ • Pi.single e (1 : ℝ)) ⬝ᵥ u = μ * u e := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
      rw [h1]
    have hv_sub2 : v ⬝ᵥ (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) =
        u e - μ * d := by
      dsimp only [v]
      rw [sub_dotProduct]
      have h1 : g ⬝ᵥ (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) = u e := by
        have hker_p : incidenceMatrix G src tgt *ᵥ
            (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) = 0 :=
          incidenceMatrix_mulVec_cycleProjector_mulVec hG h_edge hK _
        rw [dotProduct_grad_eq_kInner_cycleProjector src tgt hK g hker_p, kInner_comm]
        change kInner K (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g))
          (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) = u e
        rw [kInner_cycleProjector_left src tgt hK, Matrix.mulVec_mulVec,
          cycleProjector_mul_self, ← kInner_cycleProjector_left src tgt hK]
        change kInner K u (couplingMatrix K *ᵥ Pi.single e 1) = u e
        rw [kInner_eq_dotProduct]
        have hcancel : invCouplingMatrix K * couplingMatrix K = 1 := by
          ext e₁ e₂
          simp only [invCouplingMatrix_def, couplingMatrix_def, Matrix.mul_apply,
            Matrix.diagonal_apply, Matrix.one_apply]
          by_cases h : e₁ = e₂
          · subst h
            rw [Finset.sum_eq_single e₁]
            · simp [inv_mul_cancel₀ (ne_of_gt (hK e₁))]
            · intro b _ hb; simp [hb.symm]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ e₁))
          · rw [Finset.sum_eq_zero]
            · simp [h]
            · intro b _
              by_cases hb : e₁ = b
              · subst hb; simp [h]
              · simp [hb]
        rw [Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec]
        simp only [dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hb
          have hb' : b ≠ e := hb
          simp [hb']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
      have h2 : (μ • Pi.single e (1 : ℝ)) ⬝ᵥ
          (cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ Pi.single e 1)) = μ * d := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single e]
        · simp only [Pi.single_apply, ↓reduceIte, mul_one]
          rw [cycleProjector_coupling_single_apply]
        · intro b _ hb; simp [hb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
      rw [h1, h2]
    rw [hv_sub1, hv_sub2]
    ring
  have hd_pos : 0 < d := not_isBridge_imp_cycleProjector_diag_pos h_edge hK he
  have hμd : μ * d = u e - 2 * ξe := div_mul_cancel₀ _ (ne_of_gt hd_pos)
  rw [hζ_eq, kNormSq_def, kInner_smul_left, kInner_smul_right, ← kNormSq_def, hw_norm,
    dotProduct_smul, smul_eq_mul, hgw, hvw_expand]
  calc
    (1 / 2) * ((1 / 2) * (g ⬝ᵥ u - 2 * μ * u e + μ ^ 2 * d)) -
        (1 / 2) * (g ⬝ᵥ u - 2 * μ * u e + μ ^ 2 * d + μ * (2 * ξe))
      = (1 / 4) * (-(g ⬝ᵥ u) + 2 * μ * (u e - 2 * ξe) - μ ^ 2 * d) := by ring
    _ = (1 / 4) * (-(g ⬝ᵥ u) + 2 * μ * (μ * d) - μ ^ 2 * d) := by rw [← hμd]
    _ = (1 / 4) * (-(g ⬝ᵥ u) + μ ^ 2 * d) := by ring

/-- **Theorem 2** (`thm:xi-a`, Eq. 20): edge-wise error bounds. For every edge $e \in \mathcal{E}$,
the error $\boldsymbol{\xi} = \boldsymbol{f}^\circ - \boldsymbol{f}^*$ satisfies
$-\chi_e \le \xi_e - \kappa_e \le \chi_e$, with $\kappa_e = \chi_e = 0$ whenever $e$ is a bridge. -/
theorem edgewise_error_bound {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} {f_star f₀ : G.edgeSet → ℝ}
    (hf_star : incidenceMatrix G src tgt *ᵥ f_star = p)
    (hmin : IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f_star)
    (hf₀ : incidenceMatrix G src tgt *ᵥ f₀ = p) (e : G.edgeSet) :
    -trustRegionRadius src tgt K f₀ e ≤
        (f₀ e - f_star e) - trustRegionCenter src tgt K f₀ e ∧
      (f₀ e - f_star e) - trustRegionCenter src tgt K f₀ e ≤
        trustRegionRadius src tgt K f₀ e := by
  by_cases he : G.IsBridge e.1
  · have hker : incidenceMatrix G src tgt *ᵥ (f₀ - f_star) = 0 := by
      rw [Matrix.mulVec_sub, hf₀, hf_star, sub_self]
    have hξ0 : f₀ e - f_star e = 0 := isBridge_imp_ker_incidence_eq_zero h_edge he hker
    rw [hξ0, trustRegionCenter_eq_zero_of_isBridge hG h_edge hK f₀ he,
      trustRegionRadius_eq_zero_of_isBridge hG h_edge hK f₀ he]
    simp
  · let ξ := f₀ - f_star
    have hker : incidenceMatrix G src tgt *ᵥ ξ = 0 := by
      rw [Matrix.mulVec_sub, hf₀, hf_star, sub_self]
    have hlem := aposteriori_error_inequality src tgt hK hf_star hmin hf₀
    have hopt := constrainedErrorOptVector_optimality hG h_edge hK f₀ he hker
    have hval := constrainedErrorOptVector_value hG h_edge hK f₀ he (ξ e)
    dsimp only at hopt hval
    set g := networkGradient K f₀
    set u := cycleProjector G src tgt K *ᵥ (couplingMatrix K *ᵥ g)
    set d := K e * cycleProjector G src tgt K e e
    set μ := (u e - 2 * ξ e) / d
    have hd_pos : 0 < d := not_isBridge_imp_cycleProjector_diag_pos h_edge hK he
    have hgu_nn : 0 ≤ g ⬝ᵥ u := by
      rw [dotProduct_grad_cycleProjector_coupling_eq_kNormSq hG h_edge hK g]
      exact kNormSq_nonneg hK _
    have hquad_le : μ ^ 2 * d ≤ g ⬝ᵥ u := by linarith
    have hμd : μ * d = u e - 2 * ξ e := div_mul_cancel₀ _ (ne_of_gt hd_pos)
    have hsq_bound : (ξ e - (1 / 2) * u e) ^ 2 ≤ ((1 / 2) * Real.sqrt (d * (g ⬝ᵥ u))) ^ 2 := by
      have h1 : (ξ e - (1 / 2) * u e) ^ 2 = (1 / 4) * (μ * d) ^ 2 := by
        rw [hμd]; ring
      have h2 : (μ * d) ^ 2 = (μ ^ 2 * d) * d := by ring
      have h3 : ((1 / 2) * Real.sqrt (d * (g ⬝ᵥ u))) ^ 2 = (1 / 4) * (d * (g ⬝ᵥ u)) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hd_pos) hgu_nn)]; ring
      rw [h1, h2, h3]
      have hmul := mul_le_mul_of_nonneg_right hquad_le (le_of_lt hd_pos)
      linarith
    have habs : |ξ e - (1 / 2) * u e| ≤ |(1 / 2) * Real.sqrt (d * (g ⬝ᵥ u))| :=
      sq_le_sq.mp hsq_bound
    have hrhs_nn : 0 ≤ (1 / 2) * Real.sqrt (d * (g ⬝ᵥ u)) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hrhs_nn, abs_le] at habs
    simpa only [ξ, Pi.sub_apply, trustRegionCenter_def, trustRegionRadius_def, g, u, d] using habs

/-- Flow trust-region containment (Eq. 30):
$f^\circ_e - \kappa_e - \chi_e \le f^*_e \le f^\circ_e - \kappa_e + \chi_e$. -/
theorem flow_mem_trustRegion {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} {f_star f₀ : G.edgeSet → ℝ}
    (hf_star : incidenceMatrix G src tgt *ᵥ f_star = p)
    (hmin : IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f_star)
    (hf₀ : incidenceMatrix G src tgt *ᵥ f₀ = p) (e : G.edgeSet) :
    f₀ e - trustRegionCenter src tgt K f₀ e - trustRegionRadius src tgt K f₀ e ≤ f_star e ∧
      f_star e ≤ f₀ e - trustRegionCenter src tgt K f₀ e + trustRegionRadius src tgt K f₀ e := by
  obtain ⟨hlo, hhi⟩ := edgewise_error_bound hG h_edge hK hf_star hmin hf₀ e
  exact ⟨by linarith, by linarith⟩

end GlobalAndEdgewiseBounds

section PhaseCohesivenessConditions

variable {V : Type*} [Fintype V]

/-- **Corollary 2** (`cor:psi-lin-psi-rp`, sufficient condition): if the DC flow
$\boldsymbol{f}^{\mathrm{DC}}$ satisfies
$|f^{\mathrm{DC}}_e - \kappa_e(\boldsymbol{f}^{\mathrm{DC}})| + \chi_e(\boldsymbol{f}^{\mathrm{DC}})
\le K_e \sin\gamma$ on every edge $e \in \mathcal{E}$ for $0 \le \gamma < \pi/2$, then there exists
a zero-winding equilibrium $\boldsymbol{\theta}$ of Eq. (1) with
$|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \gamma$ for all $e \in \mathcal{E}$. -/
theorem sufficient_phaseCohesive_of_dc {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} (hp : ∑ n : V, p n = 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < Real.pi / 2)
    (hcond : ∀ e : G.edgeSet,
      |dcFlow G src tgt K p e - trustRegionCenter src tgt K (dcFlow G src tgt K p) e| +
        trustRegionRadius src tgt K (dcFlow G src tgt K p) e ≤ K e * Real.sin γ) :
    ∃ θ : V → ℝ,
      let f : G.edgeSet → ℝ := fun e ↦ K e * Real.sin (θ (src e) - θ (tgt e))
      incidenceMatrix G src tgt *ᵥ f = p ∧
        IsZeroWinding G hG h_edge K f ∧
        ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ γ := by
  obtain ⟨f_star, ⟨hf_eq, hmin⟩, _⟩ := existsUnique_minimizer hG h_edge hK hp
  have hf_dc : incidenceMatrix G src tgt *ᵥ dcFlow G src tgt K p = p :=
    incidenceMatrix_mulVec_dcFlow hG h_edge hK hp
  have hf_bound : ∀ e : G.edgeSet, |f_star e| ≤ K e * Real.sin γ := by
    intro e
    obtain ⟨hlo, hhi⟩ := flow_mem_trustRegion hG h_edge hK hf_eq hmin hf_dc e
    set c := dcFlow G src tgt K p e - trustRegionCenter src tgt K (dcFlow G src tgt K p) e
    set r := trustRegionRadius src tgt K (dcFlow G src tgt K p) e
    have habs_c : -|c| ≤ c ∧ c ≤ |c| := abs_le.mp le_rfl
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hcond e]
    · linarith [hcond e]
  exact (exists_phaseCohesiveSolution_iff_exists_bounded_minimizer hG h_edge hK p hγ0 hγ).mpr
    ⟨f_star, hf_eq, hmin, hf_bound⟩

/-- Specialization of the trust-region parameters to trees (`G.IsAcyclic`): every edge is a
bridge, so $\kappa_e = \chi_e = 0$ on every edge. -/
theorem tree_trustRegion_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.Connected) (hTree : G.IsAcyclic) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f₀ : G.edgeSet → ℝ) (e : G.edgeSet) :
    trustRegionCenter src tgt K f₀ e = 0 ∧ trustRegionRadius src tgt K f₀ e = 0 := by
  have he : G.IsBridge e.1 := G.isAcyclic_iff_forall_isBridge.mp hTree e.2
  exact ⟨trustRegionCenter_eq_zero_of_isBridge hG h_edge hK f₀ he,
    trustRegionRadius_eq_zero_of_isBridge hG h_edge hK f₀ he⟩

/-- Tree specialization of Corollary 2 (Dörfler–Chertkov–Bullo condition): on an acyclic connected
graph, $|f^{\mathrm{DC}}_e| \le K_e \sin\gamma$ on every edge suffices for a zero-winding
phase-cohesive equilibrium. -/
theorem tree_sufficient_phaseCohesive {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.Connected) (hTree : G.IsAcyclic) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} (hp : ∑ n : V, p n = 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < Real.pi / 2)
    (hcond : ∀ e : G.edgeSet, |dcFlow G src tgt K p e| ≤ K e * Real.sin γ) :
    ∃ θ : V → ℝ,
      let f : G.edgeSet → ℝ := fun e ↦ K e * Real.sin (θ (src e) - θ (tgt e))
      incidenceMatrix G src tgt *ᵥ f = p ∧
        IsZeroWinding G hG h_edge K f ∧
        ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ γ := by
  refine sufficient_phaseCohesive_of_dc hG h_edge hK hp hγ0 hγ fun e ↦ ?_
  obtain ⟨hc, hr⟩ := tree_trustRegion_eq_zero hG hTree h_edge hK (dcFlow G src tgt K p) e
  rw [hc, hr, sub_zero, add_zero]
  exact hcond e

/-- **Corollary 3** (`cor:psi-lin-necessary`, necessary condition): if there exists a zero-winding
solution $\boldsymbol{\theta}$ of Eq. (1) with
$|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \gamma$ ($0 \le \gamma < \pi/2$) on all
edges, then the DC flow $\boldsymbol{f}^{\mathrm{DC}}$ satisfies
$|f^{\mathrm{DC}}_e - \kappa_e(\boldsymbol{f}^{\mathrm{DC}})| - \chi_e(\boldsymbol{f}^{\mathrm{DC}})
\le K_e \sin\gamma$ for every edge $e \in \mathcal{E}$. -/
theorem necessary_phaseCohesive_of_dc {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (p : V → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < Real.pi / 2)
    (hex : ∃ θ : V → ℝ,
      let f : G.edgeSet → ℝ := fun e ↦ K e * Real.sin (θ (src e) - θ (tgt e))
      incidenceMatrix G src tgt *ᵥ f = p ∧
        IsZeroWinding G hG h_edge K f ∧
        ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ γ) (e : G.edgeSet) :
    |dcFlow G src tgt K p e - trustRegionCenter src tgt K (dcFlow G src tgt K p) e| -
      trustRegionRadius src tgt K (dcFlow G src tgt K p) e ≤ K e * Real.sin γ := by
  obtain ⟨f_star, hf_eq, hmin, hf_bound⟩ :=
    (exists_phaseCohesiveSolution_iff_exists_bounded_minimizer hG h_edge hK p hγ0 hγ).mp hex
  have hp : ∑ n : V, p n = 0 := by
    rw [← hf_eq]
    exact sum_incidenceMatrix_mulVec h_edge f_star
  have hf_dc : incidenceMatrix G src tgt *ᵥ dcFlow G src tgt K p = p :=
    incidenceMatrix_mulVec_dcFlow hG h_edge hK hp
  obtain ⟨hlo, hhi⟩ := flow_mem_trustRegion hG h_edge hK hf_eq hmin hf_dc e
  have hf_abs := abs_le.mp (hf_bound e)
  set c := dcFlow G src tgt K p e - trustRegionCenter src tgt K (dcFlow G src tgt K p) e
  set r := trustRegionRadius src tgt K (dcFlow G src tgt K p) e
  rw [sub_le_iff_le_add, abs_le]
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Cohesiveness upper bound $\Psi := \max_{e \in \mathcal{E}}
\frac{|f^{\mathrm{DC}}_e - \kappa_e| + \chi_e}{K_e}$ defined in Eq. (32) (set to $0$ if
$\mathcal{E} = \emptyset$). -/
noncomputable def dcCohesivenessBound {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V]
    (src tgt : G.edgeSet → V) (K : G.edgeSet → ℝ) (p : V → ℝ) : ℝ := by
  classical
  exact if h : Nonempty G.edgeSet then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) fun e : G.edgeSet ↦
      (|dcFlow G src tgt K p e - trustRegionCenter src tgt K (dcFlow G src tgt K p) e| +
        trustRegionRadius src tgt K (dcFlow G src tgt K p) e) / K e
  else 0

private lemma edgeGradient_eq_arcsin_of_abs_le {Ke x : ℝ} (hK : 0 < Ke) (hx : |x| ≤ Ke) :
    edgeGradient Ke x = Real.arcsin (x / Ke) := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact edgeGradient_eq_of_abs_lt hK hlt
  · rcases (abs_eq (le_of_lt hK)).mp heq with hx_eq | hx_eq
    · rw [hx_eq]
      have hfl : periodicBranchIndex Ke Ke = 1 := by
        rw [periodicBranchIndex_def, Int.floor_eq_iff]
        have hdiv : Ke / Ke = 1 := div_self (ne_of_gt hK)
        rw [hdiv]
        norm_num
      rw [edgeGradient_def, hfl, div_self (ne_of_gt hK), Real.arcsin_one]
      simp only [Int.cast_one, mul_one]
      have harg : (1 : ℝ) - 2 = -1 := by ring
      rw [harg, Real.arcsin_neg_one]
      ring
    · rw [hx_eq]
      have hfl : periodicBranchIndex Ke (-Ke) = 0 := by
        rw [periodicBranchIndex_def, Int.floor_eq_iff]
        have hdiv : -Ke / Ke = -1 := by field_simp [ne_of_gt hK]
        rw [hdiv]
        norm_num
      rw [edgeGradient_def, hfl]
      have hdiv : -Ke / Ke = -1 := by field_simp [ne_of_gt hK]
      rw [hdiv]
      simp

/-- Upper bound $\sin |\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \Psi$ (Eq. 32)
for any solution $\boldsymbol{\theta}$ in the principal domain
$|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \pi/2$ (which automatically satisfies the
zero-winding condition $\boldsymbol{z} = \boldsymbol{0}$). -/
theorem sin_maxPhaseDiff_le_dcCohesivenessBound {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableEq V] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} {θ : V → ℝ}
    (hθ_prin : ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ Real.pi / 2)
    (hf_eq : incidenceMatrix G src tgt *ᵥ
      (fun e : G.edgeSet ↦ K e * Real.sin (θ (src e) - θ (tgt e))) = p)
    (e : G.edgeSet) :
    Real.sin |θ (src e) - θ (tgt e)| ≤ dcCohesivenessBound src tgt K p := by
  let f_star : G.edgeSet → ℝ := fun e' ↦ K e' * Real.sin (θ (src e') - θ (tgt e'))
  have h_arcsin_eq : ∀ e' : G.edgeSet,
      Real.arcsin ((K e')⁻¹ * f_star e') = θ (src e') - θ (tgt e') := by
    intro e'
    dsimp only [f_star]
    have hmul : (K e')⁻¹ * (K e' * Real.sin (θ (src e') - θ (tgt e'))) =
        Real.sin (θ (src e') - θ (tgt e')) :=
      inv_mul_cancel_left₀ (ne_of_gt (hK e')) _
    rw [hmul]
    exact Real.arcsin_sin (by linarith [(abs_le.mp (hθ_prin e')).1])
      (by linarith [(abs_le.mp (hθ_prin e')).2])
  have hgrad_eq : ∀ e' : G.edgeSet, networkGradient K f_star e' = θ (src e') - θ (tgt e') := by
    intro e'
    have hsin_le : |Real.sin (θ (src e') - θ (tgt e'))| ≤ 1 := Real.abs_sin_le_one _
    have hf_le : |f_star e'| ≤ K e' := by
      dsimp only [f_star]
      rw [abs_mul, abs_of_pos (hK e')]
      nlinarith [hK e']
    rw [networkGradient_def, edgeGradient_eq_arcsin_of_abs_le (hK e') hf_le, div_eq_inv_mul]
    exact h_arcsin_eq e'
  have hmin : IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f_star := by
    rw [isMinOn_feasible_iff_grad_orth_ker src tgt hK hf_eq]
    intro ξ hξ
    have hdot : ∑ e' : G.edgeSet, networkGradient K f_star e' * ξ e' =
        θ ⬝ᵥ (incidenceMatrix G src tgt *ᵥ ξ) := by
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      have htr := incidenceMatrix_transpose_mulVec_apply h_edge θ e'
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at htr
      rw [hgrad_eq e', ← htr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hdot, hξ, dotProduct_zero]
  have hp : ∑ n : V, p n = 0 := by
    rw [← hf_eq]
    exact sum_incidenceMatrix_mulVec h_edge f_star
  have hf_dc : incidenceMatrix G src tgt *ᵥ dcFlow G src tgt K p = p :=
    incidenceMatrix_mulVec_dcFlow hG h_edge hK hp
  obtain ⟨hlo, hhi⟩ := flow_mem_trustRegion hG h_edge hK hf_eq hmin hf_dc e
  set c := dcFlow G src tgt K p e - trustRegionCenter src tgt K (dcFlow G src tgt K p) e
  set r := trustRegionRadius src tgt K (dcFlow G src tgt K p) e
  have hf_bound : |f_star e| ≤ |c| + r := by
    have habs_c : -|c| ≤ c ∧ c ≤ |c| := abs_le.mp le_rfl
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hsin_abs : |f_star e| = K e * Real.sin |θ (src e) - θ (tgt e)| := by
    dsimp only [f_star]
    rw [abs_mul, abs_of_pos (hK e)]
    congr 1
    rcases le_total 0 (θ (src e) - θ (tgt e)) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [(abs_le.mp (hθ_prin e)).2, Real.pi_pos]))]
    · have hsin_np : Real.sin (θ (src e) - θ (tgt e)) ≤ 0 := by
        have hp := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(θ (src e) - θ (tgt e)))
          (by linarith [(abs_le.mp (hθ_prin e)).1, Real.pi_pos])
        rw [Real.sin_neg] at hp
        linarith
      rw [abs_of_nonpos hsin_np, abs_of_nonpos h, Real.sin_neg]
  have hdiv_bound : Real.sin |θ (src e) - θ (tgt e)| ≤ (|c| + r) / K e := by
    rw [le_div_iff₀ (hK e), mul_comm, ← hsin_abs]
    exact hf_bound
  have hne : Nonempty G.edgeSet := ⟨e⟩
  simp only [dcCohesivenessBound, hne, ↓reduceDIte]
  exact le_trans hdiv_bound
    (Finset.le_sup' (f := fun e' : G.edgeSet ↦
      (|dcFlow G src tgt K p e' - trustRegionCenter src tgt K (dcFlow G src tgt K p) e'| +
        trustRegionRadius src tgt K (dcFlow G src tgt K p) e') / K e')
      (Finset.mem_univ e))

end PhaseCohesivenessConditions

section NonVacuityWitness

/-- Complete graph $K_3$ on 3 vertices: a genuinely meshed network with 3 edges, cycle space
dimension $3 - 3 + 1 = 1$, and zero bridges. -/
abbrev triangleGraph : SimpleGraph (Fin 3) := ⊤

/-- Source endpoint selector for edges of `triangleGraph`. -/
noncomputable def triangleSrc (e : triangleGraph.edgeSet) : Fin 3 :=
  e.1.out.1

/-- Target endpoint selector for edges of `triangleGraph`. -/
noncomputable def triangleTgt (e : triangleGraph.edgeSet) : Fin 3 :=
  e.1.out.2

/-- Edge endpoint consistency for `triangleGraph`. -/
theorem triangle_edge (e : triangleGraph.edgeSet) :
    s(triangleSrc e, triangleTgt e) = e.1 :=
  e.1.out_eq

/-- Connectivity of the triangle graph $K_3$. -/
theorem triangleGraph_connected : triangleGraph.Connected := by
  refine ⟨fun a b ↦ ?_⟩
  by_cases h : a = b
  · subst h; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable h

/-- Balanced nodal power injection vector $p = (1/4, -1/4, 0)$ on $K_3$. -/
noncomputable def triangleInjection : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 4
  | ⟨1, _⟩ => -(1 / 4)
  | ⟨2, _⟩ => 0

private lemma triangleGraph_not_isBridge (e : triangleGraph.edgeSet) :
    ¬ triangleGraph.IsBridge e.1 := by
  intro hbr
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := hs
    obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v
      · exact False.elim (huv rfl)
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact False.elim (huv rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact False.elim (huv rfl)
    rw [SimpleGraph.isBridge_iff] at hbr
    apply hbr
    have h1 : (triangleGraph.deleteEdges {s(u, v)}).Adj u w := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hwu.symm, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      tauto
    have h2 : (triangleGraph.deleteEdges {s(u, v)}).Adj w v := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hwv, ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      tauto
    exact h1.reachable.trans h2.reachable

private lemma triangleInjection_sum : ∑ n : Fin 3, triangleInjection n = 0 := by
  simp [Fin.sum_univ_three, triangleInjection]

private lemma triangle_edge_inc (e : triangleGraph.edgeSet) {u v : Fin 3}
    (huv : u ≠ v) (he : e.1 = s(u, v)) (n : Fin 3) (x : Fin 3 → ℝ) :
    incidenceMatrix triangleGraph triangleSrc triangleTgt n e *
        (x (triangleSrc e) - x (triangleTgt e)) =
      (if n = u then (1 : ℝ) else if n = v then -1 else 0) * (x u - x v) := by
  have hs : s(triangleSrc e, triangleTgt e) = s(u, v) := (triangle_edge e).trans he
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [incidenceMatrix_apply, h1, h2]
  · simp only [incidenceMatrix_apply, h1, h2]
    by_cases hnu : n = u
    · subst hnu; simp [huv]
    · by_cases hnv : n = v
      · subst hnv; simp [huv.symm]
      · simp [hnu, hnv]

private lemma triangle_laplacian_mulVec (x : Fin 3 → ℝ) (n : Fin 3) :
    (weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ x) n =
      3 * x n - (x 0 + x 1 + x 2) := by
  rw [weightedLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have htr : (incidenceMatrix triangleGraph triangleSrc triangleTgt)ᵀ *ᵥ x =
      fun e ↦ x (triangleSrc e) - x (triangleTgt e) :=
    funext fun e ↦ incidenceMatrix_transpose_mulVec_apply triangle_edge x e
  rw [htr]
  have hdiag : couplingMatrix (fun _ : triangleGraph.edgeSet ↦ (1 : ℝ)) *ᵥ
      (fun e ↦ x (triangleSrc e) - x (triangleTgt e)) =
      fun e ↦ x (triangleSrc e) - x (triangleTgt e) := by
    ext e
    simp only [couplingMatrix_def, Matrix.mulVec, Matrix.diagonal_apply, dotProduct]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
  rw [hdiag]
  simp only [Matrix.mulVec, dotProduct]
  let e01 : triangleGraph.edgeSet := ⟨s(0, 1), by decide⟩
  let e02 : triangleGraph.edgeSet := ⟨s(0, 2), by decide⟩
  let e12 : triangleGraph.edgeSet := ⟨s(1, 2), by decide⟩
  have huniv : (Finset.univ : Finset triangleGraph.edgeSet) = {e01, e02, e12} := by
    ext e
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v
      · exact False.elim (by revert hs; decide)
      · left; exact Subtype.ext rfl
      · right; left; exact Subtype.ext rfl
      · left; exact Subtype.ext (Sym2.eq_swap)
      · exact False.elim (by revert hs; decide)
      · right; right; exact Subtype.ext rfl
      · right; left; exact Subtype.ext (Sym2.eq_swap)
      · right; right; exact Subtype.ext (Sym2.eq_swap)
      · exact False.elim (by revert hs; decide)
  have h01_02 : e01 ≠ e02 := by intro h; have := congrArg Subtype.val h; revert this; decide
  have h01_12 : e01 ≠ e12 := by intro h; have := congrArg Subtype.val h; revert this; decide
  have h02_12 : e02 ≠ e12 := by intro h; have := congrArg Subtype.val h; revert this; decide
  have hnotmem1 : e01 ∉ ({e02, e12} : Finset triangleGraph.edgeSet) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01_02, h01_12⟩
  have hnotmem2 : e02 ∉ ({e12} : Finset triangleGraph.edgeSet) := by
    simp only [Finset.mem_singleton]
    exact h02_12
  rw [huniv, Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem2, Finset.sum_singleton]
  rw [triangle_edge_inc e01 (by decide) rfl,
    triangle_edge_inc e02 (by decide) rfl,
    triangle_edge_inc e12 (by decide) rfl]
  fin_cases n <;> simp <;> ring

private lemma triangle_dcAngles :
    dcAngles triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection =
      fun n ↦ (1 / 3 : ℝ) * triangleInjection n := by
  have hK : ∀ e : triangleGraph.edgeSet, (0 : ℝ) < (fun _ ↦ 1) e := fun _ ↦ zero_lt_one
  let θ₀ : Fin 3 → ℝ := fun n ↦ (1 / 3 : ℝ) * triangleInjection n
  have hLθ : weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ θ₀ =
      triangleInjection := by
    ext n
    rw [triangle_laplacian_mulVec]
    dsimp only [θ₀]
    fin_cases n <;> simp [triangleInjection]
  have hsum_θ : ∑ n : Fin 3, θ₀ n = 0 := by
    simp [Fin.sum_univ_three, θ₀, triangleInjection]
  have hdiff : weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
      (dcAngles triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection - θ₀) = 0 := by
    rw [Matrix.mulVec_sub, hLθ, dcAngles_def,
      weightedLaplacian_mulVec_laplacianPinv_mulVec triangleGraph_connected triangle_edge hK
        triangleInjection_sum, sub_self]
  have hconst := (weightedLaplacian_mulVec_eq_zero_iff_const triangleGraph_connected
    triangle_edge hK _).mp hdiff
  let c : ℝ :=
    (dcAngles triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection - θ₀) 0
  have hc : ∀ n : Fin 3,
      dcAngles triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection n - θ₀ n = c :=
    fun n ↦ hconst n 0
  have hsum_dc : ∑ n : Fin 3,
      dcAngles triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection n = 0 := by
    have hsym := isSymm_laplacianPinv triangleGraph triangleSrc triangleTgt
      (fun _ : triangleGraph.edgeSet ↦ (1 : ℝ))
    have hL1 : weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
        (fun _ ↦ 1) = 0 :=
      weightedLaplacian_mulVec_const triangle_edge (fun _ : triangleGraph.edgeSet ↦ (1 : ℝ)) 1
    have hdot : (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ
        (dcAngles triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection) = 0 := by
      rw [dcAngles_def]
      have hpinv :=
        laplacianPinv_mul_weightedLaplacian_mul_self triangleGraph triangleSrc triangleTgt
          (fun _ : triangleGraph.edgeSet ↦ (1 : ℝ))
      have h1 :
          laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ (fun _ ↦ 1) = 0 := by
        calc
          laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ (fun _ ↦ 1)
            = (laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *
                weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *
                laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1)) *ᵥ
              (fun _ ↦ 1) := by
              rw [hpinv]
          _ = laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
                (weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
                  (laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
                    (fun _ ↦ 1))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
                (laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
                  (weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
                    (fun _ ↦ 1))) := by
              have hsym' := isSymm_weightedLaplacian_mul_pinv triangleGraph triangleSrc triangleTgt
                (fun _ : triangleGraph.edgeSet ↦ (1 : ℝ))
              have hmul_eq : weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *
                  laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) =
                  laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *
                    weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) := by
                calc
                  weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *
                      laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1)
                    = (weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *
                        laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1))ᵀ :=
                      hsym'.eq.symm
                  _ = (laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1))ᵀ *
                        (weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1))ᵀ :=
                      Matrix.transpose_mul _ _
                  _ = laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *
                        weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) := by
                      rw [hsym.eq,
                        (isSymm_weightedLaplacian triangleGraph triangleSrc triangleTgt _).eq]
              rw [Matrix.mulVec_mulVec
                    (M := weightedLaplacian triangleGraph triangleSrc triangleTgt (fun _ ↦ 1)),
                  hmul_eq, ← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hL1, Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [Matrix.dotProduct_mulVec, dotProduct_comm]
      have hvec : (fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ*
          laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) =
          laplacianPinv triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ (fun _ ↦ 1) := by
        ext n
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have he := congrFun (congrFun hsym.eq n) m
        simpa [Matrix.transpose_apply] using he
      rw [hvec, h1, dotProduct_zero]
    simpa [dotProduct] using hdot
  have hc0 : c = 0 := by
    have hsum_diff : ∑ n : Fin 3,
        (dcAngles triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection n - θ₀ n) =
        0 := by
      rw [Finset.sum_sub_distrib, hsum_dc, hsum_θ, sub_zero]
    simp_rw [hc] at hsum_diff
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hsum_diff
    exact hsum_diff
  ext n
  have hn := hc n
  rw [hc0, sub_eq_zero] at hn
  exact hn

private lemma triangle_dcFlow_eq (e : triangleGraph.edgeSet) :
    dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection e =
      (1 / 3 : ℝ) * (triangleInjection (triangleSrc e) - triangleInjection (triangleTgt e)) := by
  rw [dcFlow_def]
  simp only [triangle_dcAngles, couplingMatrix_def, Matrix.mulVec, Matrix.diagonal_apply,
    dotProduct]
  rw [Finset.sum_eq_single e]
  · simp only [↓reduceIte, one_mul]
    have htr : ∑ x : Fin 3,
        (incidenceMatrix triangleGraph triangleSrc triangleTgt)ᵀ e x *
          ((1 / 3 : ℝ) * triangleInjection x) =
        ((incidenceMatrix triangleGraph triangleSrc triangleTgt)ᵀ *ᵥ
          (fun x ↦ (1 / 3 : ℝ) * triangleInjection x)) e := rfl
    rw [htr, incidenceMatrix_transpose_mulVec_apply triangle_edge]
    ring
  · intro b _ hb
    simp [hb.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ e))

private lemma triangle_dcFlow_abs_le (e : triangleGraph.edgeSet) :
    |dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection e| ≤ 1 / 6 := by
  rw [triangle_dcFlow_eq]
  generalize triangleSrc e = u, triangleTgt e = v
  fin_cases u <;> fin_cases v <;> simp [triangleInjection] <;> norm_num

private lemma triangle_dcGradient_eq (e : triangleGraph.edgeSet) :
    networkGradient (fun _ ↦ (1 : ℝ))
      (dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection) e =
      Real.arcsin
        (dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection e) := by
  have habs :
      |dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection e| < 1 := by
    linarith [triangle_dcFlow_abs_le e]
  rw [networkGradient_def, edgeGradient_eq_of_abs_lt zero_lt_one habs, div_one]

/-- Non-vacuity witness on the meshed triangle graph $K_3$: with unit couplings $K_e = 1$,
balanced nodal injections $p = (1/4, -1/4, 0)$, and $\gamma = \pi/3 < \pi/2$, every edge of $K_3$
is a non-bridge cycle edge and Corollary 2 produces a genuine zero-winding phase-cohesive
equilibrium $\boldsymbol{\theta}$ satisfying
$|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \pi/3$. -/
theorem triangleNetwork_phaseCohesive_witness :
    (∀ e : triangleGraph.edgeSet, ¬ triangleGraph.IsBridge e.1) ∧
    (∃ θ : Fin 3 → ℝ,
      let f : triangleGraph.edgeSet → ℝ := fun e ↦ Real.sin (θ (triangleSrc e) - θ (triangleTgt e))
      incidenceMatrix triangleGraph triangleSrc triangleTgt *ᵥ f = triangleInjection ∧
        IsZeroWinding triangleGraph triangleGraph_connected triangle_edge (fun _ ↦ 1) f ∧
        ∀ e : triangleGraph.edgeSet, |θ (triangleSrc e) - θ (triangleTgt e)| ≤ Real.pi / 3) := by
  refine ⟨triangleGraph_not_isBridge, ?_⟩
  have hK : ∀ e : triangleGraph.edgeSet, (0 : ℝ) < (fun _ ↦ 1) e := fun _ ↦ zero_lt_one
  have hγ0 : (0 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have hγ : Real.pi / 3 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin : (19 : ℝ) / 24 ≤ Real.sin (Real.pi / 3) := by
    rw [Real.sin_pi_div_three]
    have hsq : ((19 : ℝ) / 12) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hle : (19 : ℝ) / 12 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hcard_le : (Fintype.card triangleGraph.edgeSet : ℝ) ≤ 3 := by
    let e01 : triangleGraph.edgeSet := ⟨s(0, 1), by decide⟩
    let e02 : triangleGraph.edgeSet := ⟨s(0, 2), by decide⟩
    let e12 : triangleGraph.edgeSet := ⟨s(1, 2), by decide⟩
    have huniv : (Finset.univ : Finset triangleGraph.edgeSet) ⊆ {e01, e02, e12} := by
      intro e _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        fin_cases u <;> fin_cases v
        · exact False.elim (by revert hs; decide)
        · left; exact Subtype.ext rfl
        · right; left; exact Subtype.ext rfl
        · left; exact Subtype.ext (Sym2.eq_swap)
        · exact False.elim (by revert hs; decide)
        · right; right; exact Subtype.ext rfl
        · right; left; exact Subtype.ext (Sym2.eq_swap)
        · right; right; exact Subtype.ext (Sym2.eq_swap)
        · exact False.elim (by revert hs; decide)
    have hle : Fintype.card triangleGraph.edgeSet ≤ 3 := by
      calc
        Fintype.card triangleGraph.edgeSet = (Finset.univ : Finset triangleGraph.edgeSet).card :=
          (Finset.card_univ).symm
        _ ≤ ({e01, e02, e12} : Finset triangleGraph.edgeSet).card := Finset.card_le_card huniv
        _ ≤ 3 := by
          refine le_trans (Finset.card_insert_le _ _) ?_
          refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
          simp
    exact_mod_cast hle
  have harcsin_bound : ∀ x : ℝ, |x| ≤ 1 / 6 → |Real.arcsin x| ≤ 1 / 3 := by
    intro x hx
    have hx_lo : -(1 / 6 : ℝ) ≤ x := (abs_le.mp hx).1
    have hx_hi : x ≤ 1 / 6 := (abs_le.mp hx).2
    have hderiv : ∀ t ∈ Set.Icc (-(1 / 6 : ℝ)) (1 / 6),
        HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      refine Real.hasDerivAt_arcsin ?_ ?_
      · linarith [ht.1]
      · linarith [ht.2]
    have hslope : ∀ t ∈ Set.Icc (-(1 / 6 : ℝ)) (1 / 6),
        1 / Real.sqrt (1 - t ^ 2) ≤ 2 := by
      intro t ht
      have ht2 : t ^ 2 ≤ 1 / 36 := by nlinarith [ht.1, ht.2]
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (Real.sqrt (1 - t ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2) := by
        nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
      rw [div_le_iff₀ (by linarith)]
      linarith
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.arcsin
        (fun t ↦ 1 / Real.sqrt (1 - t ^ 2)) hlt
        (fun t ht ↦
          (hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hc_le := hslope c ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      rw [Real.arcsin_zero, zero_sub, zero_sub, eq_div_iff (by linarith : -x ≠ 0)] at hc_eq
      have hneg_arcsin : -Real.arcsin x ≤ 2 * (-x) := by nlinarith
      have harc_nonpos : Real.arcsin x ≤ 0 := by
        have hpos_d : 0 ≤ 1 / Real.sqrt (1 - c ^ 2) := by positivity
        nlinarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.arcsin
        (fun t ↦ 1 / Real.sqrt (1 - t ^ 2)) hgt
        (fun t ht ↦
          (hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hc_le := hslope c ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      rw [Real.arcsin_zero, sub_zero, sub_zero, eq_div_iff (ne_of_gt hgt)] at hc_eq
      have hpos_arcsin : Real.arcsin x ≤ 2 * x := by nlinarith
      have harc_nonneg : 0 ≤ Real.arcsin x := by
        have hpos_d : 0 ≤ 1 / Real.sqrt (1 - c ^ 2) := by positivity
        nlinarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hcond : ∀ e : triangleGraph.edgeSet,
      |dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection e -
          trustRegionCenter triangleSrc triangleTgt (fun _ ↦ 1)
            (dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection) e| +
        trustRegionRadius triangleSrc triangleTgt (fun _ ↦ 1)
          (dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection) e ≤
      (1 : ℝ) * Real.sin (Real.pi / 3) := by
    intro e
    set fdc := dcFlow triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) triangleInjection
    set g := networkGradient (fun _ : triangleGraph.edgeSet ↦ (1 : ℝ)) fdc
    set u := cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
      (couplingMatrix (fun _ ↦ 1) *ᵥ g)
    have hK_id : couplingMatrix (fun _ : triangleGraph.edgeSet ↦ (1 : ℝ)) = 1 := by
      ext e₁ e₂
      simp [couplingMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]
    have hu_norm_le : kNormSq (fun _ ↦ 1) u ≤ kNormSq (fun _ ↦ 1) g := by
      have hsub_nn : 0 ≤ kNormSq (fun _ ↦ 1) (g - u) := kNormSq_nonneg hK _
      rw [kNormSq_sub] at hsub_nn
      have hinner_ug : kInner (fun _ ↦ 1) g u = kNormSq (fun _ ↦ 1) u := by
        dsimp only [u]
        rw [hK_id, Matrix.one_mulVec, kNormSq_def]
        conv_lhs =>
          rw [← cycleProjector_mul_self triangleGraph triangleSrc triangleTgt (fun _ ↦ 1),
            ← Matrix.mulVec_mulVec]
        rw [← kInner_cycleProjector_left triangleSrc triangleTgt hK]
      linarith
    have hg_abs : ∀ e' : triangleGraph.edgeSet, |g e'| ≤ 1 / 3 := by
      intro e'
      dsimp only [g, fdc]
      rw [triangle_dcGradient_eq e']
      exact harcsin_bound _ (triangle_dcFlow_abs_le e')
    have hg_norm_le : kNormSq (fun _ ↦ 1) g ≤ 3 / 8 := by
      rw [kNormSq_def, kInner_def]
      calc
        ∑ e' : triangleGraph.edgeSet, (1 : ℝ)⁻¹ * g e' * g e'
          ≤ ∑ _e' : triangleGraph.edgeSet, (1 / 9 : ℝ) := by
            refine Finset.sum_le_sum fun e' _ ↦ ?_
            have h1 := abs_le.mp (hg_abs e')
            nlinarith
        _ = (Fintype.card triangleGraph.edgeSet : ℝ) * (1 / 9) := by simp
        _ ≤ 3 / 8 := by linarith
    have hu_entry_sq : (u e) ^ 2 ≤ 3 / 8 := by
      have h1 : (u e) ^ 2 ≤ kNormSq (fun _ ↦ 1) u := by
        rw [kNormSq_def, kInner_def]
        have hle := Finset.single_le_sum
          (f := fun e' : triangleGraph.edgeSet ↦ (1 : ℝ)⁻¹ * u e' * u e')
          (fun e' _ ↦ by
            nlinarith [show (1 : ℝ)⁻¹ * u e' * u e' = (u e') ^ 2 by ring, sq_nonneg (u e')])
          (Finset.mem_univ e)
        linarith [show (1 : ℝ)⁻¹ * u e * u e = (u e) ^ 2 by ring]
      linarith
    have hu_abs : |u e| ≤ 5 / 8 := by
      have hsq : |u e| ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have hPi_le : cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) e e ≤ 1 := by
      set w : triangleGraph.edgeSet → ℝ := Pi.single e 1
      have h1 : (1 : ℝ) * cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) e e =
          kNormSq (fun _ ↦ 1)
            (cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
              (couplingMatrix (fun _ ↦ 1) *ᵥ w)) :=
        cycleProjector_diag_mul_coupling_eq_kNormSq triangleGraph triangleSrc triangleTgt hK e
      have hproj_le : kNormSq (fun _ ↦ 1)
          (cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
            (couplingMatrix (fun _ ↦ 1) *ᵥ w)) ≤
          kNormSq (fun _ ↦ 1) w := by
        set pw := cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) *ᵥ
          (couplingMatrix (fun _ ↦ 1) *ᵥ w)
        have hsub_nn : 0 ≤ kNormSq (fun _ ↦ 1) (w - pw) := kNormSq_nonneg hK _
        rw [kNormSq_sub] at hsub_nn
        have hinner_wpw : kInner (fun _ ↦ 1) w pw = kNormSq (fun _ ↦ 1) pw := by
          dsimp only [pw]
          rw [hK_id, Matrix.one_mulVec, kNormSq_def]
          conv_lhs =>
            rw [← cycleProjector_mul_self triangleGraph triangleSrc triangleTgt (fun _ ↦ 1),
              ← Matrix.mulVec_mulVec]
          rw [← kInner_cycleProjector_left triangleSrc triangleTgt hK]
        linarith
      have hw_norm : kNormSq (fun _ ↦ 1) w = 1 := by
        rw [kNormSq_def, kInner_def, Finset.sum_eq_single e]
        · simp [w]
        · intro b _ hb; simp [w, hb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ e))
      linarith
    have hgu_eq : g ⬝ᵥ u = kNormSq (fun _ ↦ 1) u :=
      dotProduct_grad_cycleProjector_coupling_eq_kNormSq triangleGraph_connected triangle_edge hK g
    have hrad_le : trustRegionRadius triangleSrc triangleTgt (fun _ ↦ 1) fdc e ≤
        5 / 16 := by
      rw [trustRegionRadius_def]
      change (1 / 2) * Real.sqrt (1 * cycleProjector triangleGraph triangleSrc triangleTgt
        (fun _ ↦ 1) e e * (g ⬝ᵥ u)) ≤ 5 / 16
      rw [hgu_eq]
      have hprod_le : 1 * cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) e e *
          kNormSq (fun _ ↦ 1) u ≤ 25 / 64 := by
        set w : triangleGraph.edgeSet → ℝ := Pi.single e 1
        have hPi_nn : 0 ≤ cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) e e := by
          have hdiag :=
            cycleProjector_diag_mul_coupling_eq_kNormSq triangleGraph triangleSrc triangleTgt hK e
          linarith [kNormSq_nonneg hK (cycleProjector triangleGraph triangleSrc triangleTgt
            (fun _ ↦ 1) *ᵥ (couplingMatrix (fun _ ↦ 1) *ᵥ w))]
        nlinarith [kNormSq_nonneg hK u]
      have hsqrt_le : Real.sqrt (1 * cycleProjector triangleGraph triangleSrc triangleTgt
          (fun _ ↦ 1) e e * kNormSq (fun _ ↦ 1) u) ≤ 5 / 8 := by
        calc
          Real.sqrt (1 * cycleProjector triangleGraph triangleSrc triangleTgt (fun _ ↦ 1) e e *
              kNormSq (fun _ ↦ 1) u)
            ≤ Real.sqrt (25 / 64) := Real.sqrt_le_sqrt hprod_le
          _ = 5 / 8 := by
            rw [show (25 / 64 : ℝ) = (5 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hcen_le : |trustRegionCenter triangleSrc triangleTgt (fun _ ↦ 1) fdc e| ≤
        5 / 16 := by
      rw [trustRegionCenter_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      change (1 / 2) * |u e| ≤ 5 / 16
      linarith
    have htri : |fdc e - trustRegionCenter triangleSrc triangleTgt (fun _ ↦ 1) fdc e| ≤
        |fdc e| + |trustRegionCenter triangleSrc triangleTgt (fun _ ↦ 1) fdc e| :=
      abs_sub _ _
    have hfdc_le : |fdc e| ≤ 1 / 6 := triangle_dcFlow_abs_le e
    linarith
  obtain ⟨θ, hf_eq, hzw, hθ_bound⟩ := sufficient_phaseCohesive_of_dc triangleGraph_connected
    triangle_edge hK triangleInjection_sum hγ0 hγ hcond
  refine ⟨θ, ?_⟩
  dsimp only
  simp only [one_mul] at hf_eq hzw
  exact ⟨hf_eq, hzw, hθ_bound⟩

end NonVacuityWitness

end Papers.arxiv_2610_24595
