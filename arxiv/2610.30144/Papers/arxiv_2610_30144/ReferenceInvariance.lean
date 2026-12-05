module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144 (v1),
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.PlanGeometry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.NhdsWithin

/-!
# Reference Invariance, Product-Reference Decomposition, and Fixed-Reference Plan-KL

Proves the product-reference Bregman decomposition, the algebraic relation to symmetric Sinkhorn
debiasing, invariance under positive diagonal rescaling of a
fixed entropy reference or additive row/column cost potentials (`prop:reference-invariance`),
and the semi-dual and exact plan-KL identity for arbitrary
fixed positive references (`appendix.tex:140`) for `arXiv:2610.30144v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_30144.eotValue_eq_productRefEotValue_add`,
  `Papers.arxiv_2610_30144.hasFDerivWithinAt_productRefEotValue`, and
  `Papers.arxiv_2610_30144.tcDivergence_eq_productBregman_add_marginalKL`: product-reference EOT
  decomposition and relative gradient.
* `Papers.arxiv_2610_30144.hasFDerivWithinAt_neg_half_diag_eotValue`,
  `Papers.arxiv_2610_30144.tcDivergence_eq_symmetricSinkhornDiv_sub_bregman`, and
  `Papers.arxiv_2610_30144.tcDivergence_eq_symmetricSinkhornDiv_sub_bregman_of_hasFDerivWithinAt`:
  diagonal relative gradient and relation to symmetric Sinkhorn divergence.
* `Papers.arxiv_2610_30144.fixedRefEotValue_diag_scaling`,
  `Papers.arxiv_2610_30144.fixedRefTcDivergence_diag_scaling_sub`,
  `Papers.arxiv_2610_30144.fixedRefSemiDualPotential_diag_scaling`,
  `Papers.arxiv_2610_30144.prop_reference_invariance`, and
  `Papers.arxiv_2610_30144.tcDivergence_add_row_col_potentials`: fixed-reference
  diagonal-scaling and row/column cost-potential invariance (`prop:reference-invariance`).
* `Papers.arxiv_2610_30144.fixedRefShiftedCost`, `fixedRefOptimalPlan`,
  `fixedRefSemiDualPotential`, `fixedRefLogPartitionA`,
  `Papers.arxiv_2610_30144.fixedRefEotValue_eq_sSup_semidual`,
  `Papers.arxiv_2610_30144.fixedRefTcDivergence_eq_planKL`, and
  `Papers.arxiv_2610_30144.fixedRefTcDivergence_ge_marginalKL_and_l1`: arbitrary fixed positive
  reference semi-dual representation, plan-KL identity, and KL/TV bounds (`appendix.tex:140`).

## Source correspondence

* `main.tex`.
* `appendix.tex` (`\label{eq:reference-affine-app}`, `appendix.tex:140`).

## Formalization notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section ProductAndSymmetricRelations

variable {m : ℕ}

private lemma posOrthant_mem_nhds {p : Fin m → ℝ} (hp0 : ∀ j, 0 < p j) :
    {q : Fin m → ℝ | ∀ j, 0 < q j} ∈ 𝓝 p := by
  have hopen : IsOpen {q : Fin m → ℝ | ∀ j, 0 < q j} := by
    have heq : {q : Fin m → ℝ | ∀ j, 0 < q j} =
        ⋂ j : Fin m, {q : Fin m → ℝ | 0 < q j} := by
      ext q; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
  exact hopen.mem_nhds hp0

private lemma hasFDerivAt_sum_mul_log {p : Fin m → ℝ} (hp0 : ∀ j, 0 < p j) :
    HasFDerivAt (fun q : Fin m → ℝ ↦ ∑ j, q j * Real.log (q j))
      (∑ j, (Real.log (p j) + 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) p := by
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hd := (Real.hasDerivAt_mul_log (hp0 j).ne').comp_hasFDerivAt p
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
  exact hd.congr_fderiv (by ext v; simp)

/-- Identity `\label{eq:T-h-relation-app}` relating counting-reference and product-reference
entropic OT values:
$T_\gamma(q, p) = h_{\gamma, p}(q) + \gamma \sum_j q_j \log q_j + \gamma \sum_i p_i \log p_i
- \gamma$. -/
theorem eotValue_eq_productRefEotValue_add {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    eotValue C γ q p =
      productRefEotValue C γ q p +
        γ * ∑ j, q j * Real.log (q j) +
        γ * ∑ i, p i * Real.log (p i) - γ := by
  have h := eotValue_eq_entropicTransportValue_add hq hp C γ
  rw [productRefEotValue_def]
  linarith

/-- Envelope derivative of $q \mapsto h_{\gamma, p}(q)$ along the hyperplane $\{\sum_j q_j = 1\}$
at $p \in \Delta_m^\circ$: its relative gradient is
$\nu_{\gamma, p} - \gamma(\log p + \mathbf{1})$. -/
theorem hasFDerivWithinAt_productRefEotValue {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasFDerivWithinAt (fun q : Fin m → ℝ ↦ productRefEotValue C γ q p)
      (∑ j, (semiDualPotential C γ p p j - γ * (Real.log (p j) + 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {q : Fin m → ℝ | ∑ j, q j = 1} p := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  have heot := hasFDerivWithinAt_eotValue hp hp C hγ
  have hent_sum := hasFDerivAt_sum_mul_log hp0
  have hent : HasFDerivWithinAt
      (fun q : Fin m → ℝ ↦ γ * ∑ j, q j * Real.log (q j) +
        γ * ∑ i, p i * Real.log (p i) - γ)
      (∑ j, (γ * (Real.log (p j) + 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {q : Fin m → ℝ | ∑ j, q j = 1} p := by
    have h1 : HasFDerivAt
        (fun q : Fin m → ℝ ↦ γ * ∑ j, q j * Real.log (q j) +
          γ * ∑ i, p i * Real.log (p i) - γ)
        (γ • ∑ j, (Real.log (p j) + 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) p :=
      ((hent_sum.const_mul γ).add_const (γ * ∑ i, p i * Real.log (p i))).sub_const γ
    refine h1.hasFDerivWithinAt.congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  have hdiff := heot.fun_sub hent
  have hev_eq : (fun q : Fin m → ℝ ↦ productRefEotValue C γ q p) =ᶠ[
        𝓝[{q : Fin m → ℝ | ∑ j, q j = 1}] p]
      fun q ↦ eotValue C γ q p -
        (γ * ∑ j, q j * Real.log (q j) + γ * ∑ i, p i * Real.log (p i) - γ) := by
    filter_upwards [nhdsWithin_le_nhds (posOrthant_mem_nhds hp0),
      self_mem_nhdsWithin] with q hq_pos hq_sum
    have hq_mem := mem_simplex_iff.2 ⟨fun j ↦ (hq_pos j).le, hq_sum⟩
    linarith [eotValue_eq_productRefEotValue_add hq_mem hp' C γ]
  refine (hdiff.congr_of_eventuallyEq hev_eq
    (by linarith [eotValue_eq_productRefEotValue_add hp' hp' C γ])).congr_fderiv ?_
  ext v
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib]

/-- Decomposition `\label{eq:product-decomposition}` relating tangent-centered divergence to
product-reference EOT Bregman remainder:
$D_\gamma^{\mathrm{TC}}(q \Vert p) = B_{h_{\gamma, p}}(q, p) + \gamma \mathrm{KL}(q \Vert p)$. -/
theorem tcDivergence_eq_productBregman_add_marginalKL {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasFDerivWithinAt (fun x : Fin m → ℝ ↦ productRefEotValue C γ x p)
      (∑ j, (semiDualPotential C γ p p j - γ * (Real.log (p j) + 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {x : Fin m → ℝ | ∑ j, x j = 1} p ∧
    tcDivergence C γ (semiDualPotential C γ p p) q p =
      bregmanRemainder (fun x ↦ productRefEotValue C γ x p)
        (fun j ↦ semiDualPotential C γ p p j - γ * (Real.log (p j) + 1)) q p +
        γ * marginalKL q p := by
  refine ⟨hasFDerivWithinAt_productRefEotValue hp C hγ, ?_⟩
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  have hrel_q := eotValue_eq_productRefEotValue_add hq hp' C γ
  have hrel_p := eotValue_eq_productRefEotValue_add hp' hp' C γ
  have hkl :
      γ * marginalKL q p =
        (γ * ∑ j, q j * Real.log (q j)) - (γ * ∑ j, p j * Real.log (p j)) -
          ∑ j, γ * (Real.log (p j) + 1) * (q j - p j) := by
    rw [marginalKL_eq_sum]
    have hsum_diff : ∑ j, (q j - p j) = 0 := by
      rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
    have hterm (j : Fin m) :
        γ * (q j * Real.log (q j / p j)) =
          γ * (q j * Real.log (q j)) - γ * (p j * Real.log (p j)) -
            γ * (Real.log (p j) + 1) * (q j - p j) + γ * (q j - p j) := by
      rcases eq_or_lt_of_le (hq0 j) with h0 | hpos
      · simp [← h0]
        ring
      · rw [Real.log_div hpos.ne' (hp0 j).ne']
        ring
    simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_diff]
    ring
  simp only [tcDivergence_def, bregmanRemainder_def, vecDot_def, Pi.sub_apply]
  rw [hrel_q, hrel_p, hkl]
  have hdot :
      (∑ j, (semiDualPotential C γ p p j - γ * (Real.log (p j) + 1)) * (q j - p j)) =
        (∑ j, semiDualPotential C γ p p j * (q j - p j)) -
          ∑ j, γ * (Real.log (p j) + 1) * (q j - p j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot]
  ring

/-- Relative gradient of $G_\gamma(x) = -\frac{1}{2} T_\gamma(x, x)$ along
$\{\sum_j x_j = 1\}$ at $p \in \Delta_m^\circ$ when $C = C^{\mathsf T}$ and $\gamma > 0$:
the relative gradient is $-\nu_{\gamma, p}$. -/
theorem hasFDerivWithinAt_neg_half_diag_eotValue {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : Cᵀ = C) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) {γ : ℝ} (hγ : 0 < γ) :
    HasFDerivWithinAt (fun x : Fin m → ℝ ↦ -(2⁻¹ : ℝ) * eotValue C γ x x)
      (∑ j, (-semiDualPotential C γ p p j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {x : Fin m → ℝ | ∑ j, x j = 1} p := by
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  set P := optimalPlan C γ p p
  have hP := optimalPlan_mem_transportPolytope hp' hp' C γ
  have hmin := optimalPlan_isMinOn_entropicTransportObjective hp' hp' C γ
  obtain ⟨f, g, hfg⟩ := (Matrix.isMinOn_entropicTransportObjective_iff hγ hp0 hp0 hP).1 hmin
  have : NeZero m := neZero_of_mem_simplex hp'
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
  have hPt : Pᵀ = P := optimalPlan_self_transpose hp hC hγ
  have hfg_symm (j : Fin m) : f j - g j = f i₀ - g i₀ := by
    have hPeq : optimalPlan C γ p p j i₀ = optimalPlan C γ p p i₀ j :=
      congrFun (congrFun hPt i₀) j
    have hCeq : C j i₀ = C i₀ j := congrFun (congrFun hC i₀) j
    rw [hfg j i₀, hfg i₀ j, hCeq] at hPeq
    have hpos : p j * p i₀ ≠ 0 := (mul_pos (hp0 j) (hp0 i₀)).ne'
    have hexp : Real.exp ((f j + g i₀ - C i₀ j) / γ) =
        Real.exp ((f i₀ + g j - C i₀ j) / γ) := by
      apply mul_left_cancel₀ hpos
      calc p j * p i₀ * Real.exp ((f j + g i₀ - C i₀ j) / γ)
        _ = p i₀ * p j * Real.exp ((f i₀ + g j - C i₀ j) / γ) := hPeq
        _ = p j * p i₀ * Real.exp ((f i₀ + g j - C i₀ j) / γ) := by ring
    have harg := Real.exp_injective hexp
    have hmul : f j + g i₀ - C i₀ j = f i₀ + g j - C i₀ j := by
      have h1 := congrArg (· * γ) harg
      rwa [div_mul_cancel₀ _ hγ.ne', div_mul_cancel₀ _ hγ.ne'] at h1
    linarith
  have hconst : ∃ c : ℝ, ∀ j, f j + γ * Real.log (p j) - semiDualPotential C γ p p j = c := by
    set u := semiDualPotential C γ p p
    refine ⟨f i₀ + γ * Real.log (p i₀) - u i₀, fun j ↦ ?_⟩
    have h1 := hfg j i₀
    have h2 := optimalPlan_eq_mul_condSoftmax hp hp C hγ j i₀
    have h3 := hfg i₀ i₀
    have h4 := optimalPlan_eq_mul_condSoftmax hp hp C hγ i₀ i₀
    rw [h1] at h2
    rw [h3] at h4
    have hlog1 := congrArg Real.log h2
    have hlog2 := congrArg Real.log h4
    simp only [condSoftmax_def] at hlog1 hlog2
    have hden : 0 < ∑ k, Real.exp ((u k - C k i₀) / γ) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
    rw [Real.log_mul (mul_pos (hp0 j) (hp0 i₀)).ne' (Real.exp_pos _).ne',
      Real.log_mul (hp0 j).ne' (hp0 i₀).ne', Real.log_exp,
      Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden).ne',
      Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp] at hlog1
    rw [Real.log_mul (mul_pos (hp0 i₀) (hp0 i₀)).ne' (Real.exp_pos _).ne',
      Real.log_mul (hp0 i₀).ne' (hp0 i₀).ne', Real.log_exp,
      Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden).ne',
      Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp] at hlog2
    have hmul1 : γ * (Real.log (p j) + Real.log (p i₀) + (f j + g i₀ - C j i₀) / γ) =
        γ * (Real.log (p i₀) + ((u j - C j i₀) / γ -
          Real.log (∑ k, Real.exp ((u k - C k i₀) / γ)))) := congrArg (γ * ·) hlog1
    have hmul2 : γ * (Real.log (p i₀) + Real.log (p i₀) + (f i₀ + g i₀ - C i₀ i₀) / γ) =
        γ * (Real.log (p i₀) + ((u i₀ - C i₀ i₀) / γ -
          Real.log (∑ k, Real.exp ((u k - C k i₀) / γ)))) := congrArg (γ * ·) hlog2
    field_simp [hγ.ne'] at hmul1 hmul2
    linarith
  have hH_prod := Matrix.hasFDerivWithinAt_entropicTransportValue_marginals_fixedMass
    hγ hp0 hp0 hP hfg
  have hemb_deriv : HasFDerivAt (fun x : Fin m → ℝ ↦ (x, x))
      ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ))) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_id p)
  have hemb_maps : Set.MapsTo (fun x : Fin m → ℝ ↦ (x, x)) {x : Fin m → ℝ | ∑ j, x j = 1}
      {z : (Fin m → ℝ) × (Fin m → ℝ) | ∑ j, z.1 j = ∑ j, p j ∧ ∑ i, z.2 i = ∑ i, p i} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact ⟨by simp [hx, hp1], by simp [hx, hp1]⟩
  have hH_comp := hH_prod.comp (f := fun x : Fin m → ℝ ↦ (x, x))
    p hemb_deriv.hasFDerivWithinAt hemb_maps
  have hent_sum := hasFDerivAt_sum_mul_log hp0
  have hent : HasFDerivWithinAt
      (fun x : Fin m → ℝ ↦ γ * (∑ j, x j * Real.log (x j) + ∑ i, x i * Real.log (x i) - 1))
      (∑ j, (2 * γ * (Real.log (p j) + 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {x : Fin m → ℝ | ∑ j, x j = 1} p := by
    have h1 : HasFDerivAt
        (fun x : Fin m → ℝ ↦ γ * (∑ j, x j * Real.log (x j) + ∑ i, x i * Real.log (x i) - 1))
        (γ • ((∑ j, (Real.log (p j) + 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) +
          (∑ j, (Real.log (p j) + 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j))) p :=
      (((hent_sum.fun_add hent_sum).sub_const (1 : ℝ)).const_mul γ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring)
    refine h1.hasFDerivWithinAt.congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum := hH_comp.fun_add hent
  have hev_eq : (fun x : Fin m → ℝ ↦ eotValue C γ x x) =ᶠ[
        𝓝[{x : Fin m → ℝ | ∑ j, x j = 1}] p]
      fun x ↦ C.entropicTransportValue γ x x +
        γ * (∑ j, x j * Real.log (x j) + ∑ i, x i * Real.log (x i) - 1) := by
    filter_upwards [nhdsWithin_le_nhds (posOrthant_mem_nhds hp0),
      self_mem_nhdsWithin] with x hx_pos hx_sum
    have hx_mem := mem_simplex_iff.2 ⟨fun j ↦ (hx_pos j).le, hx_sum⟩
    exact eotValue_eq_entropicTransportValue_add hx_mem hx_mem C γ
  have hraw : HasFDerivWithinAt (fun x : Fin m → ℝ ↦ eotValue C γ x x) _
      {x : Fin m → ℝ | ∑ j, x j = 1} p :=
    hsum.congr_of_eventuallyEq hev_eq (eotValue_eq_entropicTransportValue_add hp' hp' C γ)
  obtain ⟨c, hc⟩ := hconst
  have hdiag : HasFDerivWithinAt (fun x : Fin m → ℝ ↦ eotValue C γ x x)
      (∑ j, (2 * semiDualPotential C γ p p j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {x : Fin m → ℝ | ∑ j, x j = 1} p := by
    rw [hasFDerivWithinAt_iff_isLittleO] at hraw ⊢
    refine hraw.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_sum : ∑ j, (x - p) j = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      have hx1 : ∑ j, x j = 1 := hx
      linarith
    congr 1
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hdiff :
        ∑ j, (f j + g j + 2 * γ * (Real.log (p j) + 1) -
            2 * semiDualPotential C γ p p j) * (x - p) j = 0 := by
      have hterm (j : Fin m) :
          f j + g j + 2 * γ * (Real.log (p j) + 1) -
              2 * semiDualPotential C γ p p j =
            2 * c - (f i₀ - g i₀) + 2 * γ := by
        linarith [hc j, hfg_symm j]
      calc ∑ j, (f j + g j + 2 * γ * (Real.log (p j) + 1) -
            2 * semiDualPotential C γ p p j) * (x - p) j
        _ = ∑ j, (2 * c - (f i₀ - g i₀) + 2 * γ) * (x - p) j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
        _ = (2 * c - (f i₀ - g i₀) + 2 * γ) * ∑ j, (x - p) j := by rw [← Finset.mul_sum]
        _ = 0 := by rw [hx_sum, mul_zero]
    linarith [show (∑ j, f j * (x - p) j + ∑ i, g i * (x - p) i) +
        (∑ j, 2 * γ * (Real.log (p j) + 1) * (x - p) j) -
        (∑ j, 2 * semiDualPotential C γ p p j * (x - p) j) =
        ∑ j, (f j + g j + 2 * γ * (Real.log (p j) + 1) -
          2 * semiDualPotential C γ p p j) * (x - p) j by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring]
  refine (hdiag.const_mul (-(2⁻¹ : ℝ))).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Relation `\label{eq:tc-symmetric-relation-app}` to symmetric Sinkhorn divergence:
for symmetric $C = C^{\mathsf T}$, $\gamma > 0$, and $p \in \Delta_m^\circ$, the function
$G_\gamma(x) = -\frac{1}{2} T_\gamma(x, x)$ has relative gradient $-\nu_{\gamma, p}$ at $p$ along
$\{\sum_j x_j = 1\}$, and $D_\gamma^{\mathrm{TC}}(q \Vert p) = S_\gamma(q, p) - B_{G_\gamma}(q, p)$.
-/
theorem tcDivergence_eq_symmetricSinkhornDiv_sub_bregman
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : Cᵀ = C) {γ : ℝ} (hγ : 0 < γ)
    (q : Fin m → ℝ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) :
    HasFDerivWithinAt (fun x : Fin m → ℝ ↦ -(2⁻¹ : ℝ) * eotValue C γ x x)
      (∑ j, (-semiDualPotential C γ p p j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {x : Fin m → ℝ | ∑ j, x j = 1} p ∧
    tcDivergence C γ (semiDualPotential C γ p p) q p =
      symmetricSinkhornDiv C γ q p -
        bregmanRemainder (fun x ↦ -(2⁻¹) * eotValue C γ x x)
          (fun j ↦ -semiDualPotential C γ p p j) q p := by
  refine ⟨hasFDerivWithinAt_neg_half_diag_eotValue hC hp hγ, ?_⟩
  simp only [tcDivergence_def, symmetricSinkhornDiv_def, bregmanRemainder_def, vecDot_def,
    Pi.sub_apply]
  have hneg : (∑ j, -semiDualPotential C γ p p j * (q j - p j)) =
      -(∑ j, semiDualPotential C γ p p j * (q j - p j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hneg]
  ring

/-- Arbitrary relative-gradient form of `\label{eq:tc-symmetric-relation-app}`: for any vector
$g \in \mathbb{R}^m$ representing the relative gradient of
$G_\gamma(x) = -\frac{1}{2} T_\gamma(x, x)$ at $p \in \Delta_m^\circ$ along
$\{\sum_j x_j = 1\}$, we have
$D_\gamma^{\mathrm{TC}}(q \Vert p) = S_\gamma(q, p) - B_{G_\gamma}(q, p; g)$ for all
$q \in \Delta_m$. -/
theorem tcDivergence_eq_symmetricSinkhornDiv_sub_bregman_of_hasFDerivWithinAt
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : Cᵀ = C) {γ : ℝ} (hγ : 0 < γ)
    {q p : Fin m → ℝ} (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    {g : Fin m → ℝ}
    (hg : HasFDerivWithinAt (fun x : Fin m → ℝ ↦ -(2⁻¹ : ℝ) * eotValue C γ x x)
      (∑ j, g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {x : Fin m → ℝ | ∑ j, x j = 1} p) :
    tcDivergence C γ (semiDualPotential C γ p p) q p =
      symmetricSinkhornDiv C γ q p -
        bregmanRemainder (fun x ↦ -(2⁻¹) * eotValue C γ x x) g q p := by
  obtain ⟨_, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨_, hp1⟩ := mem_interiorSimplex_iff.1 hp
  set v : Fin m → ℝ := q - p
  have hv : ∑ j, v j = 0 := by
    simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, hq1, hp1, sub_self]
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    have h := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    exact h.congr_deriv (by simp)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ p + t • v) Set.univ
      {x : Fin m → ℝ | ∑ j, x j = 1} := by
    intro t _
    rw [Set.mem_ofPred_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1, hv, mul_zero, add_zero]
  have hcanon := hasFDerivWithinAt_neg_half_diag_eotValue hC hp hγ
  have hcomp_deriv (a : Fin m → ℝ)
      (ha : HasFDerivWithinAt (fun x : Fin m → ℝ ↦ -(2⁻¹ : ℝ) * eotValue C γ x x)
        (∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
        {x : Fin m → ℝ | ∑ j, x j = 1} p) :
      HasDerivAt (fun t : ℝ ↦ -(2⁻¹ : ℝ) * eotValue C γ (p + t • v) (p + t • v))
        (∑ j, a j * v j) 0 := by
    have ha0 : HasFDerivWithinAt (fun x : Fin m → ℝ ↦ -(2⁻¹ : ℝ) * eotValue C γ x x)
        (∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
        {x : Fin m → ℝ | ∑ j, x j = 1} (p + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using ha
    have hcomp := ha0.comp_hasDerivWithinAt (0 : ℝ)
      (hline.hasDerivWithinAt (s := Set.univ)) hmaps
    rw [hasDerivWithinAt_univ] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hdot_eq :
      (∑ j, -semiDualPotential C γ p p j * (q j - p j)) = ∑ j, g j * (q j - p j) :=
    (hcomp_deriv _ hcanon).unique (hcomp_deriv _ hg)
  have hbreg :
      bregmanRemainder (fun x ↦ -(2⁻¹) * eotValue C γ x x) g q p =
        bregmanRemainder (fun x ↦ -(2⁻¹) * eotValue C γ x x)
          (fun j ↦ -semiDualPotential C γ p p j) q p := by
    simp only [bregmanRemainder_def, vecDot_def, Pi.sub_apply]
    rw [hdot_eq]
  rw [hbreg]
  exact (tcDivergence_eq_symmetricSinkhornDiv_sub_bregman hC hγ q hp).2

/-- Affine transformation of $T_{\gamma, R}(q, p)$ under positive diagonal scaling
$R'_{ji} = r_j R_{ji} c_i$. -/
theorem fixedRefEotValue_diag_scaling {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {r c : Fin m → ℝ} (hr : ∀ j, 0 < r j) (hc : ∀ i, 0 < c i)
    {γ : ℝ} (hγ : 0 < γ) :
    fixedRefEotValue C (Matrix.of fun j i ↦ r j * R j i * c i) γ q p =
      fixedRefEotValue C R γ q p -
        γ * ∑ j, q j * Real.log (r j) -
        γ * ∑ i, p i * Real.log (c i) := by
  have hobj (P : Matrix (Fin m) (Fin m) ℝ) (hP : P ∈ Matrix.transportPolytope q p) :
      fixedRefEotObjective C (Matrix.of fun j i ↦ r j * R j i * c i) γ P =
        fixedRefEotObjective C R γ P -
          γ * ∑ j, q j * Real.log (r j) -
          γ * ∑ i, p i * Real.log (c i) := by
    obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
    obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    have hterm (j i : Fin m) :
        P j i * Real.log (P j i / (r j * R j i * c i)) =
          P j i * Real.log (P j i / R j i) -
            P j i * Real.log (r j) - P j i * Real.log (c i) := by
      rcases eq_or_lt_of_le (hP0 j i) with h0 | hpos
      · simp [← h0]
      · have hRji : 0 < R j i := hR j i
        have hrj : 0 < r j := hr j
        have hci : 0 < c i := hc i
        have hdiv : P j i / (r j * R j i * c i) = (P j i / R j i) / (r j * c i) := by
          field_simp [hRji.ne', hrj.ne', hci.ne']
        rw [hdiv, Real.log_div (div_pos hpos hRji).ne' (mul_pos hrj hci).ne',
          Real.log_mul hrj.ne' hci.ne']
        ring
    simp only [fixedRefEotObjective_def, Matrix.of_apply, hterm, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hqr : (∑ j, ∑ i, P j i * Real.log (r j)) = ∑ j, q j * Real.log (r j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hPr j]
    have hpc : (∑ j, ∑ i, P j i * Real.log (c i)) = ∑ i, p i * Real.log (c i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hPc i]
    rw [hqr, hpc]
    ring
  rw [fixedRefEotValue_def, fixedRefEotValue_def]
  have hset :
      (fixedRefEotObjective C (Matrix.of fun j i ↦ r j * R j i * c i) γ ''
          Matrix.transportPolytope q p) =
        (fun x ↦ x - γ * ∑ j, q j * Real.log (r j) - γ * ∑ i, p i * Real.log (c i)) ''
          (fixedRefEotObjective C R γ '' Matrix.transportPolytope q p) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P, hP, (hobj P hP).symm⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P, hP, hobj P hP⟩
  have hne : (fixedRefEotObjective C R γ '' Matrix.transportPolytope q p).Nonempty :=
    (transportPolytope_nonempty hq hp).image _
  have hbdd : BddBelow (fixedRefEotObjective C R γ '' Matrix.transportPolytope q p) := by
    let Rmax : ℝ := 1 + ∑ j, ∑ i, R j i
    have hRmax : ∀ j i, R j i ≤ Rmax := fun j i ↦ by
      have h1 : R j i ≤ ∑ i', R j i' :=
        Finset.single_le_sum (fun k _ ↦ (hR j k).le) (Finset.mem_univ i)
      have h2 : ∑ i', R j i' ≤ ∑ j', ∑ i', R j' i' :=
        Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ (hR k l).le)
          (Finset.mem_univ j)
      linarith
    refine ⟨eotValue C γ q p - γ * Real.log Rmax, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
    obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    have hsumP : ∑ j, ∑ i, P j i = 1 := by
      simp_rw [hPr]
      exact (mem_simplex_iff.1 hq).2
    have hle_eot : eotObjective C γ P - γ * Real.log Rmax ≤ fixedRefEotObjective C R γ P := by
      have hterm (j i : Fin m) :
          C j i * P j i + γ * (P j i * Real.log (P j i) - P j i) - γ * P j i * Real.log Rmax ≤
            C j i * P j i + γ * (P j i * Real.log (P j i / R j i) - P j i) := by
        rcases eq_or_lt_of_le (hP0 j i) with h0 | hpos
        · simp [← h0]
        · have hlog : Real.log (P j i) - Real.log Rmax ≤ Real.log (P j i / R j i) := by
            rw [Real.log_div hpos.ne' (hR j i).ne']
            linarith [Real.log_le_log (hR j i) (hRmax j i)]
          have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hγ hpos).le
          linarith [show γ * P j i * (Real.log (P j i) - Real.log Rmax) =
              γ * (P j i * Real.log (P j i) - P j i) -
                γ * P j i * Real.log Rmax + γ * P j i by ring,
            show γ * P j i * Real.log (P j i / R j i) =
              γ * (P j i * Real.log (P j i / R j i) - P j i) + γ * P j i by ring]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm j i
      rw [eotObjective_def, fixedRefEotObjective_def]
      have hsum_Rmax :
          (∑ j, ∑ i, γ * P j i * Real.log Rmax) = γ * Real.log Rmax := by
        have hrew : (∑ j, ∑ i, γ * P j i * Real.log Rmax) =
            (γ * Real.log Rmax) * ∑ j, ∑ i, P j i := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew, hsumP, mul_one]
      simp only [Finset.sum_sub_distrib] at hsum
      linarith
    have heot_min : eotValue C γ q p ≤ eotObjective C γ P := by
      rw [eotValue_eq_eotObjective_optimalPlan hq hp C γ]
      exact optimalPlan_isMinOn hq hp C γ hP
    linarith
  rw [hset]
  have hmono : Monotone (fun x : ℝ ↦
      x - γ * ∑ j, q j * Real.log (r j) - γ * ∑ i, p i * Real.log (c i)) :=
    fun _ _ h ↦ by linarith
  have hcont : Continuous (fun x : ℝ ↦
      x - γ * ∑ j, q j * Real.log (r j) - γ * ∑ i, p i * Real.log (c i)) := by
    continuity
  exact (hmono.map_csInf_of_continuousAt hcont.continuousAt hne hbdd).symm

/-- Positive diagonal rescaling $R'_{ji} = r_j R_{ji} c_i$ leaves the fixed-reference
tangent-centered discrepancy unchanged when an arbitrary subgradient vector $\nu$ shifts by
$-\gamma \log r$ (`prop:reference-invariance`). -/
theorem fixedRefTcDivergence_diag_scaling_sub {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {r c : Fin m → ℝ} (hr : ∀ j, 0 < r j) (hc : ∀ i, 0 < c i)
    {γ : ℝ} (hγ : 0 < γ) (ν : Fin m → ℝ) :
    fixedRefTcDivergence C (Matrix.of fun j i ↦ r j * R j i * c i) γ
        (fun j ↦ ν j - γ * Real.log (r j)) q p =
      fixedRefTcDivergence C R γ ν q p := by
  have hq_eq := fixedRefEotValue_diag_scaling hq hp C R hR hr hc hγ
  have hp_eq := fixedRefEotValue_diag_scaling hp hp C R hR hr hc hγ
  simp only [fixedRefTcDivergence_def, bregmanRemainder_def, vecDot_def, Pi.sub_apply]
  rw [hq_eq, hp_eq]
  have hdot :
      (∑ j, (ν j - γ * Real.log (r j)) * (q j - p j)) =
        (∑ j, ν j * (q j - p j)) -
          (γ * ∑ j, q j * Real.log (r j) - γ * ∑ j, p j * Real.log (r j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot]
  ring

private theorem eq_optimalPlan_of_isMinOn_simplex {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.transportPolytope q p)
    (hmin : IsMinOn (eotObjective C γ) (Matrix.transportPolytope q p) P) :
    P = optimalPlan C γ q p := by
  set P₁ := optimalPlan C γ q p
  have hP₁_mem := optimalPlan_mem_transportPolytope hq hp C γ
  have hmin₁ := isMinOn_iff.1 (optimalPlan_isMinOn hq hp C γ) P hP
  have hmin₂ := isMinOn_iff.1 hmin P₁ hP₁_mem
  have heq_obj : eotObjective C γ P = eotObjective C γ P₁ := by linarith
  obtain ⟨hP₁0, hP₁m⟩ := Matrix.mem_transportPolytope.1 hP₁_mem
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hP₁r, hP₁c⟩ := (Matrix.hasMarginals_def _ _ _).1 hP₁m
  obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  change ∀ j, ∑ i, P₁ j i = q j at hP₁r
  change ∀ i, ∑ j, P₁ j i = p i at hP₁c
  change ∀ j, ∑ i, P j i = q j at hPr
  change ∀ i, ∑ j, P j i = p i at hPc
  set Pmid : Matrix (Fin m) (Fin m) ℝ := (2⁻¹ : ℝ) • P₁ + (2⁻¹ : ℝ) • P
  have hPmid_mem : Pmid ∈ Matrix.transportPolytope q p := by
    refine Matrix.mem_transportPolytope.2 ⟨fun j i ↦ ?_,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
    · exact add_nonneg (mul_nonneg (by positivity) (hP₁0 j i))
        (mul_nonneg (by positivity) (hP0 j i))
    · simp only [Pmid, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hP₁r j, hPr j]
      ring
    · simp only [Pmid, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hP₁c i, hPc i]
      ring
  have hmin_mid := isMinOn_iff.1 (optimalPlan_isMinOn hq hp C γ) Pmid hPmid_mem
  have hterm_le (j i : Fin m) :
      C j i * Pmid j i + γ * (Pmid j i * Real.log (Pmid j i) - Pmid j i) ≤
        2⁻¹ * (C j i * P₁ j i + γ * (P₁ j i * Real.log (P₁ j i) - P₁ j i)) +
          2⁻¹ * (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) := by
    have hconv := Real.concaveOn_negMulLog.2 (hP₁0 j i) (hP0 j i)
      (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [Real.negMulLog_def, smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hγ.le
    have hPmid_ji : Pmid j i = 2⁻¹ * P₁ j i + 2⁻¹ * P j i := rfl
    rw [hPmid_ji]
    linarith
  ext j i
  by_contra hne
  have hstrict := Real.strictConcaveOn_negMulLog.2 (hP₁0 j i) (hP0 j i) (Ne.symm hne)
    (by positivity : (0 : ℝ) < 2⁻¹) (by positivity : (0 : ℝ) < 2⁻¹) (by norm_num)
  simp only [Real.negMulLog_def, smul_eq_mul] at hstrict
  have hmul_lt := mul_lt_mul_of_pos_left hstrict hγ
  have hterm_lt :
      C j i * Pmid j i + γ * (Pmid j i * Real.log (Pmid j i) - Pmid j i) <
        2⁻¹ * (C j i * P₁ j i + γ * (P₁ j i * Real.log (P₁ j i) - P₁ j i)) +
          2⁻¹ * (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) := by
    have hPmid_ji : Pmid j i = 2⁻¹ * P₁ j i + 2⁻¹ * P j i := rfl
    rw [hPmid_ji]
    linarith
  have hrow_lt :
      (∑ i', (C j i' * Pmid j i' + γ * (Pmid j i' * Real.log (Pmid j i') - Pmid j i'))) <
        2⁻¹ * ∑ i', (C j i' * P₁ j i' + γ * (P₁ j i' * Real.log (P₁ j i') - P₁ j i')) +
          2⁻¹ * ∑ i', (C j i' * P j i' + γ * (P j i' * Real.log (P j i') - P j i')) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i' _ ↦ hterm_le j i') ⟨i, Finset.mem_univ i, hterm_lt⟩
  have htot_lt :
      eotObjective C γ Pmid < 2⁻¹ * eotObjective C γ P₁ + 2⁻¹ * eotObjective C γ P := by
    rw [eotObjective_def, eotObjective_def, eotObjective_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun j' _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i' _ ↦ hterm_le j' i') ⟨j, Finset.mem_univ j, hrow_lt⟩
  change eotObjective C γ P₁ ≤ eotObjective C γ Pmid at hmin_mid
  linarith

private theorem optimalPlan_add_row_col_potentials {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    optimalPlan (Matrix.of fun j i ↦ C j i + a j + b i) γ q p = optimalPlan C γ q p := by
  set C' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ C j i + a j + b i
  have hobj_eq (P : Matrix (Fin m) (Fin m) ℝ)
      (hP : P ∈ Matrix.transportPolytope q p) :
      eotObjective C' γ P = eotObjective C γ P + vecDot a q + vecDot b p := by
    obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.1 hP
    obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    simp only [eotObjective_def, C', Matrix.of_apply]
    have hterm (j i : Fin m) :
        (C j i + a j + b i) * P j i + γ * (P j i * Real.log (P j i) - P j i) =
          (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) +
            a j * P j i + b i * P j i := by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have ha : (∑ j, ∑ i, a j * P j i) = vecDot a q := by
      rw [vecDot_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, hPr j]
    have hb : (∑ j, ∑ i, b i * P j i) = vecDot b p := by
      rw [Finset.sum_comm, vecDot_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, hPc i]
    rw [ha, hb]
  set P₂ := optimalPlan C' γ q p
  have hP₂_mem := optimalPlan_mem_transportPolytope hq hp C' γ
  refine eq_optimalPlan_of_isMinOn_simplex hq hp C hγ hP₂_mem (isMinOn_iff.2 fun Q hQ ↦ ?_)
  have hle := isMinOn_iff.1 (optimalPlan_isMinOn hq hp C' γ) Q hQ
  rw [hobj_eq P₂ hP₂_mem, hobj_eq Q hQ] at hle
  linarith

/-- Adding arbitrary row and column potentials $C'_{ji} = C_{ji} + a_j + b_i$ leaves
$D_\gamma^{\mathrm{TC}}(q \Vert p)$ invariant (`prop:reference-invariance`). -/
theorem tcDivergence_add_row_col_potentials {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    tcDivergence (Matrix.of fun j i ↦ C j i + a j + b i) γ
        (semiDualPotential (Matrix.of fun j i ↦ C j i + a j + b i) γ p p) q p =
      tcDivergence C γ (semiDualPotential C γ p p) q p := by
  have hp' := interiorSimplex_subset_simplex m hp
  set C' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ C j i + a j + b i
  rw [tcDivergence_eq_planKL hq hp C' hγ, tcDivergence_eq_planKL hq hp C hγ]
  dsimp only [C']
  rw [optimalPlan_add_row_col_potentials hq hp' C a b hγ,
    optimalPlan_add_row_col_potentials hp' hp' C a b hγ]

end ProductAndSymmetricRelations

section FixedReferencePlanKL

variable {m : ℕ}

/-- Shifted cost matrix $\widetilde C_{ji} = C_{ji} - \gamma \log R_{ji}$ absorbing a fixed
positive entropy reference $R \in \mathbb{R}_{++}^{m \times m}$ (`appendix.tex:140`). -/
noncomputable def fixedRefShiftedCost (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i ↦ C j i - γ * Real.log (R j i)

lemma fixedRefShiftedCost_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    fixedRefShiftedCost C R γ = Matrix.of fun j i ↦ C j i - γ * Real.log (R j i) :=
  (rfl)

@[simp] lemma fixedRefShiftedCost_apply (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (j i : Fin m) :
    fixedRefShiftedCost C R γ j i = C j i - γ * Real.log (R j i) :=
  (rfl)

/-- For any nonnegative plan $P$ and positive reference $R$, the fixed-reference objective
coincides with the counting-reference objective under `fixedRefShiftedCost`. -/
theorem fixedRefEotObjective_eq_eotObjective (C R : Matrix (Fin m) (Fin m) ℝ)
    (hR : ∀ j i, 0 < R j i) (γ : ℝ) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : ∀ j i, 0 ≤ P j i) :
    fixedRefEotObjective C R γ P = eotObjective (fixedRefShiftedCost C R γ) γ P := by
  rw [fixedRefEotObjective_def, eotObjective_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fixedRefShiftedCost_apply]
  rcases (hP j i).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [Real.log_div hpos.ne' (hR j i).ne']
    ring

/-- For $q, p \in \Delta_m$ and positive reference $R$, the fixed-reference EOT value
$T_{\gamma, R}(q, p)$ equals the counting-reference EOT value with shifted cost
`fixedRefShiftedCost C R γ`. -/
theorem fixedRefEotValue_eq_eotValue {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i) (γ : ℝ) :
    fixedRefEotValue C R γ q p = eotValue (fixedRefShiftedCost C R γ) γ q p := by
  have hne := transportPolytope_nonempty hq hp
  have himg : fixedRefEotObjective C R γ '' Matrix.transportPolytope q p =
      eotObjective (fixedRefShiftedCost C R γ) γ '' Matrix.transportPolytope q p := by
    refine Set.image_congr fun P hP ↦ ?_
    exact fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hP).1
  have hb₁ : BddBelow (fixedRefEotObjective C R γ '' Matrix.transportPolytope q p) := by
    obtain ⟨P₀, _, hmin₀⟩ := exists_isMinOn_eotObjective hq hp (fixedRefShiftedCost C R γ) γ
    refine ⟨eotObjective (fixedRefShiftedCost C R γ) γ P₀, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rw [fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hP).1]
    exact isMinOn_iff.1 hmin₀ P hP
  have hb₂ : BddBelow (eotObjective (fixedRefShiftedCost C R γ) γ ''
      Matrix.transportPolytope q p) := by
    rwa [← himg]
  rw [fixedRefEotValue_def, eotValue_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image _) ?_
    rintro y hy
    rw [← himg] at hy
    exact csInf_le hb₁ hy
  · refine le_csInf (hne.image _) ?_
    rintro y hy
    rw [himg] at hy
    exact csInf_le hb₂ hy

/-- Entropic optimal coupling $\Pi_{\gamma, R}^{q, p} \in \Gamma(q, p)$ for a fixed positive
entropy reference $R \in \mathbb{R}_{++}^{m \times m}$. -/
noncomputable def fixedRefOptimalPlan (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  optimalPlan (fixedRefShiftedCost C R γ) γ q p

lemma fixedRefOptimalPlan_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) :
    fixedRefOptimalPlan C R γ q p = optimalPlan (fixedRefShiftedCost C R γ) γ q p :=
  (rfl)

/-- Semi-dual potential $\nu_{\gamma, R}^{q, p} \in \mathbb{R}^m$ for a fixed positive entropy
reference $R \in \mathbb{R}_{++}^{m \times m}$. -/
noncomputable def fixedRefSemiDualPotential (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : Fin m → ℝ :=
  semiDualPotential (fixedRefShiftedCost C R γ) γ q p

lemma fixedRefSemiDualPotential_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) :
    fixedRefSemiDualPotential C R γ q p =
      semiDualPotential (fixedRefShiftedCost C R γ) γ q p :=
  (rfl)

/-- Fixed-reference semi-dual log-partition function
$A_{\gamma, R, p}(u) = \gamma \sum_i p_i \log \sum_j R_{ji} \exp((u_j - C_{ji})/\gamma)$
(`appendix.tex:140`). -/
noncomputable def fixedRefLogPartitionA (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) : ℝ :=
  γ * ∑ i, p i * Real.log (∑ j, R j i * Real.exp ((u j - C j i) / γ))

lemma fixedRefLogPartitionA_def (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u : Fin m → ℝ) :
    fixedRefLogPartitionA C R γ p u =
      γ * ∑ i, p i * Real.log (∑ j, R j i * Real.exp ((u j - C j i) / γ)) :=
  (rfl)

/-- The fixed-reference optimal plan `fixedRefOptimalPlan C R γ q p` lies in $\Gamma(q, p)$. -/
theorem fixedRefOptimalPlan_mem_transportPolytope {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    fixedRefOptimalPlan C R γ q p ∈ Matrix.transportPolytope q p := by
  rw [fixedRefOptimalPlan_def]
  exact optimalPlan_mem_transportPolytope hq hp (fixedRefShiftedCost C R γ) γ

/-- The fixed-reference optimal plan `fixedRefOptimalPlan C R γ q p` minimizes
`fixedRefEotObjective C R γ` over $\Gamma(q, p)$. -/
theorem fixedRefOptimalPlan_isMinOn {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i) (γ : ℝ) :
    IsMinOn (fixedRefEotObjective C R γ) (Matrix.transportPolytope q p)
      (fixedRefOptimalPlan C R γ q p) := by
  refine isMinOn_iff.2 fun Q hQ ↦ ?_
  have hP := fixedRefOptimalPlan_mem_transportPolytope hq hp C R γ
  rw [fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hP).1,
    fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hQ).1,
    fixedRefOptimalPlan_def]
  exact isMinOn_iff.1 (optimalPlan_isMinOn hq hp (fixedRefShiftedCost C R γ) γ) Q hQ

/-- Uniqueness of the fixed-reference optimal coupling $\Pi_{\gamma, R}^{q, p}$ on $\Gamma(q, p)$
for $q, p \in \Delta_m$, $\gamma > 0$, and positive reference $R$. -/
theorem eq_fixedRefOptimalPlan_of_isMinOn {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {γ : ℝ} (hγ : 0 < γ) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P ∈ Matrix.transportPolytope q p)
    (hmin : IsMinOn (fixedRefEotObjective C R γ) (Matrix.transportPolytope q p) P) :
    P = fixedRefOptimalPlan C R γ q p := by
  rw [fixedRefOptimalPlan_def]
  refine eq_optimalPlan_of_isMinOn_simplex hq hp (fixedRefShiftedCost C R γ) hγ hP ?_
  refine isMinOn_iff.2 fun Q hQ ↦ ?_
  have hle := isMinOn_iff.1 hmin Q hQ
  rw [fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hP).1,
    fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hQ).1] at hle
  exact hle

/-- The fixed-reference EOT value $T_{\gamma, R}(q, p)$ equals `fixedRefEotObjective` at
`fixedRefOptimalPlan C R γ q p`. -/
theorem fixedRefEotValue_eq_fixedRefEotObjective_optimalPlan {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i) (γ : ℝ) :
    fixedRefEotValue C R γ q p =
      fixedRefEotObjective C R γ (fixedRefOptimalPlan C R γ q p) := by
  have hP := fixedRefOptimalPlan_mem_transportPolytope hq hp C R γ
  rw [fixedRefEotValue_eq_eotValue hq hp C R hR γ,
    fixedRefEotObjective_eq_eotObjective C R hR γ (Matrix.mem_transportPolytope.1 hP).1,
    fixedRefOptimalPlan_def]
  exact eotValue_eq_eotObjective_optimalPlan hq hp (fixedRefShiftedCost C R γ) γ

/-- For $\gamma > 0$ and positive reference $R$, the fixed-reference log-partition function
$A_{\gamma, R, p}(u)$ equals `logPartitionA (fixedRefShiftedCost C R γ) γ p u`. -/
theorem fixedRefLogPartitionA_eq_logPartitionA (C R : Matrix (Fin m) (Fin m) ℝ)
    (hR : ∀ j i, 0 < R j i) {γ : ℝ} (hγ : 0 < γ) (p u : Fin m → ℝ) :
    fixedRefLogPartitionA C R γ p u =
      logPartitionA (fixedRefShiftedCost C R γ) γ p u := by
  rw [fixedRefLogPartitionA_def, logPartitionA_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fixedRefShiftedCost_apply]
  have harg : (u j - (C j i - γ * Real.log (R j i))) / γ =
      (u j - C j i) / γ + Real.log (R j i) := by
    field_simp [hγ.ne']
    ring
  rw [harg, Real.exp_add, Real.exp_log (hR j i), mul_comm]

/-- Fixed-reference semi-dual supremum representation (`appendix.tex:140`): for
$q, p \in \Delta_m^\circ$, $\gamma > 0$, and positive reference $R$,
$T_{\gamma, R}(q, p) = \sup_{w \in \mathbb{R}^m} \{w^{\mathsf T} q - A_{\gamma, R, p}(w)\}
+ \gamma \sum_i p_i \log p_i - \gamma$. -/
theorem fixedRefEotValue_eq_sSup_semidual {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {γ : ℝ} (hγ : 0 < γ) :
    fixedRefEotValue C R γ q p =
      sSup (Set.range fun w : Fin m → ℝ ↦ vecDot w q - fixedRefLogPartitionA C R γ p w) +
        γ * ∑ i, p i * Real.log (p i) - γ := by
  have hq' := interiorSimplex_subset_simplex m hq
  have hp' := interiorSimplex_subset_simplex m hp
  rw [fixedRefEotValue_eq_eotValue hq' hp' C R hR γ,
    eotValue_eq_sSup_semidual hq hp (fixedRefShiftedCost C R γ) hγ]
  have hfun : (fun w : Fin m → ℝ ↦ vecDot w q - fixedRefLogPartitionA C R γ p w) =
      fun w : Fin m → ℝ ↦ vecDot w q - logPartitionA (fixedRefShiftedCost C R γ) γ p w := by
    ext w
    rw [fixedRefLogPartitionA_eq_logPartitionA C R hR hγ p w]
  rw [hfun]

/-- For $q, p \in \Delta_m$ and positive reference $R$, the fixed-reference tangent-centered
discrepancy reduces to the counting-reference discrepancy under `fixedRefShiftedCost`. -/
theorem fixedRefTcDivergence_eq_tcDivergence {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    (γ : ℝ) (ν : Fin m → ℝ) :
    fixedRefTcDivergence C R γ ν q p =
      tcDivergence (fixedRefShiftedCost C R γ) γ ν q p := by
  rw [fixedRefTcDivergence_def, tcDivergence_def, bregmanRemainder_def,
    fixedRefEotValue_eq_eotValue hq hp C R hR γ,
    fixedRefEotValue_eq_eotValue hp hp C R hR γ]

private lemma fixedRefShiftedCost_diag_scaling (C R : Matrix (Fin m) (Fin m) ℝ)
    (hR : ∀ j i, 0 < R j i) {r c : Fin m → ℝ} (hr : ∀ j, 0 < r j) (hc : ∀ i, 0 < c i)
    (γ : ℝ) :
    fixedRefShiftedCost C (Matrix.of fun j i ↦ r j * R j i * c i) γ =
      Matrix.of fun j i ↦
        fixedRefShiftedCost C R γ j i + (-γ * Real.log (r j)) + (-γ * Real.log (c i)) := by
  ext j i
  simp only [fixedRefShiftedCost_apply, Matrix.of_apply]
  rw [Real.log_mul (mul_pos (hr j) (hR j i)).ne' (hc i).ne',
    Real.log_mul (hr j).ne' (hR j i).ne']
  ring

/-- Positive diagonal rescaling $R'_{ji} = r_j R_{ji} c_i$ shifts the canonical fixed-reference
semi-dual potential $\nu_{\gamma, R}^{p, p}$ by $-\gamma \log r$ modulo
$\mathrm{span}\{\mathbf{1}\}$ (`prop:reference-invariance`). -/
theorem fixedRefSemiDualPotential_diag_scaling {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {r c : Fin m → ℝ} (hr : ∀ j, 0 < r j) (hc : ∀ i, 0 < c i) {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℝ, ∀ j,
      fixedRefSemiDualPotential C (Matrix.of fun j i ↦ r j * R j i * c i) γ p p j -
        (fixedRefSemiDualPotential C R γ p p j - γ * Real.log (r j)) = k := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  have : NeZero m := neZero_of_mem_simplex hp'
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
  set R' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ r j * R j i * c i
  set Ctilde : Matrix (Fin m) (Fin m) ℝ := fixedRefShiftedCost C R γ
  set Ctilde' : Matrix (Fin m) (Fin m) ℝ := fixedRefShiftedCost C R' γ
  set a : Fin m → ℝ := fun j ↦ -γ * Real.log (r j)
  set b : Fin m → ℝ := fun i ↦ -γ * Real.log (c i)
  have hCtilde' : Ctilde' = Matrix.of fun j i ↦ Ctilde j i + a j + b i :=
    fixedRefShiftedCost_diag_scaling C R hR hr hc γ
  have hP_eq : optimalPlan Ctilde' γ p p = optimalPlan Ctilde γ p p := by
    rw [hCtilde']
    exact optimalPlan_add_row_col_potentials hp' hp' Ctilde a b hγ
  set u' := fixedRefSemiDualPotential C R' γ p p
  set u := fixedRefSemiDualPotential C R γ p p
  refine ⟨u' i₀ - (u i₀ - γ * Real.log (r i₀)), fun j ↦ ?_⟩
  have h1 : optimalPlan Ctilde' γ p p j i₀ = p i₀ * condSoftmax Ctilde' γ u' j i₀ :=
    optimalPlan_eq_mul_condSoftmax hp hp Ctilde' hγ j i₀
  have h2 : optimalPlan Ctilde γ p p j i₀ = p i₀ * condSoftmax Ctilde γ u j i₀ :=
    optimalPlan_eq_mul_condSoftmax hp hp Ctilde hγ j i₀
  have h3 : optimalPlan Ctilde' γ p p i₀ i₀ = p i₀ * condSoftmax Ctilde' γ u' i₀ i₀ :=
    optimalPlan_eq_mul_condSoftmax hp hp Ctilde' hγ i₀ i₀
  have h4 : optimalPlan Ctilde γ p p i₀ i₀ = p i₀ * condSoftmax Ctilde γ u i₀ i₀ :=
    optimalPlan_eq_mul_condSoftmax hp hp Ctilde hγ i₀ i₀
  have hsoft_j : p i₀ * condSoftmax Ctilde' γ u' j i₀ = p i₀ * condSoftmax Ctilde γ u j i₀ := by
    rw [← h1, ← h2, hP_eq]
  have hsoft_i : p i₀ * condSoftmax Ctilde' γ u' i₀ i₀ = p i₀ * condSoftmax Ctilde γ u i₀ i₀ := by
    rw [← h3, ← h4, hP_eq]
  have hlog1 := congrArg Real.log hsoft_j
  have hlog2 := congrArg Real.log hsoft_i
  simp only [condSoftmax_def] at hlog1 hlog2
  have hden' : 0 < ∑ k, Real.exp ((u' k - Ctilde' k i₀) / γ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hden : 0 < ∑ k, Real.exp ((u k - Ctilde k i₀) / γ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  rw [Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden').ne',
    Real.log_div (Real.exp_pos _).ne' hden'.ne', Real.log_exp,
    Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden).ne',
    Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp] at hlog1 hlog2
  have hCji₀ : Ctilde' j i₀ = Ctilde j i₀ + a j + b i₀ := congrFun (congrFun hCtilde' j) i₀
  have hCi₀i₀ : Ctilde' i₀ i₀ = Ctilde i₀ i₀ + a i₀ + b i₀ := congrFun (congrFun hCtilde' i₀) i₀
  rw [hCji₀] at hlog1
  rw [hCi₀i₀] at hlog2
  have hmul1 := congrArg (γ * ·) hlog1
  have hmul2 := congrArg (γ * ·) hlog2
  field_simp [hγ.ne'] at hmul1 hmul2
  dsimp only [a] at hmul1 hmul2
  linarith

/-- Proposition `prop:reference-invariance`: positive diagonal rescaling
$R'_{ji} = r_j R_{ji} c_i$ leaves the canonical fixed-reference tangent-centered discrepancy
$D_{\gamma, R}^{\mathrm{TC}}(q \Vert p)$ invariant. -/
theorem prop_reference_invariance {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {r c : Fin m → ℝ} (hr : ∀ j, 0 < r j) (hc : ∀ i, 0 < c i)
    {γ : ℝ} (hγ : 0 < γ) :
    fixedRefTcDivergence C (Matrix.of fun j i ↦ r j * R j i * c i) γ
        (fixedRefSemiDualPotential C (Matrix.of fun j i ↦ r j * R j i * c i) γ p p) q p =
      fixedRefTcDivergence C R γ (fixedRefSemiDualPotential C R γ p p) q p := by
  set R' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i ↦ r j * R j i * c i
  have hR' : ∀ j i, 0 < R' j i := fun j i ↦ mul_pos (mul_pos (hr j) (hR j i)) (hc i)
  have hp' := interiorSimplex_subset_simplex m hp
  rw [fixedRefTcDivergence_eq_tcDivergence hq hp' C R' hR' γ _,
    fixedRefTcDivergence_eq_tcDivergence hq hp' C R hR γ _,
    fixedRefSemiDualPotential_def C R' γ p p,
    fixedRefSemiDualPotential_def C R γ p p,
    fixedRefShiftedCost_diag_scaling C R hR hr hc γ]
  exact tcDivergence_add_row_col_potentials hq hp (fixedRefShiftedCost C R γ)
    (fun j ↦ -γ * Real.log (r j)) (fun i ↦ -γ * Real.log (c i)) hγ

/-- Exact plan-KL identity for arbitrary fixed positive reference
$R \in \mathbb{R}_{++}^{m \times m}$ (`appendix.tex:140`): for every $q \in \Delta_m$,
$p \in \Delta_m^\circ$, and $\gamma > 0$,
$D_{\gamma, R}^{\mathrm{TC}}(q \Vert p) =
\gamma \mathrm{KL}(\Pi_{\gamma, R}^{q, p} \Vert \Pi_{\gamma, R}^{p, p})$. -/
theorem fixedRefTcDivergence_eq_planKL {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {γ : ℝ} (hγ : 0 < γ) :
    fixedRefTcDivergence C R γ (fixedRefSemiDualPotential C R γ p p) q p =
      γ * planKL (fixedRefOptimalPlan C R γ q p) (fixedRefOptimalPlan C R γ p p) := by
  have hp' := interiorSimplex_subset_simplex m hp
  rw [fixedRefTcDivergence_eq_tcDivergence hq hp' C R hR γ _,
    fixedRefSemiDualPotential_def, fixedRefOptimalPlan_def, fixedRefOptimalPlan_def]
  exact tcDivergence_eq_planKL hq hp (fixedRefShiftedCost C R γ) hγ

/-- Marginal KL and total-variation lower bounds for arbitrary fixed positive reference $R$
(`appendix.tex:140`): $D_{\gamma, R}^{\mathrm{TC}}(q \Vert p) \ge \gamma \mathrm{KL}(q \Vert p)$
and $D_{\gamma, R}^{\mathrm{TC}}(q \Vert p) \ge \frac{\gamma}{2} \|q - p\|_1^2$. -/
theorem fixedRefTcDivergence_ge_marginalKL_and_l1 {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C R : Matrix (Fin m) (Fin m) ℝ) (hR : ∀ j i, 0 < R j i)
    {γ : ℝ} (hγ : 0 < γ) :
    γ * marginalKL q p ≤
        fixedRefTcDivergence C R γ (fixedRefSemiDualPotential C R γ p p) q p ∧
      γ / 2 * l1Norm (q - p) ^ 2 ≤
        fixedRefTcDivergence C R γ (fixedRefSemiDualPotential C R γ p p) q p := by
  have hp' := interiorSimplex_subset_simplex m hp
  rw [fixedRefTcDivergence_eq_tcDivergence hq hp' C R hR γ _,
    fixedRefSemiDualPotential_def]
  obtain ⟨h1, h2⟩ := tcDivergence_ge_marginalKL_and_l1 hq hp (fixedRefShiftedCost C R γ) hγ
  exact ⟨h1, by linarith⟩

end FixedReferencePlanKL

end Papers.arxiv_2610_30144

end
