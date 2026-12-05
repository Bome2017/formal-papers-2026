module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Mazzoncini, Hugo Defienne, Romain
   Alléaume, Sylvain Gigan, "Reconfigurable Optical Platform for One-way Quantum Communication
   Complexity", arXiv:2607.27181, https://arxiv.org/abs/2607.27181. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27181.Defs
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_27181.BorellTIS
import Papers.arxiv_2607_27181.KamathMax
import Papers.arxiv_2607_27181.SphereChiSquare
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Vector in a Subspace (`VS`) Classical Protocol Upper Bounds (`arXiv:2607.27181`)

This module proves the classical one-way communication-complexity error bound and closed-form
sufficient communication cost for the Vector in a Subspace (`VS`) problem from
Mazzoncini–Defienne–Alléaume–Gigan (`arXiv:2607.27181`), strictly under standard Lean axioms.

## Main results

* `vs_classical_protocol_error_le` (Main text Theorem 2, `theo:VS_communication`,
  `main.tex:279-306`; Supplementary Material Theorem 1, `supp:theo:VS_communication`,
  `main.tex:979-1006`): for even `n ≥ 4`, `d ≥ 1`, and any `(x, H)` satisfying `VSPromise n x H`,
  `(vsProtocol n d).errorProb (VSRelation n) x H ≤ epsVS d n`.
* `vs_closed_form_sufficient_cost` (Supplementary Material Corollary 1, `supp:cor:VS_closed_form`,
  `main.tex:1239-1275`): for even `n ≥ 4`, `0 < ε < 1`, and
  `π (t_ε + √(A_{ε,n} B_{ε,n}))² ≤ d`, we have `epsVS d n ≤ ε` and hence
  `(vsProtocol n d).errorProb (VSRelation n) x H ≤ ε` for every valid `(x, H)`.
* `vs_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness on `n = 4`.
-/

public section

namespace Papers.arxiv_2607_27181

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set
open scoped NNReal Real RealInnerProductSpace

/-! ### Orthogonal Gaussian decomposition and distribution of the argmax vector -/

/-- Characteristic functional of a product measure factors over the two marginals. -/
private lemma charFunDual_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [SecondCountableTopology F]
    (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M : StrongDual ℝ (E × F)) :
    charFunDual (μ.prod ν) M =
      charFunDual μ (M.comp (ContinuousLinearMap.inl ℝ E F)) *
        charFunDual ν (M.comp (ContinuousLinearMap.inr ℝ E F)) := by
  rw [charFunDual_apply, charFunDual_apply, charFunDual_apply]
  have hsplit : ∀ p : E × F,
      Complex.exp ((M p : ℂ) * Complex.I) =
        Complex.exp ((M.comp (ContinuousLinearMap.inl ℝ E F) p.1 : ℂ) * Complex.I) *
          Complex.exp ((M.comp (ContinuousLinearMap.inr ℝ E F) p.2 : ℂ) * Complex.I) := fun p ↦ by
    have hM : M p = M (p.1, 0) + M (0, p.2) := by
      rw [← map_add]; congr 1; ext <;> simp
    rw [hM, Complex.ofReal_add, add_mul, Complex.exp_add]
    rfl
  simp_rw [hsplit]
  exact integral_prod_mul
    (fun x : E ↦ Complex.exp ((M.comp (ContinuousLinearMap.inl ℝ E F) x : ℂ) * Complex.I))
    (fun y : F ↦ Complex.exp ((M.comp (ContinuousLinearMap.inr ℝ E F) y : ℂ) * Complex.I))

/-- Orthogonal decomposition of `stdGaussian E` along a unit vector `x`: the scalar projection
`⟪·, x⟫` and orthogonal projection onto `(ℝ ∙ x)ᗮ` are independent with laws `N(0, 1)` and
`stdGaussian (ℝ ∙ x)ᗮ`. -/
private lemma stdGaussian_map_inner_prod_proj {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun v ↦ (⟪v, x⟫, (ℝ ∙ x)ᗮ.orthogonalProjectionOnto v)) =
      (gaussianReal 0 1).prod (stdGaussian (ℝ ∙ x)ᗮ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Eperp : Submodule ℝ E := (ℝ ∙ x)ᗮ
  let L : E →L[ℝ] ℝ × Eperp := (innerSL ℝ x).prod Eperp.orthogonalProjectionOnto
  have hL_eq : (fun v : E ↦ (⟪v, x⟫, Eperp.orthogonalProjectionOnto v)) = ⇑L := by
    ext v
    · simp only [L, ContinuousLinearMap.prod_apply, innerSL_apply_apply, real_inner_comm]
    · rfl
  rw [hL_eq]
  apply Measure.ext_of_charFunDual
  ext M
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_prod]
  set M1 : StrongDual ℝ ℝ := M.comp (ContinuousLinearMap.inl ℝ ℝ Eperp)
  set M2 : StrongDual ℝ Eperp := M.comp (ContinuousLinearMap.inr ℝ ℝ Eperp)
  have hcf1 : charFunDual (gaussianReal 0 1) M1 =
      Complex.exp (-((M1 1 : ℂ) ^ 2) / 2) := by
    rw [charFunDual_apply]
    have hM1 : ∀ r : ℝ, M1 r = r * M1 1 := fun r ↦ by
      have h := M1.map_smul r (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at h
      exact h
    have hcf : (∫ r : ℝ, Complex.exp ((M1 r : ℂ) * Complex.I) ∂gaussianReal 0 1) =
        charFun (gaussianReal 0 1) (M1 1) := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      dsimp only
      rw [hM1 r]
      simp [mul_comm]
    rw [hcf, charFun_gaussianReal]
    simp [neg_div]
  have hcf2 : charFunDual (stdGaussian Eperp) M2 =
      Complex.exp (-((‖M2‖ : ℂ) ^ 2) / 2) := by
    rw [charFunDual_stdGaussian]
  rw [hcf1, hcf2, ← Complex.exp_add]
  -- Compute `‖M.comp L‖ ^ 2 = (M1 1) ^ 2 + ‖M2‖ ^ 2` via Riesz representation.
  set w0 : Eperp := (InnerProductSpace.toDual ℝ Eperp).symm M2
  have hw0_norm : ‖w0‖ = ‖M2‖ := (InnerProductSpace.toDual ℝ Eperp).symm.norm_map M2
  have hML : M.comp L = innerSL ℝ ((M1 1) • x + (w0 : E)) := by
    ext v
    have hM_split : M (L v) = M1 (L v).1 + M2 (L v).2 := by
      change M (L v) = M ((L v).1, 0) + M (0, (L v).2)
      rw [← map_add]; congr 1; ext <;> simp
    have h1 : M1 (L v).1 = ⟪(M1 1) • x, v⟫ := by
      have hM1r : M1 ⟪x, v⟫ = ⟪x, v⟫ * M1 1 := by
        have h := M1.map_smul ⟪x, v⟫ (1 : ℝ)
        simp only [smul_eq_mul, mul_one] at h
        exact h
      change M1 ⟪x, v⟫ = ⟪(M1 1) • x, v⟫
      rw [hM1r, real_inner_smul_left, mul_comm]
    have h2 : M2 (L v).2 = ⟪(w0 : E), v⟫ := by
      change M2 (Eperp.orthogonalProjectionOnto v) = ⟪(w0 : E), v⟫
      have hdual :
          M2 (Eperp.orthogonalProjectionOnto v) = ⟪w0, Eperp.orthogonalProjectionOnto v⟫ := by
        rw [show M2 = InnerProductSpace.toDual ℝ Eperp w0 from
          ((InnerProductSpace.toDual ℝ Eperp).apply_symm_apply M2).symm]
        rfl
      have hproj : ⟪(w0 : E), (Eperp.orthogonalProjectionOnto v : E)⟫ = ⟪(w0 : E), v⟫ := by
        have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := Eperp) v
        have horth : ⟪(w0 : E), Eperpᗮ.starProjection v⟫ = 0 :=
          Submodule.inner_right_of_mem_orthogonal w0.2 (Eperpᗮ.orthogonalProjectionOnto v).2
        conv_rhs => rw [← hsum]
        rw [inner_add_right, horth, add_zero]
        rfl
      rw [hdual]
      exact hproj
    change M (L v) = ⟪(M1 1) • x + (w0 : E), v⟫
    rw [hM_split, h1, h2, inner_add_left]
  have hnorm_sq : ‖M.comp L‖ ^ 2 = (M1 1) ^ 2 + ‖M2‖ ^ 2 := by
    rw [hML, show ‖innerSL ℝ ((M1 1) • x + (w0 : E))‖ = ‖(M1 1) • x + (w0 : E)‖ from
      (InnerProductSpace.toDual ℝ E).norm_map _]
    have horth : ⟪(M1 1) • x, (w0 : E)⟫ = 0 := by
      rw [real_inner_smul_left,
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self x) w0.2,
        mul_zero]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hx, mul_one,
      sq_abs]
    change (M1 1) ^ 2 + ‖w0‖ ^ 2 = (M1 1) ^ 2 + ‖M2‖ ^ 2
    rw [hw0_norm]
  congr 1
  have hcast : ((‖M.comp L‖ : ℂ) ^ 2) = (M1 1 : ℂ) ^ 2 + (‖M2‖ : ℂ) ^ 2 := by
    exact_mod_cast hnorm_sq
  rw [hcast]
  ring

/-- Orthogonal decomposition of `vsGaussianVecMeasure n = N(0, (1/n) I_n)` along a unit vector
`x`. -/
private lemma vsGaussianVecMeasure_map_inner_prod_proj {n : ℕ} (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    (vsGaussianVecMeasure n).map
        (fun v ↦ (⟪v, x⟫, (ℝ ∙ x)ᗮ.orthogonalProjectionOnto v)) =
      (gaussianReal 0 ⟨(n : ℝ)⁻¹, by positivity⟩).prod
        ((stdGaussian (ℝ ∙ x)ᗮ).map fun w : (ℝ ∙ x)ᗮ ↦ (Real.sqrt (n : ℝ))⁻¹ • w) := by
  set σ := (Real.sqrt (n : ℝ))⁻¹
  have hdecomp := stdGaussian_map_inner_prod_proj hx
  rw [vsGaussianVecMeasure_eq_map_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun v : EuclideanSpace ℝ (Fin n) ↦
        (⟪v, x⟫, (ℝ ∙ x)ᗮ.orthogonalProjectionOnto v)) ∘ fun v ↦ σ • v) =
      (Prod.map (fun r : ℝ ↦ σ * r) (fun w : (ℝ ∙ x)ᗮ ↦ σ • w)) ∘
        fun v ↦ (⟪v, x⟫, (ℝ ∙ x)ᗮ.orthogonalProjectionOnto v) := by
    ext v
    · simp [real_inner_smul_left]
    · simp [map_smul]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hdecomp,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  congr 1
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp only [σ, mul_one, NNReal.coe_mk]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rfl

/-- Under `stdGaussian E`, the squared Euclidean norm follows `chiSquaredMeasure (finrank ℝ E)`. -/
private lemma stdGaussian_map_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).map (fun w : E ↦ ‖w‖ ^ 2) = chiSquaredMeasure (Module.finrank ℝ E) := by
  set b := stdOrthonormalBasis ℝ E
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop)]
  have hnorm : ((fun w : E ↦ ‖w‖ ^ 2) ∘ fun c : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, c i • b i) =
      fun c ↦ ∑ i : Fin (Module.finrank ℝ E), c i ^ 2 := by
    ext c
    simp only [Function.comp_apply]
    have hrepr : b.repr (∑ i, c i • b i) = WithLp.toLp 2 c := by
      ext j
      simp [Pi.single_apply]
    rw [← b.repr.norm_map, hrepr, EuclideanSpace.real_norm_sq_eq]
  rw [hnorm, TauCeti.Probability.map_sum_sq_pi_gaussianReal 1]
  simp

/-- Helper: `sphereDirection e (σ • w) = sphereDirection e w` for any `σ > 0` and any `w : E`. -/
private lemma sphereDirection_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Metric.sphere (0 : E) 1) {σ : ℝ} (hσ : 0 < σ) (w : E) :
    sphereDirection e (σ • w) = sphereDirection e w := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_eq : w = ‖w‖ • (sphereDirection e w : E) := (norm_smul_sphereDirection e w).symm
    conv_lhs => rw [hw_eq, smul_smul]
    exact sphereDirection_smul_of_pos e (mul_pos hσ hpos) (sphereDirection e w)

/-! ### Main text Theorem 2 / Supplementary Theorem 1 -/

/-- Core case of Theorem 2 when `x ∈ H` (the case `x ∈ Hᗮ` reduces symmetrically by swapping
`H` and `Hᗮ`). -/
private lemma vs_error_le_of_mem {n d : ℕ} (hn4 : 4 ≤ n) (heven : Even n) (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin n)} {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hx : ‖x‖ = 1) (hHdim : Module.finrank ℝ H = n / 2) (hxH : x ∈ H) :
    (vsPublicMeasure n d).real
        {z | ‖H.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2 ≤
          ‖Hᗮ.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2} ≤
      epsVS d n := by
  let E := EuclideanSpace ℝ (Fin n)
  let Eperp : Submodule ℝ E := (ℝ ∙ x)ᗮ
  set k := 2 ^ d
  have hk_pos : 0 < k := Nat.two_pow_pos d
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  set σ : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hσ_sq : σ ^ 2 = (n : ℝ)⁻¹ := by
    dsimp only [σ]; rw [inv_pow, Real.sq_sqrt hn_pos.le]
  set P := vsPublicMeasure n d
  let v_n : ℝ≥0 := ⟨(n : ℝ)⁻¹, by positivity⟩
  set νX : Measure ℝ := gaussianReal 0 v_n
  set νW : Measure Eperp := (stdGaussian Eperp).map fun w : Eperp ↦ σ • w
  have : IsProbabilityMeasure νX := by dsimp only [νX]; infer_instance
  have : IsProbabilityMeasure νW :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  -- Decompose every `z : Fin k → E` into `(X_1..X_k)` and `(W_1..W_k)`.
  let X : Fin k → (Fin k → E) → ℝ := fun j z ↦ ⟪z j, x⟫
  let W : Fin k → (Fin k → E) → Eperp := fun j z ↦ Eperp.orthogonalProjectionOnto (z j)
  let Xall : (Fin k → E) → (Fin k → ℝ) := fun z j ↦ X j z
  let Wall : (Fin k → E) → (Fin k → Eperp) := fun z j ↦ W j z
  let jhat : (Fin k → E) → Fin k := fun z ↦ argmaxFin hk_pos (Xall z)
  let Y : (Fin k → E) → ℝ := fun z ↦ Finset.univ.sup' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ (Xall z)
  let Wsel : (Fin k → E) → Eperp := fun z ↦ W (jhat z) z
  have hXall_meas : Measurable Xall :=
    Measurable.of_eval fun j ↦ (continuous_id.inner continuous_const).measurable.comp
      (measurable_pi_apply j)
  have hWall_meas : Measurable Wall :=
    Measurable.of_eval fun j ↦ Eperp.orthogonalProjectionOnto.continuous.measurable.comp
      (measurable_pi_apply j)
  have hjhat_meas : Measurable jhat := (measurable_argmaxFin hk_pos).comp hXall_meas
  -- Joint law of `(Xall, Wall)` is `(Measure.pi νX).prod (Measure.pi νW)`.
  have hjoint : P.map (fun z ↦ (Xall z, Wall z)) =
      (Measure.pi fun _ : Fin k ↦ νX).prod (Measure.pi fun _ : Fin k ↦ νW) := by
    have hstep1 : P.map (fun z j ↦ (X j z, W j z)) = Measure.pi fun _ : Fin k ↦ νX.prod νW := by
      have h := vsPublicMeasure_map_pi (n := n) (d := d)
        (f := fun (_ : Fin k) (v : E) ↦ (⟪v, x⟫, Eperp.orthogonalProjectionOnto v))
        (fun _ ↦ by fun_prop)
      change (vsPublicMeasure n d).map (fun z j ↦ (⟪z j, x⟫,
        Eperp.orthogonalProjectionOnto (z j))) = _
      rw [h]
      congr 1
      funext _
      exact vsGaussianVecMeasure_map_inner_prod_proj (by omega) hx
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ Eperp (Fin k)
      (fun _ ↦ νX) (fun _ ↦ νW)
    have hcomp : (fun z : Fin k → E ↦ (Xall z, Wall z)) =
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ Eperp (Fin k)) ∘
          fun z j ↦ (X j z, W j z) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), hstep1, hmp.map_eq]
  -- Marginal law of `Xall` -> `X` is i.i.d. `N(0, σ²)`.
  have hXall_law : P.map Xall = Measure.pi fun _ : Fin k ↦ νX := by
    have h : P.map Xall = (P.map fun z ↦ (Xall z, Wall z)).map Prod.fst := by
      rw [Measure.map_map measurable_fst (hXall_meas.prodMk hWall_meas)]; rfl
    rw [h, hjoint, Measure.map_fst_prod, measure_univ, one_smul]
  have hX_law : ∀ j : Fin k, HasLaw (X j) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := fun j ↦ by
    have heq_nn : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = ⟨(n : ℝ)⁻¹, by positivity⟩ :=
      NNReal.eq hσ_sq
    refine ⟨(continuous_id.inner continuous_const).measurable.comp
      (measurable_pi_apply j) |>.aemeasurable, ?_⟩
    have h1 : P.map (X j) = (P.map Xall).map (fun f : Fin k → ℝ ↦ f j) := by
      rw [Measure.map_map (measurable_pi_apply j) hXall_meas]; rfl
    rw [h1, hXall_law, heq_nn]
    simpa [measure_univ] using Measure.pi_map_eval (fun _ : Fin k ↦ νX) j
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hX_law j).aemeasurable)]
    change P.map Xall = Measure.pi fun j ↦ P.map (X j)
    rw [hXall_law]
    congr 1
    funext j
    have heq_nn : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = ⟨(n : ℝ)⁻¹, by positivity⟩ :=
      NNReal.eq hσ_sq
    rw [(hX_law j).map_eq, heq_nn]
  -- Marginal law of selected orthogonal component `Wsel` is `νW`.
  have hWsel_meas : Measurable Wsel := by
    have heq : Wsel = fun z ↦ ∑ j : Fin k, if jhat z = j then W j z else 0 := by
      ext z; simp [Wsel]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Measurable.ite (hjhat_meas (measurableSet_singleton j))
      (Eperp.orthogonalProjectionOnto.continuous.measurable.comp (measurable_pi_apply j))
      measurable_const
  have hWsel_law : HasLaw Wsel νW P := by
    refine ⟨hWsel_meas.aemeasurable, ?_⟩
    ext S hS
    rw [Measure.map_apply hWsel_meas hS]
    have hpart : Wsel ⁻¹' S = ⋃ j ∈ (Finset.univ : Finset (Fin k)),
        ({z | jhat z = j} ∩ {z | W j z ∈ S}) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Wsel]
      exact ⟨fun h ↦ ⟨jhat z, rfl, h⟩, fun ⟨j, hj, hS'⟩ ↦ hj ▸ hS'⟩
    have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun j ↦ {z : Fin k → E | jhat z = j} ∩ {z | W j z ∈ S}) := by
      intro i _ j _ hij
      refine Set.disjoint_left.mpr fun z hzi hzj ↦ hij (hzi.1.symm.trans hzj.1)
    have hmeas_piece : ∀ j : Fin k,
        MeasurableSet ({z : Fin k → E | jhat z = j} ∩ {z | W j z ∈ S}) := fun j ↦
      (hjhat_meas (measurableSet_singleton j)).inter
        ((Eperp.orthogonalProjectionOnto.continuous.measurable.comp (measurable_pi_apply j)) hS)
    rw [hpart, measure_biUnion_finset hdisj (fun j _ ↦ hmeas_piece j)]
    -- Independence of `jhat` and `W j` for each `j` via `hjoint`.
    have hpiece : ∀ j : Fin k,
        P ({z | jhat z = j} ∩ {z | W j z ∈ S}) = P {z | jhat z = j} * νW S := fun j ↦ by
      set A : Set (Fin k → ℝ) := {f | argmaxFin hk_pos f = j}
      set B : Set (Fin k → Eperp) := {g | g j ∈ S}
      have hA : MeasurableSet A := (measurable_argmaxFin hk_pos) (measurableSet_singleton j)
      have hB : MeasurableSet B := (measurable_pi_apply j) hS
      have hpre : ({z : Fin k → E | jhat z = j} ∩ {z | W j z ∈ S}) =
          (fun z ↦ (Xall z, Wall z)) ⁻¹' (A ×ˢ B) := by ext z; rfl
      rw [hpre, ← Measure.map_apply (hXall_meas.prodMk hWall_meas) (hA.prod hB),
        hjoint, Measure.prod_prod]
      have hPA : (Measure.pi fun _ : Fin k ↦ νX) A = P {z | jhat z = j} := by
        rw [← hXall_law, Measure.map_apply hXall_meas hA]; rfl
      have hPB : (Measure.pi fun _ : Fin k ↦ νW) B = νW S := by
        have h1 : (Measure.pi fun _ : Fin k ↦ νW) B =
            ((Measure.pi fun _ : Fin k ↦ νW).map fun g ↦ g j) S :=
          (Measure.map_apply (measurable_pi_apply j) hS).symm
        rw [h1]
        have heval : (Measure.pi fun _ : Fin k ↦ νW).map (fun g ↦ g j) = νW := by
          simpa [measure_univ] using Measure.pi_map_eval (fun _ : Fin k ↦ νW) j
        rw [heval]
      rw [hPA, hPB]
    rw [Finset.sum_congr rfl (fun j _ ↦ hpiece j), ← Finset.sum_mul]
    have hsum1 : ∑ j : Fin k, P {z | jhat z = j} = 1 := by
      have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin k)), {z : Fin k → E | jhat z = j}) =
          Set.univ := by
        ext z
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq,
          Set.mem_univ, iff_true]
        exact ⟨jhat z, rfl⟩
      have hdisj' : PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
          (fun j ↦ {z : Fin k → E | jhat z = j}) := fun i _ j _ hij ↦
        Set.disjoint_left.mpr fun z h1 h2 ↦ hij (h1.symm.trans h2)
      rw [← measure_biUnion_finset hdisj' (fun j _ ↦ hjhat_meas (measurableSet_singleton j)),
        hunion, measure_univ]
    rw [hsum1, one_mul]
  -- Dimensions of `Eperp = (ℝ ∙ x)ᗮ` and `F = Hᗮ ∩ Eperp`.
  have hx_ne : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; norm_num at hx
  have hEperp_dim : Module.finrank ℝ Eperp = n - 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hx_ne,
      finrank_euclideanSpace_fin]
  have hEperp_gt2 : 2 < Module.finrank ℝ Eperp := by omega
  have hHperp_dim : Module.finrank ℝ Hᗮ = n / 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal H
    rw [finrank_euclideanSpace_fin, hHdim] at hadd
    obtain ⟨m, hm⟩ := heven
    omega
  have hHperp_le : Hᗮ ≤ Eperp := by
    intro u hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact Submodule.inner_left_of_mem_orthogonal hxH hu
  let F : Submodule ℝ Eperp := Hᗮ.comap Eperp.subtype
  have hF_dim : Module.finrank ℝ F = n / 2 := by
    have hmap : F.map Eperp.subtype = Hᗮ := by
      ext u
      simp only [F, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv, fun hu ↦ ⟨⟨u, hHperp_le hu⟩, hu, rfl⟩⟩
    rw [← hHperp_dim, ← hmap]
    exact (Submodule.equivMapOfInjective Eperp.subtype Subtype.val_injective F).finrank_eq
  -- Polar decomposition of `Wsel`: direction `ν ~ Unif(S(Eperp))` and `n * ‖Wsel‖² ~ χ²(n - 1)`.
  have hEperp_nt : Nontrivial Eperp :=
    Module.nontrivial_of_finrank_pos (lt_trans (by norm_num : 0 < 2) hEperp_gt2)
  obtain ⟨u0, hu0⟩ := exists_ne (0 : Eperp)
  let e0 : Metric.sphere (0 : Eperp) 1 :=
    ⟨‖u0‖⁻¹ • u0, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]⟩
  let ν : (Fin k → E) → Metric.sphere (0 : Eperp) 1 := fun z ↦ sphereDirection e0 (Wsel z)
  let r : (Fin k → E) → ℝ := fun z ↦ ‖Wsel z‖
  have hν_law : HasLaw ν (uniformSphereMeasure Eperp) P := by
    have hsd_meas : Measurable (sphereDirection e0) := measurable_sphereDirection e0
    refine ⟨hsd_meas.comp hWsel_meas |>.aemeasurable, ?_⟩
    have h1 : P.map ν = (P.map Wsel).map (sphereDirection e0) := by
      rw [Measure.map_map hsd_meas hWsel_meas]; rfl
    rw [h1, hWsel_law.map_eq]
    dsimp only [νW]
    rw [Measure.map_map hsd_meas (by fun_prop)]
    have hinv : (sphereDirection e0 ∘ fun w : Eperp ↦ σ • w) = sphereDirection e0 := by
      funext w; exact sphereDirection_smul_pos e0 hσ_pos w
    rw [hinv, stdGaussian_map_sphereDirection e0]
  have hU_law : HasLaw (fun z ↦ (n : ℝ) * r z ^ 2) (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)) P := by
    refine ⟨(measurable_const.mul ((measurable_norm.comp hWsel_meas).pow_const 2)).aemeasurable, ?_⟩
    have h1 : P.map (fun z ↦ (n : ℝ) * r z ^ 2) =
        (P.map Wsel).map (fun w : Eperp ↦ (n : ℝ) * ‖w‖ ^ 2) := by
      rw [Measure.map_map (by fun_prop) hWsel_meas]; rfl
    rw [h1, hWsel_law.map_eq]
    dsimp only [νW]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hsimp : ((fun w : Eperp ↦ (n : ℝ) * ‖w‖ ^ 2) ∘ fun w : Eperp ↦ σ • w) =
        fun w : Eperp ↦ ‖w‖ ^ 2 := by
      ext w
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos, mul_pow,
        hσ_sq]
      field_simp [hn_pos.ne']
    rw [hsimp, stdGaussian_map_norm_sq, hEperp_dim]
  -- Pointwise decomposition of `z^(jhat)` and its projections onto `H` and `Hᗮ`.
  have hproj_F : ∀ w : Eperp, ‖Hᗮ.starProjection (w : E)‖ = ‖F.starProjection w‖ := fun w ↦ by
    have heq : Hᗮ.starProjection (w : E) = ((F.starProjection w : Eperp) : E) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
      · exact (F.orthogonalProjectionOnto w).2
      · intro u hu
        have hu' : (⟨u, hHperp_le hu⟩ : Eperp) ∈ F := hu
        have horth := Submodule.inner_left_of_mem_orthogonal hu'
          (Submodule.sub_starProjection_mem_orthogonal w)
        exact horth
    rw [heq]
    rfl
  have hdecomp_z : ∀ z : Fin k → E,
      z (jhat z) = Y z • x + r z • ((ν z : Eperp) : E) := fun z ↦ by
    have h1 : (ℝ ∙ x).starProjection (z (jhat z)) + Eperp.starProjection (z (jhat z)) =
        z (jhat z) := Submodule.starProjection_add_starProjection_orthogonal (z (jhat z))
    have hspan : (ℝ ∙ x).starProjection (z (jhat z)) = Y z • x := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)) ?_
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨a, rfl⟩
      have hY : Y z = ⟪z (jhat z), x⟫ :=
        (apply_argmaxFin_eq_sup' hk_pos (Xall z)).symm
      rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hx, one_pow, mul_one, hY, sub_self, mul_zero]
    have hW_eq : Eperp.starProjection (z (jhat z)) = r z • ((ν z : Eperp) : E) := by
      have h2 := norm_smul_sphereDirection e0 (Wsel z)
      have h3 : Eperp.starProjection (z (jhat z)) = (Wsel z : E) :=
        (Submodule.coe_orthogonalProjectionOnto_apply Eperp (z (jhat z))).symm
      rw [h3, ← h2]
      rfl
    rw [← h1, hspan, hW_eq]
  have hnorm_H_Hperp : ∀ z : Fin k → E,
      ‖Hᗮ.starProjection (z (jhat z))‖ ^ 2 = r z ^ 2 * ‖F.starProjection (ν z : Eperp)‖ ^ 2 ∧
      ‖H.starProjection (z (jhat z))‖ ^ 2 =
        Y z ^ 2 + r z ^ 2 * (1 - ‖F.starProjection (ν z : Eperp)‖ ^ 2) := by
    intro z
    have hdec := hdecomp_z z
    have hHpx : Hᗮ.starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (K := Hᗮ)).mpr
        (Submodule.le_orthogonal_orthogonal H hxH)
    have hHp : Hᗮ.starProjection (z (jhat z)) = r z • Hᗮ.starProjection ((ν z : Eperp) : E) := by
      rw [hdec, map_add, map_smul, map_smul, hHpx, smul_zero, zero_add]
    have hq_eq : ‖Hᗮ.starProjection (z (jhat z))‖ ^ 2 =
        r z ^ 2 * ‖F.starProjection (ν z : Eperp)‖ ^ 2 := by
      rw [hHp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow,
        hproj_F (ν z : Eperp)]
    have hpyth_H : ‖H.starProjection (z (jhat z))‖ ^ 2 + ‖Hᗮ.starProjection (z (jhat z))‖ ^ 2 =
        ‖z (jhat z)‖ ^ 2 := by
      have horth : ⟪H.starProjection (z (jhat z)), Hᗮ.starProjection (z (jhat z))⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (H.orthogonalProjectionOnto _).2
          (Hᗮ.orthogonalProjectionOnto _).2
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := H) (z (jhat z))
      have hsq := norm_add_sq_real (H.starProjection (z (jhat z))) (Hᗮ.starProjection (z (jhat z)))
      rw [hsum, horth, mul_zero, add_zero] at hsq
      linarith
    have hpyth_z : ‖z (jhat z)‖ ^ 2 = Y z ^ 2 + r z ^ 2 := by
      have horth : ⟪Y z • x, r z • ((ν z : Eperp) : E)⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right,
          Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self x) (ν z).1.2,
          mul_zero, mul_zero]
      have hsq := norm_add_sq_real (Y z • x) (r z • ((ν z : Eperp) : E))
      have hν_norm : ‖((ν z : Eperp) : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (ν z).2
      rw [← hdec, horth, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, hx, mul_one, hν_norm, mul_one, sq_abs, sq_abs] at hsq
      exact hsq
    exact ⟨hq_eq, by linarith⟩
  -- Apply `le_epsVS` and prove the union bound for arbitrary `0 < t < √(d/π)` and `u > 0`.
  refine le_epsVS hd fun t u ht0 ht1 hu ↦ ?_
  set E1 : Set (Fin k → E) := {z | Y z < (Real.sqrt ((d : ℝ) / Real.pi) - t) / Real.sqrt (n : ℝ)}
  set E2 : Set (Fin k → E) :=
    {z | u / Real.sqrt ((n : ℝ) - 1) ≤
      |‖F.starProjection (ν z : Eperp)‖ ^ 2 - (n / 2 : ℕ) / ((n : ℝ) - 1)|}
  set E3 : Set (Fin k → E) := {z | vsThreshold n d t u ≤ r z ^ 2}
  -- Bound 1: Kamath + Borell–TIS gives `P.real E1 ≤ exp (-t² / 2)`.
  have hE1 : P.real E1 ≤ Real.exp (-(t ^ 2) / 2) := by
    have hkam := kamath_expectation_max_gaussian hk_pos hσ_pos.le hX_indep hX_law
    have hEY_ge : Real.sqrt ((d : ℝ) / Real.pi) / Real.sqrt (n : ℝ) ≤ ∫ z, Y z ∂P := by
      have hlogk : Real.log (k : ℝ) = (d : ℝ) * Real.log 2 := by
        dsimp only [k]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have heq : (1 / Real.sqrt (Real.pi * Real.log 2)) * σ * Real.sqrt (Real.log (k : ℝ)) =
          Real.sqrt ((d : ℝ) / Real.pi) / Real.sqrt (n : ℝ) := by
        rw [hlogk, Real.sqrt_mul hpi_pos.le, Real.sqrt_mul (Nat.cast_nonneg d),
          Real.sqrt_div (Nat.cast_nonneg d)]
        dsimp only [σ]
        field_simp [(Real.sqrt_pos.mpr hlog2_pos).ne', (Real.sqrt_pos.mpr hpi_pos).ne',
          (Real.sqrt_pos.mpr hn_pos).ne']
      linarith
    have hbt := borell_tis_max_gaussian hk_pos hσ_pos hX_indep hX_law
      (t := t / Real.sqrt (n : ℝ)) (div_pos ht0 (Real.sqrt_pos.mpr hn_pos))
    have hsub : E1 ⊆ {z | Y z - ∫ z', Y z' ∂P < -(t / Real.sqrt (n : ℝ))} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, E1] at hz ⊢
      have hdiv : (Real.sqrt ((d : ℝ) / Real.pi) - t) / Real.sqrt (n : ℝ) =
          Real.sqrt ((d : ℝ) / Real.pi) / Real.sqrt (n : ℝ) - t / Real.sqrt (n : ℝ) := sub_div _ _ _
      linarith
    refine le_trans (measureReal_mono hsub) (le_trans hbt (le_of_eq ?_))
    congr 1
    rw [hσ_sq, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  -- Bound 2: Lévy's lemma on `Eperp` gives `P.real E2 ≤ 2 exp (-u² / 2)`.
  have hE2 : P.real E2 ≤ 2 * Real.exp (-(u ^ 2) / 2) := by
    have hlevy := levy_subspace_projection hEperp_gt2 hν_law F hu
    have hcast_n1 : ((Module.finrank ℝ Eperp : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [hEperp_dim, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcast_F : ((Module.finrank ℝ F : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) := by rw [hF_dim]
    rw [hcast_n1, hcast_F] at hlevy
    exact hlevy
  -- Bound 3: Laurent–Massart chi-square tail gives `P.real E3 ≤ exp (-vsXParam n d t u)`.
  have hE3 : P.real E3 ≤ Real.exp (-(vsXParam n d t u)) := by
    by_cases hne : (vsAdmissibleSet n d t u).Nonempty
    · have hmem := vsXParam_mem_of_nonempty (by omega : 1 ≤ n) hne
      set xtu := vsXParam n d t u
      rcases eq_or_lt_of_le hmem.1 with h0 | hpos
      · rw [← h0, neg_zero, Real.exp_zero]
        exact measureReal_le_one
      · have hchi := chi_square_upper_tail (D := ((n - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) hU_law hpos
        have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast_n1] at hchi
        refine le_trans (measureReal_mono ?_) hchi
        intro z hz
        have hz' : vsThreshold n d t u ≤ r z ^ 2 := hz
        have hle_T : ((n : ℝ) - 1 + 2 * Real.sqrt (((n : ℝ) - 1) * xtu) + 2 * xtu) / (n : ℝ) ≤
            r z ^ 2 := le_trans hmem.2 hz'
        have hmul := (div_le_iff₀ hn_pos).mp hle_T
        rw [mul_comm (r z ^ 2) (n : ℝ)] at hmul
        change 2 * Real.sqrt (((n : ℝ) - 1) * xtu) + 2 * xtu ≤ (n : ℝ) * r z ^ 2 - ((n : ℝ) - 1)
        linarith
    · rw [vsXParam_of_empty hne, neg_zero, Real.exp_zero]
      exact measureReal_le_one
  -- Show the error event is contained in `E1 ∪ E2 ∪ E3`.
  have hcover : {z | ‖H.starProjection (z (jhat z))‖ ^ 2 ≤ ‖Hᗮ.starProjection (z (jhat z))‖ ^ 2} ⊆
      E1 ∪ (E2 ∪ E3) := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_le, E1, E2, E3] at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have hdiff_pos : 0 < Real.sqrt ((d : ℝ) / Real.pi) - t := sub_pos.mpr ht1
    have hy_sq : (Real.sqrt ((d : ℝ) / Real.pi) - t) ^ 2 / (n : ℝ) ≤ Y z ^ 2 := by
      have hsq : ((Real.sqrt ((d : ℝ) / Real.pi) - t) / Real.sqrt (n : ℝ)) ^ 2 ≤ Y z ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hdiff_pos.le (Real.sqrt_nonneg _)) h1 2
      rwa [div_pow, Real.sq_sqrt hn_pos.le] at hsq
    have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      obtain ⟨k', hk'⟩ := heven
      have : n / 2 = k' := by omega
      rw [this, hk', Nat.cast_add]; ring
    set q := ‖F.starProjection (ν z : Eperp)‖ ^ 2
    have hq_le : q ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) + u / Real.sqrt ((n : ℝ) - 1) := by
      have habs := (abs_lt.mp h2).2
      rw [hhalf, div_div] at habs
      linarith
    have h2q1 : 2 * q - 1 ≤ 1 / ((n : ℝ) - 1) + 2 * u / Real.sqrt ((n : ℝ) - 1) := by
      have hident : 2 * ((n : ℝ) / (2 * ((n : ℝ) - 1))) - 1 = 1 / ((n : ℝ) - 1) := by
        field_simp [hn1_pos.ne']; ring
      have h2u : 2 * (u / Real.sqrt ((n : ℝ) - 1)) = 2 * u / Real.sqrt ((n : ℝ) - 1) := by ring
      linarith
    have hden_pos : 0 < 1 / ((n : ℝ) - 1) + 2 * u / Real.sqrt ((n : ℝ) - 1) := by positivity
    have hT_eq : vsThreshold n d t u =
        ((Real.sqrt ((d : ℝ) / Real.pi) - t) ^ 2 / (n : ℝ)) /
          (1 / ((n : ℝ) - 1) + 2 * u / Real.sqrt ((n : ℝ) - 1)) :=
      vsThreshold_eq_div_inv (by omega) t u
    rw [hT_eq, lt_div_iff₀ hden_pos] at h3
    have hprod_lt : r z ^ 2 * (2 * q - 1) < Y z ^ 2 := by
      have hmul_le : r z ^ 2 * (2 * q - 1) ≤
          r z ^ 2 * (1 / ((n : ℝ) - 1) + 2 * u / Real.sqrt ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h2q1 (sq_nonneg _)
      linarith
    have hnorms := hnorm_H_Hperp z
    simp only [Set.mem_ofPred_eq] at hz
    linarith
  have hunion : P.real (E1 ∪ (E2 ∪ E3)) ≤ P.real E1 + P.real E2 + P.real E3 := by
    have h1 := measureReal_union_le (μ := P) E1 (E2 ∪ E3)
    have h2 := measureReal_union_le (μ := P) E2 E3
    linarith
  calc P.real {z | ‖H.starProjection (z (jhat z))‖ ^ 2 ≤ ‖Hᗮ.starProjection (z (jhat z))‖ ^ 2}
        ≤ P.real (E1 ∪ (E2 ∪ E3)) := measureReal_mono hcover
       _ ≤ P.real E1 + P.real E2 + P.real E3 := hunion
       _ ≤ vsObjective d n t u := by rw [vsObjective_apply]; linarith

/-- **Classical one-way communication complexity bound for Vector in a Subspace (`VS`)**
(Main text Theorem 2, `theo:VS_communication`, `main.tex:279-306`; Supplementary Material
Theorem 1, `supp:theo:VS_communication`, `main.tex:979-1006`).

For even `n ≥ 4`, communication cost `d ≥ 1`, and any valid `VS` instance `(x, H)` satisfying
`VSPromise n x H`, the explicit `d`-bit one-way public-coin protocol `vsProtocol n d` errs with
probability at most `epsVS d n`. -/
theorem vs_classical_protocol_error_le {n d : ℕ} (hn4 : 4 ≤ n) (heven : Even n) (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin n)} {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hvalid : VSPromise n x H) :
    (vsProtocol n d).errorProb (VSRelation n) x H ≤ epsVS d n := by
  rcases hvalid with ⟨hx, hHdim, hxH | hxHp⟩
  · -- Case `x ∈ H`: `VSRelation n x H b` holds iff `b = false`.
    have hsub : {z : Fin (2 ^ d) → EuclideanSpace ℝ (Fin n) |
        ¬ VSRelation n x H ((vsProtocol n d).run z x H)} ⊆
        {z | ‖H.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2 ≤
          ‖Hᗮ.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, vsRelation_iff_of_mem hx hxH, vsProtocol_run,
        decide_eq_false_iff_not, not_lt, not_le] at hz ⊢
      exact hz.le
    refine le_trans ((vsProtocol n d).errorProb_le_measureReal_of_subset hsub) ?_
    rw [vsProtocol_coinMeasure]
    exact vs_error_le_of_mem hn4 heven hd hx hHdim hxH
  · -- Case `x ∈ Hᗮ`: apply `vs_error_le_of_mem` to `Hᗮ` using `Hᗮᗮ = H`.
    have hHp_dim : Module.finrank ℝ Hᗮ = n / 2 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal H
      rw [finrank_euclideanSpace_fin, hHdim] at hadd
      obtain ⟨m, hm⟩ := heven
      omega
    have hsub : {z : Fin (2 ^ d) → EuclideanSpace ℝ (Fin n) |
        ¬ VSRelation n x H ((vsProtocol n d).run z x H)} ⊆
        {z | ‖Hᗮ.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2 ≤
          ‖Hᗮᗮ.starProjection (z (argmaxFin (Nat.two_pow_pos d) fun j ↦ ⟪z j, x⟫))‖ ^ 2} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, vsRelation_iff_of_mem_orthogonal hx hxHp, vsProtocol_run,
        decide_eq_true_eq, not_lt, Submodule.orthogonal_orthogonal] at hz ⊢
      exact hz
    refine le_trans ((vsProtocol n d).errorProb_le_measureReal_of_subset hsub) ?_
    rw [vsProtocol_coinMeasure]
    exact vs_error_le_of_mem hn4 heven hd hx hHp_dim hxHp

/-! ### Supplementary Corollary 1: Closed-form sufficient communication cost -/

/-- **Closed-form sufficient communication cost for `VS`**
(Supplementary Material Corollary 1, `supp:cor:VS_closed_form`, `main.tex:1239-1275`).

For even `n ≥ 4`, target error probability `0 < ε < 1`, and communication budget `d : ℕ`
satisfying `π * (t_ε + √(A_{ε,n} B_{ε,n}))² ≤ d`, we have `epsVS d n ≤ ε`, and therefore
`vsProtocol n d` solves the `n`-dimensional `VS` problem on every valid instance `(x, H)` with
error probability at most `ε`. -/
theorem vs_closed_form_sufficient_cost {n d : ℕ} (hn4 : 4 ≤ n) (heven : Even n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hd : Real.pi * (vsClosedT ε + Real.sqrt (vsClosedA ε n * vsClosedB ε n)) ^ 2 ≤ (d : ℝ)) :
    epsVS d n ≤ ε ∧
      ∀ {x : EuclideanSpace ℝ (Fin n)} {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))},
        VSPromise n x H → (vsProtocol n d).errorProb (VSRelation n) x H ≤ ε := by
  have ht_pos : 0 < vsClosedT ε := vsClosedT_pos hε0 hε1
  have hu_pos : 0 < vsClosedU ε := vsClosedU_pos hε0 hε1
  have hx_pos : 0 < vsClosedX ε := vsClosedX_pos hε0 hε1
  have hA_pos : 0 < vsClosedA ε n := vsClosedA_pos hε0 hε1 (by omega)
  have hB_pos : 0 < vsClosedB ε n := vsClosedB_pos hε0 hε1 (by omega)
  have hAB_pos : 0 < Real.sqrt (vsClosedA ε n * vsClosedB ε n) :=
    Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)
  have hsqrt_d : vsClosedT ε + Real.sqrt (vsClosedA ε n * vsClosedB ε n) ≤
      Real.sqrt ((d : ℝ) / Real.pi) := by
    have hdiv : (vsClosedT ε + Real.sqrt (vsClosedA ε n * vsClosedB ε n)) ^ 2 ≤
        (d : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    calc vsClosedT ε + Real.sqrt (vsClosedA ε n * vsClosedB ε n)
          = Real.sqrt ((vsClosedT ε + Real.sqrt (vsClosedA ε n * vsClosedB ε n)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
         _ ≤ Real.sqrt ((d : ℝ) / Real.pi) := Real.sqrt_le_sqrt hdiv
  have ht_lt : vsClosedT ε < Real.sqrt ((d : ℝ) / Real.pi) := by linarith
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero, zero_div, Real.sqrt_zero] at ht_lt
    linarith
  have hx_mem : vsClosedX ε ∈ vsAdmissibleSet n d (vsClosedT ε) (vsClosedU ε) := by
    refine ⟨hx_pos.le, ?_⟩
    change vsClosedB ε n ≤ vsThreshold n d (vsClosedT ε) (vsClosedU ε)
    have hT_eq : vsThreshold n d (vsClosedT ε) (vsClosedU ε) =
        (Real.sqrt ((d : ℝ) / Real.pi) - vsClosedT ε) ^ 2 / vsClosedA ε n := rfl
    rw [hT_eq, le_div_iff₀ hA_pos]
    have hsub : Real.sqrt (vsClosedA ε n * vsClosedB ε n) ≤
        Real.sqrt ((d : ℝ) / Real.pi) - vsClosedT ε := by linarith
    have hsq := pow_le_pow_left₀ hAB_pos.le hsub 2
    rw [Real.sq_sqrt (mul_pos hA_pos hB_pos).le] at hsq
    linarith
  have hx_le : vsClosedX ε ≤ vsXParam n d (vsClosedT ε) (vsClosedU ε) :=
    le_vsXParam_of_mem (by omega) hx_mem
  have hexp_t : Real.exp (-(vsClosedT ε ^ 2) / 2) = ε / 3 :=
    exp_neg_sq_div_two_vsClosedT hε0 hε1
  have hexp_u : 2 * Real.exp (-(vsClosedU ε ^ 2) / 2) = ε / 3 :=
    two_mul_exp_neg_sq_div_two_vsClosedU hε0 hε1
  have hexp_x : Real.exp (-(vsXParam n d (vsClosedT ε) (vsClosedU ε))) ≤ ε / 3 := by
    calc Real.exp (-(vsXParam n d (vsClosedT ε) (vsClosedU ε)))
          ≤ Real.exp (-(vsClosedX ε)) := Real.exp_le_exp.mpr (neg_le_neg hx_le)
         _ = ε / 3 := exp_neg_vsClosedX hε0
  have heps_le : epsVS d n ≤ ε := by
    have hobj := epsVS_le_vsObjective (n := n) ht_pos ht_lt hu_pos
    rw [vsObjective_apply] at hobj
    linarith
  refine ⟨heps_le, fun hvalid ↦
    le_trans (vs_classical_protocol_error_le hn4 heven hd_pos hvalid) heps_le⟩

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for Main text Theorem 2
(`vs_classical_protocol_error_le`) and Supplementary Corollary 1
(`vs_closed_form_sufficient_cost`) on `n = 4` with `H = span {e_0, e_1}` and both `x = e_0 ∈ H`
and `x' = e_2 ∈ Hᗮ`. -/
theorem vs_nonvacuity_witness :
    ∃ (n : ℕ) (x x' : EuclideanSpace ℝ (Fin n)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      4 ≤ n ∧ Even n ∧ VSPromise n x H ∧ VSPromise n x' H ∧ x ∈ H ∧ x' ∈ Hᗮ ∧
      (∀ d : ℕ, 1 ≤ d →
        (vsProtocol n d).errorProb (VSRelation n) x H ≤ epsVS d n ∧
        (vsProtocol n d).errorProb (VSRelation n) x' H ≤ epsVS d n) ∧
      (∃ d : ℕ, epsVS d n ≤ 1 / 2 ∧
        (vsProtocol n d).errorProb (VSRelation n) x H ≤ 1 / 2) := by
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 1
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ ({e0, e1} : Set _)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he2_norm : ‖e2‖ = 1 := by simp [e2]
  have he0_mem : e0 ∈ H := Submodule.subset_span (by simp)
  have he2_mem : e2 ∈ Hᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, e2⟫ = 0) ?_ ?_ ?_ ?_ hu
    · intro v hv
      rcases hv with rfl | rfl
      · simp [e0, e2, EuclideanSpace.inner_single_left]
      · simp [e1, e2, EuclideanSpace.inner_single_left]
    · simp
    · intro u v _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro a u _ h1; rw [real_inner_smul_left, h1, mul_zero]
  have hH_dim : Module.finrank ℝ H = 4 / 2 := by
    let b2 : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![e0, e1]
    have horth : Orthonormal ℝ b2 := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [b2, e0, e1, EuclideanSpace.inner_single_left]
    have hrange : Set.range b2 = ({e0, e1} : Set _) := by
      ext v
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, b2]
      tauto
    have hH_eq : H = Submodule.span ℝ (Set.range b2) := by rw [hrange]
    rw [hH_eq, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  have hprom0 : VSPromise 4 e0 H := ⟨he0_norm, hH_dim, Or.inl he0_mem⟩
  have hprom2 : VSPromise 4 e2 H := ⟨he2_norm, hH_dim, Or.inr he2_mem⟩
  obtain ⟨d, hd⟩ := exists_nat_ge
    (Real.pi * (vsClosedT (1 / 2) + Real.sqrt (vsClosedA (1 / 2) 4 * vsClosedB (1 / 2) 4)) ^ 2)
  have hcor := vs_closed_form_sufficient_cost (n := 4) (d := d) (by omega) ⟨2, rfl⟩
    (ε := 1 / 2) (by norm_num) (by norm_num) hd
  exact ⟨4, e0, e2, H, le_rfl, ⟨2, rfl⟩, hprom0, hprom2, he0_mem, he2_mem,
    fun d' hd' ↦ ⟨vs_classical_protocol_error_le le_rfl ⟨2, rfl⟩ hd' hprom0,
      vs_classical_protocol_error_le le_rfl ⟨2, rfl⟩ hd' hprom2⟩,
    ⟨d, hcor.1, hcor.2 hprom0⟩⟩

end Papers.arxiv_2607_27181
