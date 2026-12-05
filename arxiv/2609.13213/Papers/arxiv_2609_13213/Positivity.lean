module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Caraballo, Macarena Gómez-Mármol,
   Ignacio Roldán, "A Stochastic Model of Intracellular Calcium Concentrations",
   arXiv:2609.13213 (v1), https://arxiv.org/abs/2609.13213. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13213.Defs

/-!
# Positivity of Intracellular Calcium Concentrations (`\label{posi}`, Theorem 4.1)

This file formalizes the variation-of-constants representation `\eqref{Zt}` (`main.tex:276-279`),
Theorem 2.2 (`\label{posi}`, `main.tex:264-287`) on almost-sure nonnegativity and strict positivity
of $Z_t$ for the 3D stochastic ICC model `\eqref{SICC}`, and Theorem 4.1 (Section 4 `\label{sec5}`,
`main.tex:811-822`) on almost-sure nonnegativity and strict positivity of $(Z_{1,t}, Z_{2,t})$ for
both the 4-Wiener 6D coupled model `\eqref{S6d}` and the 2-Wiener shared-noise linear coupled model
`\eqref{lineal6d}`, all proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_13213

open MeasureTheory ProbabilityTheory TauCeti Filter Set Topology
open scoped NNReal ENNReal

@[expose] public section

noncomputable section

/-! ### 1. Pathwise Variation-of-Constants Formula (`\eqref{Zt}`, `main.tex:276-279`) -/

/-- **Pathwise variation-of-constants identity (`\eqref{Zt}`, `main.tex:276-279`)**: any continuous
trajectory $(x, z) : \mathbb{R}_{\ge 0} \to \mathbb{R} \times \mathbb{R}$ satisfying the calcium
integral equation
$$z(t) = z_{\mathrm{init}} + \int_{(0, t]} \tau \varepsilon
  \left(\phi_r(x(s)) - \frac{z(s) - z_b}{\tau_z}\right)\mathrm{d}s \qquad (\forall t \le T)$$
obeys for every $t \le T$:
$$z(t) = z_{\mathrm{init}} \exp\!\left(-\frac{\tau \varepsilon}{\tau_z} t\right)
  + \tau \varepsilon \int_0^t \exp\!\left(-\frac{\tau \varepsilon}{\tau_z}(t - s)\right)
    \left(\phi_r(x(s)) + \frac{z_b}{\tau_z}\right)\mathrm{d}s.$$ -/
theorem calcium_variation_of_constants (p : ICCParams) {T : ℝ≥0}
    {x z : ℝ≥0 → ℝ} {z_init : ℝ}
    (hx_cont : Continuous x) (hz_cont : Continuous z)
    (heq : ∀ t ≤ T, z t = z_init +
      ∫ s in Ioc 0 t, p.τ * p.ε *
        (sigmoidActivation p.lam p.ρ p.xon (x s) - (z s - p.zb) / p.τz) ∂nnvolume)
    {t : ℝ≥0} (ht : t ≤ T) :
    z t = z_init * Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) +
      p.τ * p.ε * ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
          (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz) := by
  let γ : ℝ := p.τ * p.ε / p.τz
  let Xr : ℝ → ℝ := fun r ↦ x r.toNNReal
  let Zr : ℝ → ℝ := fun r ↦ z r.toNNReal
  have hcXr : Continuous Xr := hx_cont.comp continuous_real_toNNReal
  have hcZr : Continuous Zr := hz_cont.comp continuous_real_toNNReal
  let rhs : ℝ → ℝ := fun s ↦
    p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Xr s) - (Zr s - p.zb) / p.τz)
  have hcrhs : Continuous rhs := by
    dsimp only [rhs]
    exact continuous_const.mul
      (((continuous_sigmoidActivation p.lam p.ρ p.xon).comp hcXr).sub
        ((hcZr.sub continuous_const).div_const p.τz))
  have hZr_eq (r : ℝ) (hr0 : 0 ≤ r) (hrT : r ≤ (T : ℝ)) :
      Zr r = z_init + ∫ s in (0 : ℝ)..r, rhs s := by
    let u : ℝ≥0 := ⟨r, hr0⟩
    have huT : u ≤ T := by exact_mod_cast hrT
    have hru : r.toNNReal = u := Subtype.ext (Real.coe_toNNReal r hr0)
    have hsub : Set.Ioc (0 : ℝ) (u : ℝ) ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
    have hmap : ∫ s in (0 : ℝ)..(u : ℝ), rhs s =
        ∫ s in Set.Ioc (0 : ℝ≥0) u, rhs (s : ℝ) ∂nnvolume := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg u),
        ← Set.inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioc,
        ← TauCeti.map_coe_nnvolume,
        MeasureTheory.setIntegral_map measurableSet_Ioc hcrhs.aestronglyMeasurable
          NNReal.continuous_coe.measurable.aemeasurable,
        show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (u : ℝ) = Set.Ioc (0 : ℝ≥0) u by ext v; simp]
    change z r.toNNReal = z_init + ∫ s in (0 : ℝ)..(u : ℝ), rhs s
    rw [hru, heq u huT, hmap]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    dsimp [rhs, Xr, Zr]
    rw [Real.toNNReal_coe]
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h0t | ht_pos
  · rw [← h0t]
    have hz0 := heq 0 (zero_le : (0 : ℝ≥0) ≤ T)
    simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero, NNReal.coe_zero,
      mul_zero, Real.exp_zero, mul_one, intervalIntegral.integral_same] at hz0 ⊢
    linarith
  · have ht_real_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
    have htT_real : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    let q : ℝ → ℝ := fun s ↦
      Real.exp (γ * s) * (p.τ * p.ε *
        (sigmoidActivation p.lam p.ρ p.xon (Xr s) + p.zb / p.τz))
    have hcq : Continuous q := by
      dsimp only [q]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul
          (((continuous_sigmoidActivation p.lam p.ρ p.xon).comp hcXr).add continuous_const))
    let G : ℝ → ℝ := fun r ↦ Real.exp (γ * r) * Zr r - ∫ s in (0 : ℝ)..r, q s
    have hcG : Continuous G := by
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcZr).sub ?_
      exact intervalIntegral.continuous_primitive (fun a b ↦ hcq.intervalIntegrable a b) 0
    have hdG : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), HasDerivAt G 0 r := by
      intro r hr
      have hZr_deriv : HasDerivAt Zr (rhs r) r := by
        have hftc := intervalIntegral.integral_hasDerivAt_right
          (hcrhs.intervalIntegrable 0 r)
          (hcrhs.stronglyMeasurableAtFilter volume (𝓝 r))
          hcrhs.continuousAt
        have hev : Zr =ᶠ[𝓝 r] fun u ↦ z_init + ∫ s in (0 : ℝ)..u, rhs s :=
          Filter.eventually_of_mem (Ioo_mem_nhds hr.1 (hr.2.trans_le htT_real)) fun u hu ↦
            hZr_eq u (le_of_lt hu.1) (le_of_lt hu.2)
        exact (hftc.const_add z_init).congr_of_eventuallyEq hev
      have hexp_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (γ * u))
          (Real.exp (γ * r) * (γ * 1)) r :=
        ((hasDerivAt_id r).const_mul γ).exp
      have hprod_deriv := hexp_deriv.mul hZr_deriv
      have hq_deriv := intervalIntegral.integral_hasDerivAt_right
        (hcq.intervalIntegrable 0 r)
        (hcq.stronglyMeasurableAtFilter volume (𝓝 r))
        hcq.continuousAt
      have hsub_deriv := hprod_deriv.sub hq_deriv
      have hτz_ne : p.τz ≠ 0 := ne_of_gt p.hτz
      have hzero : Real.exp (γ * r) * (γ * 1) * Zr r + Real.exp (γ * r) * rhs r - q r = 0 := by
        dsimp only [γ, rhs, q]
        field_simp [hτz_ne]
        ring
      rwa [hzero] at hsub_deriv
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope G (fun _ ↦ (0 : ℝ))
      ht_real_pos hcG.continuousOn hdG
    have hGt_eq_G0 : G (t : ℝ) = G 0 := by
      have hdiv : (G (t : ℝ) - G 0) / ((t : ℝ) - 0) = 0 := hc_slope.symm
      rw [sub_zero, div_eq_zero_iff] at hdiv
      rcases hdiv with h1 | h2
      · linarith
      · exact False.elim (ht_real_pos.ne' h2)
    have hG0 : G 0 = z_init := by
      dsimp [G]
      rw [hZr_eq 0 le_rfl (NNReal.coe_nonneg T), intervalIntegral.integral_same]
      simp
    have hGt : Real.exp (γ * (t : ℝ)) * z t = z_init + ∫ s in (0 : ℝ)..(t : ℝ), q s := by
      have h1 : G (t : ℝ) = z_init := hGt_eq_G0.trans hG0
      dsimp only [G, Zr] at h1
      rw [Real.toNNReal_coe] at h1
      linarith
    have hmul : Real.exp (-γ * (t : ℝ)) * (Real.exp (γ * (t : ℝ)) * z t) =
        Real.exp (-γ * (t : ℝ)) * (z_init + ∫ s in (0 : ℝ)..(t : ℝ), q s) :=
      congrArg (fun v ↦ Real.exp (-γ * (t : ℝ)) * v) hGt
    have hexp_cancel : Real.exp (-γ * (t : ℝ)) * (Real.exp (γ * (t : ℝ)) * z t) = z t := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [hexp_cancel, mul_add, ← intervalIntegral.integral_const_mul] at hmul
    rw [hmul, mul_comm (Real.exp (-γ * (t : ℝ))) z_init, ← intervalIntegral.integral_const_mul]
    dsimp only [γ]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [q, γ, Xr]
    have hexp_sub : Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) *
        Real.exp (p.τ * p.ε / p.τz * s) =
        Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) *
          (Real.exp (p.τ * p.ε / p.τz * s) *
            (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz)))
        = p.τ * p.ε * ((Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) *
            Real.exp (p.τ * p.ε / p.τz * s)) *
              (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz)) := by ring
      _ = p.τ * p.ε * (Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
            (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz)) := by
          rw [hexp_sub]

/-- **Pathwise nonnegativity and strict positivity of calcium trajectories** from `\eqref{Zt}`:
1. if $z_{\mathrm{init}} \ge 0$, then $z(t) \ge 0$ for all $t \le T$ and $z(t) > 0$ for all
   $0 < t \le T$;
2. if $z_{\mathrm{init}} > 0$, then $z(t) > 0$ for all $t \le T$. -/
theorem calcium_nonneg_and_pos_of_variation_of_constants (p : ICCParams) {T : ℝ≥0}
    {x z : ℝ≥0 → ℝ} {z_init : ℝ}
    (hx_cont : Continuous x) (hz_cont : Continuous z)
    (heq : ∀ t ≤ T, z t = z_init +
      ∫ s in Ioc 0 t, p.τ * p.ε *
        (sigmoidActivation p.lam p.ρ p.xon (x s) - (z s - p.zb) / p.τz) ∂nnvolume) :
    (0 ≤ z_init → (∀ t ≤ T, 0 ≤ z t) ∧ ∀ t ≤ T, 0 < t → 0 < z t) ∧
      (0 < z_init → ∀ t ≤ T, 0 < z t) := by
  have hτ_pos := p.hτ
  have hε_pos := p.hε
  have hzb_pos := p.hzb
  have hτz_pos := p.hτz
  have hInt_pos (t : ℝ≥0) (ht_pos : 0 < t) :
      0 < ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
          (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz) := by
    have hcont_f : Continuous (fun s : ℝ ↦
        Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
          (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (((continuous_sigmoidActivation p.lam p.ρ p.xon).comp
          (hx_cont.comp continuous_real_toNNReal)).add continuous_const)
    have hconst_le : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
        Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) * (p.zb / p.τz) ≤
          Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
            (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz) := by
      intro s hs
      have hexp_le : Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) ≤
          Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) := by
        refine Real.exp_le_exp.mpr ?_
        have hγ_pos : 0 < p.τ * p.ε / p.τz := div_pos (mul_pos hτ_pos hε_pos) hτz_pos
        nlinarith [hs.1]
      have hsig_nn : 0 ≤ sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) :=
        le_of_lt (sigmoidActivation_pos p.hlam _)
      exact mul_le_mul hexp_le (by linarith) (div_nonneg hzb_pos.le hτz_pos.le)
        (Real.exp_pos _).le
    have hmono := intervalIntegral.integral_mono_on (NNReal.coe_nonneg t)
      (continuous_const.intervalIntegrable (μ := volume) 0 (t : ℝ))
      (hcont_f.intervalIntegrable (μ := volume) 0 (t : ℝ)) hconst_le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hpos_lower : 0 < (t : ℝ) *
        (Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) * (p.zb / p.τz)) :=
      mul_pos (NNReal.coe_pos.mpr ht_pos)
        (mul_pos (Real.exp_pos _) (div_pos hzb_pos hτz_pos))
    exact lt_of_lt_of_le hpos_lower hmono
  refine ⟨fun hz0 ↦ ⟨fun t ht ↦ ?_, fun t ht ht_pos ↦ ?_⟩, fun hz0 t ht ↦ ?_⟩
  · rw [calcium_variation_of_constants p hx_cont hz_cont heq ht]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
          (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz) :=
      intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s _ ↦
        mul_nonneg (Real.exp_pos _).le
          (add_nonneg (sigmoidActivation_pos p.hlam _).le (div_pos hzb_pos hτz_pos).le)
    exact add_nonneg (mul_nonneg hz0 (Real.exp_pos _).le)
      (mul_nonneg (mul_pos hτ_pos hε_pos).le hint_nn)
  · rw [calcium_variation_of_constants p hx_cont hz_cont heq ht]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hz0 (Real.exp_pos _).le)
      (mul_pos (mul_pos hτ_pos hε_pos) (hInt_pos t ht_pos))
  · rw [calcium_variation_of_constants p hx_cont hz_cont heq ht]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
          (sigmoidActivation p.lam p.ρ p.xon (x s.toNNReal) + p.zb / p.τz) :=
      intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s _ ↦
        mul_nonneg (Real.exp_pos _).le
          (add_nonneg (sigmoidActivation_pos p.hlam _).le (div_pos hzb_pos hτz_pos).le)
    exact add_pos_of_pos_of_nonneg (mul_pos hz0 (Real.exp_pos _))
      (mul_nonneg (mul_pos hτ_pos hε_pos).le hint_nn)

/-! ### 2. Theorem 2.2 (`\label{posi}`, `main.tex:264-287`): 3D Calcium Positivity -/

/-- **Theorem 2.2 (`\label{posi}`, `main.tex:264-287`, finite horizon $[0, T]$)**: for any strong
$L^2$ solution $\xi_t = (X_t, Y_t, Z_t)$ of the 3D stochastic ICC model `\eqref{SICC}` on $[0, T]$:
1. `\eqref{Zt}` holds simultaneously for all $t \in [0, T]$ $P$-almost surely;
2. if $Z_0 \ge 0$ $P$-a.s., then
   $P(\forall t \in [0, T],\; Z_t \ge 0 \text{ and } (t > 0 \Rightarrow Z_t > 0)) = 1$;
3. if $Z_0 > 0$ $P$-a.s., then $P(\forall t \in [0, T],\; Z_t > 0) = 1$. -/
theorem ICCParams.calcium_positivity_on (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hsol : p.IsStochasticSolutionOn hB T g₁ g₂ ξ₀ ξ) :
    (∀ᵐ ω ∂P, ∀ t ≤ T, (ξ t ω).ofLp 2 =
      (ξ₀ ω).ofLp 2 * Real.exp (-(p.τ * p.ε / p.τz) * (t : ℝ)) +
        p.τ * p.ε * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-(p.τ * p.ε / p.τz) * ((t : ℝ) - s)) *
            (sigmoidActivation p.lam p.ρ p.xon ((ξ s.toNNReal ω).ofLp 0) + p.zb / p.τz)) ∧
    ((∀ᵐ ω ∂P, ξ₀ ω ∈ iccDomain) →
      ∀ᵐ ω ∂P, (∀ t ≤ T, ξ t ω ∈ iccDomain) ∧ ∀ t ≤ T, 0 < t → ξ t ω ∈ iccStrictDomain) ∧
    ((∀ᵐ ω ∂P, ξ₀ ω ∈ iccStrictDomain) →
      ∀ᵐ ω ∂P, ∀ t ≤ T, ξ t ω ∈ iccStrictDomain) := by
  have hσ2 : ∀ (k : Fin 2) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 3)),
      (p.diffusionVec g₁ g₂ k v).ofLp 2 = 0 := by
    intro k s v; fin_cases k <;> simp
  have hz_eq := hsol.ae_forall_le_drift_coord_eq_of_zero_diff hcW 2 hσ2
  refine ⟨?_, fun hinit ↦ ?_, fun hinit ↦ ?_⟩
  · filter_upwards [hsol.ae_continuous, hz_eq] with ω hcξ heq t ht
    exact calcium_variation_of_constants p
      ((EuclideanSpace.proj 0).continuous.comp hcξ)
      ((EuclideanSpace.proj 2).continuous.comp hcξ) heq ht
  · filter_upwards [hinit, hsol.ae_continuous, hz_eq] with ω h0 hcξ heq
    exact (calcium_nonneg_and_pos_of_variation_of_constants p
      ((EuclideanSpace.proj 0).continuous.comp hcξ)
      ((EuclideanSpace.proj 2).continuous.comp hcξ) heq).1 h0
  · filter_upwards [hinit, hsol.ae_continuous, hz_eq] with ω h0 hcξ heq
    exact (calcium_nonneg_and_pos_of_variation_of_constants p
      ((EuclideanSpace.proj 0).continuous.comp hcξ)
      ((EuclideanSpace.proj 2).continuous.comp hcξ) heq).2 h0

/-- **Global $[0, \infty)$ corollary of Theorem 2.2**: for any global strong $L^2$
solution of `\eqref{SICC}` starting in $\mathcal{R}$ $P$-almost surely, $\xi_t \in \mathcal{R}$ for
all $t \ge 0$ and $Z_t > 0$ for all $t > 0$ $P$-almost surely. -/
theorem ICCParams.calcium_positivity_global (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)}
    (hsol : p.IsStochasticSolution hB g₁ g₂ ξ₀ ξ)
    (hinit : ∀ᵐ ω ∂P, ξ₀ ω ∈ iccDomain) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, ξ t ω ∈ iccDomain) ∧ ∀ t : ℝ≥0, 0 < t → ξ t ω ∈ iccStrictDomain := by
  have hN (N : ℕ) := (p.calcium_positivity_on hcW (hsol (N + 1 : ℝ≥0))).2.1 hinit
  filter_upwards [ae_all_iff.mpr hN] with ω hω
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    exact (hω ⌊(t : ℝ)⌋₊).1 t ht_le
  · have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    exact (hω ⌊(t : ℝ)⌋₊).2 t ht_le ht

private lemma ode_calcium_pos_on_Icc {τ ε τz zb lam ρ xon : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hτz : 0 < τz) (hzb : 0 < zb) (hlam : 0 < lam)
    {x z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn z (Icc 0 T))
    (hderiv : ∀ r ∈ Ioo 0 T,
      HasDerivAt z (τ * ε * (sigmoidActivation lam ρ xon (x r) - (z r - zb) / τz)) r)
    (hz0 : 0 ≤ z 0) :
    (∀ t ∈ Icc 0 T, 0 ≤ z t) ∧ ∀ t ∈ Ioc 0 T, 0 < z t := by
  rcases eq_or_lt_of_le hT with rfl | _
  · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact hz0
    · linarith [ht.1, ht.2]
  · have hpos_Ioc : ∀ t ∈ Ioc 0 T, 0 < z t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      let γ : ℝ := τ * ε / τz
      let q : ℝ → ℝ := fun s ↦
        Real.exp (γ * s) * (τ * ε * (sigmoidActivation lam ρ xon (x s) + zb / τz))
      let H : ℝ → ℝ := fun r ↦ Real.exp (γ * r) * z r
      have hcH : ContinuousOn H (Icc 0 t) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hcont.mono (Icc_subset_Icc_right ht.2))
      have hdH : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivAt H (q r) r := by
        intro r hr
        have hz_d := hderiv r ⟨hr.1, hr.2.trans_le ht.2⟩
        have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s))
            (Real.exp (γ * r) * (γ * 1)) r :=
          ((hasDerivAt_id r).const_mul γ).exp
        have hprod := hexp_d.mul hz_d
        have hτz_ne : τz ≠ 0 := ne_of_gt hτz
        have heq : Real.exp (γ * r) * (γ * 1) * z r +
            Real.exp (γ * r) *
              (τ * ε * (sigmoidActivation lam ρ xon (x r) - (z r - zb) / τz)) = q r := by
          dsimp only [γ, q]
          field_simp [hτz_ne]
          ring
        rwa [heq] at hprod
      obtain ⟨c, _, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope H (fun r ↦ q r) ht_pos hcH hdH
      have hqc_pos : 0 < q c :=
        mul_pos (Real.exp_pos _) (mul_pos (mul_pos hτ hε)
          (add_pos (sigmoidActivation_pos hlam _) (div_pos hzb hτz)))
      have hH0_nn : 0 ≤ H 0 := mul_nonneg (Real.exp_pos _).le hz0
      have hHt_gt : H 0 < H t := by
        have hdiff : H t - H 0 = q c * t := by
          rw [sub_zero] at hc_slope
          field_simp [ht_pos.ne'] at hc_slope
          linarith
        nlinarith
      have hHt_pos : 0 < Real.exp (γ * t) * z t := lt_of_le_of_lt hH0_nn hHt_gt
      exact pos_of_mul_pos_right hHt_pos (Real.exp_pos _).le
    refine ⟨fun t ht ↦ ?_, hpos_Ioc⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hz0
    · exact (hpos_Ioc t ⟨ht_pos, ht.2⟩).le

/-- Deterministic positivity on `[0, T]` for any local forward ODE solution of `\eqref{ICC}`
starting in $\mathcal{R}$ (`u₀ ∈ iccDomain`). -/
theorem ICCParams.calcium_positivity_of_localForwardODESol (p : ICCParams)
    {u₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : 0 ≤ T) (hu : ODE.IsLocalForwardODESol p.drift Set.univ u₀ T u)
    (hu₀ : u₀ ∈ iccDomain) :
    (∀ t ∈ Icc 0 T, u t ∈ iccDomain) ∧ ∀ t ∈ Ioc 0 T, u t ∈ iccStrictDomain := by
  have hz0 : 0 ≤ (u 0).ofLp 2 := by
    rw [hu.apply_zero]
    exact hu₀
  have hcont : ContinuousOn (fun s ↦ (u s).ofLp 2) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hu.continuousOn
  have hderiv : ∀ r ∈ Ioo 0 T, HasDerivAt (fun s ↦ (u s).ofLp 2)
      (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon ((u r).ofLp 0) -
        ((u r).ofLp 2 - p.zb) / p.τz)) r := by
    intro r hr
    simpa only [Function.comp_def, ContinuousLinearMap.coe_proj,
      EuclideanSpace.coe_proj, Function.eval_apply, ICCParams.drift_apply_two] using
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt r
        (hu.hasDerivAt hr)
  exact ode_calcium_pos_on_Icc p.hτ p.hε p.hτz p.hzb p.hlam hT hcont hderiv hz0

/-- Deterministic positivity on `[0, ∞)` for any global forward ODE solution of `\eqref{ICC}`
starting in $\mathcal{R}$ (`u₀ ∈ iccDomain`). -/
theorem ICCParams.deterministic_calcium_positivity (p : ICCParams)
    {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ODE.IsGlobalForwardODESol p.drift Set.univ u₀ u)
    (hu₀ : u₀ ∈ iccDomain) :
    (∀ t ≥ 0, u t ∈ iccDomain) ∧ ∀ t > 0, u t ∈ iccStrictDomain := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (p.calcium_positivity_of_localForwardODESol ht (hu.restrict_Icc ht) hu₀).1
      t ⟨ht, le_rfl⟩
  · exact (p.calcium_positivity_of_localForwardODESol ht.le (hu.restrict_Icc ht.le) hu₀).2
      t ⟨ht, le_rfl⟩

/-! ### 3. Theorem 4.1 (`\label{sec5}`, `main.tex:811-822`): 6D Coupled Calcium Positivity -/

/-- **Theorem 4.1 (Section 4 `\label{sec5}`, `main.tex:811-822`)**: for any strong $L^2$ solution
$\Xi_t = (X_{1,t}, Y_{1,t}, Z_{1,t}, X_{2,t}, Y_{2,t}, Z_{2,t})$ on $[0, T]$ of the 6D coupled
stochastic ICC model `\eqref{S6d}`:
1. if $Z_{1,0}, Z_{2,0} \ge 0$ $P$-a.s., then $Z_{1,t}, Z_{2,t} \ge 0$ on $[0, T]$ and
   $Z_{1,t}, Z_{2,t} > 0$ on $(0, T]$ $P$-a.s.;
2. if $Z_{1,0}, Z_{2,0} > 0$ $P$-a.s., then $Z_{1,t}, Z_{2,t} > 0$ on $[0, T]$ $P$-a.s. -/
theorem CoupledICCParams.calcium_positivity_on (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hsol : p.IsStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ) :
    ((∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) →
      ∀ᵐ ω ∂P, (∀ t ≤ T, Ξ t ω ∈ coupledICCDomain) ∧
        ∀ t ≤ T, 0 < t → Ξ t ω ∈ coupledICCStrictDomain) ∧
    ((∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCStrictDomain) →
      ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCStrictDomain) := by
  have hσ2 : ∀ (k : Fin 4) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (p.diffusionVec G₁ G₂ G₃ G₄ k v).ofLp 2 = 0 := by
    intro k s v; fin_cases k <;> simp
  have hσ5 : ∀ (k : Fin 4) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (p.diffusionVec G₁ G₂ G₃ G₄ k v).ofLp 5 = 0 := by
    intro k s v; fin_cases k <;> simp
  have hz₁_eq := hsol.ae_forall_le_drift_coord_eq_of_zero_diff hcW 2 hσ2
  have hz₂_eq := hsol.ae_forall_le_drift_coord_eq_of_zero_diff hcW 5 hσ5
  refine ⟨fun hinit ↦ ?_, fun hinit ↦ ?_⟩
  · filter_upwards [hinit, hsol.ae_continuous, hz₁_eq, hz₂_eq] with ω h0 hcΞ heq₁ heq₂
    have hc1 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell1Params
      ((EuclideanSpace.proj 0).continuous.comp hcΞ)
      ((EuclideanSpace.proj 2).continuous.comp hcΞ) heq₁).1 h0.1
    have hc2 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell2Params
      ((EuclideanSpace.proj 3).continuous.comp hcΞ)
      ((EuclideanSpace.proj 5).continuous.comp hcΞ) heq₂).1 h0.2
    exact ⟨fun t ht ↦ ⟨hc1.1 t ht, hc2.1 t ht⟩,
      fun t ht ht0 ↦ ⟨hc1.2 t ht ht0, hc2.2 t ht ht0⟩⟩
  · filter_upwards [hinit, hsol.ae_continuous, hz₁_eq, hz₂_eq] with ω h0 hcΞ heq₁ heq₂ t ht
    have hc1 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell1Params
      ((EuclideanSpace.proj 0).continuous.comp hcΞ)
      ((EuclideanSpace.proj 2).continuous.comp hcΞ) heq₁).2 h0.1 t ht
    have hc2 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell2Params
      ((EuclideanSpace.proj 3).continuous.comp hcΞ)
      ((EuclideanSpace.proj 5).continuous.comp hcΞ) heq₂).2 h0.2 t ht
    exact ⟨hc1, hc2⟩

/-- **Positivity for the 2-Wiener shared-noise 6D coupled model (`\eqref{lineal6d}`)**: the same
almost-sure calcium nonnegativity and strict positivity hold when both cells share $W^1, W^2$. -/
theorem CoupledICCParams.shared_calcium_positivity_on (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hsol : p.IsSharedStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ) :
    ((∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) →
      ∀ᵐ ω ∂P, (∀ t ≤ T, Ξ t ω ∈ coupledICCDomain) ∧
        ∀ t ≤ T, 0 < t → Ξ t ω ∈ coupledICCStrictDomain) ∧
    ((∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCStrictDomain) →
      ∀ᵐ ω ∂P, ∀ t ≤ T, Ξ t ω ∈ coupledICCStrictDomain) := by
  have hσ2 : ∀ (k : Fin 2) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (p.sharedDiffusionVec G₁ G₂ G₃ G₄ k v).ofLp 2 = 0 := by
    intro k s v; fin_cases k <;> simp
  have hσ5 : ∀ (k : Fin 2) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 6)),
      (p.sharedDiffusionVec G₁ G₂ G₃ G₄ k v).ofLp 5 = 0 := by
    intro k s v; fin_cases k <;> simp
  have hz₁_eq := hsol.ae_forall_le_drift_coord_eq_of_zero_diff hcW 2 hσ2
  have hz₂_eq := hsol.ae_forall_le_drift_coord_eq_of_zero_diff hcW 5 hσ5
  refine ⟨fun hinit ↦ ?_, fun hinit ↦ ?_⟩
  · filter_upwards [hinit, hsol.ae_continuous, hz₁_eq, hz₂_eq] with ω h0 hcΞ heq₁ heq₂
    have hc1 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell1Params
      ((EuclideanSpace.proj 0).continuous.comp hcΞ)
      ((EuclideanSpace.proj 2).continuous.comp hcΞ) heq₁).1 h0.1
    have hc2 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell2Params
      ((EuclideanSpace.proj 3).continuous.comp hcΞ)
      ((EuclideanSpace.proj 5).continuous.comp hcΞ) heq₂).1 h0.2
    exact ⟨fun t ht ↦ ⟨hc1.1 t ht, hc2.1 t ht⟩,
      fun t ht ht0 ↦ ⟨hc1.2 t ht ht0, hc2.2 t ht ht0⟩⟩
  · filter_upwards [hinit, hsol.ae_continuous, hz₁_eq, hz₂_eq] with ω h0 hcΞ heq₁ heq₂ t ht
    have hc1 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell1Params
      ((EuclideanSpace.proj 0).continuous.comp hcΞ)
      ((EuclideanSpace.proj 2).continuous.comp hcΞ) heq₁).2 h0.1 t ht
    have hc2 := (calcium_nonneg_and_pos_of_variation_of_constants p.cell2Params
      ((EuclideanSpace.proj 3).continuous.comp hcΞ)
      ((EuclideanSpace.proj 5).continuous.comp hcΞ) heq₂).2 h0.2 t ht
    exact ⟨hc1, hc2⟩

/-- **Global $[0, \infty)$ positivity for the 6D coupled model `\eqref{S6d}`**. -/
theorem CoupledICCParams.calcium_positivity_global (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hsol : p.IsStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ)
    (hinit : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ t : ℝ≥0, 0 < t → Ξ t ω ∈ coupledICCStrictDomain := by
  have hN (N : ℕ) := (p.calcium_positivity_on hcW (hsol (N + 1 : ℝ≥0))).1 hinit
  filter_upwards [ae_all_iff.mpr hN] with ω hω
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    exact (hω ⌊(t : ℝ)⌋₊).1 t ht_le
  · have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    exact (hω ⌊(t : ℝ)⌋₊).2 t ht_le ht

/-- **Global $[0, \infty)$ positivity for the 2-Wiener shared-noise 6D coupled model
(`\eqref{lineal6d}`)**: for any global strong $L^2$ solution of `\eqref{lineal6d}` starting in
$\mathcal{R} \times \mathcal{R}$ $P$-almost surely, $\Xi_t \in \mathcal{R} \times \mathcal{R}$ for
all $t \ge 0$ and $Z_{1,t}, Z_{2,t} > 0$ for all $t > 0$ $P$-almost surely. -/
theorem CoupledICCParams.shared_calcium_positivity_global (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hsol : p.IsSharedStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ)
    (hinit : ∀ᵐ ω ∂P, Ξ₀ ω ∈ coupledICCDomain) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, Ξ t ω ∈ coupledICCDomain) ∧
      ∀ t : ℝ≥0, 0 < t → Ξ t ω ∈ coupledICCStrictDomain := by
  have hN (N : ℕ) := (p.shared_calcium_positivity_on hcW (hsol (N + 1 : ℝ≥0))).1 hinit
  filter_upwards [ae_all_iff.mpr hN] with ω hω
  have hle (t : ℝ≥0) : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
    exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  exact ⟨fun t ↦ (hω ⌊(t : ℝ)⌋₊).1 t (hle t), fun t ht ↦ (hω ⌊(t : ℝ)⌋₊).2 t (hle t) ht⟩

/-- Deterministic positivity on `[0, T]` for any local forward ODE solution of `\eqref{6d}`
starting in $\mathcal{R} \times \mathcal{R}$ (`U₀ ∈ coupledICCDomain`). -/
theorem CoupledICCParams.calcium_positivity_of_localForwardODESol (p : CoupledICCParams)
    {U₀ : EuclideanSpace ℝ (Fin 6)} {T : ℝ} {U : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hT : 0 ≤ T) (hU : ODE.IsLocalForwardODESol p.drift Set.univ U₀ T U)
    (hU₀ : U₀ ∈ coupledICCDomain) :
    (∀ t ∈ Icc 0 T, U t ∈ coupledICCDomain) ∧ ∀ t ∈ Ioc 0 T, U t ∈ coupledICCStrictDomain := by
  have hz1_0 : 0 ≤ (U 0).ofLp 2 := by
    rw [hU.apply_zero]
    exact hU₀.1
  have hz2_0 : 0 ≤ (U 0).ofLp 5 := by
    rw [hU.apply_zero]
    exact hU₀.2
  have hc1 : ContinuousOn (fun s ↦ (U s).ofLp 2) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp_continuousOn hU.continuousOn
  have hc2 : ContinuousOn (fun s ↦ (U s).ofLp 5) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).continuous.comp_continuousOn hU.continuousOn
  have hd1 : ∀ r ∈ Ioo 0 T, HasDerivAt (fun s ↦ (U s).ofLp 2)
      (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon ((U r).ofLp 0) -
        ((U r).ofLp 2 - p.zb) / p.τz)) r := by
    intro r hr
    simpa only [Function.comp_def, ContinuousLinearMap.coe_proj,
      EuclideanSpace.coe_proj, Function.eval_apply, CoupledICCParams.drift_apply_two] using
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).hasFDerivAt.comp_hasDerivAt r
        (hU.hasDerivAt hr)
  have hd2 : ∀ r ∈ Ioo 0 T, HasDerivAt (fun s ↦ (U s).ofLp 5)
      (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon ((U r).ofLp 3) -
        ((U r).ofLp 5 - p.zb) / p.τz)) r := by
    intro r hr
    simpa only [Function.comp_def, ContinuousLinearMap.coe_proj,
      EuclideanSpace.coe_proj, Function.eval_apply, CoupledICCParams.drift_apply_five] using
      (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).hasFDerivAt.comp_hasDerivAt r
        (hU.hasDerivAt hr)
  have h1 := ode_calcium_pos_on_Icc p.hτ p.hε p.hτz p.hzb p.hlam hT hc1 hd1 hz1_0
  have h2 := ode_calcium_pos_on_Icc p.hτ p.hε p.hτz p.hzb p.hlam hT hc2 hd2 hz2_0
  exact ⟨fun t ht ↦ ⟨h1.1 t ht, h2.1 t ht⟩, fun t ht ↦ ⟨h1.2 t ht, h2.2 t ht⟩⟩

/-- Deterministic positivity on `[0, ∞)` for any global forward ODE solution of `\eqref{6d}`
starting in $\mathcal{R} \times \mathcal{R}$ (`U₀ ∈ coupledICCDomain`). -/
theorem CoupledICCParams.deterministic_calcium_positivity (p : CoupledICCParams)
    {U₀ : EuclideanSpace ℝ (Fin 6)} {U : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hU : ODE.IsGlobalForwardODESol p.drift Set.univ U₀ U)
    (hU₀ : U₀ ∈ coupledICCDomain) :
    (∀ t ≥ 0, U t ∈ coupledICCDomain) ∧ ∀ t > 0, U t ∈ coupledICCStrictDomain := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (p.calcium_positivity_of_localForwardODESol ht (hU.restrict_Icc ht) hU₀).1
      t ⟨ht, le_rfl⟩
  · exact (p.calcium_positivity_of_localForwardODESol ht.le (hU.restrict_Icc ht.le) hU₀).2
      t ⟨ht, le_rfl⟩

end

end

end Papers.arxiv_2609_13213
