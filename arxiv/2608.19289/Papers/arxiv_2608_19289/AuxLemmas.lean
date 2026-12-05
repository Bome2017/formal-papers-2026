module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania M. Demaria, Fernando D. Mazzone,
   "Existence of periodic solutions for Hamiltonian inclusion systems using Clarke duality",
   arXiv:2608.19289, https://arxiv.org/abs/2608.19289. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19289.Defs

/-!
# Auxiliary Lemmas and Symplectic Witnesses (`arXiv:2608.19289`)

Auxiliary results from Sections 1–4 of `arXiv:2608.19289`, proved under standard Lean axioms:
symplectic quadratic form lower bounds (`lem:form_quad`, both integrable, $\Delta_2$-unconditional,
and extended-real forms), equivalence of the mean-plus-derivative norm on $W^{1,\phi}_T$
(`propos:noprmas_equi`), positive-definite quadratic and separable symplectic $G$-function
witnesses, continuous symplectic embedding (`incrustsimplec`), anisotropic Orlicz Hölder
inequality, weak symplectic Banach space structure on $L^G$, subdifferential conjugate growth bound
(`cota1`), anisotropic Poincaré–Wirtinger inequality (`lem:inclusion orliczII`), Ruf's dual norm
characterization (`lem:6.2ruf`), and the Orlicz finite subspace $E^G \le L^G$ / $E^G = L^G$ under
$\Delta_2$.

## Main declarations

* `Papers.arxiv_2608_19289.symplecticQuadBound_of_const_integrableOn`,
  `exists_symplecticQuadBound`, `exists_symplecticQuadBound_of_delta2`,
  `exists_symplecticQuadBound_ereal`.
* `Papers.arxiv_2608_19289.periodicSobolev_norm_equiv`.
* `Papers.arxiv_2608_19289.quadG_isRealGFunction`, `realGConj_quadG`, `quadG_isSymplectic_iff`,
  `blockDiag_isSymplectic`, `sepSymplecticG_isSymplectic`, `quadG_nFunction_growth`.
* `Papers.arxiv_2608_19289.symplecticEmbedding_norm_le_of_constants`,
  `symplecticEmbedding_norm_le`, `holder_inner_le`, `anisoOrlicz_isSymplecticBanachSpace`.
* `Papers.arxiv_2608_19289.prop_cota1_of_nonneg`, `prop_cota1`.
* `Papers.arxiv_2608_19289.aniso_poincare_wirtinger`,
  `aniso_poincare_wirtinger_bochner`.
* `Papers.arxiv_2608_19289.dual_norm_characterization_ruf`.
* `Papers.arxiv_2608_19289.orliczFiniteSubspace_le_top`,
  `orliczFiniteSubspace_eq_top_of_delta2`.

## Source correspondence

Corresponds to `SistHamiltoniano.tex` (`arXiv:2608.19289`):
* Section 1:
  `symplecticQuadBound_of_const_integrableOn`, `exists_symplecticQuadBound`,
  `exists_symplecticQuadBound_of_delta2`, `exists_symplecticQuadBound_ereal`,
  `periodicSobolev_norm_equiv`.
* Section 2: `quadG_isRealGFunction`, `realGConj_quadG`, `quadG_isSymplectic_iff`,
  `blockDiag_isSymplectic`, `sepSymplecticG_isSymplectic`, `quadG_nFunction_growth`,
  `symplecticEmbedding_norm_le_of_constants`, `symplecticEmbedding_norm_le`, `holder_inner_le`,
  `anisoOrlicz_isSymplecticBanachSpace`.
* Section 3:
  `prop_cota1_of_nonneg`, `prop_cota1`, `aniso_poincare_wirtinger`,
  `aniso_poincare_wirtinger_bochner`, `dual_norm_characterization_ruf`.
* Section 4 (Remark on $E^G \subseteq L^G$ and $E^G = L^G$ under $\Delta_2$):
  `orliczFiniteSubspace_le_top`, `orliczFiniteSubspace_eq_top_of_delta2`.

## Formalization Notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_19289

public section

section SymplecticQuadraticBounds

private lemma integrableOn_comp_smul_of_delta2 {n : ℕ} {G : PhaseSpace n → ℝ}
    [Fact (MeasureTheory.IsRealGFunction G)]
    (hG : MeasureTheory.IsRealGFunction G) (hd2 : MeasureTheory.SatisfiesRealAnisoDelta2 G)
    (T : ℝ) (u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T) :
    MeasureTheory.IntegrableOn (fun t ↦ G (T • u.1.derivOrlicz t)) (Set.Ioo 0 T) := by
  have hu_mem : MeasureTheory.MemAnisoOrlicz G u.1.derivOrlicz
      (MeasureTheory.volume.restrict (Set.Ioo 0 T)) :=
    MeasureTheory.AnisoOrliczSpace.memAnisoOrlicz u.1.derivOrlicz
  obtain ⟨hu_meas, r, hr_pos, hmod⟩ :=
    (MeasureTheory.memAnisoOrlicz_iff_exists_anisoModular_lt_top hG).1 hu_mem
  rw [MeasureTheory.anisoModular_apply] at hmod
  have hint_r : MeasureTheory.IntegrableOn (fun t ↦ G (r⁻¹ • u.1.derivOrlicz t))
      (Set.Ioo 0 T) := by
    refine ⟨hG.continuous.comp_aestronglyMeasurable (hu_meas.const_smul r⁻¹), ?_⟩
    simpa only [MeasureTheory.HasFiniteIntegral, Real.eNorm_eq_ofReal (hG.nonneg _)] using hmod
  obtain ⟨K, _, M, _, hsmul⟩ := hd2.smul_le hG (T * r)
  refine ((hint_r.const_mul K).add
    (MeasureTheory.integrableOn_const (C := M) (hs := by simp))).mono'
    (hG.continuous.comp_aestronglyMeasurable (hu_meas.const_smul T))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hG.nonneg _)]
  have hrew : T • u.1.derivOrlicz t = (T * r) • (r⁻¹ • u.1.derivOrlicz t) := by
    rw [smul_smul]
    congr 1
    field_simp [hr_pos.ne']
  rw [hrew]
  exact hsmul (r⁻¹ • u.1.derivOrlicz t)

/-- Explicit-constant quadratic form lower bound (`lem:form_quad`) for periodic Orlicz–Sobolev
paths satisfying `IntegrableOn (fun t ↦ G (T • u.1.derivOrlicz t)) (Set.Ioo 0 T)`. -/
theorem symplecticQuadBound_of_const_integrableOn {n : ℕ}
    {G : PhaseSpace n → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (MeasureTheory.IsRealGFunction G)] {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hdom : ∀ x : PhaseSpace n, MeasureTheory.realGConj G (symplecticJ n x) ≤ G (K • x) + C)
    {T : ℝ} (hT : 0 < T)
    {u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T}
    (hintG : MeasureTheory.IntegrableOn
      (fun t ↦ G (T • u.1.derivOrlicz t)) (Set.Ioo 0 T)) :
    -(MeasureTheory.symplecticQuadConst₁ K T *
        ∫ t in (0 : ℝ)..T, G (T • u.1.derivOrlicz t)) - (K * C + 1) ≤
      ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (u.1.derivOrlicz t), u.1 t⟫_ℝ := by
  simpa only [symplecticJ_apply] using
    MeasureTheory.integral_inner_symplecticJ_deriv_ge_of_const
      (isSemiSymplecticGFunction_iff.1 hG) hK hC
      (fun x ↦ by simpa only [symplecticJ_apply] using hdom x) hT hintG

/-- Existential quadratic form lower bound (`lem:form_quad` / ) for semi-symplectic
$G$-functions on periodic paths with `G(T u')` integrable on `(0, T)`. -/
theorem exists_symplecticQuadBound {n : ℕ}
    {G : PhaseSpace n → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (MeasureTheory.IsRealGFunction G)] {T : ℝ} (hT : 0 < T) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
        MeasureTheory.IntegrableOn (fun t ↦ G (T • u.1.derivOrlicz t)) (Set.Ioo 0 T) →
        -(C₁ * ∫ t in (0 : ℝ)..T, G (T • u.1.derivOrlicz t)) - C₂ ≤
          ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (u.1.derivOrlicz t), u.1 t⟫_ℝ := by
  simpa only [symplecticJ_apply] using
    MeasureTheory.exists_integral_inner_symplecticJ_deriv_ge
      (isSemiSymplecticGFunction_iff.1 hG) hT

/-- Unconditional quadratic form lower bound (`lem:form_quad` / ) when `G`
satisfies the anisotropic $\Delta_2$-condition. -/
theorem exists_symplecticQuadBound_of_delta2 {n : ℕ}
    {G : PhaseSpace n → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (MeasureTheory.IsRealGFunction G)]
    (hd2 : MeasureTheory.SatisfiesRealAnisoDelta2 G) {T : ℝ} (hT : 0 < T) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
        -(C₁ * ∫ t in (0 : ℝ)..T, G (T • u.1.derivOrlicz t)) - C₂ ≤
          ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (u.1.derivOrlicz t), u.1 t⟫_ℝ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := exists_symplecticQuadBound hG hT
  exact ⟨C₁, hC₁, C₂, hC₂, fun u ↦
    hbound u (integrableOn_comp_smul_of_delta2 Fact.out hd2 T u)⟩

/-- Unconditional extended-real quadratic form lower bound (`lem:form_quad`) for arbitrary
semi-symplectic $G$-functions without $\Delta_2$ or integrability hypotheses. -/
theorem exists_symplecticQuadBound_ereal {n : ℕ}
    {G : PhaseSpace n → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (MeasureTheory.IsRealGFunction G)] {T : ℝ} (hT : 0 < T) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
        -((C₁ : EReal) *
            ((∫⁻ t in Set.Ioo 0 T,
                ENNReal.ofReal (G (T • u.1.derivOrlicz t))).toEReal)) - (C₂ : EReal) ≤
          ((∫ t in (0 : ℝ)..T, ⟪symplecticJ n (u.1.derivOrlicz t), u.1 t⟫_ℝ : ℝ) : EReal) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hbound⟩ := exists_symplecticQuadBound hG hT
  refine ⟨C₁, hC₁, C₂, hC₂, fun u ↦ ?_⟩
  set L : ℝ≥0∞ := ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal (G (T • u.1.derivOrlicz t))
  by_cases hL : L = ⊤
  · rw [hL, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hC₁, EReal.neg_top, EReal.bot_sub]
    exact bot_le
  · have hG_real : MeasureTheory.IsRealGFunction G := Fact.out
    have hu_meas : MeasureTheory.AEStronglyMeasurable
        (u.1.derivOrlicz : ℝ → PhaseSpace n) (MeasureTheory.volume.restrict (Set.Ioo 0 T)) :=
      MeasureTheory.AnisoOrliczSpace.aestronglyMeasurable u.1.derivOrlicz
    have hintG : MeasureTheory.IntegrableOn
        (fun t ↦ G (T • u.1.derivOrlicz t)) (Set.Ioo 0 T) := by
      refine ⟨hG_real.continuous.comp_aestronglyMeasurable (hu_meas.const_smul T), ?_⟩
      change ∫⁻ t in Set.Ioo 0 T, ‖G (T • u.1.derivOrlicz t)‖ₑ < ⊤
      have hcongr : ∫⁻ t in Set.Ioo 0 T, ‖G (T • u.1.derivOrlicz t)‖ₑ = L :=
        lintegral_congr fun t ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG_real.nonneg _)]
      rw [hcongr]
      exact lt_top_iff_ne_top.2 hL
    have hL_eq : L = ENNReal.ofReal (∫ t in (0 : ℝ)..T, G (T • u.1.derivOrlicz t)) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hintG
          (Filter.Eventually.of_forall fun t ↦ hG_real.nonneg _)]
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, G (T • u.1.derivOrlicz t) :=
      intervalIntegral.integral_nonneg hT.le fun t _ ↦ hG_real.nonneg _
    rw [hL_eq, EReal.coe_ennreal_ofReal, sup_of_le_left hint_nn, ← EReal.coe_mul,
      ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hbound u hintG

end SymplecticQuadraticBounds

section PeriodicNormEquivalence

/-- Equivalence of `‖intervalMean T u‖ + ‖u.derivOrlicz‖` and the full Sobolev norm on
`AnisoOrliczSobolevPeriodic E φ T` (`propos:noprmas_equi`). -/
theorem periodicSobolev_norm_equiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} [Fact (MeasureTheory.IsRealGFunction φ)] {T : ℝ} (hT : 0 < T) :
    ∃ C > (0 : ℝ), ∀ u : MeasureTheory.AnisoOrliczSobolevPeriodic E φ T,
      ‖MeasureTheory.intervalMean T (u : MeasureTheory.AnisoOrliczSobolev E φ T)‖ +
        ‖(u : MeasureTheory.AnisoOrliczSobolev E φ T).derivOrlicz‖ ≤
        C * ‖(u : MeasureTheory.AnisoOrliczSobolev E φ T)‖ ∧
      ‖(u : MeasureTheory.AnisoOrliczSobolev E φ T)‖ ≤
        C * (‖MeasureTheory.intervalMean T (u : MeasureTheory.AnisoOrliczSobolev E φ T)‖ +
          ‖(u : MeasureTheory.AnisoOrliczSobolev E φ T).derivOrlicz‖) :=
  MeasureTheory.anisoOrliczSobolevPeriodic_norm_equiv hT

end PeriodicNormEquivalence

section QuadraticAndSeparableWitnesses

/-- A positive-definite matrix `A` defines a finite-valued Trudinger $G$-function `quadG A`. -/
theorem quadG_isRealGFunction {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    MeasureTheory.IsRealGFunction (MeasureTheory.quadG A) :=
  MeasureTheory.isRealGFunction_quadG hA

/-- The complementary function of `quadG A` for positive-definite `A` is `quadG A⁻¹`. -/
theorem realGConj_quadG {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    MeasureTheory.realGConj (MeasureTheory.quadG A) = MeasureTheory.quadG A⁻¹ :=
  MeasureTheory.realGConj_quadG hA

/-- Characterization of symplectic quadratic $G$-functions: for
positive-definite `A`, `quadG A` is symplectic iff `A ∈ Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem quadG_isSymplectic_iff {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    IsSymplecticGFunction (MeasureTheory.quadG A) ↔
      A ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [isSymplecticGFunction_iff]
  exact MeasureTheory.isSymplecticGFunction_quadratic_iff hA

/-- Block-diagonal symplectic witness: `quadG (fromBlocks C 0 0 C⁻¹)` is symplectic whenever `C`
is symmetric positive-definite. -/
theorem blockDiag_isSymplectic {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hCsymm : C.IsSymm) (hC : C.PosDef) :
    IsSymplecticGFunction (MeasureTheory.quadG (Matrix.fromBlocks C 0 0 C⁻¹)) := by
  rw [isSymplecticGFunction_iff]
  exact MeasureTheory.isSymplecticGFunction_blockDiag hCsymm hC

/-- Separable symplectic witness: `(q, p) ↦ φ q + realGConj φ p` is symplectic whenever `φ` is a
finite-valued $G$-function with finite conjugate everywhere. -/
theorem sepSymplecticG_isSymplectic {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : MeasureTheory.IsRealGFunction φ)
    (hfin : ∀ y, MeasureTheory.gConj (fun x ↦ (φ x : EReal)) y ≠ ⊤) :
    IsSymplecticGFunction (MeasureTheory.sepSymplecticG φ) := by
  rw [isSymplecticGFunction_iff]
  exact MeasureTheory.isSymplecticGFunction_prod_add_realGConj hφ hfin

private lemma quadG_smul {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (c : ℝ)
    (x : PhaseSpace n) :
    MeasureTheory.quadG A (c • x) = c ^ 2 * MeasureTheory.quadG A x := by
  simp only [MeasureTheory.quadG_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- Quadratic $N$-function growth conditions for positive-definite `A`: `quadG A` satisfies a
quadratic lower bound `k * ‖x‖^2 ≤ quadG A x`, superlinearity at `∞`, and sublinearity near `0`. -/
theorem quadG_nFunction_growth {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    (∃ k > (0 : ℝ), ∀ x : PhaseSpace n, k * ‖x‖ ^ 2 ≤ MeasureTheory.quadG A x) ∧
      Filter.Tendsto (fun x : PhaseSpace n ↦ MeasureTheory.quadG A x / ‖x‖)
        (Bornology.cobounded (PhaseSpace n)) Filter.atTop ∧
      Filter.Tendsto (fun x : PhaseSpace n ↦ MeasureTheory.quadG A x / ‖x‖)
        (𝓝[≠] (0 : PhaseSpace n)) (𝓝 0) := by
  have hreal := quadG_isRealGFunction hA
  have hquad_low : ∃ k > (0 : ℝ), ∀ x : PhaseSpace n, k * ‖x‖ ^ 2 ≤ MeasureTheory.quadG A x := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      simp
    · have : NeZero n := ⟨hn⟩
      let u₁ : PhaseSpace n := EuclideanSpace.single (Sum.inl 0) 1
      have hu₁ : u₁ ∈ Metric.sphere (0 : PhaseSpace n) 1 := by simp [u₁]
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        (isCompact_sphere (0 : PhaseSpace n) 1).exists_isMinOn ⟨u₁, hu₁⟩
          hreal.continuous.continuousOn
      have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
      have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
        have h0 : u₀ = 0 := WithLp.ofLp_injective 2 h
        rw [h0, norm_zero] at hu₀_norm
        norm_num at hu₀_norm
      have hk_pos : 0 < MeasureTheory.quadG A u₀ := by
        rw [MeasureTheory.quadG_apply]
        have hdot : ⟪WithLp.toLp 2 (A.mulVec u₀.ofLp), u₀⟫_ℝ =
            u₀.ofLp ⬝ᵥ A.mulVec u₀.ofLp := by
          simp [PiLp.inner_apply, dotProduct]
        rw [hdot]
        exact mul_pos (by norm_num) (hA.dotProduct_mulVec_pos hu₀_ne)
      refine ⟨MeasureTheory.quadG A u₀, hk_pos, fun x ↦ ?_⟩
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      set u : PhaseSpace n := ‖x‖⁻¹ • x
      have hu_mem : u ∈ Metric.sphere (0 : PhaseSpace n) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hx_eq : x = ‖x‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      calc MeasureTheory.quadG A u₀ * ‖x‖ ^ 2
          ≤ MeasureTheory.quadG A u * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hu₀_min hu_mem) (sq_nonneg _)
        _ = ‖x‖ ^ 2 * MeasureTheory.quadG A u := by ring
        _ = MeasureTheory.quadG A (‖x‖ • u) := (quadG_smul A ‖x‖ u).symm
        _ = MeasureTheory.quadG A x := by rw [← hx_eq]
  obtain ⟨k, hk, hlow⟩ := hquad_low
  refine ⟨⟨k, hk, hlow⟩, ?_, ?_⟩
  · refine Filter.tendsto_atTop_mono' _ ?_
      (tendsto_norm_cobounded_atTop.const_mul_atTop hk)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with x hx
    rw [le_div_iff₀ hx]
    calc k * ‖x‖ * ‖x‖ = k * ‖x‖ ^ 2 := by ring
      _ ≤ MeasureTheory.quadG A x := hlow x
  · let L₀ : PhaseSpace n →ₗ[ℝ] PhaseSpace n :=
      { toFun := fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp)
        map_add' := fun x y ↦ by simp [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
        map_smul' := fun c x ↦ by simp [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul] }
    let L : PhaseSpace n →L[ℝ] PhaseSpace n := L₀.toContinuousLinearMap
    have hup : ∀ x : PhaseSpace n, MeasureTheory.quadG A x ≤ ((1 / 2 : ℝ) * ‖L‖) * ‖x‖ ^ 2 := by
      intro x
      rw [MeasureTheory.quadG_apply]
      have h1 : ⟪WithLp.toLp 2 (A.mulVec x.ofLp), x⟫_ℝ = ⟪L x, x⟫_ℝ := rfl
      rw [h1]
      have hcs : ⟪L x, x⟫_ℝ ≤ ‖L x‖ * ‖x‖ := real_inner_le_norm (L x) x
      have hL : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      nlinarith [norm_nonneg x, norm_nonneg L]
    have ht0 : Filter.Tendsto (fun x : PhaseSpace n ↦ ((1 / 2 : ℝ) * ‖L‖) * ‖x‖)
        (𝓝[≠] (0 : PhaseSpace n)) (𝓝 0) := by
      have hc : Continuous (fun x : PhaseSpace n ↦ ((1 / 2 : ℝ) * ‖L‖) * ‖x‖) :=
        continuous_const.mul continuous_norm
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 ?_ ?_
    · filter_upwards with x
      exact div_nonneg (hreal.nonneg x) (norm_nonneg x)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [div_le_iff₀ hx_pos]
      calc MeasureTheory.quadG A x ≤ ((1 / 2 : ℝ) * ‖L‖) * ‖x‖ ^ 2 := hup x
        _ = ((1 / 2 : ℝ) * ‖L‖) * ‖x‖ * ‖x‖ := by ring

end QuadraticAndSeparableWitnesses

section SymplecticEmbeddingAndBanachSpace

private lemma isRealGFunction_comp_symplecticJ {n : ℕ} {φ : PhaseSpace n → ℝ}
    (hφ : MeasureTheory.IsRealGFunction φ) :
    MeasureTheory.IsRealGFunction (fun x : PhaseSpace n ↦ φ (symplecticJ n x)) := by
  refine ⟨fun x ↦ hφ.nonneg _, ?_, ?_, by simp [map_zero, hφ.map_zero],
    fun x ↦ by simp [map_neg, hφ.map_neg], ?_⟩
  · simpa [Function.comp_def, symplecticJ_apply] using
      hφ.convexOn.comp_linearMap (MeasureTheory.symplecticJ n).toLinearMap
  · rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨R, -, hR⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : PhaseSpace n)).eventually_iff.mp
        (hφ.tendsto_cobounded.eventually (Filter.eventually_ge_atTop B))
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with x hx
    refine hR ?_
    simpa [Metric.mem_closedBall, dist_zero_right, symplecticJ_apply,
      MeasureTheory.norm_symplecticJ] using hx
  · obtain ⟨δ, hδ, M, hM⟩ := hφ.exists_bdd_nhds_zero
    exact ⟨δ, hδ, M, fun x hx ↦
      hM _ (by simpa [symplecticJ_apply, MeasureTheory.norm_symplecticJ] using hx)⟩

/-- Quantitative symplectic embedding bound (`incrustsimplec`): for ANY `K > 0`, `C ≥ 0`
satisfying `realGConj G (J x) ≤ G (K • x) + C`,
`‖symplecticEmbedding hG hT u‖ ≤ K * (C * T + 1) * ‖u‖`. -/
theorem symplecticEmbedding_norm_le_of_constants {n : ℕ}
    {G : PhaseSpace n → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (MeasureTheory.IsRealGFunction G)]
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T : ℝ} (hT : 0 < T) {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hdom : ∀ x : PhaseSpace n,
      MeasureTheory.realGConj G (symplecticJ n x) ≤ G (K • x) + C)
    (u : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) G
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    ‖MeasureTheory.symplecticEmbedding (isSemiSymplecticGFunction_iff.1 hG) hT u‖ ≤
      K * (C * T + 1) * ‖u‖ := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 T)
  let φ₁ : PhaseSpace n → ℝ := fun x ↦ MeasureTheory.realGConj G (symplecticJ n x)
  have hφ₁ : MeasureTheory.IsRealGFunction φ₁ :=
    isRealGFunction_comp_symplecticJ Fact.out
  have hmod_eq : ∀ r : ℝ≥0,
      MeasureTheory.anisoModular (MeasureTheory.realGConj G)
        (fun t ↦ (r : ℝ)⁻¹ • MeasureTheory.symplecticJ n (u t)) μ =
        MeasureTheory.anisoModular φ₁ (fun t ↦ (r : ℝ)⁻¹ • u t) μ := fun r ↦ by
    simp only [MeasureTheory.anisoModular_apply, φ₁, symplecticJ_apply, map_smul]
  have helux_eq :
      MeasureTheory.anisoELuxemburgNorm (MeasureTheory.realGConj G)
        (fun t ↦ MeasureTheory.symplecticJ n (u t)) μ =
        MeasureTheory.anisoELuxemburgNorm φ₁ u μ := by
    simp only [MeasureTheory.anisoELuxemburgNorm_apply, hmod_eq]
  have hnorm_eq :
      ‖MeasureTheory.symplecticEmbedding (isSemiSymplecticGFunction_iff.1 hG) hT u‖ =
        MeasureTheory.anisoLuxemburgNorm φ₁ u μ := by
    rw [MeasureTheory.AnisoOrliczSpace.norm_def,
      MeasureTheory.anisoLuxemburgNorm_congr_ae
        (MeasureTheory.symplecticEmbedding_apply (isSemiSymplecticGFunction_iff.1 hG) hT u),
      MeasureTheory.anisoLuxemburgNorm_apply, helux_eq,
      MeasureTheory.anisoLuxemburgNorm_apply]
  have hle := (MeasureTheory.anisoLuxemburgNorm_le_of_ae_le_add hφ₁
    (isSemiSymplecticGFunction_iff.1 hG).isRealGFunction hK hC hdom
    (MeasureTheory.AnisoOrliczSpace.memAnisoOrlicz u)).2
  have hμ_real : μ.real Set.univ = T := by
    simp [μ, MeasureTheory.Measure.real, Real.volume_Ioo, hT.le]
  dsimp only [μ] at hnorm_eq hμ_real
  rw [hnorm_eq]
  simpa only [hμ_real, ← MeasureTheory.AnisoOrliczSpace.norm_def] using hle

/-- Existential symplectic embedding bound (`incrustsimplec`). -/
theorem symplecticEmbedding_norm_le {n : ℕ}
    {G : PhaseSpace n → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (MeasureTheory.IsRealGFunction G)]
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T : ℝ} (hT : 0 < T) :
    ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ x : PhaseSpace n,
        MeasureTheory.realGConj G (symplecticJ n x) ≤ G (K • x) + C) ∧
      ∀ u : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) G
          (MeasureTheory.volume.restrict (Set.Ioo 0 T)),
        ‖MeasureTheory.symplecticEmbedding (isSemiSymplecticGFunction_iff.1 hG) hT u‖ ≤
          K * (C * T + 1) * ‖u‖ := by
  simpa only [symplecticJ_apply] using
    MeasureTheory.symplecticEmbedding_norm_le (isSemiSymplecticGFunction_iff.1 hG) hT

/-- Anisotropic Orlicz Hölder inequality on `(0, T)`. -/
theorem holder_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → ℝ} {T : ℝ} (hT : 0 < T) [hG : Fact (MeasureTheory.IsRealGFunction G)]
    [hGc : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    (u : MeasureTheory.AnisoOrliczSpace E G
      (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (v : MeasureTheory.AnisoOrliczSpace E (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    |∫ t in (0 : ℝ)..T, ⟪v t, u t⟫_ℝ| ≤ 2 * ‖u‖ * ‖v‖ := by
  have hfin : ∀ y : E, MeasureTheory.gConj (fun z ↦ (G z : EReal)) y ≠ ⊤ :=
    MeasureTheory.gConj_ne_top_of_isRealGFunction_realGConj hG.out hGc.out
  have hint_eq : ∫ t in (0 : ℝ)..T, ⟪v t, u t⟫_ℝ =
      ∫ t, ⟪u t, v t⟫_ℝ ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ real_inner_comm _ _
  rw [hint_eq]
  exact MeasureTheory.AnisoOrliczSpace.abs_integral_inner_le hfin u v

/-- For a semi-symplectic $G$-function `G` and `0 < T`, `(L^G((0, T), ℝ^{2n}), ω)` is a symplectic
Banach space. -/
theorem anisoOrlicz_isSymplecticBanachSpace {n : ℕ}
    {G : PhaseSpace n → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (MeasureTheory.IsRealGFunction G)]
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T : ℝ} (hT : 0 < T) :
    IsSymplecticBanachSpace
      (MeasureTheory.AnisoOrliczSpace (PhaseSpace n) G
        (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
      (MeasureTheory.symplecticBilForm (isSemiSymplecticGFunction_iff.1 hG) hT) := by
  rw [isSymplecticBanachSpace_iff]
  exact MeasureTheory.isSymplecticBanachSpace_anisoOrlicz
    (isSemiSymplecticGFunction_iff.1 hG) hT

end SymplecticEmbeddingAndBanachSpace

section AdditionalLemmas

/-- Conjugate growth bound (`cota1` / ) with nonnegativity assumptions `0 ≤ β, γ`. -/
theorem prop_cota1_of_nonneg {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {H G : X → ℝ} (_hH : ConvexOn ℝ Set.univ H) (_hG_conv : ConvexOn ℝ Set.univ G)
    {β γ : ℝ} (_hβ : 0 ≤ β) (_hγ : 0 ≤ γ)
    (hacot : ∀ x, -β ≤ H x ∧ H x ≤ G x + γ)
    {r : ℝ} (hr : 1 < r) {u ξ : X}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ X) (fun x ↦ (H x : EReal)) u) :
    MeasureTheory.gConj (fun x ↦ (G x : EReal)) ξ ≠ ⊤ ∧
      MeasureTheory.realGConj G ξ ≤
        (1 / (r - 1)) * G (r • u) + (r / (r - 1)) * (β + γ) := by
  have hG_add : MeasureTheory.gConj (fun x ↦ ((G x + γ : ℝ) : EReal)) ξ =
      MeasureTheory.gConj (fun x ↦ (G x : EReal)) ξ - (γ : EReal) := by
    have hfn : (fun x ↦ ((G x + γ : ℝ) : EReal)) = fun x ↦ (G x : EReal) + (γ : EReal) := by
      ext x; rw [EReal.coe_add]
    rw [hfn, MeasureTheory.gConj_def, TauCeti.fenchelConjugate_add_const, ← MeasureTheory.gConj_def]
  have hle_conj : MeasureTheory.gConj (fun x ↦ (G x : EReal)) ξ - (γ : EReal) ≤
      MeasureTheory.gConj (fun x ↦ (H x : EReal)) ξ := by
    rw [← hG_add, MeasureTheory.gConj_def, MeasureTheory.gConj_def]
    exact TauCeti.fenchelConjugate_antitone (innerₗ X)
      (fun x ↦ EReal.coe_le_coe_iff.2 (hacot x).2) ξ
  have hH_eq : MeasureTheory.gConj (fun x ↦ (H x : EReal)) ξ =
      ((⟪u, ξ⟫_ℝ - H u : ℝ) : EReal) := by
    rw [MeasureTheory.gConj_def, TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ X) hξ,
      innerₗ_apply_apply, EReal.coe_sub]
  have hG_ne_top : MeasureTheory.gConj (fun x ↦ (G x : EReal)) ξ ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_sub_coe, hH_eq] at hle_conj
    exact EReal.coe_ne_top _ (top_unique hle_conj)
  have hG_ne_bot : MeasureTheory.gConj (fun x ↦ (G x : EReal)) ξ ≠ ⊥ := by
    rw [MeasureTheory.gConj_def]
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ X) (x := 0) (EReal.coe_ne_top _) ξ
  have hG_coe : (MeasureTheory.realGConj G ξ : EReal) =
      MeasureTheory.gConj (fun x ↦ (G x : EReal)) ξ := by
    rw [MeasureTheory.realGConj_apply]
    exact EReal.coe_toReal hG_ne_top hG_ne_bot
  have hstep1 : MeasureTheory.realGConj G ξ - γ ≤ ⟪u, ξ⟫_ℝ - H u := by
    rw [hH_eq, ← hG_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_conj
    exact hle_conj
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ X) (fun x ↦ (G x : EReal)) (r • u) ξ
  rw [innerₗ_apply_apply, ← MeasureTheory.gConj_def, ← hG_coe, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, real_inner_smul_left] at hfy
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1_pos : 0 < r - 1 := sub_pos.2 hr
  have hstep2 : ⟪u, ξ⟫_ℝ ≤ (1 / r) * MeasureTheory.realGConj G ξ + (1 / r) * G (r • u) := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith : r * ⟪u, ξ⟫_ℝ ≤
      MeasureTheory.realGConj G ξ + G (r • u)) (one_div_nonneg.2 hr_pos.le)
    rw [← mul_assoc, one_div_mul_cancel hr_pos.ne', one_mul] at hmul
    linarith
  have hcomb : (1 - 1 / r) * MeasureTheory.realGConj G ξ ≤
      (1 / r) * G (r • u) + (β + γ) := by
    linarith [(hacot u).1]
  have hfinal := mul_le_mul_of_nonneg_left hcomb (div_nonneg hr_pos.le hr1_pos.le)
  have hcoeff1 : (r / (r - 1)) * (1 - 1 / r) = 1 := by
    field_simp [hr_pos.ne', hr1_pos.ne']
  have hcoeff2 : (r / (r - 1)) * (1 / r) = 1 / (r - 1) := by
    field_simp [hr_pos.ne', hr1_pos.ne']
  refine ⟨hG_ne_top, ?_⟩
  calc MeasureTheory.realGConj G ξ
      = (r / (r - 1)) * ((1 - 1 / r) * MeasureTheory.realGConj G ξ) := by
        rw [← mul_assoc, hcoeff1, one_mul]
    _ ≤ (r / (r - 1)) * ((1 / r) * G (r • u) + (β + γ)) := hfinal
    _ = (1 / (r - 1)) * G (r • u) + (r / (r - 1)) * (β + γ) := by
        rw [mul_add, ← mul_assoc, hcoeff2]

/-- Conjugate growth bound (`cota1` / ) with strict positivity `0 < β, γ`. -/
theorem prop_cota1 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {H G : X → ℝ} (hH : ConvexOn ℝ Set.univ H) (hG_conv : ConvexOn ℝ Set.univ G)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hacot : ∀ x, -β ≤ H x ∧ H x ≤ G x + γ)
    {r : ℝ} (hr : 1 < r) {u ξ : X}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ X) (fun x ↦ (H x : EReal)) u) :
    MeasureTheory.gConj (fun x ↦ (G x : EReal)) ξ ≠ ⊤ ∧
      MeasureTheory.realGConj G ξ ≤
        (1 / (r - 1)) * G (r • u) + (r / (r - 1)) * (β + γ) :=
  prop_cota1_of_nonneg hH hG_conv hβ.le hγ.le hacot hr hξ

/-- Anisotropic Poincaré–Wirtinger inequality (`lem:inclusion orliczII` / ),
extended modular form. -/
theorem aniso_poincare_wirtinger {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ}
    (hφ : MeasureTheory.IsRealGFunction φ) {T : ℝ} (hT : 0 < T)
    {u u' : ℝ → E} (hu' : MeasureTheory.IntegrableOn u' (Set.Ioo 0 T))
    (hftc : ∀ s ∈ Set.Icc 0 T, u s = u 0 + ∫ r in (0 : ℝ)..s, u' r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ENNReal.ofReal (φ (MeasureTheory.intervalOscillation T u t)) ≤
      ENNReal.ofReal T⁻¹ * ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (φ (T • u' s)) :=
  MeasureTheory.aniso_poincare_wirtinger hφ hT hu' hftc ht

/-- Anisotropic Poincaré–Wirtinger inequality (`lem:inclusion orliczII` / ),
Bochner integral form. -/
theorem aniso_poincare_wirtinger_bochner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ}
    (hφ : MeasureTheory.IsRealGFunction φ) {T : ℝ} (hT : 0 < T)
    {u u' : ℝ → E} (hu' : MeasureTheory.IntegrableOn u' (Set.Ioo 0 T))
    (hftc : ∀ s ∈ Set.Icc 0 T, u s = u 0 + ∫ r in (0 : ℝ)..s, u' r)
    (hintφ : MeasureTheory.IntegrableOn (fun s ↦ φ (T • u' s)) (Set.Ioo 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    φ (MeasureTheory.intervalOscillation T u t) ≤ T⁻¹ * ∫ s in (0 : ℝ)..T, φ (T • u' s) :=
  MeasureTheory.aniso_poincare_wirtinger_bochner hφ hT hu' hftc hintφ ht

/-- Ruf's dual norm characterization (`lem:6.2ruf` / ). -/
theorem dual_norm_characterization_ruf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : E → ℝ}
    (hG : MeasureTheory.IsRealGFunction G)
    (hG_conj : MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))
    {T : ℝ} {u : ℝ → E}
    (hu : MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    {K : ℝ} (hK : 0 < K)
    (hbdd : ∀ ψ : ℝ → E,
      MeasureTheory.AEStronglyMeasurable ψ (MeasureTheory.volume.restrict (Set.Ioo 0 T)) →
      MeasureTheory.MemLp ψ ∞ (MeasureTheory.volume.restrict (Set.Ioo 0 T)) →
      |∫ t in Set.Ioo 0 T, ⟪u t, ψ t⟫_ℝ| ≤
        K * MeasureTheory.anisoLuxemburgNorm G ψ (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    MeasureTheory.MemAnisoOrlicz (MeasureTheory.realGConj G) u
        (MeasureTheory.volume.restrict (Set.Ioo 0 T)) ∧
      MeasureTheory.anisoLuxemburgNorm (MeasureTheory.realGConj G) u
        (MeasureTheory.volume.restrict (Set.Ioo 0 T)) ≤ K :=
  ⟨MeasureTheory.memAnisoOrlicz_realGConj_of_abs_integral_inner_le hG hG_conj hu hK hbdd,
    MeasureTheory.anisoLuxemburgNorm_realGConj_le_of_abs_integral_inner_le hG hG_conj hu hK hbdd⟩

end AdditionalLemmas

section OrliczFiniteSubspaceRemark

/-- The closed subspace `E^φ` (`orliczFiniteSubspace φ T`) is always a submodule of `L^φ`. -/
theorem orliczFiniteSubspace_le_top {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T : ℝ) :
    orliczFiniteSubspace φ T ≤ ⊤ :=
  le_top

/-- When `φ` satisfies the anisotropic $\Delta_2$-condition, `orliczFiniteSubspace φ T = ⊤`. -/
theorem orliczFiniteSubspace_eq_top_of_delta2 {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (MeasureTheory.IsRealGFunction φ)] (T : ℝ)
    (hd2 : MeasureTheory.SatisfiesRealAnisoDelta2 φ) :
    orliczFiniteSubspace φ T = ⊤ := by
  rw [orliczFiniteSubspace_eq_anisoOrliczFiniteSubmodule]
  exact MeasureTheory.anisoOrliczFiniteSubmodule_eq_top_of_delta2 hd2

end OrliczFiniteSubspaceRemark

end

end Papers.arxiv_2608_19289
