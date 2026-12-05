module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02614.Sensitivity
public import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Probability.Density

/-!
# Reduced Resolvent, Correlation Laplace Transform, and Autocorrelation RP Theory

Formalizes Section 2.3 (resolvent block identities and correlation transforms) and Section 3
(RP autocorrelation early-warning expansions and conjugate observables) of Chekroun and Lucarini
(`arXiv:2609.02614v1`):

1. **Reduced resolvent & block Laurent formula (Eqs. 34--35)**:
   `RPWindow.exists_hasGrowthBound_zero`, `reducedResolvent`, `resolvent_centeringProj_eq`,
   `l2Mean_resolvent_centeredObs`, and global algebraic block identity `resolvent_comp_proj`.
2. **Correlation Laplace transform (Eqs. 36--38)**: `corrTransform`, resolvent pairing
   `corrTransform_eq_pairL2_resolvent`, RP spectral-block expansion `corrTransform_rp_expansion`,
   and the remainder bound `norm_corrTransform_rem_le`.
3. **Autocorrelation & response-correlation duality (Eqs. 48--50, Sec. 3)**: `autocorrRP`,
   `corrResidue`, `autocorrRP_rp_expansion`, `integratedAutocorr`,
   `integratedAutocorr_eq_neg_pairL2_poissonCorrector`, `IsConjugateObs`, and
   `rpResponseResidue_eq_pairL2_conjugateObs`.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti TauCeti.Contour TauCeti.Semigroups
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section FinsetHelpers

private lemma finset_sum_induction {ι α F : Type*} [AddCommMonoid F] (P : (α → F) → Prop)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v)) (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, P (f i)) : P (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun a ↦ ∑ _ ∈ (∅ : Finset ι), f _ a) = 0 from funext fun _ ↦ Finset.sum_empty]
    exact h0
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = f i + fun a ↦ ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum]
    exact hadd _ _ (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum' {ι α F : Type*} [TopologicalSpace α] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) :=
  finset_sum_induction Continuous continuous_const (fun _ _ hu hv ↦ hu.add hv) s hf

private lemma integrableOn_finset_sum' {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) : IntegrableOn (fun a ↦ ∑ i ∈ s, f i a) t μ :=
  finset_sum_induction (fun u ↦ IntegrableOn u t μ) integrableOn_zero
    (fun _ _ hu hv ↦ hu.add hv) s hf

private lemma integral_finset_sum' {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ := by
      simpa only [← integrableOn_univ] using
        integrableOn_finset_sum' s (fun j hj ↦ (h2 j hj).integrableOn)
    simpa only [Finset.sum_insert hi] using
      (MeasureTheory.integral_add h1 hsum).trans (by rw [ih h2])

end FinsetHelpers

section ReducedResolventAndBlocks

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private lemma norm_centeringProj_le : ‖centeringProj μ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [centeringProj_apply, one_mul, Lp.norm_const (μ := μ) (p := 2) _ (by norm_num)]
  simpa [measureReal_def] using norm_l2Mean_le μ f

private lemma exists_bound_pow_mul_exp_of_neg {a : ℝ} (ha : a < 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (a * t) ≤ C := by
  have hy : Tendsto (fun t : ℝ ↦ (-a) * t) atTop atTop :=
    Tendsto.const_mul_atTop (neg_pos.mpr ha) tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (a * t)) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hy).const_mul ((-a)⁻¹ ^ k)
    rw [mul_zero] at h0
    refine h0.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    calc (-a)⁻¹ ^ k * ((-a * t) ^ k * Real.exp (-(-a * t)))
        = ((-a)⁻¹ * (-a * t)) ^ k * Real.exp (a * t) := by
          rw [← mul_assoc, ← mul_pow, neg_mul, neg_neg]
      _ = t ^ k * Real.exp (a * t) := by
          rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr ha.ne), one_mul]
  obtain ⟨R, hR⟩ := (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ k * Real.exp (a * t)) (Set.Icc 0 (max R 0)) :=
    ((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_max_right R 0)) hcont
  refine ⟨max 1 (t₀ ^ k * Real.exp (a * t₀)), le_trans zero_le_one (le_max_left _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t (max R 0) with hle | hgt
  · exact (ht₀ ⟨ht, hle⟩).trans (le_max_right _ _)
  · have hlt := hR t (le_trans (le_max_left R 0) hgt.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le)]
      at hlt
    exact hlt.le.trans (le_max_left _ _)

private lemma norm_rpBlockExp_le_of_re_lt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →ₗ.[ℂ] E) {lam : ℂ} (hlam : lam.re < 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖rpBlockExp A lam m (t : ℂ)‖ ≤ C := by
  choose Ck hCk0 hCk using fun k : ℕ ↦ exists_bound_pow_mul_exp_of_neg hlam k
  refine ⟨∑ k ∈ Finset.range m,
      (Ck k / (Nat.factorial k : ℝ)) * ‖A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam‖,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hCk0 k) (by positivity)) (norm_nonneg _),
    fun t ht ↦ ?_⟩
  rw [rpBlockExp_def, norm_smul, Complex.norm_exp,
    show (lam * (t : ℂ)).re = lam.re * t by simp [Complex.mul_re]]
  calc Real.exp (lam.re * t) * ‖∑ k ∈ Finset.range m, _‖
      ≤ Real.exp (lam.re * t) * ∑ k ∈ Finset.range m,
          ‖((t : ℂ) ^ k / (Nat.factorial k : ℂ)) •
            (A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ k ∈ Finset.range m,
          ((t ^ k * Real.exp (lam.re * t)) / (Nat.factorial k : ℝ)) *
            ‖A.pointRieszNilpotent lam ^ k * A.pointRieszProjection lam‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
          Complex.norm_natCast]
        ring
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by gcongr; exact hCk k t ht

/-- Every `RPWindow` satisfies an `ω = 0` semigroup growth bound `HasGrowthBound 0 M`. -/
theorem RPWindow.exists_hasGrowthBound_zero (W : RPWindow α μ) :
    ∃ M : ℝ, W.semigroup.HasGrowthBound 0 M := by
  choose Cj hCj0 hCj using fun j : Fin W.numBlocks ↦
    norm_rpBlockExp_le_of_re_lt_zero W.generator (W.resonance_re_lt_zero j) (W.order j)
  let M : ℝ := 1 + (∑ j : Fin W.numBlocks, Cj j) + W.remConst
  have hM : 1 ≤ M := by
    have h1 : 0 ≤ ∑ j : Fin W.numBlocks, Cj j := Finset.sum_nonneg fun j _ ↦ hCj0 j
    linarith [W.remConst_pos]
  refine ⟨M, StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  let _ : NormedSpace ℝ (Lp ℂ 2 μ) := NormedSpace.complexToReal
  refine ContinuousLinearMap.opNorm_le_bound (W.semigroup.realOperator t)
    (le_trans zero_le_one hM) fun x ↦ ?_
  have hnorm : ‖W.op t.toNNReal‖ ≤ M := by
    rw [W.semigroup_rp_expansion t]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖centeringProj μ + ∑ j : Fin W.numBlocks,
        rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ)‖ ≤
        1 + ∑ j : Fin W.numBlocks, Cj j :=
      (norm_add_le _ _).trans (add_le_add norm_centeringProj_le
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hCj j t ht)))
    have h2 : ‖W.remainderOp t‖ ≤ W.remConst := by
      have hre := W.rem_norm_le t ht
      rw [W.remainderOp_def, W.op_def, W.generator_def]
      exact hre.trans (mul_le_of_le_one_right W.remConst_pos.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr W.remRate_pos.le) ht)))
    exact add_le_add h1 h2
  have hrop : ‖W.semigroup.realOperator t x‖ = ‖W.op t.toNNReal x‖ := by
    rw [W.op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
      StronglyContinuousSemigroup.realOperator_def]
  rw [hrop]
  exact (ContinuousLinearMap.le_opNorm (W.op t.toNNReal) x).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))

/-- Every `z : ℂ` with `0 < z.re` belongs to `W.generator.resolventSet`. -/
theorem RPWindow.mem_resolventSet_of_re_pos (W : RPWindow α μ) {z : ℂ} (hz : 0 < z.re) :
    z ∈ W.generator.resolventSet := by
  obtain ⟨M, hb⟩ := W.exists_hasGrowthBound_zero
  rw [W.generator_def]
  exact W.semigroup.mem_resolventSet_complexGenerator W.isComplexLinear hb hz

/-- Laplace representation of `W.generator.resolvent z` on `{z | 0 < z.re}`. -/
theorem RPWindow.resolvent_apply_of_re_pos (W : RPWindow α μ) {z : ℂ} (hz : 0 < z.re)
    (g : Lp ℂ 2 μ) :
    W.generator.resolvent z g =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • W.op t.toNNReal g := by
  obtain ⟨M, hb⟩ := W.exists_hasGrowthBound_zero
  rw [W.generator_def, W.semigroup.resolvent_complexGenerator_apply W.isComplexLinear hb hz g]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [W.op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
    StronglyContinuousSemigroup.realOperator_def]

/-- **Reduced resolvent** `R_c(z; K) = R(z; K) (I - Π₀)` on centered observables (Eq. 34). -/
def reducedResolvent (W : RPWindow α μ) (z : ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  W.generator.resolvent z ∘L (1 - centeringProj μ)

theorem reducedResolvent_def (W : RPWindow α μ) (z : ℂ) :
    reducedResolvent W z = W.generator.resolvent z ∘L (1 - centeringProj μ) := by
  rw [reducedResolvent]

@[simp] theorem reducedResolvent_apply (W : RPWindow α μ) (z : ℂ) (g : Lp ℂ 2 μ) :
    reducedResolvent W z g = W.generator.resolvent z (centeredObs μ g) := by
  rw [reducedResolvent_def, ContinuousLinearMap.comp_apply, _root_.sub_apply, one_apply_eq_self,
    ← centeredObs_def]

theorem reducedResolvent_centeredObs (W : RPWindow α μ) (z : ℂ) (g : Lp ℂ 2 μ) :
    reducedResolvent W z (centeredObs μ g) = W.generator.resolvent z (centeredObs μ g) := by
  rw [reducedResolvent_apply, centeredObs_centeredObs]

theorem reducedResolvent_const (W : RPWindow α μ) (z : ℂ) (c : ℂ) :
    reducedResolvent W z (Lp.const 2 μ c) = 0 := by
  rw [reducedResolvent_apply, centeredObs_const, map_zero]

/-- Any `z ∈ W.generator.resolventSet` is nonzero because `K 1 = 0`. -/
theorem RPWindow.ne_zero_of_mem_resolventSet (W : RPWindow α μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) : z ≠ 0 := by
  intro h0; subst h0
  have heq := LinearPMap.eq_zero_of_apply_eq_smul hz
    ⟨Lp.const 2 μ (1 : ℂ), W.const_one_mem_generator_domain⟩
    (by rw [W.apply_generator_const_one, zero_smul])
  have h1 : Lp.const 2 μ (1 : ℂ) = 0 := congrArg Subtype.val heq
  have hmean := congrArg (l2Mean μ) h1
  rw [l2Mean_const, map_zero] at hmean
  exact one_ne_zero hmean

/-- On `centeringProj μ g`, `W.generator.resolvent z` acts as `z⁻¹` (Eq. 34 complement). -/
theorem RPWindow.resolvent_centeringProj_eq (W : RPWindow α μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (g : Lp ℂ 2 μ) :
    W.generator.resolvent z (centeringProj μ g) = z⁻¹ • centeringProj μ g := by
  have hc : centeringProj μ g = l2Mean μ g • Lp.const 2 μ (1 : ℂ) := by
    rw [centeringProj_apply]
    change (Lp.constL 2 μ ℂ) (l2Mean μ g) = l2Mean μ g • (Lp.constL 2 μ ℂ) 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hc, map_smul]
  have h1 : W.generator.resolvent z (Lp.const 2 μ (1 : ℂ)) = z⁻¹ • Lp.const 2 μ (1 : ℂ) := by
    have h := LinearPMap.resolvent_apply_of_apply_eq_smul hz
      ⟨Lp.const 2 μ (1 : ℂ), W.const_one_mem_generator_domain⟩
      (by rw [W.apply_generator_const_one, zero_smul])
    simpa using h
  rw [h1, smul_comm]

/-- Resolvent decomposition `R(z; K) g = z⁻¹ Π₀ g + R_c(z; K) g` (Eq. 34). -/
theorem RPWindow.resolvent_eq_inv_centeringProj_add_reducedResolvent (W : RPWindow α μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (g : Lp ℂ 2 μ) :
    W.generator.resolvent z g = z⁻¹ • centeringProj μ g + reducedResolvent W z g := by
  rw [reducedResolvent_apply, centeredObs_def, map_sub, W.resolvent_centeringProj_eq hz,
    add_sub_cancel]

/-- The resolvent preserves the centered subspace `l2Mean μ (R(z; K) g^c) = 0`. -/
@[simp] theorem RPWindow.l2Mean_resolvent_centeredObs (W : RPWindow α μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (g : Lp ℂ 2 μ) :
    l2Mean μ (W.generator.resolvent z (centeredObs μ g)) = 0 := by
  have hz0 : z ≠ 0 := W.ne_zero_of_mem_resolventSet hz
  have hm := congrArg (l2Mean μ) (LinearPMap.smul_sub_apply_resolvent hz (centeredObs μ g))
  rw [map_sub, map_smul, l2Mean_generator_eq_zero, sub_zero, l2Mean_centeredObs, smul_eq_mul,
    mul_eq_zero] at hm
  exact hm.resolve_left hz0

/-- **RP spectral-block resolvent identity (Eq. 35)**: for every `z ∈ K.resolventSet \ {λ_j}`,
`R(z; K) Π_j = ∑_{k=0}^{m_j - 1} (z - λ_j)^{-(k+1)} N_j^k Π_j`. -/
theorem RPWindow.resolvent_comp_proj (W : RPWindow α μ) (j : Fin W.numBlocks) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (hzj : z ≠ W.resonance j) :
    W.generator.resolvent z ∘L W.proj j =
      ∑ k ∈ Finset.range (W.order j),
        (((z - W.resonance j) ^ (k + 1))⁻¹) • (W.nilp j ^ k * W.proj j) := by
  ext1 x
  let lam := W.resonance j; let m := W.order j
  let term : ℕ → Lp ℂ 2 μ := fun k ↦ (W.nilp j ^ k * W.proj j) x
  have hdz : z - lam ≠ 0 := sub_ne_zero.mpr hzj
  let S : W.generator.domain := ∑ k ∈ Finset.range m,
    (((z - lam) ^ (k + 1))⁻¹) • ⟨term k, W.nilp_pow_mul_proj_mem_domain x j k⟩
  have hS_val : (S : Lp ℂ 2 μ) = ∑ k ∈ Finset.range m, (((z - lam) ^ (k + 1))⁻¹) • term k := by
    simp [S, term]
  have htele : z • (S : Lp ℂ 2 μ) - W.generator S = W.proj j x := by
    rw [hS_val, Finset.smul_sum]
    change (∑ k ∈ Finset.range m, z • (((z - lam) ^ (k + 1))⁻¹ • term k)) -
      W.generator.toFun (∑ k ∈ Finset.range m, (((z - lam) ^ (k + 1))⁻¹) •
        ⟨term k, W.nilp_pow_mul_proj_mem_domain x j k⟩) = _
    rw [map_sum, ← Finset.sum_sub_distrib]
    have hstep : ∀ k ∈ Finset.range m,
        z • (((z - lam) ^ (k + 1))⁻¹ • term k) -
          W.generator.toFun ((((z - lam) ^ (k + 1))⁻¹) •
            ⟨term k, W.nilp_pow_mul_proj_mem_domain x j k⟩) =
          ((z - lam) ^ k)⁻¹ • term k - ((z - lam) ^ (k + 1))⁻¹ • term (k + 1) := fun k _ ↦ by
      change z • (((z - lam) ^ (k + 1))⁻¹ • term k) -
        W.generator (((z - lam) ^ (k + 1))⁻¹ • ⟨term k, W.nilp_pow_mul_proj_mem_domain x j k⟩) = _
      rw [W.generator.map_smul]
      have hrec := LinearPMap.apply_pointRieszNilpotent_pow_mul_pointRieszProjection
        (W.isFinitePole_generator j).isIsolated k x
      have hsubk : (⟨(W.generator.pointRieszNilpotent lam ^ k *
          W.generator.pointRieszProjection lam) x,
          LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain
            (W.isFinitePole_generator j).isIsolated k x⟩ : W.generator.domain) =
          ⟨term k, W.nilp_pow_mul_proj_mem_domain x j k⟩ :=
        Subtype.ext (by simp [term, W.nilp_def, W.proj_def, lam])
      rw [hsubk] at hrec
      rw [hrec, smul_add, smul_smul, smul_smul, ← W.nilp_def, ← W.proj_def]
      have hsub_coeff : (z * ((z - lam) ^ (k + 1))⁻¹ - ((z - lam) ^ (k + 1))⁻¹ * lam) • term k =
          ((z - lam) ^ k)⁻¹ • term k := by
        congr 1; rw [pow_succ]; field_simp [hdz]
      change (z * ((z - lam) ^ (k + 1))⁻¹) • term k -
          ((((z - lam) ^ (k + 1))⁻¹ * lam) • term k +
            ((z - lam) ^ (k + 1))⁻¹ • term (k + 1)) =
        ((z - lam) ^ k)⁻¹ • term k - ((z - lam) ^ (k + 1))⁻¹ • term (k + 1)
      rw [sub_add_eq_sub_sub, ← sub_smul, hsub_coeff]
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub' (fun k ↦ ((z - lam) ^ k)⁻¹ • term k) m]
    have hm0 : term m = 0 := by
      dsimp [term, m]; rw [W.nilp_pow_order, zero_mul, _root_.zero_apply]
    rw [hm0, smul_zero, sub_zero, pow_zero, inv_one, one_smul]
    dsimp [term]; rw [pow_zero, one_mul]
  have happ := congrArg (W.generator.resolvent z) htele
  rw [LinearPMap.resolvent_smul_sub_apply hz S] at happ
  simpa [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply, hS_val, term, lam, m]
    using happ.symm

end ReducedResolventAndBlocks

section CorrelationTransform

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Laplace transform of cross-correlation** `Ĉ_{f,g}(z) = ∫₀^∞ e^{-zt} μ(f^c P_t g^c) dt`
(Eq. 36). -/
def corrTransform (W : RPWindow α μ) (f g : Lp ℂ 2 μ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) *
    pairL2 μ (centeredObs μ f) (W.op t.toNNReal (centeredObs μ g))

theorem corrTransform_def (W : RPWindow α μ) (f g : Lp ℂ 2 μ) (z : ℂ) :
    corrTransform W f g z =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) *
        pairL2 μ (centeredObs μ f) (W.op t.toNNReal (centeredObs μ g)) := by
  rw [corrTransform]

/-- Bochner integrability of `t ↦ e^{-zt} • P_t g^c` on `(0, ∞)` when `0 < z.re`. -/
theorem integrableOn_cexp_neg_mul_op_centeredObs (W : RPWindow α μ) (g : Lp ℂ 2 μ) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • W.op t.toNNReal (centeredObs μ g))
      (Set.Ioi 0) := by
  obtain ⟨M, hb⟩ := W.exists_hasGrowthBound_zero
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (-(z * (t : ℂ))) • W.op t.toNNReal (centeredObs μ g)) := by
    have h1 : Continuous (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ)))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg
    have h2 : Continuous (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ g)) := by
      have heq : (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ g)) =
          fun t : ℝ ↦ W.semigroup.realOperator t (centeredObs μ g) := funext fun t ↦ by
        rw [W.op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
          StronglyContinuousSemigroup.realOperator_def]
      rw [heq]; exact W.semigroup.continuous_realOperator_apply _
    exact h1.smul h2
  refine Integrable.mono'
    (g := fun t : ℝ ↦ (M * ‖centeredObs μ g‖) * (t ^ 0 * Real.exp (-(z.re * t))))
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hz).const_mul (M * ‖centeredObs μ g‖))
    hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht ↦ ?_
  rw [norm_smul, Complex.norm_exp, show (-(z * (t : ℂ))).re = -(z.re * t) by simp [Complex.mul_re]]
  have hnorm : ‖W.op t.toNNReal (centeredObs μ g)‖ ≤ M * ‖centeredObs μ g‖ := by
    have hrop :
        W.op t.toNNReal (centeredObs μ g) = W.semigroup.realOperator t (centeredObs μ g) := by
      rw [W.op_def, StronglyContinuousSemigroup.complexLinearOperator_apply,
        StronglyContinuousSemigroup.realOperator_def]
    rw [hrop]
    have hbd := hb.bound t ht.le
    rw [zero_mul, Real.exp_zero, mul_one] at hbd
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
  calc Real.exp (-(z.re * t)) * ‖W.op t.toNNReal (centeredObs μ g)‖
      ≤ Real.exp (-(z.re * t)) * (M * ‖centeredObs μ g‖) :=
        mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = (M * ‖centeredObs μ g‖) * (t ^ 0 * Real.exp (-(z.re * t))) := by
        rw [pow_zero, one_mul]; ring

/-- **Resolvent representation of `corrTransform`** (Eq. 37):
for `0 < z.re`, `Ĉ_{f,g}(z) = μ(f^c R(z; K) g^c) = μ(f^c R_c(z; K) g)`. -/
theorem corrTransform_eq_pairL2_resolvent (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : 0 < z.re) :
    corrTransform W f g z =
      pairL2 μ (centeredObs μ f) (W.generator.resolvent z (centeredObs μ g)) := by
  rw [corrTransform_def, W.resolvent_apply_of_re_pos hz]
  have hint := (integrableOn_cexp_neg_mul_op_centeredObs W g hz).integrable
  have hcomm := (pairL2BL μ (centeredObs μ f)).integral_comp_comm hint
  rw [pairL2BL_apply] at hcomm
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [pairL2BL_apply, pairL2_smul_right]

/-- `corrTransform` expressed via the reduced resolvent `R_c(z; K)` (Eq. 37). -/
theorem corrTransform_eq_pairL2_reducedResolvent (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : 0 < z.re) :
    corrTransform W f g z = pairL2 μ (centeredObs μ f) (reducedResolvent W z g) := by
  rw [corrTransform_eq_pairL2_resolvent W f g hz, reducedResolvent_apply]

/-- **Analytic resolvent continuation of `corrTransform`**: `z ↦ μ(f^c R(z; K) g^c)`,
agreeing with the Laplace integral on `{0 < z.re}` and extending holomorphically to the full
resolvent set `W.generator.resolventSet` (and meromorphically at every RP resonance). -/
def corrSpectralFun (W : RPWindow α μ) (f g : Lp ℂ 2 μ) (z : ℂ) : ℂ :=
  pairL2 μ (centeredObs μ f) (W.generator.resolvent z (centeredObs μ g))

theorem corrSpectralFun_def (W : RPWindow α μ) (f g : Lp ℂ 2 μ) (z : ℂ) :
    corrSpectralFun W f g z =
      pairL2 μ (centeredObs μ f) (W.generator.resolvent z (centeredObs μ g)) := by
  rw [corrSpectralFun]

theorem corrTransform_eq_corrSpectralFun (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : 0 < z.re) : corrTransform W f g z = corrSpectralFun W f g z :=
  corrTransform_eq_pairL2_resolvent W f g hz

/-- `corrSpectralFun` is analytic on the entire resolvent set `W.generator.resolventSet`
(Eq. 37 analytic continuation past the imaginary axis). -/
theorem analyticOnNhd_corrSpectralFun (W : RPWindow α μ) (f g : Lp ℂ 2 μ) :
    AnalyticOnNhd ℂ (corrSpectralFun W f g) W.generator.resolventSet := by
  intro z hz
  have hres : AnalyticAt ℂ W.generator.resolvent z :=
    TauCeti.LinearPMap.analyticAt_resolvent hz
  have happ : AnalyticAt ℂ (fun w ↦ W.generator.resolvent w (centeredObs μ g)) z :=
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) (centeredObs μ g)).analyticAt _ |>.comp hres
  have hpair : AnalyticAt ℂ
      (fun w ↦ pairL2BL μ (centeredObs μ f) (W.generator.resolvent w (centeredObs μ g))) z :=
    (pairL2BL μ (centeredObs μ f)).analyticAt _ |>.comp happ
  have hfun : (fun w ↦ pairL2BL μ (centeredObs μ f)
      (W.generator.resolvent w (centeredObs μ g))) = corrSpectralFun W f g := funext fun w ↦ by
    rw [corrSpectralFun_def, pairL2BL_apply]
  rwa [hfun] at hpair

/-- `corrSpectralFun` is meromorphic at every finite-order RP resonance `W.resonance j`. -/
theorem meromorphicAt_corrSpectralFun (W : RPWindow α μ) (f g : Lp ℂ 2 μ)
    (j : Fin W.numBlocks) :
    MeromorphicAt (corrSpectralFun W f g) (W.resonance j) := by
  obtain ⟨n, hn⟩ := LinearPMap.meromorphicAt_resolvent_of_isFiniteSpectralPole
    (W.isFinitePole_generator j)
  let L : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →L[ℂ] ℂ :=
    (pairL2BL μ (centeredObs μ f)).comp
      (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) (centeredObs μ g))
  have hL : AnalyticAt ℂ (fun w ↦ L ((w - W.resonance j) ^ n • W.generator.resolvent w))
      (W.resonance j) :=
    (L.analyticAt _).comp hn
  refine ⟨n, hL.congr (Eventually.of_forall fun w ↦ ?_)⟩
  simp only [L, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    pairL2BL_apply, ← corrSpectralFun_def]

/-- **Boundary limit on the imaginary axis (Eq. 37)**: for `iω ∈ ρ(K)`,
`Ĉ_{f,g}(η + iω) → corrSpectralFun W f g (iω)` as `η ↓ 0`. -/
theorem tendsto_corrTransform_boundary (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {ω : ℝ}
    (hω : Complex.I * (ω : ℂ) ∈ W.generator.resolventSet) :
    Tendsto (fun η : ℝ ↦ corrTransform W f g ((η : ℂ) + Complex.I * (ω : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (corrSpectralFun W f g (Complex.I * (ω : ℂ)))) := by
  have hcont : ContinuousAt (corrSpectralFun W f g) (Complex.I * (ω : ℂ)) :=
    (analyticOnNhd_corrSpectralFun W f g _ hω).continuousAt
  have harg : Tendsto (fun η : ℝ ↦ (η : ℂ) + Complex.I * (ω : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (ω : ℂ))) := by
    have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using h0.add tendsto_const_nhds
  refine (hcont.tendsto.comp harg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hre : 0 < ((η : ℂ) + Complex.I * (ω : ℂ)).re := by
    simp [Complex.add_re, Complex.mul_re, hη]
  exact (corrTransform_eq_corrSpectralFun W f g hre).symm

private lemma integrableOn_cexp_sub_mul_pow_Ioi {a : ℂ} (ha : a.re < 0) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ)))
      (Set.Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (a * (t : ℂ)) * ((t : ℂ) ^ k / (Nat.factorial k : ℂ))) := by fun_prop
  refine Integrable.mono'
    (g := fun t : ℝ ↦ (Nat.factorial k : ℝ)⁻¹ * (t ^ k * Real.exp (-((-a.re) * t))))
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k (neg_pos.mpr ha)).const_mul
      (Nat.factorial k : ℝ)⁻¹) hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht ↦ ?_
  rw [norm_mul, norm_div, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Complex.norm_natCast, show (a * (t : ℂ)).re = a.re * t by simp [Complex.mul_re],
    div_eq_mul_inv, neg_mul, neg_neg]
  exact le_of_eq (by ring)

private lemma integrableOn_cexp_rem_pairL2 (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : -W.remRate < z.re) :
    IntegrableOn (fun t : ℝ ↦
        Complex.exp (-(z * (t : ℂ))) *
          pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g)))
      (Set.Ioi 0) := by
  have hr : 0 < z.re + W.remRate := by linarith
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (-(z * (t : ℂ))) *
        pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))) := by
    refine (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal).neg).mul ?_
    have hrem : Continuous (fun t : ℝ ↦ W.remainderOp t (centeredObs μ g)) := by
      have heq : (fun t : ℝ ↦ W.remainderOp t (centeredObs μ g)) =
          fun t : ℝ ↦ W.semigroup.realOperator t (centeredObs μ g) -
            centeringProj μ (centeredObs μ g) -
            ∑ j : Fin W.numBlocks, rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ)
              (centeredObs μ g) := funext fun t ↦ by
        simp [RPWindow.remainderOp_def, W.op_def,
          StronglyContinuousSemigroup.complexLinearOperator_apply,
          StronglyContinuousSemigroup.realOperator_def]
      rw [heq]
      refine ((W.semigroup.continuous_realOperator_apply _).sub continuous_const).sub ?_
      refine continuous_finset_sum' Finset.univ fun j _ ↦ ?_
      simp only [rpBlockExp_def, _root_.smul_apply, _root_.sum_apply]
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        (continuous_finset_sum' _ fun k _ ↦
          ((Complex.continuous_ofReal.pow k).div_const _).smul continuous_const)
    exact ((pairL2BL μ (centeredObs μ f)).continuous.comp hrem).congr fun t ↦
      pairL2BL_apply μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))
  refine Integrable.mono'
    (g := fun t : ℝ ↦ (W.remConst * ‖centeredObs μ f‖ * ‖centeredObs μ g‖) *
      (t ^ 0 * Real.exp (-((z.re + W.remRate) * t))))
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hr).const_mul _)
    hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht ↦ ?_
  rw [norm_mul, Complex.norm_exp, show (-(z * (t : ℂ))).re = -(z.re * t) by simp [Complex.mul_re]]
  have h1 := (norm_pairL2_le μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))).trans
    (mul_le_mul_of_nonneg_left (W.norm_remainderOp_apply_le ht.le (centeredObs μ g))
      (norm_nonneg _))
  calc Real.exp (-(z.re * t)) * ‖pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))‖
      ≤ Real.exp (-(z.re * t)) *
          (‖centeredObs μ f‖ * ((W.remConst * ‖centeredObs μ g‖) * Real.exp (-W.remRate * t))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by
        rw [pow_zero, one_mul, show -((z.re + W.remRate) * t) = -(z.re * t) + (-W.remRate * t) by
          ring, Real.exp_add]; ring

/-- **RP spectral-block expansion of `corrTransform`** (Eq. 38) for `0 ≤ z.re`:
`Ĉ_{f,g}(z) = ∑_{j,k} μ(f^c N_j^k Π_j g^c) / (z - λ_j)^{k+1} + ∫₀^∞ e^{-zt} μ(f^c R_N(t) g^c) dt`.
-/
theorem corrTransform_rp_expansion (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : 0 ≤ z.re) :
    corrTransform W f g z =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        pairL2 μ (centeredObs μ f) ((W.nilp j ^ k * W.proj j) (centeredObs μ g)) /
          (z - W.resonance j) ^ (k + 1)) +
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) *
        pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g)) := by
  let fc := centeredObs μ f; let gc := centeredObs μ g
  have hsplit : (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) * pairL2 μ fc (W.op t.toNNReal gc)) =
      fun t : ℝ ↦ (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
          (Complex.exp ((W.resonance j - z) * (t : ℂ)) *
            ((t : ℂ) ^ k / (Nat.factorial k : ℂ))) *
            pairL2 μ fc ((W.nilp j ^ k * W.proj j) gc)) +
        Complex.exp (-(z * (t : ℂ))) * pairL2 μ fc (W.remainderOp t gc) := by
    ext t
    have hexp := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T gc) (W.semigroup_rp_expansion t)
    rw [_root_.add_apply, _root_.add_apply, centeringProj_centeredObs, zero_add,
      _root_.sum_apply] at hexp
    rw [hexp, pairL2_add_right, mul_add]
    congr 1
    rw [show pairL2 μ fc (∑ j : Fin W.numBlocks,
        rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) gc) =
        ∑ j : Fin W.numBlocks,
          pairL2 μ fc (rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) gc) from by
      simpa only [pairL2BL_apply] using
        map_sum (pairL2BL μ fc)
          (fun j ↦ rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) gc) Finset.univ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rpBlockExp_def, _root_.smul_apply, _root_.sum_apply, pairL2_smul_right,
      ← W.nilp_def, ← W.proj_def]
    rw [show pairL2 μ fc (∑ k ∈ Finset.range (W.order j),
        ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) • (W.nilp j ^ k * W.proj j) gc) =
        ∑ k ∈ Finset.range (W.order j),
          ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) *
            pairL2 μ fc ((W.nilp j ^ k * W.proj j) gc) from by
      simpa only [pairL2BL_apply, pairL2_smul_right] using
        map_sum (pairL2BL μ fc) (fun k ↦
          ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) • (W.nilp j ^ k * W.proj j) gc)
          (Finset.range (W.order j)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (W.resonance j - z) * (t : ℂ) = W.resonance j * (t : ℂ) + -(z * (t : ℂ)) by ring,
      Complex.exp_add]; ring
  have hre : ∀ j : Fin W.numBlocks, (W.resonance j - z).re < 0 := fun j ↦ by
    have := W.resonance_re_lt_zero j; simp only [Complex.sub_re]; linarith
  have hint_term : ∀ j : Fin W.numBlocks, ∀ k ∈ Finset.range (W.order j),
      IntegrableOn (fun t : ℝ ↦ (Complex.exp ((W.resonance j - z) * (t : ℂ)) *
        ((t : ℂ) ^ k / (Nat.factorial k : ℂ))) *
        pairL2 μ fc ((W.nilp j ^ k * W.proj j) gc)) (Set.Ioi 0) := fun j k _ ↦
    (integrableOn_cexp_sub_mul_pow_Ioi (hre j) k).mul_const _
  have hint_j : ∀ j : Fin W.numBlocks, IntegrableOn (fun t : ℝ ↦
      ∑ k ∈ Finset.range (W.order j), (Complex.exp ((W.resonance j - z) * (t : ℂ)) *
        ((t : ℂ) ^ k / (Nat.factorial k : ℂ))) *
        pairL2 μ fc ((W.nilp j ^ k * W.proj j) gc)) (Set.Ioi 0) := fun j ↦
    integrableOn_finset_sum' _ (hint_term j)
  have hint_sum := integrableOn_finset_sum' Finset.univ fun j _ ↦ hint_j j
  have hint_rem := integrableOn_cexp_rem_pairL2 W f g (by linarith [W.remRate_pos])
  rw [corrTransform_def, hsplit, MeasureTheory.integral_add hint_sum hint_rem]
  congr 1
  rw [integral_finset_sum' Finset.univ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finset_sum' _ (hint_term j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_mul_const]
  have hi := congrArg Neg.neg (timeIntegral_exp_mul_div_factorial (hre j) k)
  rw [neg_neg, neg_neg_one_pow_div_eq_inv_neg, neg_sub] at hi
  rw [hi, inv_mul_eq_div]

/-- Remainder norm bound in `corrTransform_rp_expansion` for `-W.remRate < z.re` (Eq. 38). -/
theorem norm_corrTransform_rem_le (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : -W.remRate < z.re) :
    ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) *
        pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))‖ ≤
      (W.remConst / (z.re + W.remRate)) * ‖centeredObs μ f‖ * ‖centeredObs μ g‖ := by
  have hr : 0 < z.re + W.remRate := by linarith
  have h1 : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) *
      pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-(z * (t : ℂ))) *
      pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hint_rhs : IntegrableOn (fun t : ℝ ↦
      (W.remConst * ‖centeredObs μ f‖ * ‖centeredObs μ g‖) *
        (t ^ 0 * Real.exp (-((z.re + W.remRate) * t)))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hr).const_mul _
  have hle : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0),
      ‖Complex.exp (-(z * (t : ℂ))) *
          pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))‖ ≤
        (W.remConst * ‖centeredObs μ f‖ * ‖centeredObs μ g‖) *
          (t ^ 0 * Real.exp (-((z.re + W.remRate) * t))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t ht ↦ ?_
    rw [norm_mul, Complex.norm_exp, show (-(z * (t : ℂ))).re = -(z.re * t) by simp [Complex.mul_re]]
    have hp := (norm_pairL2_le μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))).trans
      (mul_le_mul_of_nonneg_left (W.norm_remainderOp_apply_le ht.le (centeredObs μ g))
        (norm_nonneg _))
    calc Real.exp (-(z.re * t)) * ‖pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ g))‖
        ≤ Real.exp (-(z.re * t)) *
            (‖centeredObs μ f‖ * ((W.remConst * ‖centeredObs μ g‖) * Real.exp (-W.remRate * t))) :=
          mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ = _ := by
          rw [pow_zero, one_mul, show -((z.re + W.remRate) * t) = -(z.re * t) + (-W.remRate * t) by
            ring, Real.exp_add]; ring
  have h2 := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_rhs hle
  have h3 : ∫ t in Set.Ioi (0 : ℝ), (W.remConst * ‖centeredObs μ f‖ * ‖centeredObs μ g‖) *
        (t ^ 0 * Real.exp (-((z.re + W.remRate) * t))) =
      (W.remConst / (z.re + W.remRate)) * ‖centeredObs μ f‖ * ‖centeredObs μ g‖ := by
    rw [MeasureTheory.integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hr]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]; ring
  exact h1.trans (h2.trans_eq h3)

end CorrelationTransform

section AutocorrelationAndConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Bilinear autocorrelation function** `C_f(t) = μ(f^c P_t f^c)` for `t ≥ 0` (Eq. 48). -/
def autocorrRP (W : RPWindow α μ) (f : Lp ℂ 2 μ) (t : ℝ) : ℂ :=
  pairL2 μ (centeredObs μ f) (W.op t.toNNReal (centeredObs μ f))

theorem autocorrRP_def (W : RPWindow α μ) (f : Lp ℂ 2 μ) (t : ℝ) :
    autocorrRP W f t = pairL2 μ (centeredObs μ f) (W.op t.toNNReal (centeredObs μ f)) := by
  rw [autocorrRP]

/-- **Correlation RP residue** `𝒜_{j,k}^f = μ(f^c N_j^k Π_j f^c)` (Eq. 49). -/
def corrResidue (W : RPWindow α μ) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks) (k : ℕ) : ℂ :=
  pairL2 μ (centeredObs μ f) ((W.nilp j ^ k * W.proj j) (centeredObs μ f))

theorem corrResidue_def (W : RPWindow α μ) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks) (k : ℕ) :
    corrResidue W f j k =
      pairL2 μ (centeredObs μ f) ((W.nilp j ^ k * W.proj j) (centeredObs μ f)) := by
  rw [corrResidue]

/-- **RP expansion of autocorrelation** (Eq. 48):
`C_f(t) = ∑_{j,k} 𝒜_{j,k}^f e^{λ_j t} t^k / k! + μ(f^c R_N(t) f^c)`. -/
theorem autocorrRP_rp_expansion (W : RPWindow α μ) (f : Lp ℂ 2 μ) (t : ℝ) :
    autocorrRP W f t =
      (∑ j : Fin W.numBlocks, Complex.exp (W.resonance j * (t : ℂ)) *
        ∑ k ∈ Finset.range (W.order j),
          ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) * corrResidue W f j k) +
      pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ f)) := by
  let fc := centeredObs μ f
  have hexp := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T fc) (W.semigroup_rp_expansion t)
  rw [_root_.add_apply, _root_.add_apply, centeringProj_centeredObs, zero_add,
    _root_.sum_apply] at hexp
  rw [autocorrRP_def, hexp, pairL2_add_right]
  congr 1
  rw [show pairL2 μ fc (∑ j : Fin W.numBlocks,
      rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) fc) =
      ∑ j : Fin W.numBlocks,
        pairL2 μ fc (rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) fc) from by
    simpa only [pairL2BL_apply] using
      map_sum (pairL2BL μ fc)
        (fun j ↦ rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) fc) Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rpBlockExp_def, _root_.smul_apply, pairL2_smul_right, _root_.sum_apply]
  congr 1
  have hs : (∑ k ∈ Finset.range (W.order j),
      (((t : ℂ) ^ k / (Nat.factorial k : ℂ)) •
        (W.generator.pointRieszNilpotent (W.resonance j) ^ k *
          W.generator.pointRieszProjection (W.resonance j))) fc) =
      ∑ k ∈ Finset.range (W.order j),
        ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) •
          ((W.generator.pointRieszNilpotent (W.resonance j) ^ k *
            W.generator.pointRieszProjection (W.resonance j)) fc) :=
    Finset.sum_congr rfl fun k _ ↦ _root_.smul_apply _ _ _
  rw [hs]
  simpa only [pairL2BL_apply, pairL2_smul_right, corrResidue_def, W.nilp_def, W.proj_def] using
    map_sum (pairL2BL μ fc) (fun k ↦ ((t : ℂ) ^ k / (Nat.factorial k : ℂ)) •
      (W.generator.pointRieszNilpotent (W.resonance j) ^ k *
        W.generator.pointRieszProjection (W.resonance j)) fc)
      (Finset.range (W.order j))

/-- Exponential remainder bound for `autocorrRP` (Eq. 48). -/
theorem norm_autocorrRP_rem_le (W : RPWindow α μ) (f : Lp ℂ 2 μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ f))‖ ≤
      (W.remConst * ‖centeredObs μ f‖ ^ 2) * Real.exp (-W.remRate * t) := by
  calc ‖pairL2 μ (centeredObs μ f) (W.remainderOp t (centeredObs μ f))‖
      ≤ ‖centeredObs μ f‖ * ‖W.remainderOp t (centeredObs μ f)‖ := norm_pairL2_le _ _ _
    _ ≤ ‖centeredObs μ f‖ * ((W.remConst * ‖centeredObs μ f‖) * Real.exp (-W.remRate * t)) :=
        mul_le_mul_of_nonneg_left (W.norm_remainderOp_apply_le ht _) (norm_nonneg _)
    _ = (W.remConst * ‖centeredObs μ f‖ ^ 2) * Real.exp (-W.remRate * t) := by ring

/-- **Integrated autocorrelation** `ℐ_f = ∫₀^∞ C_f(t) dt` (Eq. 50). -/
def integratedAutocorr (W : RPWindow α μ) (f : Lp ℂ 2 μ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), autocorrRP W f t

theorem integratedAutocorr_def (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    integratedAutocorr W f = ∫ t in Set.Ioi (0 : ℝ), autocorrRP W f t := by
  rw [integratedAutocorr]

/-- **Integrated autocorrelation via Poisson corrector (Eq. 50)**:
`ℐ_f = μ(f^c (-u_f))`. -/
theorem integratedAutocorr_eq_neg_pairL2_poissonCorrector (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    integratedAutocorr W f = pairL2 μ (centeredObs μ f) (-W.poissonCorrector f) := by
  rw [integratedAutocorr_def, W.poissonCorrector_def, neg_neg]
  have hint := (W.integrableOn_op_centeredObs f).integrable
  have hcomm := (pairL2BL μ (centeredObs μ f)).integral_comp_comm hint
  simpa [pairL2BL_apply, autocorrRP_def] using hcomm

/-- **RP spectral-block expansion of `ℐ_f`** (Eq. 50):
`ℐ_f = ∑_{j,k} 𝒜_{j,k}^f / (-λ_j)^{k+1} - μ(f^c ℛ_N^{(0)} f^c)`. -/
theorem integratedAutocorr_rp_expansion (W : RPWindow α μ) (f : Lp ℂ 2 μ) :
    integratedAutocorr W f =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        corrResidue W f j k / (-W.resonance j) ^ (k + 1)) -
      pairL2 μ (centeredObs μ f) (W.poissonRemainder (centeredObs μ f)) := by
  have hneg : ∀ u v : Lp ℂ 2 μ, pairL2 μ u (-v) = -pairL2 μ u v := fun u v ↦ by
    rw [← neg_one_smul ℂ v, pairL2_smul_right, neg_one_mul]
  rw [integratedAutocorr_eq_neg_pairL2_poissonCorrector, W.poissonCorrector_rp_expansion f,
    neg_add, pairL2_add_right, hneg, hneg, ← sub_eq_add_neg]
  congr 1
  rw [show pairL2 μ (centeredObs μ f) (∑ j : Fin W.numBlocks,
      rpBlockInverse W.generator (W.resonance j) (W.order j) (centeredObs μ f)) =
      ∑ j : Fin W.numBlocks, pairL2 μ (centeredObs μ f)
        (rpBlockInverse W.generator (W.resonance j) (W.order j) (centeredObs μ f)) from by
    simpa only [pairL2BL_apply] using map_sum (pairL2BL μ (centeredObs μ f))
      (fun j ↦ rpBlockInverse W.generator (W.resonance j) (W.order j) (centeredObs μ f))
      Finset.univ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rpBlockInverse_def, _root_.sum_apply]
  simp only [_root_.smul_apply]
  rw [show pairL2 μ (centeredObs μ f) (∑ k ∈ Finset.range (W.order j),
      ((-1 : ℂ) ^ k / W.resonance j ^ (k + 1)) •
        (W.generator.pointRieszNilpotent (W.resonance j) ^ k *
          W.generator.pointRieszProjection (W.resonance j)) (centeredObs μ f)) =
      ∑ k ∈ Finset.range (W.order j),
        ((-1 : ℂ) ^ k / W.resonance j ^ (k + 1)) * corrResidue W f j k from by
    simpa only [pairL2BL_apply, pairL2_smul_right, corrResidue_def, W.nilp_def, W.proj_def] using
      map_sum (pairL2BL μ (centeredObs μ f))
        (fun k ↦ ((-1 : ℂ) ^ k / W.resonance j ^ (k + 1)) •
          (W.generator.pointRieszNilpotent (W.resonance j) ^ k *
            W.generator.pointRieszProjection (W.resonance j)) (centeredObs μ f))
        (Finset.range (W.order j)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_mul, neg_neg_one_pow_div_eq_inv_neg, inv_mul_eq_div]

end AutocorrelationAndConjugate

section ConjugateObservable

variable {α : Type*} [MeasurableSpace α]

/-- **Conjugate observable** `g_B ∈ L²_μ` representing `ℒ_B(u) = μ(g_B u)` (Sec. 3, line 973). -/
def IsConjugateObs (μ : Measure α) [IsProbabilityMeasure μ]
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (g_B : Lp ℂ 2 μ) : Prop :=
  ∀ u (hu : u ∈ B.domain), l2Mean μ (B ⟨u, hu⟩) = pairL2 μ g_B u

theorem isConjugateObs_iff (μ : Measure α) [IsProbabilityMeasure μ]
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (g_B : Lp ℂ 2 μ) :
    IsConjugateObs μ B g_B ↔ ∀ u (hu : u ∈ B.domain), l2Mean μ (B ⟨u, hu⟩) = pairL2 μ g_B u := by
  rw [IsConjugateObs]

/-- **Response vs correlation residue duality (Sec. 3)**: when `g_B` is conjugate to `B`,
`ℛ_{j,k}^f(B) = μ(g_B N_j^k Π_j f^c)`, paralleling `𝒜_{j,k}^f = μ(f^c N_j^k Π_j f^c)`. -/
theorem rpResponseResidue_eq_pairL2_conjugateObs {μ : Measure α} [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) {g_B : Lp ℂ 2 μ}
    (hconj : IsConjugateObs μ B g_B) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks) (k : ℕ)
    (hk : (W.nilp j ^ k * W.proj j) (centeredObs μ f) ∈ B.domain) :
    rpResponseResidue W B f j k hk =
      pairL2 μ g_B ((W.nilp j ^ k * W.proj j) (centeredObs μ f)) := by
  rw [rpResponseResidue_def, perturbationFunctional_def]
  exact hconj _ hk

/-- **Global RP spectral-block expansion of `corrSpectralFun` (Eq. 38 analytic continuation)**:
valid for all `z ∈ W.generator.resolventSet` away from the RP resonances `{W.resonance j}`
(including `-W.remRate < z.re ≤ 0`). -/
theorem corrSpectralFun_rp_expansion {μ : Measure α} [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (f g : Lp ℂ 2 μ) {z : ℂ} (hz : z ∈ W.generator.resolventSet)
    (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j) :
    corrSpectralFun W f g z =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        pairL2 μ (centeredObs μ f) ((W.nilp j ^ k * W.proj j) (centeredObs μ g)) /
          (z - W.resonance j) ^ (k + 1)) +
      pairL2 μ (centeredObs μ f)
        (W.generator.resolvent z ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j)
          (centeredObs μ g))) := by
  let fc := centeredObs μ f; let gc := centeredObs μ g
  have hsplit : gc = (∑ j : Fin W.numBlocks, W.proj j gc) +
      (1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) gc := by
    simp only [_root_.sub_apply, one_apply_eq_self, _root_.sum_apply]
    dsimp [gc]; rw [centeringProj_centeredObs, sub_zero]; abel
  rw [corrSpectralFun_def]
  conv_lhs => arg 3; arg 2; change gc; rw [hsplit]
  rw [map_add, map_sum, pairL2_add_right]
  congr 1
  rw [show pairL2 μ fc (∑ j : Fin W.numBlocks, W.generator.resolvent z (W.proj j gc)) =
      ∑ j : Fin W.numBlocks, pairL2 μ fc (W.generator.resolvent z (W.proj j gc)) from by
    simpa only [pairL2BL_apply] using
      map_sum (pairL2BL μ fc) (fun j ↦ W.generator.resolvent z (W.proj j gc)) Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcp := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T gc) (W.resolvent_comp_proj j hz (hzj j))
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply] at hcp
  rw [hcp]
  rw [show pairL2 μ fc (∑ k ∈ Finset.range (W.order j),
      ((z - W.resonance j) ^ (k + 1))⁻¹ • (W.nilp j ^ k * W.proj j) gc) =
      ∑ k ∈ Finset.range (W.order j),
        ((z - W.resonance j) ^ (k + 1))⁻¹ *
          pairL2 μ fc ((W.nilp j ^ k * W.proj j) gc) from by
    simpa only [pairL2BL_apply, pairL2_smul_right] using
      map_sum (pairL2BL μ fc)
        (fun k ↦ ((z - W.resonance j) ^ (k + 1))⁻¹ • (W.nilp j ^ k * W.proj j) gc)
        (Finset.range (W.order j))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inv_mul_eq_div]

/-- **Real-observable autocorrelation bridge (Sec. 3 / Sec. 4.4)**:
for a.e. real-valued observables `f`, bilinear `autocorrRP W f t` coincides with the Hilbert
inner product `⟪f^c, P_t f^c⟫_ℂ`, so `(autocorrRP W f t).re` matches `NonNormalIndex.autocorr`.
-/
theorem autocorrRP_eq_inner_of_ae_real {μ : Measure α} [IsProbabilityMeasure μ]
    (W : RPWindow α μ) {f : Lp ℂ 2 μ} (hf : ∀ᵐ x ∂μ, ((f : α → ℂ) x).im = 0) (t : ℝ) :
    autocorrRP W f t = ⟪centeredObs μ f, W.op t.toNNReal (centeredObs μ f)⟫_ℂ := by
  have him : (l2Mean μ f).im = 0 := by
    rw [l2Mean_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm ((Lp.memLp f).integrable one_le_two),
      integral_congr_ae (hf.mono fun x hx ↦ by simpa using hx), integral_zero]
  have hfc : ∀ᵐ x ∂μ, ((centeredObs μ f : α → ℂ) x).im = 0 := by
    filter_upwards [hf, Lp.coeFn_sub f (centeringProj μ f), Lp.coeFn_const 2 μ (l2Mean μ f)]
      with x hfx hxsub hxconst
    rw [centeredObs_def]; simp only [Pi.sub_apply] at hxsub
    rw [hxsub, centeringProj_apply, hxconst]; simp [hfx, him]
  rw [autocorrRP_def, pairL2_eq_inner_of_ae_real μ hfc]

/-- **Euclidean conjugate density representation `g_B = ρ⁻¹ B† ρ` (Sec. 3, line 973)**:
when `μ` has positive density `ρ` against a base measure `ν` and `B` admits formal adjoint
density `adjRho` (`∫ (B u) ρ dν = ∫ adjRho u dν`), `g_B = adjRho / ρ` satisfies `IsConjugateObs`.
-/
theorem isConjugateObs_of_density_adjoint {ν : Measure α} {ρ : α → ℝ}
    {μ : Measure α} [IsProbabilityMeasure μ]
    (hμ : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hρ_meas : Measurable ρ) (hρ_pos : ∀ᵐ x ∂ν, 0 < ρ x)
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (adjRho : α → ℂ) (g_B : Lp ℂ 2 μ)
    (hgB_ae : (g_B : α → ℂ) =ᵐ[μ] fun x ↦ adjRho x / (ρ x : ℂ))
    (hadj : ∀ u (hu : u ∈ B.domain),
      ∫ x, (B ⟨u, hu⟩ : α → ℂ) x * (ρ x : ℂ) ∂ν = ∫ x, adjRho x * (u : α → ℂ) x ∂ν) :
    IsConjugateObs μ B g_B := by
  intro u hu
  have hρ_nn : ∀ᵐ x ∂ν, 0 ≤ ρ x := hρ_pos.mono fun _ h ↦ h.le
  have hL : l2Mean μ (B ⟨u, hu⟩) = ∫ x, (B ⟨u, hu⟩ : α → ℂ) x * (ρ x : ℂ) ∂ν := by
    rw [l2Mean_apply]
    have hm : (∫ x, (B ⟨u, hu⟩ : α → ℂ) x ∂μ) =
        ∫ x, (B ⟨u, hu⟩ : α → ℂ) x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
      congrArg (fun m ↦ ∫ x, (B ⟨u, hu⟩ : α → ℂ) x ∂m) hμ
    rw [hm, TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn]
    refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
    dsimp only; rw [Complex.real_smul, mul_comm]
  have hR : pairL2 μ g_B u = ∫ x, adjRho x * (u : α → ℂ) x ∂ν := by
    rw [pairL2_def]
    have hm : (∫ x, (g_B : α → ℂ) x * (u : α → ℂ) x ∂μ) =
        ∫ x, (g_B : α → ℂ) x * (u : α → ℂ) x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
      congrArg (fun m ↦ ∫ x, (g_B : α → ℂ) x * (u : α → ℂ) x ∂m) hμ
    rw [hm, TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn]
    have hνμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
      have hof : AEMeasurable (fun x ↦ ENNReal.ofReal (ρ x)) (ν.restrict s) :=
        (ENNReal.measurable_ofReal.comp hρ_meas).aemeasurable
      rw [hμ, withDensity_apply _ hs, lintegral_eq_zero_iff' hof] at hμs
      have hzero : ∀ᵐ x ∂(ν.restrict s), False := by
        filter_upwards [hμs, ae_restrict_of_ae hρ_pos] with x hx hpos
        exact (ENNReal.ofReal_pos.mpr hpos).ne' hx
      rw [ae_iff] at hzero
      simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using hzero
    refine integral_congr_ae ?_
    filter_upwards [hνμ.ae_eq hgB_ae, hρ_pos] with x hxg hxpos
    have hρ0 : (ρ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    rw [Complex.real_smul, hxg]
    field_simp [hρ0]
  rw [hL, hR, hadj u hu]

/-- **Section 3 structural separation (TeX lines 975--979)**:
when all correlation residues `𝒜_{j,k}^f = 0` vanish on an RP window, `integratedAutocorr W f`
reduces strictly to the remainder `-μ(f^c ℛ_N^{(0)} f^c)` (bounded by `(M_N / ε_N) ‖f^c‖²`),
even while linear response `rp_sensitivity_residue_formula` can still have nonzero response residues
`ℛ_{j,k}^f(B)` (equivalently `μ(g_B N_j^k Π_j f^c)` under a conjugate observable `g_B`). -/
theorem section_three_diagnostic_separation {μ : Measure α} [IsProbabilityMeasure μ]
    (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (hdom : W.generator.domain ≤ B.domain)
    (f : Lp ℂ 2 μ) (hzero : ∀ j : Fin W.numBlocks, ∀ k ∈ Finset.range (W.order j),
      corrResidue W f j k = 0) :
    integratedAutocorr W f =
        -pairL2 μ (centeredObs μ f) (W.poissonRemainder (centeredObs μ f)) ∧
      ‖integratedAutocorr W f‖ ≤ (W.remConst / W.remRate) * ‖centeredObs μ f‖ ^ 2 ∧
      -perturbationFunctional μ B (W.poissonCorrector f)
          (hdom (W.poissonCorrector_mem_domain f)) =
        (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
          ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) *
            rpResponseResidue W B f j k
              (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k))) -
        perturbationFunctional μ B (W.poissonRemainder (centeredObs μ f))
          (hdom (W.poissonRemainder_centeredObs_mem_domain f)) := by
  have hint_eq : integratedAutocorr W f =
      -pairL2 μ (centeredObs μ f) (W.poissonRemainder (centeredObs μ f)) := by
    rw [integratedAutocorr_rp_expansion]
    have hsum0 : (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        corrResidue W f j k / (-W.resonance j) ^ (k + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by
        rw [hzero j k hk, zero_div]
    rw [hsum0, zero_sub]
  refine ⟨hint_eq, ?_, rp_sensitivity_residue_formula W B hdom f⟩
  rw [hint_eq, norm_neg]
  calc ‖pairL2 μ (centeredObs μ f) (W.poissonRemainder (centeredObs μ f))‖
      ≤ ‖centeredObs μ f‖ * ‖W.poissonRemainder (centeredObs μ f)‖ := norm_pairL2_le _ _ _
    _ ≤ ‖centeredObs μ f‖ * ((W.remConst / W.remRate) * ‖centeredObs μ f‖) :=
        mul_le_mul_of_nonneg_left (W.norm_poissonRemainder_le (centeredObs μ f)) (norm_nonneg _)
    _ = (W.remConst / W.remRate) * ‖centeredObs μ f‖ ^ 2 := by ring

end ConjugateObservable

end Papers.arxiv_2609_02614

end
