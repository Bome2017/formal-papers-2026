module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Labouriau, "Markov Properties of
   $k$-Record Processes via Order Statistics", arXiv:2607.11283v2,
   https://arxiv.org/abs/2607.11283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11283.MarkovRecords
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.Probability.Cdf

/-!
# Recovery of Classical Distributional Results for $k$-Record Processes (Section 6)

This module formalizes Section 6 (`\label{sec:classical-results}`) of Rodrigo Labouriau,
*Markov Properties of $k$-Record Processes via Order Statistics* (`arXiv:2607.11283v2`):

1. **Representation through $F_{1:k} = 1 - (1 - F)^k$ (Section 6.1)**:
   - The transformed probability measure `transformedRecordMeasure μ k` with distribution function
     $F_{1:k}(x) = 1 - (1 - F(x))^k$ (`isProbabilityMeasure_transformedRecordMeasure`,
     `cdf_transformedRecordMeasure`, `continuous_cdf_transformedRecordMeasure`).
   - Initial record value law `map_kRecordValue_one_eq_transformedRecordMeasure`:
     $P.\text{map }(R_1^{(k)}) = \text{transformedRecordMeasure }(P.\text{map }(X_0))\, k$.
   - **Proposition 6.1 (`\label{prop:F1k-kernel}`)**:
     `kRecordKernel_eq_ordinaryRecordKernel_transformedRecordMeasure`, showing that
     $K_k = \text{kRecordKernel }\mu\, k$ coincides with the ordinary ($1$-record) transition
     kernel $\text{kRecordKernel }(\text{transformedRecordMeasure }\mu\, k)\, 1$ associated with
     $F_{1:k}$.
   - **Corollary 6.2 (`\label{cor:F1k-representation}`) & Remark 6.3
     (`\label{rem:F1k-literature}`)**:
     `hasLaw_kRecordValue_ordinaryRecordChainLaw` and
     `map_kRecordValue_eq_map_ordinaryRecordValue`, showing that $(R_n^{(k)})_{n \ge 1}$ has the
     same distribution on $\mathbb{N} \to \mathbb{R}$ as the sequence of ordinary record values
     associated with $F_{1:k}$.
2. **Joint Density Formulae for the First $m$ $k$-Records (Section 6.2)**:
   - Joint density `kRecordJointDensity` and transformed marginal density
     `transformedRecordDensity`.
   - Proof identities `transformedRecordDensity_div_one_sub` and
     `kRecordJointDensity_eq_ordinaryRecordJointDensity_transformed`.
   - **Theorem 6.4 (`\label{thm:joint-density-k-records}`) & Remarks 6.5–6.6
     (`\label{rem:joint-density-literature}`, `\label{rem:connection-Weibull}`)**:
     `map_prefix_kRecordValue_eq_withDensity`, proving that when $F$ has Lebesgue density $f$, the
     joint distribution of $(R_1^{(k)}, \dots, R_{m+1}^{(k)})$ has Lebesgue density
     $$f_{R_1^{(k)}, \dots, R_{m+1}^{(k)}}(r_0, \dots, r_m)
       = k^{m+1} \left(\prod_{i=0}^m \frac{f(r_i)}{1 - F(r_i)}\right) (1 - F(r_m))^k$$
     on the strictly increasing chamber $r_0 < \cdots < r_m$.
3. **Concrete Non-Vacuity Verification**:
   - `continuous_cdf_uniformMeasure_zero_one` and `nonvacuity_iid_uniform_kRecordProcess`,
     instantiating the standing hypotheses and main theorems on an i.i.d. $\text{Uniform}(0, 1)$
     sequence on $(\mathbb{N} \to \mathbb{R}, \text{Measure.infinitePi } \dots)$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology Finset

namespace Papers.arxiv_2607_11283

/-! ### 1. The Transformed Measure $\mu_{1:k}$ with CDF $F_{1:k} = 1 - (1 - F)^k$ -/

/-- The probability measure $\mu_{1:k}$ on $\mathbb{R}$ with distribution function
$F_{1:k}(x) = 1 - (1 - F(x))^k$ and Stieltjes differential
$dF_{1:k}(y) = k\,(1 - F(y))^{k-1}\,dF(y)$ (Proposition 6.1, `\label{prop:F1k-kernel}`, lines
926–947). -/
noncomputable def transformedRecordMeasure (μ : Measure ℝ) (k : ℕ) : Measure ℝ :=
  μ.withDensity (fun y ↦ ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1)))

theorem transformedRecordMeasure_def (μ : Measure ℝ) (k : ℕ) :
    transformedRecordMeasure μ k =
      μ.withDensity (fun y ↦ ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1))) := by rfl

theorem transformedRecordMeasure_apply (μ : Measure ℝ) (k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    transformedRecordMeasure μ k A =
      ∫⁻ y in A, ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1)) ∂μ :=
  withDensity_apply _ hA

private lemma integrable_transformedRecord_weight (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    Integrable (fun y : ℝ ↦ (k : ℝ) * (1 - cdf μ y) ^ (k - 1)) μ := by
  have hmeas : Measurable (fun y : ℝ ↦ (k : ℝ) * (1 - cdf μ y) ^ (k - 1)) :=
    measurable_const.mul ((measurable_const.sub (monotone_cdf μ).measurable).pow_const (k - 1))
  refine ⟨hmeas.aestronglyMeasurable,
    .of_bounded (C := (k : ℝ)) (Eventually.of_forall fun y ↦ ?_)⟩
  have h0 : 0 ≤ 1 - cdf μ y := sub_nonneg.mpr (cdf_le_one μ y)
  have hpow : (1 - cdf μ y) ^ (k - 1) ≤ 1 := pow_le_one₀ h0 (sub_le_self 1 (cdf_nonneg μ y))
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg h0 (k - 1))]
  exact mul_le_of_le_one_right (Nat.cast_nonneg k) hpow

/-- Tail measure of `transformedRecordMeasure μ k` on $(x, \infty)$ (Proposition 6.1 proof,
line 950): for continuous $F = \text{cdf }\mu$ and $k \ge 1$,
$$\mu_{1:k}((x, \infty)) = \text{ENNReal.ofReal }((1 - F(x))^k).$$ -/
theorem transformedRecordMeasure_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    transformedRecordMeasure μ k (Set.Ioi x) = ENNReal.ofReal ((1 - cdf μ x) ^ k) := by
  rw [transformedRecordMeasure_apply μ k measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_transformedRecord_weight μ k).integrableOn
      (Eventually.of_forall fun y ↦ mul_nonneg (Nat.cast_nonneg k)
        (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _)),
    setIntegral_Ioi_one_sub_cdf_pow μ hcont hk x]

/-- For a probability measure $\mu$ on $\mathbb{R}$ with continuous CDF and $k \ge 1$,
`transformedRecordMeasure μ k` is a probability measure. -/
theorem isProbabilityMeasure_transformedRecordMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (transformedRecordMeasure μ k) := by
  refine ⟨?_⟩
  rw [transformedRecordMeasure_apply μ k MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_transformedRecord_weight μ k)
      (Eventually.of_forall fun y ↦ mul_nonneg (Nat.cast_nonneg k)
        (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _))]
  let _ : NullSingletonClass μ :=
    ⟨fun z ↦ (Measure.continuousAt_cdf_iff μ z).mp hcont.continuousAt⟩
  let g : ℝ → ℝ := fun u ↦ (k : ℝ) * (1 - u) ^ (k - 1)
  have hg_cont : Continuous g := by fun_prop
  have hmap := integral_map hcont.measurable.aemeasurable hg_cont.aestronglyMeasurable (μ := μ)
  rw [Measure.cdf_map_eq_volume_restrict μ, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one] at hmap
  let G : ℝ → ℝ := fun u ↦ -(1 - u) ^ k
  have hderiv (u : ℝ) : HasDerivAt G (g u) u := by
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ k)
        ((k : ℝ) * (1 - u) ^ (k - 1) * (0 - 1)) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow k
    have h2 : HasDerivAt G (-((k : ℝ) * (1 - u) ^ (k - 1) * (0 - 1))) u := h1.neg
    have hfeq : -((k : ℝ) * (1 - u) ^ (k - 1) * (0 - 1)) = g u := by dsimp [g]; ring
    rwa [hfeq] at h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hg_cont.intervalIntegrable 0 1)
  dsimp [G, g] at hftc hmap
  rw [← hmap, hftc, sub_zero, one_pow, sub_self, zero_pow (by omega), neg_zero, zero_sub, neg_neg,
    ENNReal.ofReal_one]

/-- The cumulative distribution function of `transformedRecordMeasure μ k` is
$F_{1:k}(x) = 1 - (1 - F(x))^k$ (`transformedRecordCdf (cdf μ) k x`, Proposition 6.1, line 928). -/
theorem cdf_transformedRecordMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    cdf (transformedRecordMeasure μ k) x = transformedRecordCdf (cdf μ) k x := by
  let _ : IsProbabilityMeasure (transformedRecordMeasure μ k) :=
    isProbabilityMeasure_transformedRecordMeasure μ hcont hk
  have hIoi := Measure.measureReal_Ioi_eq_one_sub_cdf (transformedRecordMeasure μ k) x
  have hval : (transformedRecordMeasure μ k).real (Set.Ioi x) = (1 - cdf μ x) ^ k := by
    rw [measureReal_def, transformedRecordMeasure_Ioi μ hcont hk x,
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ x)) k)]
  rw [transformedRecordCdf_apply]
  linarith

/-- When $F = \text{cdf }\mu$ is continuous and $k \ge 1$, the transformed CDF
$F_{1:k} = \text{cdf }(\text{transformedRecordMeasure }\mu\, k)$ is continuous. -/
theorem continuous_cdf_transformedRecordMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (cdf (transformedRecordMeasure μ k)) := by
  have heq : (cdf (transformedRecordMeasure μ k) : ℝ → ℝ) = fun x ↦ 1 - (1 - cdf μ x) ^ k := by
    ext x
    rw [cdf_transformedRecordMeasure μ hcont hk x, transformedRecordCdf_apply]
  rw [heq]
  exact continuous_const.sub ((continuous_const.sub hcont).pow k)

@[simp]
theorem transformedRecordMeasure_one (μ : Measure ℝ) :
    transformedRecordMeasure μ 1 = μ := by
  ext A hA
  rw [transformedRecordMeasure_apply μ 1 hA]
  simp

/-! ### 2. Proposition 6.1, Corollary 6.2, and Remark 6.3: Representation through $F_{1:k}$ -/

/-- **Proposition 6.1 (`\label{prop:F1k-kernel}`)**:
Let $F = \text{cdf }\mu$ be continuous and $k \ge 1$. Then the $k$-record transition kernel
$K_k = \text{kRecordKernel }\mu\, k$ coincides with the transition kernel
$\text{kRecordKernel }(\text{transformedRecordMeasure }\mu\, k)\, 1$ of the ordinary record process
associated with $F_{1:k} = 1 - (1 - F)^k$. -/
theorem kRecordKernel_eq_ordinaryRecordKernel_transformedRecordMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) :
    kRecordKernel μ k = kRecordKernel (transformedRecordMeasure μ k) 1 := by
  ext x A hA
  have hcdf_eq (z : ℝ) : cdf (transformedRecordMeasure μ k) z = 1 - (1 - cdf μ z) ^ k := by
    rw [cdf_transformedRecordMeasure μ hcont hk z, transformedRecordCdf_apply]
  have hlt_iff : cdf (transformedRecordMeasure μ k) x < 1 ↔ cdf μ x < 1 := by
    rw [hcdf_eq x, sub_lt_self_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ pow_pos (sub_pos.mpr h) k⟩
    by_contra hle
    have h0 : 1 - cdf μ x = 0 :=
      le_antisymm (sub_nonpos.mpr (not_lt.mp hle)) (sub_nonneg.mpr (cdf_le_one μ x))
    rw [h0, zero_pow (by omega)] at h
    exact lt_irrefl 0 h
  by_cases hx : cdf μ x < 1
  · have hx' : cdf (transformedRecordMeasure μ k) x < 1 := hlt_iff.mpr hx
    have hmeas1 : Measurable (fun y : ℝ ↦
        ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1))) :=
      (measurable_const.mul ((measurable_const.sub
        (monotone_cdf μ).measurable).pow_const (k - 1))).ennreal_ofReal
    have hmeas2 : Measurable (fun _ : ℝ ↦
        ENNReal.ofReal ((1 : ℝ) * 1 / (1 - (1 - (1 - cdf μ x) ^ k)) ^ 1)) :=
      measurable_const
    rw [kRecordKernel_apply_measurableSet_of_cdf_lt_one μ k hx hA,
      kRecordKernel_apply_measurableSet_of_cdf_lt_one (transformedRecordMeasure μ k) 1 hx' hA]
    simp_rw [Nat.sub_self, pow_zero, Nat.cast_one, hcdf_eq x]
    rw [transformedRecordMeasure_def,
      setLIntegral_withDensity_eq_setLIntegral_mul μ hmeas1 hmeas2 (hA.inter measurableSet_Ioi)]
    refine setLIntegral_congr_fun (hA.inter measurableSet_Ioi) fun y _ ↦ ?_
    dsimp only [Pi.mul_apply]
    have hpos1 : 0 ≤ (k : ℝ) * (1 - cdf μ y) ^ (k - 1) :=
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _)
    rw [← ENNReal.ofReal_mul hpos1]
    congr 1
    simp [div_eq_mul_inv]
  · have hx' : ¬ cdf (transformedRecordMeasure μ k) x < 1 := mt hlt_iff.mp hx
    simp [kRecordKernel_apply, hx, hx']

/-- The initial $k$-record value $R_1^{(k)} = U_k = X_{1:k} = \min(X_0, \dots, X_{k-1})$ has
distribution $\mu_{1:k} = \text{transformedRecordMeasure }(P.\text{map }(X_0))\, k$ with CDF
$F_{1:k}(x) = 1 - (1 - F(x))^k$ (Corollary 6.2 proof, lines 970–972). -/
theorem map_kRecordValue_one_eq_transformedRecordMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    P.map (kRecordValue X k 1) = transformedRecordMeasure (P.map (X 0)) k := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (transformedRecordMeasure μ k) :=
    isProbabilityMeasure_transformedRecordMeasure μ hcont hk
  let _ : IsProbabilityMeasure (P.map (kRecordValue X k 1)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_kRecordValue hmeas k 1).aemeasurable).mpr inferInstance
  have : NeZero k := ⟨by omega⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_transformedRecordMeasure μ hcont hk x, transformedRecordCdf_apply]
  have hpre_eq : kRecordValue X k 1 ⁻¹' Set.Ioi x =
      ⋂ j ∈ Finset.range k, (X j) ⁻¹' Set.Ioi x := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iInter, Finset.mem_range,
      kRecordValue_one, runningKthOrderStat_eq_orderStatistic X hk le_rfl ω,
      Nat.sub_self, TauCeti.orderStatistic_def]
    let v : Fin k → ℝ := fun j ↦ X j ω
    let σ := Tuple.sort v
    refine ⟨fun h j hj ↦ ?_, fun h ↦ h (σ ⟨0, hk⟩).1 (σ ⟨0, hk⟩).isLt⟩
    have hle : v (σ ⟨0, hk⟩) ≤ v (σ (σ.symm ⟨j, hj⟩)) :=
      Tuple.monotone_sort v (Fin.zero_le (σ.symm ⟨j, hj⟩))
    rw [Equiv.apply_symm_apply] at hle
    exact h.trans_le hle
  have hP_Ioi : (P.map (kRecordValue X k 1)) (Set.Ioi x) = (μ (Set.Ioi x)) ^ k := by
    rw [Measure.map_apply (measurable_kRecordValue hmeas k 1) measurableSet_Ioi, hpre_eq,
      hindep.meas_biInter (fun j _ ↦ ⟨Set.Ioi x, measurableSet_Ioi, rfl⟩)]
    have hterm (j : ℕ) : P (X j ⁻¹' Set.Ioi x) = μ (Set.Ioi x) := by
      rw [← Measure.map_apply (hmeas j) measurableSet_Ioi, (hident j).map_eq]
    simp_rw [hterm, Finset.prod_const, Finset.card_range]
  have hreal_Ioi : (P.map (kRecordValue X k 1)).real (Set.Ioi x) = (1 - cdf μ x) ^ k := by
    rw [measureReal_def, hP_Ioi, ENNReal.toReal_pow, ← measureReal_def,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf (P.map (kRecordValue X k 1)) x
  linarith

/-- **Corollary 6.2 (`\label{cor:F1k-representation}`, canonical Markov-chain law form)**:
Assume that $F = \text{cdf }(P.\text{map }(X_0))$ is continuous and $k \ge 1$. Then the $k$-record
value sequence $(R_{n+1}^{(k)})_{n \ge 0}$ has the canonical Markov-chain path law with initial
distribution $\mu_{1:k} = \text{transformedRecordMeasure }(P.\text{map }(X_0))\, k$ and ordinary
($1$-record) transition kernel $\text{kRecordKernel }\mu_{1:k}\, 1$. -/
theorem hasLaw_kRecordValue_ordinaryRecordChainLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (transformedRecordMeasure (P.map (X 0)) k) :=
      isProbabilityMeasure_transformedRecordMeasure (P.map (X 0)) hcont hk
    have : IsMarkovKernel (kRecordKernel (transformedRecordMeasure (P.map (X 0)) k) 1) :=
      isMarkovKernel_kRecordKernel (transformedRecordMeasure (P.map (X 0)) k)
        (continuous_cdf_transformedRecordMeasure (P.map (X 0)) hcont hk) le_rfl
    HasLaw (fun ω n ↦ kRecordValue X k (n + 1) ω)
      (TauCeti.Probability.markovChainLaw (transformedRecordMeasure (P.map (X 0)) k)
        (kRecordKernel (transformedRecordMeasure (P.map (X 0)) k) 1)) P := by
  intro _ _ _
  let _ : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
    isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
  have hlaw := hasLaw_kRecordValue_markovChainLaw hindep hident hmeas hcont hk
  have hinit := map_kRecordValue_one_eq_transformedRecordMeasure hindep hident hmeas hcont hk
  have hkern := kRecordKernel_eq_ordinaryRecordKernel_transformedRecordMeasure
    (P.map (X 0)) hcont hk
  refine ⟨hlaw.aemeasurable, ?_⟩
  rw [hlaw.map_eq]
  congr 1

/-- **Corollary 6.2 (`\label{cor:F1k-representation}`) & Remark 6.3
(`\label{rem:F1k-literature}`, two-process distribution equality)**:
Let $(X_n)_{n \ge 0}$ be i.i.d. on $(\Omega, P)$ with continuous CDF $F$, and let
$(Y_n)_{n \ge 0}$ be i.i.d. on $(\Omega', P')$ with marginal distribution $F_{1:k}$
(`P'.map (Y 0) = transformedRecordMeasure (P.map (X 0)) k`). Then the $k$-record value sequence
$(R_{n+1}^{(k)}(X))_{n \ge 0}$ has the same distribution on $\mathbb{N} \to \mathbb{R}$ as the
sequence of ordinary ($1$-record) values $(R_{n+1}^{(1)}(Y))_{n \ge 0}$ associated with
$F_{1:k}$. -/
theorem map_kRecordValue_eq_map_ordinaryRecordValue
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindepX : iIndepFun X P)
    (hidentX : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeasX : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k)
    {Y : ℕ → Ω' → ℝ} (hindepY : iIndepFun Y P')
    (hidentY : ∀ j, IdentDistrib (Y j) (Y 0) P' P') (hmeasY : ∀ j, Measurable (Y j))
    (hY0 : P'.map (Y 0) = transformedRecordMeasure (P.map (X 0)) k) :
    P.map (fun ω n ↦ kRecordValue X k (n + 1) ω) =
      P'.map (fun ω' n ↦ kRecordValue Y 1 (n + 1) ω') := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeasX 0).aemeasurable).mpr inferInstance
  have hcontY : Continuous (cdf (P'.map (Y 0))) := by
    rw [hY0]
    exact continuous_cdf_transformedRecordMeasure (P.map (X 0)) hcont hk
  have hlawX := (hasLaw_kRecordValue_ordinaryRecordChainLaw hindepX hidentX hmeasX hcont hk).map_eq
  have hlawY := (hasLaw_kRecordValue_ordinaryRecordChainLaw hindepY hidentY hmeasY hcontY
    le_rfl).map_eq
  rw [hlawX, hlawY]
  simp only [hY0, transformedRecordMeasure_one]

/-! ### 3. Section 6.2: Joint Density Formulae for the First $m$ $k$-Records (Theorem 6.4) -/

/-- The joint density of the first $m + 1$ $k$-record values $(R_1^{(k)}, \dots, R_{m+1}^{(k)})$
on $\mathbb{R}^{m+1}$ (`Fin (m + 1) → ℝ`) from **Theorem 6.4**
(`\label{thm:joint-density-k-records}`, lines 988–997):
$$f_{R_1^{(k)}, \dots, R_{m+1}^{(k)}}(r_0, \dots, r_m)
  = k^{m+1} \left(\prod_{i=0}^m \frac{f(r_i)}{1 - F(r_i)}\right) (1 - F(r_m))^k$$
for $r_0 < \cdots < r_m$ (and $0$ outside the strictly increasing chamber). -/
noncomputable def kRecordJointDensity (F f : ℝ → ℝ) (k m : ℕ) (r : Fin (m + 1) → ℝ) : ℝ :=
  if StrictMono r then
    (k : ℝ) ^ (m + 1) * (∏ i : Fin (m + 1), f (r i) / (1 - F (r i))) *
      (1 - F (r (Fin.last m))) ^ k
  else 0

theorem kRecordJointDensity_def (F f : ℝ → ℝ) (k m : ℕ) :
    kRecordJointDensity F f k m = fun r : Fin (m + 1) → ℝ ↦
      if StrictMono r then
        (k : ℝ) ^ (m + 1) * (∏ i : Fin (m + 1), f (r i) / (1 - F (r i))) *
          (1 - F (r (Fin.last m))) ^ k
      else 0 := by rfl

@[simp]
theorem kRecordJointDensity_apply (F f : ℝ → ℝ) (k m : ℕ) (r : Fin (m + 1) → ℝ) :
    kRecordJointDensity F f k m r =
      if StrictMono r then
        (k : ℝ) ^ (m + 1) * (∏ i : Fin (m + 1), f (r i) / (1 - F (r i))) *
          (1 - F (r (Fin.last m))) ^ k
      else 0 := by rfl

theorem kRecordJointDensity_of_strictMono (F f : ℝ → ℝ) (k m : ℕ)
    {r : Fin (m + 1) → ℝ} (hr : StrictMono r) :
    kRecordJointDensity F f k m r =
      (k : ℝ) ^ (m + 1) * (∏ i : Fin (m + 1), f (r i) / (1 - F (r i))) *
        (1 - F (r (Fin.last m))) ^ k := by
  simp [kRecordJointDensity_apply, hr]

/-- The Lebesgue density $g(y) = k\,(1 - F(y))^{k-1}\,f(y)$ of the transformed distribution
$F_{1:k}(y) = 1 - (1 - F(y))^k$ when $F$ has density $f$ (Theorem 6.4 proof, line 1009). -/
def transformedRecordDensity (F f : ℝ → ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (k : ℝ) * (1 - F y) ^ (k - 1) * f y

theorem transformedRecordDensity_def (F f : ℝ → ℝ) (k : ℕ) :
    transformedRecordDensity F f k = fun y ↦ (k : ℝ) * (1 - F y) ^ (k - 1) * f y := by rfl

@[simp]
theorem transformedRecordDensity_apply (F f : ℝ → ℝ) (k : ℕ) (y : ℝ) :
    transformedRecordDensity F f k y = (k : ℝ) * (1 - F y) ^ (k - 1) * f y := by rfl

/-- When $\mu$ has Lebesgue density $f$, `transformedRecordMeasure μ k` has Lebesgue density
$g(y) = k\,(1 - F(y))^{k-1}\,f(y) = \text{transformedRecordDensity }(\text{cdf }\mu)\, f\, k\, y$
(Theorem 6.4 proof, line 1009). -/
theorem transformedRecordMeasure_eq_withDensity_of_withDensity
    (μ : Measure ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hμ : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) (k : ℕ) :
    transformedRecordMeasure μ k =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (transformedRecordDensity (cdf μ) f k y)) := by
  have hg_meas : Measurable (fun y : ℝ ↦
      ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1))) :=
    (measurable_const.mul ((measurable_const.sub
      (monotone_cdf μ).measurable).pow_const (k - 1))).ennreal_ofReal
  calc transformedRecordMeasure μ k
      = (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))).withDensity
          (fun y ↦ ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1))) := by
        rw [transformedRecordMeasure_def]
        nth_rw 1 [hμ]
    _ = volume.withDensity (fun y ↦
          ENNReal.ofReal (transformedRecordDensity (cdf μ) f k y)) := by
        ext A hA
        rw [withDensity_apply _ hA, withDensity_apply _ hA,
          setLIntegral_withDensity_eq_setLIntegral_mul volume hf_meas.ennreal_ofReal hg_meas hA]
        refine setLIntegral_congr_fun hA fun y _ ↦ ?_
        dsimp [transformedRecordDensity]
        have hpos : 0 ≤ (k : ℝ) * (1 - cdf μ y) ^ (k - 1) :=
          mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _)
        rw [mul_comm (ENNReal.ofReal (f y)), ← ENNReal.ofReal_mul hpos]

/-- **Theorem 6.4 proof identity** (lines 1014–1018):
for $k \ge 1$ and $F(y) < 1$, the hazard rate of $F_{1:k}$ satisfies
$$\frac{g(y)}{1 - F_{1:k}(y)} = \frac{k\,f(y)}{1 - F(y)}.$$ -/
theorem transformedRecordDensity_div_one_sub (F f : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {y : ℝ} (hy : F y < 1) :
    transformedRecordDensity F f k y / (1 - transformedRecordCdf F k y) =
      (k : ℝ) * f y / (1 - F y) := by
  have hpos : 0 < 1 - F y := sub_pos.mpr hy
  rw [transformedRecordDensity_apply, one_sub_transformedRecordCdf,
    show (1 - F y) ^ k = (1 - F y) ^ (k - 1) * (1 - F y) by
      rw [← pow_succ, Nat.sub_add_cancel hk],
    mul_comm ((k : ℝ)), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero (k - 1) hpos.ne')]

/-- **Theorem 6.4 proof reduction (`\label{thm:joint-density-k-records}`, lines 1000–1020)** &
**Remarks 6.5–6.6 (`\label{rem:joint-density-literature}`, `\label{rem:connection-Weibull}`)**:
For $k \ge 1$ and any $r : \text{Fin }(m + 1) \to \mathbb{R}$ with $F(r_i) < 1$ for all $i$,
the $k$-record joint density coincides with the ordinary ($1$-record) joint density associated
with the transformed distribution $(F_{1:k}, g)$:
$$f_{R_1^{(k)}, \dots, R_{m+1}^{(k)}}(r)
  = \left(\prod_{i=0}^m \frac{g(r_i)}{1 - F_{1:k}(r_i)}\right) (1 - F_{1:k}(r_m)).$$ -/
theorem kRecordJointDensity_eq_ordinaryRecordJointDensity_transformed
    (F f : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ)
    {r : Fin (m + 1) → ℝ} (hr : ∀ i, F (r i) < 1) :
    kRecordJointDensity F f k m r =
      kRecordJointDensity (transformedRecordCdf F k) (transformedRecordDensity F f k) 1 m r := by
  by_cases hsm : StrictMono r
  · rw [kRecordJointDensity_of_strictMono F f k m hsm,
      kRecordJointDensity_of_strictMono _ _ 1 m hsm, Nat.cast_one, one_pow, one_mul, pow_one,
      one_sub_transformedRecordCdf]
    congr 1
    have hcongr :
        (∏ i : Fin (m + 1),
            transformedRecordDensity F f k (r i) / (1 - transformedRecordCdf F k (r i))) =
          ∏ i : Fin (m + 1), (k : ℝ) * (f (r i) / (1 - F (r i))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [transformedRecordDensity_div_one_sub F f hk (hr i), mul_div_assoc]
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp [kRecordJointDensity_apply, hsm]

private lemma strictMono_snoc_iff {m : ℕ} {w : Fin (m + 1) → ℝ} {y : ℝ} :
    StrictMono (Fin.snoc w y) ↔ StrictMono w ∧ w (Fin.last m) < y := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · have h1 := h (Fin.castSucc_lt_castSucc_iff.mpr hij)
      simpa only [Fin.snoc_castSucc] using h1
    · have h2 := h (Fin.castSucc_lt_last (Fin.last m))
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h2
  · rintro ⟨hw, hlast⟩ i j
    refine Fin.lastCases
      (fun hij ↦ (not_lt_of_ge (Fin.le_last j) hij).elim)
      (fun i₀ ↦ Fin.lastCases
        (fun _ ↦ ?_)
        (fun j₀ hij ↦ ?_) j) i
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      rcases eq_or_lt_of_le (Fin.le_last i₀) with rfl | hlt
      · exact hlast
      · exact (hw hlt).trans hlast
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hw (Fin.castSucc_lt_castSucc_iff.mp hij)

private lemma measurable_kRecordJointDensity {F f : ℝ → ℝ}
    (hF : Measurable F) (hf : Measurable f) (k m : ℕ) :
    Measurable (kRecordJointDensity F f k m) := by
  have hprod : Measurable (fun r : Fin (m + 1) → ℝ ↦
      (k : ℝ) ^ (m + 1) * (∏ i : Fin (m + 1), f (r i) / (1 - F (r i))) *
        (1 - F (r (Fin.last m))) ^ k) :=
    (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
      (hf.comp (measurable_pi_apply i)).div
        (measurable_const.sub (hF.comp (measurable_pi_apply i))))).mul
      ((measurable_const.sub (hF.comp (measurable_pi_apply (Fin.last m)))).pow_const k)
  exact Measurable.ite TauCeti.measurableSet_setOf_strictMono hprod measurable_const

private lemma ae_volume_cdf_lt_one_or_density_nonpos
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hμ : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    ∀ᵐ y ∂(volume : Measure ℝ), cdf μ y < 1 ∨ f y ≤ 0 := by
  let _ : NullSingletonClass μ :=
    ⟨fun z ↦ (Measure.continuousAt_cdf_iff μ z).mp hcont.continuousAt⟩
  let S : Set ℝ := {y | ¬ cdf μ y < 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt (monotone_cdf μ).measurable measurable_const).compl
  have hS_eq : S = (cdf μ) ⁻¹' ({1} : Set ℝ) := by
    ext y
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ le_antisymm (cdf_le_one μ y) (not_lt.mp h), fun h ↦ by rw [h]; exact lt_irrefl 1⟩
  have hμS : μ S = 0 := by
    rw [hS_eq, ← Measure.map_apply hcont.measurable (measurableSet_singleton 1),
      Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton 1)
  have hlint : ∫⁻ y in S, ENNReal.ofReal (f y) ∂volume = 0 := by
    rw [← withDensity_apply _ hS_meas, ← hμ, hμS]
  have hae := (setLIntegral_eq_zero_iff hS_meas hf_meas.ennreal_ofReal).mp hlint
  filter_upwards [hae] with y hy
  by_cases hlt : cdf μ y < 1
  · exact Or.inl hlt
  · exact Or.inr (ENNReal.ofReal_eq_zero.mp (hy hlt))

private lemma nonneg_kRecordJointDensity (μ : Measure ℝ)
    {f : ℝ → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y) (k m : ℕ) (r : Fin (m + 1) → ℝ) :
    0 ≤ kRecordJointDensity (cdf μ) f k m r := by
  rw [kRecordJointDensity_apply]
  split_ifs with hsm
  · refine mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) ?_)
      (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ _)) k)
    exact Finset.prod_nonneg fun i _ ↦
      div_nonneg (hf_nonneg (r i)) (sub_nonneg.mpr (cdf_le_one μ (r i)))
  · exact le_rfl

private lemma kRecordJointDensity_zero_eq_transformedRecordDensity
    (μ : Measure ℝ) {f : ℝ → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy_or : cdf μ y < 1 ∨ f y ≤ 0) :
    kRecordJointDensity (cdf μ) f k 0 (fun _ : Fin 1 ↦ y) =
      transformedRecordDensity (cdf μ) f k y := by
  have hsm : StrictMono (fun _ : Fin 1 ↦ y) := Subsingleton.strictMono _
  rw [kRecordJointDensity_of_strictMono (cdf μ) f k 0 hsm, transformedRecordDensity_apply,
    pow_one, Fin.prod_univ_one]
  rcases hy_or with hy | hfy0
  · have hpos : 0 < 1 - cdf μ y := sub_pos.mpr hy
    have hpow : (1 - cdf μ y) ^ k = (1 - cdf μ y) ^ (k - 1) * (1 - cdf μ y) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow]
    field_simp [hpos.ne']
  · have hfy : f y = 0 := le_antisymm hfy0 (hf_nonneg y)
    simp [hfy]

private lemma kRecordJointDensity_snoc_step
    (μ : Measure ℝ) {f : ℝ → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (w : Fin (m + 1) → ℝ) {y : ℝ}
    (hy_or : cdf μ y < 1 ∨ f y ≤ 0) :
    ENNReal.ofReal (kRecordJointDensity (cdf μ) f k (m + 1) (Fin.snoc w y)) =
      (Set.Ioi (w (Fin.last m))).indicator
        (fun z ↦ ENNReal.ofReal (kRecordJointDensity (cdf μ) f k m w) *
          (ENNReal.ofReal ((k : ℝ) * (1 - cdf μ z) ^ (k - 1) / (1 - cdf μ (w (Fin.last m))) ^ k) *
            ENNReal.ofReal (f z))) y := by
  let F := cdf μ
  by_cases hsm : StrictMono w
  · by_cases hlt : w (Fin.last m) < y
    · have hsm_snoc : StrictMono (Fin.snoc w y) := strictMono_snoc_iff.mpr ⟨hsm, hlt⟩
      rw [Set.indicator_of_mem hlt]
      by_cases hFw : F (w (Fin.last m)) < 1
      · rcases hy_or with hFy | hfy0
        · have hpos_y : 0 < 1 - F y := sub_pos.mpr hFy
          have hpos_w : 0 < 1 - F (w (Fin.last m)) := sub_pos.mpr hFw
          have hpos_step : 0 ≤ (k : ℝ) * (1 - F y) ^ (k - 1) / (1 - F (w (Fin.last m))) ^ k :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hpos_y.le _))
              (pow_nonneg hpos_w.le _)
          have hpos_w_dens : 0 ≤ kRecordJointDensity F f k m w :=
            nonneg_kRecordJointDensity μ hf_nonneg k m w
          rw [← ENNReal.ofReal_mul hpos_step, ← ENNReal.ofReal_mul hpos_w_dens,
            kRecordJointDensity_of_strictMono F f k (m + 1) hsm_snoc,
            kRecordJointDensity_of_strictMono F f k m hsm, Fin.prod_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          congr 1
          have hpow_y : (1 - F y) ^ k = (1 - F y) ^ (k - 1) * (1 - F y) := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [pow_succ ((k : ℝ)), hpow_y]
          field_simp [hpos_y.ne', (pow_ne_zero k hpos_w.ne')]
        · have hfy : f y = 0 := le_antisymm hfy0 (hf_nonneg y)
          rw [kRecordJointDensity_of_strictMono F f k (m + 1) hsm_snoc, Fin.prod_univ_castSucc]
          simp [Fin.snoc_last, hfy]
      · have hFw1 : 1 - F (w (Fin.last m)) = 0 :=
          le_antisymm (sub_nonpos.mpr (not_lt.mp hFw)) (sub_nonneg.mpr (cdf_le_one μ _))
        have hFy1 : 1 - F y = 0 :=
          le_antisymm (sub_nonpos.mpr ((not_lt.mp hFw).trans (monotone_cdf μ hlt.le)))
            (sub_nonneg.mpr (cdf_le_one μ y))
        rw [kRecordJointDensity_of_strictMono F f k (m + 1) hsm_snoc,
          kRecordJointDensity_of_strictMono F f k m hsm]
        simp [Fin.snoc_last, hFw1, hFy1, zero_pow (by omega : k ≠ 0)]
    · have hnot : ¬ StrictMono (Fin.snoc w y) := fun h ↦ hlt (strictMono_snoc_iff.mp h).2
      rw [Set.indicator_of_notMem hlt]
      simp [kRecordJointDensity_apply, hnot]
  · have hnot : ¬ StrictMono (Fin.snoc w y) := fun h ↦ hsm (strictMono_snoc_iff.mp h).1
    simp [kRecordJointDensity_apply, hnot, hsm]

private lemma setLIntegral_kRecordJointDensity_snoc
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hμ : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (w : Fin (m + 1) → ℝ)
    {C : Set ℝ} (hC : MeasurableSet C) :
    ∫⁻ y in C, ENNReal.ofReal (kRecordJointDensity (cdf μ) f k (m + 1) (Fin.snoc w y)) ∂volume =
      ENNReal.ofReal (kRecordJointDensity (cdf μ) f k m w) *
        kRecordKernel μ k (w (Fin.last m)) C := by
  let F := cdf μ
  have hae : ∀ᵐ y ∂(volume : Measure ℝ),
      ENNReal.ofReal (kRecordJointDensity F f k (m + 1) (Fin.snoc w y)) =
        (Set.Ioi (w (Fin.last m))).indicator
          (fun z ↦ ENNReal.ofReal (kRecordJointDensity F f k m w) *
            (ENNReal.ofReal ((k : ℝ) * (1 - F z) ^ (k - 1) / (1 - F (w (Fin.last m))) ^ k) *
              ENNReal.ofReal (f z))) y := by
    filter_upwards [ae_volume_cdf_lt_one_or_density_nonpos μ hcont hf_meas hμ] with y hy
    exact kRecordJointDensity_snoc_step μ hf_nonneg hk m w hy
  rw [setLIntegral_congr_fun_ae hC (hae.mono fun y hy _ ↦ hy),
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  by_cases hsm : StrictMono w
  · by_cases hFw : F (w (Fin.last m)) < 1
    · have hg_meas : Measurable (fun z : ℝ ↦
          ENNReal.ofReal ((k : ℝ) * (1 - F z) ^ (k - 1) / (1 - F (w (Fin.last m))) ^ k)) :=
        (((measurable_const.mul ((measurable_const.sub
          (monotone_cdf μ).measurable).pow_const (k - 1))).div measurable_const)).ennreal_ofReal
      have hgh_meas : Measurable (fun z : ℝ ↦
          ENNReal.ofReal ((k : ℝ) * (1 - F z) ^ (k - 1) / (1 - F (w (Fin.last m))) ^ k) *
            ENNReal.ofReal (f z)) :=
        hg_meas.mul hf_meas.ennreal_ofReal
      rw [lintegral_const_mul (ENNReal.ofReal (kRecordJointDensity F f k m w)) hgh_meas,
        kRecordKernel_apply_measurableSet_of_cdf_lt_one μ k hFw hC, Set.inter_comm]
      congr 1
      have h1 : ∫⁻ y in C ∩ Set.Ioi (w (Fin.last m)),
          ENNReal.ofReal ((k : ℝ) * (1 - F y) ^ (k - 1) / (1 - F (w (Fin.last m))) ^ k) ∂μ =
          ∫⁻ y in C ∩ Set.Ioi (w (Fin.last m)),
            (ENNReal.ofReal (f y) *
              ENNReal.ofReal ((k : ℝ) * (1 - F y) ^ (k - 1) / (1 - F (w (Fin.last m))) ^ k))
            ∂volume := by
        conv_lhs => rw [hμ]
        rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hf_meas.ennreal_ofReal hg_meas
          (hC.inter measurableSet_Ioi)]
        rfl
      rw [h1]
      exact lintegral_congr fun y ↦ mul_comm _ _
    · have hFw1 : 1 - F (w (Fin.last m)) = 0 :=
        le_antisymm (sub_nonpos.mpr (not_lt.mp hFw)) (sub_nonneg.mpr (cdf_le_one μ _))
      have h0 : ENNReal.ofReal (kRecordJointDensity F f k m w) = 0 := by
        rw [kRecordJointDensity_of_strictMono F f k m hsm]
        simp [hFw1, zero_pow (by omega : k ≠ 0)]
      change ∫⁻ z in Set.Ioi (w (Fin.last m)) ∩ C,
        ENNReal.ofReal (kRecordJointDensity F f k m w) * _ ∂volume =
          ENNReal.ofReal (kRecordJointDensity F f k m w) * _
      rw [h0]
      simp only [zero_mul, lintegral_zero]
  · have h0 : ENNReal.ofReal (kRecordJointDensity F f k m w) = 0 := by
      simp [kRecordJointDensity_apply, hsm]
    change ∫⁻ z in Set.Ioi (w (Fin.last m)) ∩ C,
      ENNReal.ofReal (kRecordJointDensity F f k m w) * _ ∂volume =
        ENNReal.ofReal (kRecordJointDensity F f k m w) * _
    rw [h0]
    simp only [zero_mul, lintegral_zero]

/-- **Theorem 6.4 (`\label{thm:joint-density-k-records}`)** & **Remarks 6.5–6.6
(`\label{rem:joint-density-literature}`, `\label{rem:connection-Weibull}`)**:
Assume that $F = \text{cdf }(P.\text{map }(X_0))$ is continuous with nonnegative Lebesgue density
$f$ (`P.map (X 0) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y))`) and $k \ge 1$. Then for
every $m \ge 0$, the joint distribution of the first $m + 1$ $k$-record values
$(R_1^{(k)}, \dots, R_{m+1}^{(k)})$ has Lebesgue density
`kRecordJointDensity (cdf (P.map (X 0))) f k m`:
$$f_{R_1^{(k)}, \dots, R_{m+1}^{(k)}}(r_0, \dots, r_m)
  = k^{m+1} \left(\prod_{i=0}^m \frac{f(r_i)}{1 - F(r_i)}\right) (1 - F(r_m))^k$$
for $r_0 < \cdots < r_m$ (and $0$ outside the strictly increasing chamber). -/
theorem map_prefix_kRecordValue_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0))))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hX0_dens : P.map (X 0) = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    P.map (fun ω (i : Fin (m + 1)) ↦ kRecordValue X k (i.1 + 1) ω) =
      (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
        (fun r ↦ ENNReal.ofReal (kRecordJointDensity (cdf (P.map (X 0))) f k m r)) := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (kRecordKernel μ k) := isMarkovKernel_kRecordKernel μ hcont hk
  induction m with
  | zero =>
    let e₀ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e₀.symm (volume : Measure ℝ)
        (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hcomp :
        (fun ω (i : Fin (0 + 1)) ↦ kRecordValue X k (i.1 + 1) ω) =
          e₀.symm ∘ kRecordValue X k 1 := by
      funext ω i
      simp [e₀, MeasurableEquiv.funUnique, Fin.eq_zero i]
    ext E hE
    rw [hcomp, ← Measure.map_map e₀.symm.measurable (measurable_kRecordValue hmeas k 1),
      Measure.map_apply e₀.symm.measurable hE,
      map_kRecordValue_one_eq_transformedRecordMeasure hindep hident hmeas hcont hk,
      transformedRecordMeasure_eq_withDensity_of_withDensity μ hf_meas hX0_dens k,
      withDensity_apply _ (hE.preimage e₀.symm.measurable),
      withDensity_apply _ hE, ← hmp.map_eq,
      setLIntegral_map hE
        (measurable_kRecordJointDensity (monotone_cdf μ).measurable hf_meas k 0).ennreal_ofReal
        e₀.symm.measurable]
    refine setLIntegral_congr_fun_ae (hE.preimage e₀.symm.measurable) ?_
    filter_upwards [ae_volume_cdf_lt_one_or_density_nonpos μ hcont hf_meas hX0_dens] with y hy _
    exact congrArg ENNReal.ofReal
      (kRecordJointDensity_zero_eq_transformedRecordDensity μ hf_nonneg hk hy).symm
  | succ m ih =>
    have hpre_meas (n : ℕ) :
        Measurable (fun ω (i : Fin (n + 1)) ↦ kRecordValue X k (i.1 + 1) ω) :=
      measurable_pi_iff.mpr fun i ↦ measurable_kRecordValue hmeas k (i.1 + 1)
    let _ : IsProbabilityMeasure
        (P.map (fun ω (i : Fin (m + 2)) ↦ kRecordValue X k (i.1 + 1) ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hpre_meas (m + 1)).aemeasurable).mpr inferInstance
    refine Measure.ext_pi fun s hs ↦ ?_
    let B : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun i : Fin (m + 1) ↦ s i.castSucc
    let C : Set ℝ := s (Fin.last (m + 1))
    have hB : MeasurableSet B := MeasurableSet.univ_pi fun i ↦ hs i.castSucc
    have hC : MeasurableSet C := hs (Fin.last (m + 1))
    have hpre_rect :
        (fun ω (i : Fin (m + 2)) ↦ kRecordValue X k (i.1 + 1) ω) ⁻¹' (Set.univ.pi s) =
          (fun ω ↦ ((fun i : Fin (m + 1) ↦ kRecordValue X k (i.1 + 1) ω),
            kRecordValue X k (m + 2) ω)) ⁻¹' (B ×ˢ C) := by
      ext ω
      simp only [B, C, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_succ']
      rfl
    have hpair_meas :
        Measurable (fun ω ↦ ((fun i : Fin (m + 1) ↦ kRecordValue X k (i.1 + 1) ω),
          kRecordValue X k (m + 2) ω)) :=
      (hpre_meas m).prodMk (measurable_kRecordValue hmeas k (m + 2))
    have hhdens_m : Measurable (fun w : Fin (m + 1) → ℝ ↦
        ENNReal.ofReal (kRecordJointDensity (cdf μ) f k m w)) :=
      (measurable_kRecordJointDensity (monotone_cdf μ).measurable hf_meas k m).ennreal_ofReal
    have hhdens_succ : Measurable (fun r : Fin (m + 2) → ℝ ↦
        ENNReal.ofReal (kRecordJointDensity (cdf μ) f k (m + 1) r)) :=
      (measurable_kRecordJointDensity (monotone_cdf μ).measurable hf_meas k (m + 1)).ennreal_ofReal
    have hlhs :
        (P.map (fun ω (i : Fin (m + 2)) ↦ kRecordValue X k (i.1 + 1) ω)) (Set.univ.pi s) =
          ∫⁻ w in B, ENNReal.ofReal (kRecordJointDensity (cdf μ) f k m w) *
            kRecordKernel μ k (w (Fin.last m)) C
            ∂(Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) := by
      have hk_meas : Measurable (fun w : Fin (m + 1) → ℝ ↦
          kRecordKernel μ k (w (Fin.last m)) C) :=
        ((kRecordKernel μ k).measurable_coe hC).comp (measurable_pi_apply (Fin.last m))
      have hmap_B := setLIntegral_map hB hk_meas (hpre_meas m) (μ := P)
      dsimp only [Fin.val_last] at hmap_B
      rw [Measure.map_apply (hpre_meas (m + 1)) (MeasurableSet.univ_pi hs), hpre_rect,
        ← Measure.map_apply hpair_meas (hB.prod hC),
        map_kRecordValue_prefix_succ_eq_compProd hindep hident hmeas hcont hk m,
        TauCeti.Probability.prefixLaw_compProd_apply_prod (kRecordKernel μ k)
          (fun r ↦ measurable_kRecordValue hmeas k (r + 1)) m hB hC,
        ← hmap_B, ih,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hhdens_m hk_meas hB]
      rfl
    let e_succ : (Fin (m + 2) → ℝ) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))
    have hmp_succ :
        MeasurePreserving e_succ.symm
          ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)))
          (Measure.pi fun _ : Fin (m + 2) ↦ (volume : Measure ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    have he_symm (q : ℝ × (Fin (m + 1) → ℝ)) : e_succ.symm q = Fin.snoc q.2 q.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [e_succ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      · simp [e_succ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hpre_e : e_succ.symm ⁻¹' (Set.univ.pi s) = C ×ˢ B := by
      ext ⟨y, w⟩
      simp only [he_symm, B, C, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod,
        Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, and_comm]
    rw [hlhs, withDensity_apply _ (MeasurableSet.univ_pi hs), ← hmp_succ.map_eq,
      setLIntegral_map (MeasurableSet.univ_pi hs) hhdens_succ e_succ.symm.measurable, hpre_e,
      ← Measure.prod_restrict]
    have hprod_symm :=
      lintegral_prod_symm
        (f := fun q : ℝ × (Fin (m + 1) → ℝ) ↦
          ENNReal.ofReal (kRecordJointDensity (cdf μ) f k (m + 1) (e_succ.symm q)))
        (hhdens_succ.comp e_succ.symm.measurable).aemeasurable
        (μ := (volume : Measure ℝ).restrict C)
        (ν := (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).restrict B)
    rw [hprod_symm]
    refine setLIntegral_congr_fun hB fun w _ ↦ ?_
    simp_rw [he_symm]
    exact (setLIntegral_kRecordJointDensity_snoc μ hcont hf_meas hf_nonneg hX0_dens hk m w hC).symm

/-- **Theorem 6.4 (`\label{thm:joint-density-k-records}`, `HasPDF` form)**:
If $X_0$ has a Lebesgue PDF (`[HasPDF (X 0) P volume]`) and $F = \text{cdf }(P.\text{map }(X_0))$
is continuous, then for every $k \ge 1$ and $m \ge 0$, the joint distribution of
$(R_1^{(k)}, \dots, R_{m+1}^{(k)})$ has Lebesgue density
`kRecordJointDensity (cdf (P.map (X 0))) (fun y ↦ (pdf (X 0) P volume y).toReal) k m`. -/
theorem map_prefix_kRecordValue_eq_withDensity_of_hasPDF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) [HasPDF (X 0) P volume]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    P.map (fun ω (i : Fin (m + 1)) ↦ kRecordValue X k (i.1 + 1) ω) =
      (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
        (fun r ↦ ENNReal.ofReal (kRecordJointDensity (cdf (P.map (X 0)))
          (fun y ↦ (pdf (X 0) P volume y).toReal) k m r)) := by
  have hf_meas : Measurable (fun y : ℝ ↦ (pdf (X 0) P volume y).toReal) :=
    (measurable_pdf (X 0) P volume).ennreal_toReal
  have hf_nonneg : ∀ y : ℝ, 0 ≤ (pdf (X 0) P volume y).toReal := fun _ ↦ ENNReal.toReal_nonneg
  have hX0_dens :
      P.map (X 0) =
        volume.withDensity (fun y ↦ ENNReal.ofReal ((pdf (X 0) P volume y).toReal)) := by
    rw [map_eq_withDensity_pdf (X 0) P volume]
    refine withDensity_congr_ae ?_
    have hfin : ∫⁻ x, pdf (X 0) P volume x ∂volume ≠ ⊤ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← map_eq_withDensity_pdf (X 0) P volume]
      exact measure_ne_top _ _
    filter_upwards [ae_lt_top (measurable_pdf (X 0) P volume) hfin] with y hy
    exact (ENNReal.ofReal_toReal hy.ne).symm
  exact map_prefix_kRecordValue_eq_withDensity hindep hident hmeas hcont hf_meas hf_nonneg
    hX0_dens hk m

/-! ### 4. Concrete Non-Vacuity Verification on i.i.d. $\text{Uniform}(0, 1)$ Sequences -/

/-- The cumulative distribution function of the uniform probability measure on $(0, 1)$ is
continuous on $\mathbb{R}$. -/
theorem continuous_cdf_uniformMeasure_zero_one :
    Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) := by
  have : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  exact continuous_iff_continuousAt.mpr fun x ↦
    (Measure.continuousAt_cdf_iff (TauCeti.Probability.uniformMeasure 0 1) x).mpr
      (measure_singleton x)

/-- Concrete non-vacuity verification: on the canonical product probability space
$(\mathbb{N} \to \mathbb{R}, \text{Measure.infinitePi }(\text{fun }\_ \mapsto
\text{uniformMeasure }0\, 1))$ with coordinate observations $X_n(\omega) = \omega_n$, all standing
i.i.d., continuity, and Lebesgue-density hypotheses hold jointly, and Theorem 4.8, Theorem 5.2,
Corollary 5.3, Corollary 6.2, and Theorem 6.4 hold for all $k \ge 1$ and $m \ge 0$. -/
theorem nonvacuity_iid_uniform_kRecordProcess {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    have : IsMarkovKernel (kRecordKernel μ k) :=
      isMarkovKernel_kRecordKernel μ continuous_cdf_uniformMeasure_zero_one hk
    (∀ᵐ ω ∂P, ∀ n ≥ 1,
      type2RecordTime X k n ω = ordRecordTimeUn X k n ω ∧
        kRecordValue X k n ω = ordRecordValueUn X k n ω) ∧
    HasLaw (fun ω n ↦ kRecordValue X k (n + 1) ω)
      (TauCeti.Probability.markovChainLaw (transformedRecordMeasure μ k)
        (kRecordKernel μ k)) P ∧
    (∀ᵐ ω ∂P, StrictMono (fun n : ℕ ↦ kRecordValue X k (n + 1) ω)) ∧
    P.map (fun ω (i : Fin (m + 1)) ↦ kRecordValue X k (i.1 + 1) ω) =
      (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
        (fun r ↦ ENNReal.ofReal (kRecordJointDensity (cdf μ)
          (TauCeti.Probability.uniformPDFReal 0 1) k m r)) := by
  dsimp only
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let _ : IsMarkovKernel (kRecordKernel μ k) :=
    isMarkovKernel_kRecordKernel μ continuous_cdf_uniformMeasure_zero_one hk
  have hindep : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hident : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    Measure.identDistrib_eval_infinitePi μ j 0
  have hmeas : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hmap0 : P.map (X 0) = μ := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) 0
  have hcont : Continuous (cdf (P.map (X 0))) := by
    rw [hmap0]; exact continuous_cdf_uniformMeasure_zero_one
  have hdens : P.map (X 0) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 y)) := by
    rw [hmap0]
    dsimp [μ]
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    exact withDensity_congr_ae (Eventually.of_forall fun y ↦
      TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal y)
  have hf_nn : ∀ y, 0 ≤ TauCeti.Probability.uniformPDFReal 0 1 y := fun y ↦ by
    by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hy]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_forall_type2RecordTime_eq_ordRecordTimeUn hindep hident hmeas hcont hk,
      ae_forall_kRecordValue_eq_ordRecordValueUn hindep hident hmeas hcont hk] with ω h1 h2 n hn
    exact ⟨h1 n hn, h2 n hn⟩
  · have hlaw := hasLaw_kRecordValue_markovChainLaw hindep hident hmeas hcont hk
    have hinit := map_kRecordValue_one_eq_transformedRecordMeasure hindep hident hmeas hcont hk
    refine ⟨hlaw.aemeasurable, ?_⟩
    rw [hlaw.map_eq, hinit]
    simp only [hmap0, μ]
  · exact ae_strictMono_kRecordValueSeq hindep hident hmeas hcont hk
  · simpa only [hmap0] using
      map_prefix_kRecordValue_eq_withDensity hindep hident hmeas hcont
        TauCeti.Probability.measurable_uniformPDFReal hf_nn hdens hk m

end Papers.arxiv_2607_11283

