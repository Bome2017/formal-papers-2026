module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "A remark on the comparison
   of the sum and the maximum of positive random variables", arXiv:2604.10395,
   https://arxiv.org/abs/2604.10395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Relations

/-!
# Small-Argument Asymptotics of the Sum and Maximum and Uniqueness of the Scaling Constant

This module formalizes the first half of the proof in Kazuki Okamura, *A remark on the comparison
of the sum and the maximum of positive random variables* (`arXiv:2604.10395v3`, Section 2),
establishing the small-argument asymptotic behaviour of the lower tail probabilities
$\mathbb{P}(S_n \le x)$ and $\mathbb{P}(M_n \le x)$ as $x \to 0^+$, and deducing uniqueness of
the scaling constant $C$ whenever $S_n = C M_n$ in distribution.

## Main definitions

* `Papers.arxiv_2604_10395.partialSum`: partial sum $S_n = \sum_{i=0}^{n-1} X_i$ over
  `Fin n`.
* `Papers.arxiv_2604_10395.partialMax`: partial maximum
  $M_n = \max_{0 \le i < n} X_i$ over nonempty `Fin n` (`[NeZero n]`), aligned with
  `TauCeti.orderStatistic (Fin.last _)`.

## Main results

* `Papers.arxiv_2604_10395.tendsto_measureReal_partialSum_le_div`: small-argument asymptotic
  $\mathbb{P}(S_n \le x) / x^{\alpha n} \to c_1^n \Gamma(\alpha)^n / \Gamma(n\alpha + 1)$ as
  $x \to 0^+$, evaluated via Lebesgue scaling on the open simplex and the Dirichlet chart integral.
* `Papers.arxiv_2604_10395.tendsto_measureReal_partialMax_le_div`: small-argument asymptotic
  $\mathbb{P}(M_n \le x) / x^{\alpha n} \to (c_1 / \alpha)^n$ as $x \to 0^+$.
* `Papers.arxiv_2604_10395.const_eq_of_identDistrib_partialSum_mul_partialMax`: if
  $S_n \stackrel{d}{=} C M_n$, then necessarily
  $C = \Gamma(n\alpha + 1)^{1/(n\alpha)} / \Gamma(\alpha + 1)^{1/\alpha}$.

## Source correspondence

Corresponds to the first half of Section 2 (`arXiv:2604.10395v3`), covering the small-argument
asymptotics for $\mathbb{P}(S_n \le x)$ and $\mathbb{P}(M_n \le x)$ and the uniqueness of the
scaling constant $C_{\alpha, n}$ when $S_n$ and $C M_n$ are identically distributed.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2604_10395

section Definitions

variable {Ω : Type*}

/-- The `n`-th partial sum `S_n = ∑_{i=0}^{n-1} X_i` of a sequence of real-valued functions. -/
def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, X i ω

/-- Definitional unfolding of `partialSum`. -/
@[grind =]
theorem partialSum_def (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ i : Fin n, X i ω := (rfl)

/-- The zeroth partial sum vanishes. -/
@[simp]
theorem partialSum_zero (X : ℕ → Ω → ℝ) (ω : Ω) : partialSum X 0 ω = 0 := by
  simp [partialSum_def]

/-- Inductive recurrence for `partialSum`. -/
theorem partialSum_succ (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSum X (n + 1) ω = partialSum X n ω + X n ω := by
  simp [partialSum_def, Fin.sum_univ_castSucc]

/-- The `n`-th partial sum is measurable when each coordinate is measurable. -/
@[fun_prop]
theorem measurable_partialSum [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (partialSum X n) :=
  Finset.measurable_sum _ fun i _ ↦ hX i

/-- The `n`-th partial sum is a.e. measurable when each coordinate is a.e. measurable. -/
@[fun_prop]
theorem aemeasurable_partialSum [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) : AEMeasurable (partialSum X n) P :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i

/-- The `n`-th partial maximum `M_n = max_{0 ≤ i < n} X_i` for nonempty finite index sets
(`[NeZero n]`). -/
def partialMax (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ X i ω

/-- Definitional unfolding of `partialMax`. -/
@[grind =]
theorem partialMax_def (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) :
    partialMax X n ω = Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ X i ω := (rfl)

/-- The partial maximum of one variable is `X 0`. -/
@[simp]
theorem partialMax_one (X : ℕ → Ω → ℝ) (ω : Ω) : partialMax X 1 ω = X 0 ω := by
  simp [partialMax_def]

/-- On `n + 1` variables, `partialMax` coincides with the top order statistic
`TauCeti.orderStatistic (Fin.last n)`. -/
theorem partialMax_eq_orderStatistic_last (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialMax X (n + 1) ω = TauCeti.orderStatistic (Fin.last n) fun i : Fin (n + 1) ↦ X i ω :=
  (TauCeti.orderStatistic_last fun i : Fin (n + 1) ↦ X i ω).symm

/-- `partialMax X n ω ≤ x` holds if and only if every coordinate `i : Fin n` satisfies
`X i ω ≤ x`. -/
@[simp, grind =]
theorem partialMax_le_iff (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) (x : ℝ) :
    partialMax X n ω ≤ x ↔ ∀ i : Fin n, X i ω ≤ x := by
  simp only [partialMax_def, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- `x < partialMax X n ω` holds if and only if some coordinate `i : Fin n` satisfies
`x < X i ω`. -/
@[simp, grind =]
theorem lt_partialMax_iff (X : ℕ → Ω → ℝ) (n : ℕ) [NeZero n] (ω : Ω) (x : ℝ) :
    x < partialMax X n ω ↔ ∃ i : Fin n, x < X i ω := by
  rw [partialMax_def, Finset.lt_sup'_iff]
  simp only [Finset.mem_univ, true_and]

/-- The `n`-th partial maximum is measurable when each coordinate is measurable. -/
@[fun_prop]
theorem measurable_partialMax [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) [NeZero n] : Measurable (partialMax X n) := by
  have h : partialMax X n = fun ω ↦ ⨆ i : Fin n, X i ω :=
    funext fun ω ↦ by rw [partialMax_def, Finset.sup'_univ_eq_ciSup]
  rw [h]
  exact Measurable.iSup fun i ↦ hX i

/-- The `n`-th partial maximum is a.e. measurable when each coordinate is a.e. measurable. -/
@[fun_prop]
theorem aemeasurable_partialMax [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) [NeZero n] : AEMeasurable (partialMax X n) P := by
  have h : partialMax X n = fun ω ↦ ⨆ i : Fin n, X i ω :=
    funext fun ω ↦ by rw [partialMax_def, Finset.sup'_univ_eq_ciSup]
  rw [h]
  exact AEMeasurable.iSup fun i ↦ hX i

end Definitions

section Helpers

private lemma f_nonneg_of_pos_nonpos {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_nonpos : ∀ x ≤ 0, f x = 0) (x : ℝ) : 0 ≤ f x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hf_nonpos x hx]
  · exact (hf_pos x hx).le

private lemma exists_Ioo_bound_of_tendsto {f : ℝ → ℝ} {c₁ α : ℝ}
    (hf_lim : Tendsto (fun x ↦ f x / x ^ (α - 1)) (𝓝[>] 0) (𝓝 c₁)) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ‖f t / t ^ (α - 1)‖ ≤ |c₁| + 1 := by
  have hmem := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (hf_lim (Metric.ball_mem_nhds c₁ one_pos))
  rcases hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdist : |f t / t ^ (α - 1) - c₁| < 1 := by
    simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hball ht
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f t / t ^ (α - 1)) c₁]

private lemma tendsto_mul_const_nhdsGT {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ ↦ x * u) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using
      ((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).mul_const u).mono_left
        nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun _ hx ↦ mul_pos hx hu

private lemma openSimplex_measurableSet (n : ℕ) :
    MeasurableSet {u : Fin n → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by
  have h1 : MeasurableSet {u : Fin n → ℝ | ∀ i, 0 < u i} := by
    simpa only [Set.ofPred_forall] using
      MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {u : Fin n → ℝ | ∑ i, u i < 1} :=
    measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  simpa only [Set.ofPred_and] using h1.inter h2

private lemma openSimplex_integrableOn_and_integral {n : ℕ} {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : Fin n → ℝ ↦ ∏ i : Fin n, u i ^ (α - 1))
      {u : Fin n → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} volume ∧
    ∫ u in {u : Fin n → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1},
      ∏ i : Fin n, u i ^ (α - 1) =
        Real.Gamma α ^ n / Real.Gamma (n * α + 1) := by
  classical
  let D : Set (Fin n → ℝ) := {u : Fin n → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}
  let a : Fin (n + 1) → ℝ := fun i ↦ if i = Fin.last n then 1 else α
  have ha : ∀ i, 0 < a i := fun i ↦ by
    by_cases hi : i = Fin.last n <;> simp [a, hi, hα]
  have hsum_a : ∑ i : Fin (n + 1), a i = (n : ℝ) * α + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [a, Fin.castSucc_ne_last]
  have hprod_Gamma : ∏ i : Fin (n + 1), Real.Gamma (a i) = Real.Gamma α ^ n := by
    rw [Fin.prod_univ_castSucc]
    simp [a, Fin.castSucc_ne_last, Real.Gamma_one]
  let J := {i : Fin (n + 1) // i ≠ Fin.last n}
  let e : Fin n ≃ J := finSuccAboveEquiv (Fin.last n)
  let Ψ : (Fin n → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) e
  have hΨ : MeasurePreserving Ψ volume volume := volume_measurePreserving_piCongrLeft _ e
  have hint_chart : Integrable (TauCeti.Probability.dirichletChartPDFReal a (Fin.last n)) volume :=
    TauCeti.Probability.integrable_dirichletChartPDFReal ha (Fin.last n)
  have hint_comp : Integrable (fun u : Fin n → ℝ ↦
      TauCeti.Probability.dirichletChartPDFReal a (Fin.last n) (Ψ u)) volume :=
    (hΨ.integrable_comp_emb Ψ.measurableEmbedding).mpr hint_chart
  have hlint_one : ENNReal.ofReal
      (∫ z : J → ℝ, TauCeti.Probability.dirichletChartPDFReal a (Fin.last n) z) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_chart
      (ae_of_all _ (TauCeti.Probability.dirichletChartPDFReal_nonneg ha (Fin.last n)))]
    simpa only [← TauCeti.Probability.dirichletChartPDF_eq_ofReal] using
      TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha (Fin.last n)
  have hint_one : ∫ z : J → ℝ, TauCeti.Probability.dirichletChartPDFReal a (Fin.last n) z = 1 := by
    have h1 : ENNReal.ofReal
        (∫ z : J → ℝ, TauCeti.Probability.dirichletChartPDFReal a (Fin.last n) z) =
        ENNReal.ofReal 1 := by simpa only [ENNReal.ofReal_one] using hlint_one
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg
      (TauCeti.Probability.dirichletChartPDFReal_nonneg ha (Fin.last n))) zero_le_one).mp h1
  have hint_comp_one : ∫ u : Fin n → ℝ,
      TauCeti.Probability.dirichletChartPDFReal a (Fin.last n) (Ψ u) = 1 := by
    rw [hΨ.integral_comp' (g := TauCeti.Probability.dirichletChartPDFReal a (Fin.last n)), hint_one]
  let C : ℝ := Real.Gamma (n * α + 1) / Real.Gamma α ^ n
  have hC_pos : 0 < C :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (Real.Gamma_pos_of_pos hα) n)
  have hΨ_apply (u : Fin n → ℝ) (j : Fin n) : Ψ u (e j) = u j :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) e u j
  have hΨ_sum (u : Fin n → ℝ) : ∑ i : J, Ψ u i = ∑ j : Fin n, u j := by
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun j _ ↦ hΨ_apply u j
  have hmem (u : Fin n → ℝ) :
      Ψ u ∈ TauCeti.Probability.dirichletChartRegion (Fin.last n) ↔ u ∈ D := by
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff, hΨ_sum]
    refine and_congr_left fun _ ↦ ?_
    exact ⟨fun h j ↦ by simpa [hΨ_apply] using h (e j),
      fun h i ↦ by rw [← e.apply_symm_apply i, hΨ_apply]; exact h _⟩
  have hind : (fun u : Fin n → ℝ ↦
      TauCeti.Probability.dirichletChartPDFReal a (Fin.last n) (Ψ u)) =
      D.indicator fun u ↦ C * ∏ j : Fin n, u j ^ (α - 1) := by
    ext u
    by_cases hu : u ∈ D
    · rw [indicator_of_mem hu,
        TauCeti.Probability.dirichletChartPDFReal_of_mem a ((hmem u).mpr hu),
        hsum_a, hprod_Gamma]
      have ha_last : a (Fin.last n) - 1 = 0 := by simp [a]
      rw [ha_last, Real.rpow_zero, mul_one]
      have hprod_u : ∏ i : J, (Ψ u i) ^ (a i - 1) = ∏ j : Fin n, u j ^ (α - 1) := by
        rw [← Equiv.prod_comp e]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hΨ_apply]
        simp [a, (e j).2]
      rw [hprod_u]
    · rw [indicator_of_notMem hu,
        TauCeti.Probability.dirichletChartPDFReal_of_notMem a (mt (hmem u).mp hu)]
  have hint_on : IntegrableOn (fun u : Fin n → ℝ ↦ ∏ j : Fin n, u j ^ (α - 1)) D volume := by
    rw [hind, integrable_indicator_iff (openSimplex_measurableSet n)] at hint_comp
    exact (hint_comp.const_mul C⁻¹).congr
      (ae_of_all _ fun u ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul])
  refine ⟨hint_on, ?_⟩
  rw [hind, integral_indicator (openSimplex_measurableSet n), integral_const_mul] at hint_comp_one
  have hdiv : ∫ u in D, ∏ j : Fin n, u j ^ (α - 1) = C⁻¹ := by
    calc ∫ u in D, ∏ j : Fin n, u j ^ (α - 1)
        = C⁻¹ * (C * ∫ u in D, ∏ j : Fin n, u j ^ (α - 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
      _ = C⁻¹ := by rw [hint_comp_one, mul_one]
  simpa only [C, inv_div] using hdiv

private lemma volume_sum_eq_zero {n : ℕ} {x : ℝ} (hx : 0 < x) :
    (volume : Measure (Fin n → ℝ)) {y : Fin n → ℝ | ∑ i, y i = x} = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp : {y : Fin 0 → ℝ | ∑ i, y i = x} = ∅ := by
      ext y
      simp [hx.ne'.symm]
    rw [hemp, measure_empty]
  · have : NeZero n := ⟨hn⟩
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ∑ i, y i
        map_add' := fun y z ↦ Finset.sum_add_distrib
        map_smul' := fun c y ↦ by simp [Finset.mul_sum] }
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let y₀ : Fin n → ℝ := fun _ ↦ x / n
    have hy₀ : φ y₀ = x := by
      simp [φ, y₀, mul_div_cancel₀ _ hne]
    have hpre : {y : Fin n → ℝ | ∑ i, y i = x} = (fun y ↦ y + (-y₀)) ⁻¹' (LinearMap.ker φ) := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add,
        map_neg, hy₀, φ, LinearMap.coe_mk, AddHom.coe_mk]
      exact sub_eq_zero.symm
    have hker : LinearMap.ker φ ≠ ⊤ := by
      intro htop
      have h1 : (fun _ : Fin n ↦ (1 : ℝ)) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
      have hsum1 : φ (fun _ : Fin n ↦ (1 : ℝ)) = 0 := h1
      simp [φ, hne] at hsum1
    rw [hpre, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker φ) hker

private lemma ae_pos_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf_nonpos : ∀ x ≤ 0, f x = 0)
    (hlaw : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have hnull : P {ω | X ω ≤ 0} = 0 := by
    rw [hlaw.measure_eq (p := fun x : ℝ ↦ x ≤ 0) measurableSet_Iic,
      show ({x : ℝ | x ≤ 0} : Set ℝ) = Iic 0 from rfl,
      withDensity_apply _ (measurableSet_Iic (a := (0 : ℝ)))]
    rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ≥0∞))
        (fun x hx ↦ by simp [hf_nonpos x hx]), lintegral_zero]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
  exact lt_of_not_ge hω

private lemma mul_rpow_sub_one_factor {f : ℝ → ℝ} {x u α : ℝ} (hx : 0 < x) (hu : 0 < u) :
    f (x * u) = x ^ (α - 1) * ((f (x * u) / (x * u) ^ (α - 1)) * u ^ (α - 1)) := by
  have hpow_ne : (x * u) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hx hu) _).ne'
  calc f (x * u)
      = (f (x * u) / (x * u) ^ (α - 1)) * (x * u) ^ (α - 1) := (div_mul_cancel₀ _ hpow_ne).symm
    _ = (f (x * u) / (x * u) ^ (α - 1)) * (x ^ (α - 1) * u ^ (α - 1)) := by
          rw [Real.mul_rpow hx.le hu.le]
    _ = x ^ (α - 1) * ((f (x * u) / (x * u) ^ (α - 1)) * u ^ (α - 1)) := by ring

end Helpers

section Asymptotics

/-- **Small-argument asymptotic for the partial sum** `S_n`: if `X_i` are independent with
common density `f` supported on `(0, ∞)` satisfying `f(x) / x^(α - 1) → c₁` as `x → 0⁺`, then
`P(S_n ≤ x) / x^(α * n) → c₁^n * Γ(α)^n / Γ(n * α + 1)` as `x → 0⁺`. -/
theorem tendsto_measureReal_partialSum_le_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {f : ℝ → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    {c₁ α : ℝ} (hα : 0 < α)
    (hf_lim : Tendsto (fun x ↦ f x / x ^ (α - 1)) (𝓝[>] 0) (𝓝 c₁)) (n : ℕ) :
    Tendsto (fun x ↦ P.real {ω | partialSum X n ω ≤ x} / x ^ (α * n)) (𝓝[>] 0)
      (𝓝 (c₁ ^ n * Real.Gamma α ^ n / Real.Gamma (n * α + 1))) := by
  have hP_prob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    (hlaw 0).isProbabilityMeasure_iff.mp hP_prob
  have hnonneg : ∀ t, 0 ≤ f t := f_nonneg_of_pos_nonpos hf_pos hf_nonpos
  have hindep_fin : iIndepFun (fun i : Fin n ↦ X i) P := hindep.precomp Fin.val_injective
  have hlaw_pi : HasLaw (fun ω (i : Fin n) ↦ X i ω)
      (Measure.pi fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P :=
    hindep_fin.hasLaw_pi fun i : Fin n ↦ hlaw i
  have hpi_eq : (Measure.pi fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i : Fin n, f (y i))) := by
    rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ ↦ hf_meas.ennreal_ofReal), ← volume_pi]
    congr 1
    ext y
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnonneg (y i)).symm
  have hprod_meas : Measurable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, f (y i)) :=
    Finset.measurable_prod _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
  have hint_prod : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, f (y i)) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hpi_eq hprod_meas.aemeasurable
      (ae_of_all _ fun y ↦ Finset.prod_nonneg fun i _ ↦ hnonneg (y i))
  let D : Set (Fin n → ℝ) := {u : Fin n → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}
  have hD_meas : MeasurableSet D := openSimplex_measurableSet n
  have hrepr : ∀ x > 0, P.real {ω | partialSum X n ω ≤ x} / x ^ (α * n) =
      ∫ u in D, (∏ i : Fin n, f (x * u i) / (x * u i) ^ (α - 1)) *
        (∏ i : Fin n, u i ^ (α - 1)) := by
    intro x hx
    let S₁ : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∑ i, y i ≤ x}
    let S₂ : Set (Fin n → ℝ) := {y : Fin n → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i ≤ x}
    let D₁ : Set (Fin n → ℝ) := {y : Fin n → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i < x}
    have hS₁_meas : MeasurableSet S₁ :=
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
    have hS₂_meas : MeasurableSet S₂ := by
      have hpos : MeasurableSet {y : Fin n → ℝ | ∀ i, 0 < y i} := by
        simpa only [Set.ofPred_forall] using
          MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
      simpa only [S₂, Set.ofPred_and] using hpos.inter hS₁_meas
    have hprob_int : P.real {ω | partialSum X n ω ≤ x} = ∫ y in S₁, ∏ i : Fin n, f (y i) := by
      simp only [partialSum_def]
      rw [hlaw_pi.measureReal_eq (p := fun y : Fin n → ℝ ↦ ∑ i, y i ≤ x) hS₁_meas, hpi_eq]
      exact TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun y ↦ Finset.prod_nonneg fun i _ ↦ hnonneg (y i)) hS₁_meas
        hprod_meas.aemeasurable
    have hS₁_S₂ : ∫ y in S₁, ∏ i : Fin n, f (y i) = ∫ y in S₂, ∏ i : Fin n, f (y i) := by
      have hsub : S₂ ⊆ S₁ := fun _ hy ↦ hy.2
      rw [← union_sdiff_cancel hsub, setIntegral_union (disjoint_sdiff_self_right)
        (hS₁_meas.diff hS₂_meas) hint_prod.integrableOn hint_prod.integrableOn]
      have hzero : ∫ y in S₁ \ S₂, ∏ i : Fin n, f (y i) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hnot : ¬ ∀ i : Fin n, 0 < y i := fun hpos ↦ hy.2 ⟨hpos, hy.1⟩
        obtain ⟨i, hi⟩ := not_forall.mp hnot
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hf_nonpos (y i) (le_of_not_gt hi))
      rw [hzero, add_zero]
    have hS₂_D₁ : ∫ y in S₂, ∏ i : Fin n, f (y i) = ∫ y in D₁, ∏ i : Fin n, f (y i) := by
      refine setIntegral_congr_set ?_
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun y hy ↦ ?_) (volume_sum_eq_zero hx)
        exact le_antisymm hy.1.2 (le_of_not_gt fun hlt ↦ hy.2 ⟨hy.1.1, hlt⟩)
      · exact measure_mono_null (fun y hy ↦ (hy.2 ⟨hy.1.1, hy.1.2.le⟩).elim) measure_empty
    have hD₁_smul : x • D = D₁ := by
      ext y
      rw [mem_smul_set_iff_inv_smul_mem₀ hx.ne']
      simp only [D, D₁, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      refine and_congr ?_ ?_
      · exact forall_congr' fun i ↦ mul_pos_iff_of_pos_left (inv_pos.mpr hx)
      · rw [inv_mul_lt_iff₀ hx, mul_one]
    have hcov := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin n → ℝ))
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, f (y i)) D hx
    rw [Module.finrank_fin_fun, hD₁_smul, smul_eq_mul] at hcov
    simp only [Pi.smul_apply, smul_eq_mul] at hcov
    have hD₁_eq : ∫ y in D₁, ∏ i : Fin n, f (y i) =
        x ^ n * ∫ u in D, ∏ i : Fin n, f (x * u i) := by
      rw [hcov, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx.ne'), one_mul]
    have hpow_fac : ∀ u ∈ D, ∏ i : Fin n, f (x * u i) =
        x ^ ((n : ℝ) * (α - 1)) * ((∏ i : Fin n, f (x * u i) / (x * u i) ^ (α - 1)) *
          (∏ i : Fin n, u i ^ (α - 1))) := by
      intro u hu
      have hterm : ∀ i : Fin n, f (x * u i) =
          (x ^ (α - 1)) * ((f (x * u i) / (x * u i) ^ (α - 1)) * u i ^ (α - 1)) := fun i ↦
        mul_rpow_sub_one_factor hx (hu.1 i)
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_comm (α - 1) (n : ℝ)]
    have hD_int : ∫ u in D, ∏ i : Fin n, f (x * u i) =
        x ^ ((n : ℝ) * (α - 1)) * ∫ u in D,
          (∏ i : Fin n, f (x * u i) / (x * u i) ^ (α - 1)) * (∏ i : Fin n, u i ^ (α - 1)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hD_meas fun u hu ↦ hpow_fac u hu
    have hpow_tot : (x ^ n : ℝ) * x ^ ((n : ℝ) * (α - 1)) = x ^ (α * n) := by
      rw [← Real.rpow_natCast x n, ← Real.rpow_add hx]
      congr 1
      ring
    rw [hprob_int, hS₁_S₂, hS₂_D₁, hD₁_eq, hD_int, ← mul_assoc, hpow_tot, mul_div_cancel_left₀ _
      (Real.rpow_pos_of_pos hx _).ne']
  obtain ⟨hD_int, hD_val⟩ := openSimplex_integrableOn_and_integral (n := n) hα
  obtain ⟨δ, hδ, hbound_t⟩ := exists_Ioo_bound_of_tendsto hf_lim
  let F : ℝ → (Fin n → ℝ) → ℝ := fun x u ↦
    (∏ i : Fin n, f (x * u i) / (x * u i) ^ (α - 1)) * (∏ i : Fin n, u i ^ (α - 1))
  let bound : (Fin n → ℝ) → ℝ := fun u ↦ (|c₁| + 1) ^ n * ∏ i : Fin n, u i ^ (α - 1)
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) (volume.restrict D) := fun x ↦ by
    refine ((Finset.measurable_prod _ fun i _ ↦ ?_).mul
      (Finset.measurable_prod _ fun i _ ↦ ?_)).aestronglyMeasurable
    · exact (hf_meas.comp (measurable_const.mul (measurable_pi_apply i))).div
        ((measurable_const.mul (measurable_pi_apply i)).pow_const _)
    · exact (measurable_pi_apply i).pow_const _
  have h_bound : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂(volume.restrict D), ‖F x u‖ ≤ bound u := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    filter_upwards [ae_restrict_mem hD_meas] with u hu
    have hnorm1 : ‖∏ i : Fin n, f (x * u i) / (x * u i) ^ (α - 1)‖ ≤ (|c₁| + 1) ^ n := by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      have hle : ∏ i : Fin n, |f (x * u i) / (x * u i) ^ (α - 1)| ≤ ∏ _ : Fin n, (|c₁| + 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        have hui_pos : 0 < u i := hu.1 i
        have hui_lt : u i < 1 :=
          (Finset.single_le_sum (fun j _ ↦ (hu.1 j).le) (Finset.mem_univ i)).trans_lt hu.2
        have hmem : x * u i ∈ Ioo (0 : ℝ) δ :=
          ⟨mul_pos hx.1 hui_pos, (mul_lt_of_lt_one_right hx.1 hui_lt).trans hx.2⟩
        simpa only [Real.norm_eq_abs] using hbound_t (x * u i) hmem
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
    have hnorm2 : ‖∏ i : Fin n, u i ^ (α - 1)‖ = ∏ i : Fin n, u i ^ (α - 1) := by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu.1 i).le _)]
    rw [norm_mul, hnorm2]
    exact mul_le_mul_of_nonneg_right hnorm1
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hu.1 i).le _)
  have h_lim : ∀ᵐ u ∂(volume.restrict D),
      Tendsto (fun x ↦ F x u) (𝓝[>] 0) (𝓝 (c₁ ^ n * ∏ i : Fin n, u i ^ (α - 1))) := by
    filter_upwards [ae_restrict_mem hD_meas] with u hu
    have hprod_lim : Tendsto (fun x ↦ ∏ i : Fin n, f (x * u i) / (x * u i) ^ (α - 1))
        (𝓝[>] 0) (𝓝 (∏ _ : Fin n, c₁)) :=
      tendsto_finsetProd _ fun i _ ↦ hf_lim.comp (tendsto_mul_const_nhdsGT (hu.1 i))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_lim
    exact hprod_lim.mul_const _
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hF_meas) h_bound (hD_int.const_mul _) h_lim
  have hlim_eq : (∫ u in D, c₁ ^ n * ∏ i : Fin n, u i ^ (α - 1)) =
      c₁ ^ n * Real.Gamma α ^ n / Real.Gamma (n * α + 1) := by
    rw [integral_const_mul, hD_val, mul_div_assoc']
  rw [hlim_eq] at hDCT
  exact hDCT.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hrepr x hx).symm)

/-- **Small-argument asymptotic for the partial maximum** `M_n`: under the same hypotheses and
`[NeZero n]`, `P(M_n ≤ x) / x^(α * n) → (c₁ / α)^n` as `x → 0⁺`. -/
theorem tendsto_measureReal_partialMax_le_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {f : ℝ → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    {c₁ α : ℝ} (hα : 0 < α)
    (hf_lim : Tendsto (fun x ↦ f x / x ^ (α - 1)) (𝓝[>] 0) (𝓝 c₁))
    (n : ℕ) [NeZero n] :
    Tendsto (fun x ↦ P.real {ω | partialMax X n ω ≤ x} / x ^ (α * n)) (𝓝[>] 0)
      (𝓝 (c₁ ^ n / α ^ n)) := by
  have hP_prob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    (hlaw 0).isProbabilityMeasure_iff.mp hP_prob
  have hnonneg : ∀ t, 0 ≤ f t := f_nonneg_of_pos_nonpos hf_pos hf_nonpos
  have hint_f : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf_meas.aemeasurable
      (ae_of_all _ hnonneg)
  have hindep_fin : iIndepFun (fun i : Fin n ↦ X i) P := hindep.precomp Fin.val_injective
  have hmax_pow : ∀ x : ℝ, P.real {ω | partialMax X n ω ≤ x} =
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (Iic x)) ^ n := fun x ↦ by
    have h := TauCeti.Probability.measureReal_setOf_max_le_iid hindep_fin
      (fun i : Fin n ↦ hlaw i) x
    simpa only [partialMax_def, Fintype.card_fin, cdf_eq_real] using h
  have hsingle : ∀ x > 0,
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (Iic x) / x ^ α =
      ∫ u in Ioo (0 : ℝ) 1, (f (x * u) / (x * u) ^ (α - 1)) * u ^ (α - 1) := by
    intro x hx
    have hμ_int : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (Iic x) =
        ∫ t in Iic x, f t :=
      TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hnonneg)
        measurableSet_Iic hf_meas.aemeasurable
    have hIic_Ioc : ∫ t in Iic x, f t = ∫ t in Ioc 0 x, f t := by
      have hsub : Ioc (0 : ℝ) x ⊆ Iic x := Ioc_subset_Iic_self
      rw [← union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Iic.diff measurableSet_Ioc) hint_f.integrableOn hint_f.integrableOn]
      have hzero : ∫ t in Iic x \ Ioc 0 x, f t = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have ht0 : t ≤ 0 := not_lt.mp fun hpos ↦ ht.2 ⟨hpos, ht.1⟩
        exact hf_nonpos t ht0
      rw [hzero, add_zero]
    have hIoc_Ioo : ∫ t in Ioc 0 x, f t = ∫ t in Ioo 0 x, f t :=
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm
    have hsmul : x • Ioo (0 : ℝ) 1 = Ioo 0 x := by
      ext t
      rw [mem_smul_set_iff_inv_smul_mem₀ hx.ne']
      simp only [smul_eq_mul, mem_Ioo, mul_pos_iff_of_pos_left (inv_pos.mpr hx),
        inv_mul_lt_iff₀ hx, mul_one]
    have hcov := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) f (Ioo (0 : ℝ) 1) hx
    rw [Module.finrank_self, pow_one, hsmul, smul_eq_mul] at hcov
    simp only [smul_eq_mul] at hcov
    have hIoo_eq : ∫ t in Ioo 0 x, f t = x * ∫ u in Ioo (0 : ℝ) 1, f (x * u) := by
      rw [hcov, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    have hfac : ∫ u in Ioo (0 : ℝ) 1, f (x * u) =
        x ^ (α - 1) * ∫ u in Ioo (0 : ℝ) 1, (f (x * u) / (x * u) ^ (α - 1)) * u ^ (α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      exact mul_rpow_sub_one_factor hx hu.1
    have hpow_tot : x * x ^ (α - 1) = x ^ α := by
      calc x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (α - 1)) := (Real.rpow_add hx _ _).symm
        _ = x ^ α := by ring_nf
    rw [hμ_int, hIic_Ioc, hIoc_Ioo, hIoo_eq, hfac, ← mul_assoc, hpow_tot,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx _).ne']
  obtain ⟨δ, hδ, hbound_t⟩ := exists_Ioo_bound_of_tendsto hf_lim
  let F : ℝ → ℝ → ℝ := fun x u ↦ (f (x * u) / (x * u) ^ (α - 1)) * u ^ (α - 1)
  let bound : ℝ → ℝ := fun u ↦ (|c₁| + 1) * u ^ (α - 1)
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun x ↦ (((hf_meas.comp (measurable_const.mul measurable_id)).div
      ((measurable_const.mul measurable_id).pow_const _)).mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  have h_bound : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F x u‖ ≤ bound u := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hmem : x * u ∈ Ioo (0 : ℝ) δ :=
      ⟨mul_pos hx.1 hu.1, (mul_lt_of_lt_one_right hx.1 hu.2).trans hx.2⟩
    have hnorm1 : ‖f (x * u) / (x * u) ^ (α - 1)‖ ≤ |c₁| + 1 := hbound_t (x * u) hmem
    have hnorm2 : ‖u ^ (α - 1)‖ = u ^ (α - 1) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)
    rw [norm_mul, hnorm2]
    exact mul_le_mul_of_nonneg_right hnorm1 (Real.rpow_nonneg hu.1.le _)
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).1
  have h_lim : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun x ↦ F x u) (𝓝[>] 0) (𝓝 (c₁ * u ^ (α - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (hf_lim.comp (tendsto_mul_const_nhdsGT hu.1)).mul_const _
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hF_meas) h_bound (hint_rpow.const_mul _) h_lim
  have hIoo_val : ∫ u in Ioo (0 : ℝ) 1, u ^ (α - 1) = 1 / α := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < α - 1))]
    simp [Real.zero_rpow hα.ne']
  have hsingle_lim : Tendsto
      (fun x ↦ (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real (Iic x) / x ^ α)
      (𝓝[>] 0) (𝓝 (c₁ / α)) := by
    rw [integral_const_mul, hIoo_val, mul_one_div] at hDCT
    exact hDCT.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hsingle x hx).symm)
  have hpow_lim := hsingle_lim.pow n
  rw [div_pow] at hpow_lim
  refine hpow_lim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [hmax_pow x, div_pow, ← Real.rpow_natCast (x ^ α) n, ← Real.rpow_mul hx.le]

/-- **Uniqueness of the scaling constant**: if `S_n` and `C * M_n` have the same distribution
under the small-argument power-law density assumption (`c₁ > 0`, `α > 0`, `[NeZero n]`), then
`C = Γ(n * α + 1)^(1 / (n * α)) / Γ(α + 1)^(1 / α)`. -/
theorem const_eq_of_identDistrib_partialSum_mul_partialMax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {f : ℝ → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_nonpos : ∀ x ≤ 0, f x = 0)
    {c₁ α : ℝ} (hc₁ : 0 < c₁) (hα : 0 < α)
    (hf_lim : Tendsto (fun x ↦ f x / x ^ (α - 1)) (𝓝[>] 0) (𝓝 c₁))
    {n : ℕ} [NeZero n] {C : ℝ}
    (hident : IdentDistrib (partialSum X n) (fun ω ↦ C * partialMax X n ω) P P) :
    C = Real.Gamma (n * α + 1) ^ ((n * α)⁻¹) / Real.Gamma (α + 1) ^ α⁻¹ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae_pos : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < X i ω :=
    ae_all_iff.mpr fun i ↦ ae_pos_of_hasLaw_withDensity hf_nonpos (hlaw i)
  have hS_pos : ∀ᵐ ω ∂P, 0 < partialSum X n ω := by
    filter_upwards [hae_pos] with ω hω
    exact Finset.sum_pos (fun i _ ↦ hω i) Finset.univ_nonempty
  have hM_pos : ∀ᵐ ω ∂P, 0 < partialMax X n ω := by
    filter_upwards [hae_pos] with ω hω
    exact (lt_partialMax_iff X n ω 0).mpr ⟨0, hω 0⟩
  have hC_pos : 0 < C := by
    by_contra! hC
    have hCM_pos : ∀ᵐ ω ∂P, 0 < C * partialMax X n ω :=
      hident.ae_snd measurableSet_Ioi hS_pos
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hM_pos, hCM_pos] with ω hM hCM
      exact not_le.mpr hCM (mul_nonpos_of_nonpos_of_nonneg hC hM.le)
    have hzero : P Set.univ = 0 := by simpa using ae_iff.mp hfalse
    exact one_ne_zero (measure_univ.symm.trans hzero)
  have hS_lim := tendsto_measureReal_partialSum_le_div hindep hlaw hf_meas hf_pos hf_nonpos hα
    hf_lim n
  have hM_lim := tendsto_measureReal_partialMax_le_div hindep hlaw hf_meas hf_pos hf_nonpos hα
    hf_lim n
  have hdiv_tendsto : Tendsto (fun x : ℝ ↦ x / C) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using
        (continuousAt_id (x := (0 : ℝ)).div_const C).tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun _ hx ↦ div_pos hx hC_pos
  have hM_comp := (hM_lim.comp hdiv_tendsto).div_const (C ^ (α * n))
  have h_eq_ev : ∀ x > 0, P.real {ω | partialSum X n ω ≤ x} / x ^ (α * n) =
      (P.real {ω | partialMax X n ω ≤ x / C} / (x / C) ^ (α * n)) / C ^ (α * n) := by
    intro x hx
    have hmeas_eq : P.real {ω | partialSum X n ω ≤ x} = P.real {ω | partialMax X n ω ≤ x / C} := by
      have hset : {ω | C * partialMax X n ω ≤ x} = {ω | partialMax X n ω ≤ x / C} := by
        ext ω
        exact (le_div_iff₀' hC_pos).symm
      rw [measureReal_def, measureReal_def, ← hset]
      exact congrArg ENNReal.toReal (hident.measure_mem_eq measurableSet_Iic)
    rw [hmeas_eq, Real.div_rpow hx.le hC_pos.le]
    have hCpow_ne : C ^ (α * n) ≠ 0 := (Real.rpow_pos_of_pos hC_pos _).ne'
    rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ hCpow_ne]
  have hS_lim' : Tendsto (fun x ↦ P.real {ω | partialSum X n ω ≤ x} / x ^ (α * n)) (𝓝[>] 0)
      (𝓝 ((c₁ ^ n / α ^ n) / C ^ (α * n))) :=
    hM_comp.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (h_eq_ev x hx).symm)
  have heq_lim : c₁ ^ n * Real.Gamma α ^ n / Real.Gamma (n * α + 1) =
      (c₁ ^ n / α ^ n) / C ^ (α * n) :=
    tendsto_nhds_unique hS_lim hS_lim'
  have hc₁_ne : c₁ ^ n ≠ 0 := pow_ne_zero n hc₁.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hΓα_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hΓα_add_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓnα_pos : 0 < Real.Gamma (n * α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hCpow_pos : 0 < C ^ (α * n) := Real.rpow_pos_of_pos hC_pos _
  have hΓ_rec : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα_ne
  have hC_pow_eq : C ^ ((n : ℝ) * α) = Real.Gamma (n * α + 1) / Real.Gamma (α + 1) ^ n := by
    rw [mul_comm (n : ℝ) α, hΓ_rec, mul_pow]
    have hnum_ne : (α ^ n * Real.Gamma α ^ n) ≠ 0 :=
      mul_ne_zero (pow_ne_zero n hα_ne) (pow_ne_zero n hΓα_pos.ne')
    field_simp [hCpow_pos.ne', hΓnα_pos.ne', hc₁_ne, hnum_ne] at heq_lim ⊢
    linear_combination heq_lim
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hnα_ne : (n : ℝ) * α ≠ 0 := mul_ne_zero hn_pos.ne' hα_ne
  have hC_recover : (C ^ ((n : ℝ) * α)) ^ ((n * α)⁻¹) = C := by
    rw [← Real.rpow_mul hC_pos.le, mul_inv_cancel₀ hnα_ne, Real.rpow_one]
  rw [← hC_recover, hC_pow_eq, Real.div_rpow hΓnα_pos.le (pow_nonneg hΓα_add_pos.le n),
    ← Real.rpow_natCast (Real.Gamma (α + 1)) n, ← Real.rpow_mul hΓα_add_pos.le]
  congr 2
  field_simp [hn_pos.ne', hα_ne]

end Asymptotics

end Papers.arxiv_2604_10395
