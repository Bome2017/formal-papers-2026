module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.RefutedTheorem3_1

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Dyadic Compensated-Poisson and Stieltjes Riemann Approximation (`arXiv:2606.18433`)

Provides elementary Stieltjes integral bounds and dyadic left-limit Riemann approximation
lemmas for `IsVecCompensatedPoissonIntegral` and `IsCadlag` processes on `CanonicalOmega 2 1`,
used to analyze continuous-`A` reflected SDE solutions in `LinearJumpBallExample`.

## Main declarations

* `Papers.«arxiv-2606.18433».stieltjes_norm_integral_le'`: norm bound on Stieltjes reflection
  integrals over `(a, b]`.
* `Papers.«arxiv-2606.18433».dyadicQ`: nonnegative dyadic rationals `k / 2^m`.
* `Papers.«arxiv-2606.18433».exists_seq_simplePoissonGain_tendsto_IN`: extracts a.s.-convergent
  dyadic `simplePoissonGain` approximations to a vector compensated Poisson integral driven by
  `3 • leftLimProcess Xgood`.
* `Papers.«arxiv-2606.18433».tendsto_dyadic_riemann_leftLim`: convergence of dyadic left-limit
  Riemann sums to the Lebesgue integral over `(0, u]`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2606_18433

section DyadicApprox

/-- Norm bound for the Stieltjes reflection integral `∫_{(a, b]} ∇φ(X_r) dA_r` under a global
gradient bound `‖∇φ(x)‖ ≤ M₁`. -/
lemma stieltjes_norm_integral_le' {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ : ℝ} (hM₁ : ∀ x, ‖gradient φ x‖ ≤ M₁)
    {A : ℝ≥0 → ℝ} {t T a b : ℝ≥0} (htT : t ≤ T) (hAt : A t = 0)
    (hmono : MonotoneOn A (Set.Icc t T))
    (hrc : ∀ s ∈ Set.Ico t T, ContinuousWithinAt A (Set.Ici s) s)
    (hta : t ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {X : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal)) (Set.Ioc (t : ℝ) (b : ℝ))
      (stieltjesOfSegment A t T).measure) :
    ‖∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal)
        ∂(stieltjesOfSegment A t T).measure‖ ≤
      M₁ * (A b - A a) := by
  let μA := (stieltjesOfSegment A t T).measure
  have hint_ab : IntegrableOn (fun r : ℝ ↦ gradient φ (X r.toNNReal))
      (Set.Ioc (a : ℝ) (b : ℝ)) μA :=
    hint.mono_set (Set.Ioc_subset_Ioc_left (NNReal.coe_le_coe.mpr hta))
  have hmeas_Ioc : μA (Set.Ioc (a : ℝ) (b : ℝ)) = ENNReal.ofReal (A b - A a) := by
    rw [StieltjesFunction.measure_Ioc,
      stieltjesOfSegment_apply htT hAt hmono hrc (hta.trans hab) hbT,
      stieltjesOfSegment_apply htT hAt hmono hrc hta (hab.trans hbT)]
  have hsub_nn : 0 ≤ A b - A a := sub_nonneg.mpr
    (hmono ⟨hta, hab.trans hbT⟩ ⟨hta.trans hab, hbT⟩ hab)
  have hfin : μA (Set.Ioc (a : ℝ) (b : ℝ)) < ⊤ := by
    rw [hmeas_Ioc]
    exact ENNReal.ofReal_lt_top
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M₁) (Set.Ioc (a : ℝ) (b : ℝ)) μA :=
    integrableOn_const hfin.ne
  have h1 : ‖∫ r in Set.Ioc (a : ℝ) (b : ℝ), gradient φ (X r.toNNReal) ∂μA‖ ≤
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), ‖gradient φ (X r.toNNReal)‖ ∂μA :=
    norm_integral_le_integral_norm _
  have h2 : ∫ r in Set.Ioc (a : ℝ) (b : ℝ), ‖gradient φ (X r.toNNReal)‖ ∂μA ≤
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), M₁ ∂μA :=
    setIntegral_mono_on hint_ab.norm hint_const measurableSet_Ioc fun r _ ↦ hM₁ _
  have h3 : ∫ r in Set.Ioc (a : ℝ) (b : ℝ), M₁ ∂μA = M₁ * (A b - A a) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hmeas_Ioc, ENNReal.toReal_ofReal hsub_nn,
      mul_comm]
  exact h1.trans (h2.trans_eq h3)

/-- Nonnegative dyadic rational `p.2 / 2 ^ p.1`. -/
def dyadicQ (p : ℕ × ℕ) : ℝ≥0 :=
  (p.2 : ℝ≥0) / (2 : ℝ≥0) ^ p.1

/-- Definitional expansion of `dyadicQ`. -/
theorem dyadicQ_def (p : ℕ × ℕ) : dyadicQ p = (p.2 : ℝ≥0) / (2 : ℝ≥0) ^ p.1 := by
  unfold dyadicQ
  rfl

/-- Partition properties for the `2^m`-subinterval dyadic mesh on `(0, u]`. -/
lemma dyadic_pts_partition {u : ℝ≥0} (hu : 0 < u) (m : ℕ) :
    let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    pts 0 = 0 ∧ pts (2 ^ m) = u ∧
    (∀ j, pts j ≤ pts (j + 1)) ∧
    ∀ r : ℝ≥0, r ∈ Set.Ioc 0 u →
      ∃! j : ℕ, j < 2 ^ m ∧ r ∈ Set.Ioc (pts j) (pts (j + 1)) := by
  intro pts
  refine ⟨by simp [pts], by simp [pts], fun j ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp only [pts]; gcongr; exact Nat.le_succ j
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hupos : (0 : ℝ) < (u : ℝ) := hu
    let x : ℝ := (r : ℝ) * (2 : ℝ) ^ m / (u : ℝ)
    have hx_pos : 0 < x := by dsimp [x]; exact div_pos (mul_pos hr.1 h2pos) hupos
    have hx_le : x ≤ (2 : ℝ) ^ m := by
      dsimp [x]; rw [div_le_iff₀ hupos]
      calc (r : ℝ) * (2 : ℝ) ^ m ≤ (u : ℝ) * (2 : ℝ) ^ m := by gcongr; exact hr.2
        _ = (2 : ℝ) ^ m * (u : ℝ) := by ring
    let j : ℕ := Nat.ceil x - 1
    have hj_add : j + 1 = Nat.ceil x := Nat.sub_add_cancel (Nat.ceil_pos.mpr hx_pos)
    have hj_lt : j < 2 ^ m := by
      have hceil_le : Nat.ceil x ≤ 2 ^ m := Nat.ceil_le.mpr (by exact_mod_cast hx_le)
      omega
    have hj_lo : (j : ℝ) < x := by
      by_contra hle; exact absurd (Nat.ceil_le.mpr (le_of_not_gt hle)) (by omega)
    have hj_hi : x ≤ (j + 1 : ℕ) := by rw [hj_add]; exact Nat.le_ceil x
    have hr_mem : r ∈ Set.Ioc (pts j) (pts (j + 1)) := by
      rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
      dsimp only [pts]; push_cast
      constructor
      · rw [div_mul_eq_mul_div, div_lt_iff₀ h2pos]
        have := (lt_div_iff₀ hupos).mp hj_lo
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
        have := (div_le_iff₀ hupos).mp hj_hi
        push_cast at this; linarith
    refine ⟨j, ⟨hj_lt, hr_mem⟩, fun j' ⟨_, hj'_mem⟩ ↦ ?_⟩
    rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe] at hj'_mem
    dsimp only [pts] at hj'_mem; push_cast at hj'_mem
    have h1 : (j' : ℝ) / (2 : ℝ) ^ m * (u : ℝ) < (r : ℝ) := hj'_mem.1
    have h2 : (r : ℝ) ≤ ((j' : ℝ) + 1) / (2 : ℝ) ^ m * (u : ℝ) := hj'_mem.2
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos] at h2
    have hceil_eq : Nat.ceil x = j' + 1 := Nat.ceil_eq_iff (Nat.succ_ne_zero j') |>.mpr
      ⟨by dsimp [x]; rw [lt_div_iff₀ hupos]; linarith,
       by dsimp [x]; rw [div_le_iff₀ hupos]; push_cast; linarith⟩
    omega

private lemma dyadic_step_eval_unique {u : ℝ≥0} (hu : 0 < u) (m : ℕ) (g : ℝ≥0 → ℝ)
    {r : ℝ≥0} (hr : r ∈ Set.Ioc 0 u) :
    let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    ∃ j₀ : ℕ, j₀ < 2 ^ m ∧ r ∈ Set.Ioc (pts j₀) (pts (j₀ + 1)) ∧
      (∑ j ∈ Finset.range (2 ^ m),
        (Set.Ioc (pts j) (pts (j + 1))).indicator (fun _ ↦ g (pts j)) r) = g (pts j₀) := by
  intro pts
  rcases (dyadic_pts_partition hu m).2.2.2 r hr with ⟨j₀, ⟨hj₀_lt, hj₀_mem⟩, hj₀_uniq⟩
  refine ⟨j₀, hj₀_lt, hj₀_mem, ?_⟩
  rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ by
    have hnot : r ∉ Set.Ioc (pts j) (pts (j + 1)) := fun hmem ↦
      hne (hj₀_uniq j ⟨Finset.mem_range.mp hj, hmem⟩)
    exact Set.indicator_of_notMem hnot _) (fun hnot ↦ absurd (Finset.mem_range.mpr hj₀_lt) hnot)]
  exact Set.indicator_of_mem hj₀_mem _

/-- Equality of list sums over `List.range n` and `Finset.range n`. -/
lemma list_sum_map_range' (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma dyadic_step_sum_eq_integral {u : ℝ≥0} (hu : 0 < u) (m : ℕ) (g : ℝ≥0 → ℝ) :
    let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    ∑ j ∈ Finset.range (2 ^ m), g (pts j) * ((pts (j + 1) : ℝ) - (pts j : ℝ)) =
      ∫ r in Set.Ioc (0 : ℝ) (u : ℝ),
        ∑ j ∈ Finset.range (2 ^ m),
          (Set.Ioc (pts j : ℝ) (pts (j + 1) : ℝ)).indicator (fun _ ↦ g (pts j)) r := by
  intro pts
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))) := ⟨by simp⟩
  have hmeas_sum : ∀ j ∈ Finset.range (2 ^ m),
      IntegrableOn (fun r ↦ (Set.Ioc (pts j : ℝ) (pts (j + 1) : ℝ)).indicator
        (fun _ ↦ g (pts j)) r) (Set.Ioc (0 : ℝ) (u : ℝ)) volume := fun j _ ↦
    ((integrableOn_const (C := g (pts j)) (hs := by simp)).integrable_indicator
      measurableSet_Ioc).integrableOn
  rw [integral_finsetSum _ hmeas_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
  have hpts_mono := (dyadic_pts_partition hu m).2.2.1
  have hsub : Set.Ioc (pts j : ℝ) (pts (j + 1) : ℝ) ⊆ Set.Ioc (0 : ℝ) (u : ℝ) := by
    refine Set.Ioc_subset_Ioc (NNReal.coe_nonneg _) ?_
    have hpts_end : pts (j + 1) ≤ u := by
      rw [← (dyadic_pts_partition hu m).2.1]
      dsimp only [pts]; gcongr; exact hj_lt
    exact NNReal.coe_le_coe.mpr hpts_end
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hpts_mono j))), mul_comm]

private lemma dyadic_pts_tendsto_nhdsLT {u r : ℝ≥0} (hu : 0 < u) (m_pt : ℕ → ℕ)
    (hmem : ∀ m, r ∈ Set.Ioc (((m_pt m : ℝ≥0) / (2 : ℝ≥0) ^ m) * u)
      ((((m_pt m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) * u)) :
    Tendsto (fun m ↦ ((m_pt m : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) atTop (𝓝[<] r) := by
  let pts : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ (hmem m).1⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (NNReal.coe_pos.mpr hu))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hdiff : (pts m (m_pt m + 1) : ℝ) - (pts m (m_pt m) : ℝ) = (u : ℝ) * (1 / 2 : ℝ) ^ m := by
    dsimp only [pts]; push_cast; rw [one_div, inv_pow]; ring
  rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr (hmem m).1)), neg_sub]
  have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h3 : (u : ℝ) * (1 / 2 : ℝ) ^ M < ε := by
    rw [mul_comm]; exact (lt_div_iff₀ (NNReal.coe_pos.mpr hu)).mp hM
  linarith [NNReal.coe_le_coe.mpr (hmem m).2, mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg u)]

private lemma tendsto_eLpNorm_two_of_ae_bound' {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : ℕ → α → ℝ} {target dom : α → ℝ}
    (hf : ∀ m, MemLp (f m) 2 μ) (htarget : MemLp target 2 μ) (hdom : Integrable dom μ)
    (hbound : ∀ m, ∀ᵐ x ∂μ, ‖(f m x - target x) ^ 2‖ ≤ dom x)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun m ↦ f m x) atTop (𝓝 (target x))) :
    Tendsto (fun m ↦ eLpNorm (fun x ↦ f m x - target x) 2 μ) atTop (𝓝 0) := by
  have htend_sq : Tendsto (fun m ↦ ∫ x, (f m x - target x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence dom
      (fun m ↦ ((hf m).sub htarget).aestronglyMeasurable.pow 2) hdom hbound
      (hpt.mono fun _ hx ↦ by simpa using (hx.sub tendsto_const_nhds).pow 2)
    simpa only [Pi.sub_apply, Pi.pow_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero] using h
  have hnorm_eq : ∀ m, eLpNorm (fun x ↦ f m x - target x) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, (f m x - target x) ^ 2 ∂μ)) := fun m ↦ by
    have heq_sq := ((hf m).sub htarget).eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num)
    change eLpNorm (f m - target) 2 μ = _
    rw [heq_sq, Real.sqrt_eq_rpow]
    norm_num
  simp_rw [hnorm_eq]
  exact (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp htend_sq |>.congr
    (fun _ ↦ rfl) |>.mono_right (by simp)

/-- Uniform unit-ball bound for the left-limit process of a unit-ball-valued càdlàg process. -/
lemma isBounded_leftLimProcess_of_isCadlag
    {X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ ω, IsCadlag (fun s ↦ X s ω))
    (hbdd : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ‖X s ω‖ ≤ 1) :
    ∀ ω, ∀ r ∈ Set.Icc (0 : ℝ≥0) 1, ‖leftLimProcess X r ω‖ ≤ 1 := by
  intro ω r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · change ‖leftLimProcess X ⊥ ω‖ ≤ 1
    rw [leftLimProcess_bot]
    exact hbdd ω 0 ⟨le_rfl, zero_le_one⟩
  · have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr0⟩
    have htend : Tendsto (fun s ↦ ‖X s ω‖) (𝓝[<] r) (𝓝 ‖leftLimProcess X r ω‖) := by
      rw [leftLimProcess_apply]
      exact (continuous_norm.tendsto _).comp ((hc ω).tendsto_nhdsLT_leftLim r)
    have hev : ∀ᶠ s in 𝓝[<] r, ‖X s ω‖ ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT hr0] with s hs
      exact hbdd ω s ⟨hs.1.le, hs.2.le.trans hr.2⟩
    exact le_of_tendsto htend hev

/-- Extracts an a.s.-convergent subsequence of dyadic `simplePoissonGain` approximations to the
`i`-th coordinate of `I_N u` for integrand `3 • leftLimProcess Xgood`. -/
lemma exists_seq_simplePoissonGain_tendsto_IN
    {Xgood : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2)}
    {I_N : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2)}
    (hXgood_adapt : StronglyAdapted (canonicalFiltration 2 1 diracLevyMeasure) Xgood)
    (hXgood_cad : ∀ ω, IsCadlag (fun s ↦ Xgood s ω))
    (hXgood_leftLim : ∀ ω, ∀ r ∈ Set.Icc (0 : ℝ≥0) 1, ‖leftLimProcess Xgood r ω‖ ≤ 1)
    (hIN_spec : IsVecCompensatedPoissonIntegral
      (canonicalFiltration 2 1 diracLevyMeasure) (canonicalPoisson 2 1) diracLevyMeasure
      (canonicalMeasure 2 1 diracLevyMeasure)
      (fun r _ ω ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then (3 : ℝ) • leftLimProcess Xgood r ω else 0)
      I_N)
    {u : ℝ≥0} (hu : 0 < u) (hu1 : u ≤ 1) (i : Fin 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂(canonicalMeasure 2 1 diracLevyMeasure),
      Tendsto (fun m ↦
        let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ (φ m)) * u
        let terms : List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) :=
          (List.range (2 ^ (φ m))).map fun j ↦
            ⟨pts j, pts (j + 1), Set.univ,
              fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts j) ω').ofLp i⟩
        simplePoissonGain (canonicalPoisson 2 1) diracLevyMeasure terms u ω)
        atTop (𝓝 ((I_N u ω).ofLp i)) := by
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let pts : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
  let terms : ℕ → List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) := fun m ↦
    (List.range (2 ^ m)).map fun j ↦
      ⟨pts m j, pts m (j + 1), Set.univ,
        fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts m j) ω').ofLp i⟩
  have hpts_le1 : ∀ m j, j < 2 ^ m → pts m j ≤ 1 := fun m j hj ↦ by
    have h1 : pts m j ≤ 1 * u := by
      dsimp only [pts]
      gcongr
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj.le)
    rw [one_mul] at h1
    exact h1.trans hu1
  have hcoeff_bdd : ∀ m j, j < 2 ^ m → ∀ ω',
      |(3 : ℝ) * (leftLimProcess Xgood (pts m j) ω').ofLp i| ≤ 3 := fun m j hj ω' ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 : |(leftLimProcess Xgood (pts m j) ω').ofLp i| ≤ ‖leftLimProcess Xgood (pts m j) ω'‖ :=
      (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)
    linarith [hXgood_leftLim ω' (pts m j) ⟨bot_le, hpts_le1 m j hj⟩]
  have hvalid : ∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ diracLevyMeasure P term := by
    intro m term hmem
    rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
    have hj_lt : j < 2 ^ m := List.mem_range.mp hj
    have hsm : StronglyMeasurable[ℱ (pts m j)]
        (fun ω' ↦ (3 : ℝ) * (leftLimProcess Xgood (pts m j) ω').ofLp i) :=
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)).comp_stronglyMeasurable
        (hXgood_adapt.leftLimProcess_of_isCadlag hXgood_cad (pts m j))
    refine isValidSimplePoissonTerm_iff.mpr
      ⟨(dyadic_pts_partition hu m).2.2.1 j, MeasurableSet.univ, measure_lt_top diracLevyMeasure _,
        hsm, MemLp.of_bound (hsm.mono (ℱ.le _)).aestronglyMeasurable 3 (ae_of_all P fun ω' ↦ by
          rw [Real.norm_eq_abs]; exact hcoeff_bdd m j hj_lt ω')⟩
  let μu := ((nnvolume.restrict (Set.Ioc 0 u)).prod diracLevyMeasure).prod P
  have heval_eq : ∀ m r e ω,
      simplePoissonEval (terms m) r e ω =
        if r ∈ Set.Ioc 0 u then
          ∑ j ∈ Finset.range (2 ^ m),
            (Set.Ioc (pts m j) (pts m (j + 1))).indicator
              (fun _ ↦ (3 : ℝ) * (leftLimProcess Xgood (pts m j) ω).ofLp i) r
        else 0 := by
    intro m r e ω
    simp only [simplePoissonEval_def, terms, List.map_map, Function.comp_def]
    rw [list_sum_map_range' (2 ^ m) _]
    have hterm_eq : ∀ j,
        (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ (Set.univ : Set (NonZeroEuclidean 1))).indicator
          (fun _ ↦ (3 : ℝ) * (leftLimProcess Xgood (pts m j) ω).ofLp i) (r, e) =
        (Set.Ioc (pts m j) (pts m (j + 1))).indicator
          (fun _ ↦ (3 : ℝ) * (leftLimProcess Xgood (pts m j) ω).ofLp i) r := fun j ↦ by
      by_cases hr : r ∈ Set.Ioc (pts m j) (pts m (j + 1)) <;> simp [hr]
    simp_rw [hterm_eq]
    split_ifs with hru
    · rfl
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hsub : Set.Ioc (pts m j) (pts m (j + 1)) ⊆ Set.Ioc 0 u := by
        refine Set.Ioc_subset_Ioc (bot_le : (0 : ℝ≥0) ≤ _) ?_
        have h1 : pts m (j + 1) ≤ 1 * u := by
          dsimp only [pts]
          gcongr
          exact (div_le_one (by positivity)).mpr (by exact_mod_cast (Finset.mem_range.mp hj))
        simpa [one_mul] using h1
      exact Set.indicator_of_notMem (fun hmem ↦ hru (hsub hmem)) _
  have heval_bound : ∀ m r e ω, |simplePoissonEval (terms m) r e ω| ≤ 3 := fun m r e ω ↦ by
    rw [heval_eq]
    split_ifs with hru
    · rcases dyadic_step_eval_unique hu m (fun x ↦ (3 : ℝ) * (leftLimProcess Xgood x ω).ofLp i)
          hru with ⟨j₀, hj₀_lt, _, hsum_eq⟩
      rw [hsum_eq]
      exact hcoeff_bdd m j₀ hj₀_lt ω
    · norm_num
  let H_i : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 → ℝ := fun p ↦
    if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then (3 : ℝ) * (leftLimProcess Xgood p.1.1 p.2).ofLp i else 0
  have hae_eval_tend : ∀ᵐ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ∂μu,
      Tendsto (fun m ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2) atTop (𝓝 (H_i p)) := by
    have hIoc_u : ∀ᵐ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ∂μu,
        p.1.1 ∈ Set.Ioc 0 u := by
      rw [ae_iff]
      have hset : {p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 |
            ¬ p.1.1 ∈ Set.Ioc 0 u} =
          ((Set.Ioc 0 u)ᶜ ×ˢ (Set.univ : Set (NonZeroEuclidean 1))) ×ˢ
            (Set.univ : Set (CanonicalOmega 2 1)) := by ext ⟨⟨r, e⟩, ω⟩; simp
      rw [hset, Measure.prod_prod, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
        measure_empty, zero_mul, zero_mul]
    filter_upwards [hIoc_u] with ⟨⟨r, e⟩, ω⟩ hru
    have hr1 : (0 : ℝ≥0) < r ∧ r ≤ 1 := ⟨hru.1, hru.2.trans hu1⟩
    simp only [H_i, hr1, and_self, ↓reduceIte]
    have hpick : ∀ m, ∃ j : ℕ, j < 2 ^ m ∧ r ∈ Set.Ioc (pts m j) (pts m (j + 1)) ∧
        simplePoissonEval (terms m) r e ω =
          (3 : ℝ) * (leftLimProcess Xgood (pts m j) ω).ofLp i := fun m ↦ by
      rcases dyadic_step_eval_unique hu m (fun x ↦ (3 : ℝ) * (leftLimProcess Xgood x ω).ofLp i)
          hru with ⟨j₀, hj₀_lt, hj₀_mem, hsum⟩
      exact ⟨j₀, hj₀_lt, hj₀_mem, by rw [heval_eq]; simp only [hru, ↓reduceIte]; exact hsum⟩
    choose jm _ hjm_mem hjm_eq using hpick
    have htend_lt : Tendsto (fun m ↦ pts m (jm m)) atTop (𝓝[<] r) :=
      dyadic_pts_tendsto_nhdsLT hu jm hjm_mem
    have htend_ll : Tendsto (fun m ↦ leftLimProcess Xgood (pts m (jm m)) ω) atTop
        (𝓝 (leftLimProcess Xgood r ω)) :=
      ((hXgood_cad ω).isLeftContinuous_leftLim r).tendsto.comp htend_lt
    have htend_c : Tendsto (fun m ↦ (3 : ℝ) * (leftLimProcess Xgood (pts m (jm m)) ω).ofLp i)
        atTop (𝓝 ((3 : ℝ) * (leftLimProcess Xgood r ω).ofLp i)) :=
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)).tendsto _).comp
        htend_ll
    exact htend_c.congr fun m ↦ (hjm_eq m).symm
  have htend_eval : Tendsto (fun m ↦ eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean 1) ×
        CanonicalOmega 2 1 ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
            (if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then
              (3 : ℝ) • leftLimProcess Xgood p.1.1 p.2 else 0).ofLp i)
        2 μu) atTop (𝓝 0) := by
    have : IsFiniteMeasure μu := by
      dsimp only [μu]
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 u)) := ⟨by simp⟩
      infer_instance
    have hmem_eval : ∀ m, MemLp
        (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2) 2 μu := fun m ↦
      memLp_simplePoissonEval u (terms m) (hvalid m)
    have hmeas_H : AEStronglyMeasurable H_i μu :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hmem_eval m).aestronglyMeasurable)
        hae_eval_tend
    have hae_H_bound : ∀ᵐ p ∂μu, |H_i p| ≤ 3 := by
      filter_upwards [hae_eval_tend] with ⟨⟨r, e⟩, ω⟩ hp
      exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hp)
        (Eventually.of_forall fun m ↦ heval_bound m r e ω)
    have hmem_H : MemLp H_i 2 μu :=
      MemLp.of_bound hmeas_H 3 (by simpa [Real.norm_eq_abs] using hae_H_bound)
    have htend_Hi := tendsto_eLpNorm_two_of_ae_bound' hmem_eval hmem_H (integrable_const (36 : ℝ))
      (fun m ↦ hae_H_bound.mono fun ⟨⟨r, e⟩, ω⟩ hH ↦ by
        have hsub : |simplePoissonEval (terms m) r e ω - H_i ((r, e), ω)| ≤ 6 := by
          linarith [abs_sub (simplePoissonEval (terms m) r e ω) (H_i ((r, e), ω)),
            heval_bound m r e ω]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsq6 : |simplePoissonEval (terms m) r e ω - H_i ((r, e), ω)| ^ 2 ≤ 6 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsub 2
        simpa [sq_abs] using hsq6.trans_eq (by norm_num))
      hae_eval_tend
    have hcongr : ∀ m, eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
            (if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then
              (3 : ℝ) • leftLimProcess Xgood p.1.1 p.2 else 0).ofLp i) 2 μu =
        eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H_i p) 2 μu := fun m ↦ by
      refine eLpNorm_congr_ae (ae_of_all μu fun ⟨⟨r, e⟩, ω⟩ ↦ ?_)
      dsimp only [H_i]
      split_ifs <;> simp [PiLp.smul_apply, smul_eq_mul]
    simp_rw [hcongr]
    exact htend_Hi
  have htend_gain := (isCompensatedPoissonIntegral_iff.mp
    ((isVecCompensatedPoissonIntegral_iff.mp hIN_spec) i)).2.2.2.2.2 u terms hvalid htend_eval
  exact (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    htend_gain).exists_seq_tendsto_ae

/-- Dyadic left-limit Riemann sums for a bounded càdlàg path converge to the Lebesgue integral
`∫ r in (0, u], 3 * (Xgood r ω).ofLp i`. -/
lemma tendsto_dyadic_riemann_leftLim
    {Xgood : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2)} {ω : CanonicalOmega 2 1}
    (hcad : IsCadlag (fun s ↦ Xgood s ω))
    (hbdd : ∀ r ∈ Set.Icc (0 : ℝ≥0) 1, ‖leftLimProcess Xgood r ω‖ ≤ 1)
    {u : ℝ≥0} (hu : 0 < u) (hu1 : u ≤ 1) (i : Fin 2) :
    let pts : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    Tendsto (fun m ↦ ∑ j ∈ Finset.range (2 ^ m),
      ((3 : ℝ) * (leftLimProcess Xgood (pts m j) ω).ofLp i) *
        ((pts m (j + 1) : ℝ) - (pts m j : ℝ)))
      atTop (𝓝 (∫ r in Set.Ioc (0 : ℝ) (u : ℝ), (3 : ℝ) * (Xgood r.toNNReal ω).ofLp i)) := by
  intro pts
  let g : ℝ≥0 → ℝ := fun r ↦ (3 : ℝ) * (leftLimProcess Xgood r ω).ofLp i
  let f : ℝ≥0 → ℝ := fun r ↦ (3 : ℝ) * (Xgood r ω).ofLp i
  let step : ℕ → ℝ → ℝ := fun m r ↦ ∑ j ∈ Finset.range (2 ^ m),
    (Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)).indicator (fun _ ↦ g (pts m j)) r
  have hsum_eq : ∀ m, ∑ j ∈ Finset.range (2 ^ m),
      g (pts m j) * ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) =
      ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), step m r := fun m ↦
    dyadic_step_sum_eq_integral hu m g
  have hpts_le1 : ∀ m j, j < 2 ^ m → pts m j ≤ 1 := fun m j hj ↦ by
    have h1 : pts m j ≤ 1 * u := by
      dsimp only [pts]
      gcongr
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj.le)
    rw [one_mul] at h1
    exact h1.trans hu1
  have hg_bdd : ∀ r ∈ Set.Icc (0 : ℝ≥0) 1, |g r| ≤ 3 := fun r hr ↦ by
    dsimp only [g]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 : |(leftLimProcess Xgood r ω).ofLp i| ≤ ‖leftLimProcess Xgood r ω‖ :=
      (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)
    linarith [hbdd r hr]
  have hstep_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))),
      Tendsto (fun m ↦ step m r) atTop (𝓝 (g r.toNNReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_nn : r.toNNReal ∈ Set.Ioc 0 u := by
      rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1.le]
      exact hr
    have hpick : ∀ m, ∃ j : ℕ, j < 2 ^ m ∧ r.toNNReal ∈ Set.Ioc (pts m j) (pts m (j + 1)) ∧
        step m r = g (pts m j) := fun m ↦ by
      rcases dyadic_step_eval_unique hu m g hr_nn with ⟨j₀, hj₀_lt, hj₀_mem, hstep_nn⟩
      refine ⟨j₀, hj₀_lt, hj₀_mem, ?_⟩
      dsimp only [step]
      have hcongr : ∀ j,
          (Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)).indicator (fun _ ↦ g (pts m j)) r =
          (Set.Ioc (pts m j) (pts m (j + 1))).indicator
            (fun _ ↦ g (pts m j)) r.toNNReal := fun j ↦ by
        by_cases hmem : r ∈ Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)
        · have hmem' : r.toNNReal ∈ Set.Ioc (pts m j) (pts m (j + 1)) := by
            rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1.le]
            exact hmem
          simp [hmem, hmem']
        · have hmem' : r.toNNReal ∉ Set.Ioc (pts m j) (pts m (j + 1)) := fun hm ↦ hmem <| by
            rw [← Real.coe_toNNReal r hr.1.le]; exact hm
          simp [hmem, hmem']
      simp_rw [hcongr]
      exact hstep_nn
    choose jm _ hjm_mem hjm_eq using hpick
    have htend_lt : Tendsto (fun m ↦ pts m (jm m)) atTop (𝓝[<] r.toNNReal) :=
      dyadic_pts_tendsto_nhdsLT hu jm hjm_mem
    have htend_ll : Tendsto (fun m ↦ leftLimProcess Xgood (pts m (jm m)) ω) atTop
        (𝓝 (leftLimProcess Xgood r.toNNReal ω)) :=
      (hcad.isLeftContinuous_leftLim r.toNNReal).tendsto.comp htend_lt
    have htend_g : Tendsto (fun m ↦ g (pts m (jm m))) atTop (𝓝 (g r.toNNReal)) :=
      ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)).tendsto _).comp
        htend_ll
    exact htend_g.congr fun m ↦ (hjm_eq m).symm
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))) := ⟨by simp⟩
  have htend_int : Tendsto (fun m ↦ ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), step m r) atTop
      (𝓝 (∫ r in Set.Ioc (0 : ℝ) (u : ℝ), g r.toNNReal)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (3 : ℝ))
      (fun m ↦ (Finset.measurable_sum _ fun j _ ↦
        measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ ae_of_all _ fun r ↦ ?_) hstep_ae
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) (u : ℝ)
    · have hr_nn : r.toNNReal ∈ Set.Ioc 0 u := by
        rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1.le]
        exact hr
      rcases dyadic_step_eval_unique hu m g hr_nn with ⟨j₀, hj₀_lt, _, hstep_nn⟩
      have hstep_r : step m r = g (pts m j₀) := by
        dsimp only [step]
        have hcongr : ∀ j,
            (Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)).indicator (fun _ ↦ g (pts m j)) r =
            (Set.Ioc (pts m j) (pts m (j + 1))).indicator
              (fun _ ↦ g (pts m j)) r.toNNReal := fun j ↦ by
          by_cases hmem : r ∈ Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)
          · have hmem' : r.toNNReal ∈ Set.Ioc (pts m j) (pts m (j + 1)) := by
              rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe,
                Real.coe_toNNReal r hr.1.le]
              exact hmem
            simp [hmem, hmem']
          · have hmem' : r.toNNReal ∉ Set.Ioc (pts m j) (pts m (j + 1)) := fun hm ↦ hmem <| by
              rw [← Real.coe_toNNReal r hr.1.le]; exact hm
            simp [hmem, hmem']
        simp_rw [hcongr]
        exact hstep_nn
      rw [hstep_r, Real.norm_eq_abs]
      exact hg_bdd (pts m j₀) ⟨bot_le, hpts_le1 m j₀ hj₀_lt⟩
    · have hstep0 : step m r = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hsub : Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ) ⊆ Set.Ioc (0 : ℝ) (u : ℝ) := by
          refine Set.Ioc_subset_Ioc (NNReal.coe_nonneg _) ?_
          have h1 : pts m (j + 1) ≤ 1 * u := by
            dsimp only [pts]
            gcongr
            exact (div_le_one (by positivity)).mpr (by exact_mod_cast (Finset.mem_range.mp hj))
          rw [one_mul] at h1
          exact NNReal.coe_le_coe.mpr h1
        exact Set.indicator_of_notMem (fun hmem ↦ hr (hsub hmem)) _
      simp [hstep0]
  let J : Set ℝ≥0 := {t : ℝ≥0 | Xgood t ω ≠ Function.leftLim (fun s ↦ Xgood s ω) t}
  let J_real : Set ℝ := (fun x : ℝ≥0 ↦ (x : ℝ)) '' J
  have hJ_null : volume J_real = 0 :=
    ((countable_jump_ne_of_isCadlag hcad).image (fun x : ℝ≥0 ↦ (x : ℝ))).measure_zero volume
  have hnotJ_ae : ∀ᵐ r ∂volume, r ∉ J_real := compl_mem_ae_iff.mpr hJ_null
  have hint_eq : ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), g r.toNNReal =
      ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), f r.toNNReal := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hnotJ_ae] with r hr_notJ hr_Ioc
    have hnot : r.toNNReal ∉ J :=
      fun hmem ↦ hr_notJ ⟨r.toNNReal, hmem, Real.coe_toNNReal r hr_Ioc.1.le⟩
    simp only [J, Set.mem_ofPred_eq, not_not] at hnot
    simp [g, f, leftLimProcess_apply, hnot]
  rw [← hint_eq]
  exact htend_int.congr fun m ↦ (hsum_eq m).symm

end DyadicApprox

end Papers.arxiv_2606_18433
