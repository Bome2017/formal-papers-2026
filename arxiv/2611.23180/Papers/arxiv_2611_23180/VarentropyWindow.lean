module

/- Source paper attribution (adapted work):
   Adapted from: Guy Blachar, Jonathan Hermon and Justin Salez, "Cutoff on abelian groups",
   arXiv:2611.23180 (v1), https://arxiv.org/abs/2611.23180.
   Copyright (c) 2026 Guy Blachar, Jonathan Hermon and Justin Salez,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2611_23180.UniversalIDI
public import Papers.arxiv_2611_23180.BasicBounds

import Mathlib.Algebra.Order.Chebyshev

/-!
# Universal IDI Bridge and Non-Reversible Varentropy Window Bound

Bridge from the Poisson-projection universal IDI (`UniversalIDI`) to the Fourier/matrix-exponential
framework (`Defs`, `BasicBounds`), together with the non-reversible Salez varentropy mixing-window
bound for continuous-time random walks on finite abelian groups.

## Main declarations

- `ProbabilityTheory.abelianProbMeasure`,
  `ProbabilityTheory.abelianWalkPoissLaw_eq_abelianWalkMeasure`:
  equivalence between the Poisson-mixture walk law and the matrix-exponential law.
- `ProbabilityTheory.abelianWalkEntropy_hasDerivAt`,
  `ProbabilityTheory.abelianWalkVarentropy_le_psiIDI_mul_deriv`: universal IDI (`\label{th:IDI}`)
  in terms of `abelianWalkVarentropy` and `abelianWalkEntropy`.
- `ProbabilityTheory.abelianVar_abelianConv_abelianWalkLaw_le`,
  `ProbabilityTheory.abelianWalkMixTime_sub_le_of_varentropy`: non-reversible Salez varentropy
  mixing-window bound.

## Source correspondence

Corresponds to the bridge from `Theorem 3` (`\label{th:IDI}`) and the non-reversible $L^2$
varentropy mixing-window step used in Section 2.1 of Guy Blachar, Jonathan Hermon, and
Justin Salez, *Cutoff on abelian groups* (`arXiv:2611.23180v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal NNReal Matrix Topology

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. Bridge between `UniversalIDI` and `Defs` / `BasicBounds` -/

section UniversalIDIBridge

variable {G : Type*} [Fintype G]

/-- Discrete probability measure on `(G, ⊤)` associated to `hμ : IsProbDist μ`. -/
def abelianProbMeasure {μ : G → ℝ} (hμ : IsProbDist μ) : @Measure G ⊤ :=
  @PMF.toMeasure G ⊤ hμ.toPMF

lemma abelianProbMeasure_def {μ : G → ℝ} (hμ : IsProbDist μ) :
    abelianProbMeasure hμ = @PMF.toMeasure G ⊤ hμ.toPMF := rfl

@[simp]
theorem abelianProbMeasure_real_singleton {μ : G → ℝ} (hμ : IsProbDist μ) (s : G) :
    (@Measure.real G ⊤ (abelianProbMeasure hμ) {s}) = μ s := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  rw [abelianProbMeasure_def, Measure.real_def,
    PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg s)]

theorem measureSupport_abelianProbMeasure {μ : G → ℝ} (hμ : IsProbDist μ) :
    @measureSupport G _ ⊤ (abelianProbMeasure hμ) = abelianWalkSupport μ := by
  let _instMS : MeasurableSpace G := ⊤
  ext s
  rw [mem_measureSupport, abelianProbMeasure_real_singleton, mem_abelianWalkSupport_iff]

theorem muStar_abelianProbMeasure {μ : G → ℝ} (hμ : IsProbDist μ) :
    @muStar G _ ⊤ (abelianProbMeasure hμ) = abelianWalkMinProb μ hμ := by
  let _instMS : MeasurableSpace G := ⊤
  rw [muStar_def, abelianWalkMinProb_def]
  have hsupp := measureSupport_abelianProbMeasure hμ
  have hne : (measureSupport (abelianProbMeasure hμ)).Nonempty := by
    rw [hsupp]
    exact abelianWalkSupport_nonempty hμ
  split_ifs
  simp only [abelianProbMeasure_real_singleton]
  congr 1

theorem psiIDI_abelianProbMeasure {μ : G → ℝ} (hμ : IsProbDist μ) (t : ℝ) :
    @psiIDI G _ ⊤ (abelianProbMeasure hμ) t =
      550 * t * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t))) := by
  let _instMS : MeasurableSpace G := ⊤
  rw [psiIDI_def, muStar_abelianProbMeasure]

private lemma tsum_pi_fin_prod_aux :
    ∀ {d : ℕ} (f : Fin d → ℕ → ℂ),
      (∀ i, Summable fun k ↦ ‖f i k‖) →
      Summable (fun x : Fin d → ℕ ↦ ‖∏ i : Fin d, f i (x i)‖) ∧
        (∑' x : Fin d → ℕ, ∏ i : Fin d, f i (x i)) = ∏ i : Fin d, ∑' k : ℕ, f i k
  | 0, f, _ => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    have huniq : Unique (Fin 0 → ℕ) := inferInstance
    simp
  | d + 1, f, hf => by
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ by
          ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ by
          ext <;> simp }
    obtain ⟨hs_tail, ht_tail⟩ := tsum_pi_fin_prod_aux (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hprod_norm : Summable (fun p : ℕ × (Fin d → ℕ) ↦
        ‖f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)‖) := by
      have hf0_norm : Summable fun k ↦ ‖‖f 0 k‖‖ := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hf 0
      have htail_norm :
          Summable fun y : Fin d → ℕ ↦ ‖‖∏ i : Fin d, f i.succ (y i)‖‖ := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hs_tail
      have h0 := summable_mul_of_summable_norm hf0_norm htail_norm
      simpa [norm_mul] using h0
    have hs_all :
        Summable (fun x : Fin (d + 1) → ℕ ↦ ‖∏ i : Fin (d + 1), f i (x i)‖) := by
      rw [← e.symm.summable_iff]
      refine hprod_norm.congr fun p ↦ ?_
      simp [e, Fin.prod_univ_succ]
    refine ⟨hs_all, ?_⟩
    have h_eq : (∑' x : Fin (d + 1) → ℕ, ∏ i : Fin (d + 1), f i (x i)) =
        ∑' p : ℕ × (Fin d → ℕ), f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) := by
      rw [← e.symm.tsum_eq]
      refine tsum_congr fun p ↦ ?_
      simp [e, Fin.prod_univ_succ]
    rw [h_eq, ← tsum_mul_tsum_of_summable_norm (hf 0) hs_tail, ht_tail, Fin.prod_univ_succ]

/-- For `t ≥ 0`, the Poisson-mixture walk law `@abelianWalkPoissLaw` on `(G, ⊤)` agrees
pointwise on singletons with `abelianWalkLaw`. -/
theorem abelianWalkPoissLaw_real_singleton_eq_abelianWalkLaw [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) (g : G) :
    (@Measure.real G ⊤ (@abelianWalkPoissLaw G _ _ ⊤ (abelianProbMeasure hμ) t) {g}) =
      abelianWalkLaw μ t g := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
    PMF.toMeasure.isProbabilityMeasure _
  let ν : G → ℝ := fun x ↦ (abelianWalkPoissLaw (abelianProbMeasure hμ) t).real {x}
  suffices hν : ν = abelianWalkLaw μ t from congrFun hν g
  refine eq_of_abelianFourier_eq fun χ ↦ ?_
  let S := measureSupport (abelianProbMeasure hμ)
  let e := S.equivFin.symm
  let ρ : (Fin S.card → ℕ) → G := fun x ↦ ∑ i, x i • (e i).1
  let c : Fin S.card → ℂ := fun i ↦
    ((t * μ (e i).1 : ℝ) : ℂ) * (χ (Multiplicative.ofAdd (e i).1) : ℂ)
  let termC : (Fin S.card → ℕ) → ℂ := fun x ↦
    ∏ i : Fin S.card, (c i) ^ (x i) / (Nat.factorial (x i) : ℂ)
  have hnorm_summ : ∀ i : Fin S.card,
      Summable fun k : ℕ ↦ ‖(c i) ^ k / (Nat.factorial k : ℂ)‖ := fun i ↦ by
    have hnorm_c : ‖c i‖ = t * μ (e i).1 := by
      rw [norm_mul, Complex.norm_real, norm_char_eq_one, mul_one,
        Real.norm_of_nonneg (mul_nonneg ht (hμ.nonneg _))]
    have h_exp : Summable fun k : ℕ ↦ (t * μ (e i).1) ^ k / (Nat.factorial k : ℝ) := by
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ (e i).1)).summable
    refine h_exp.congr fun k ↦ ?_
    rw [norm_div, norm_pow, hnorm_c, Complex.norm_natCast]
  obtain ⟨h_term_norm_summ, h_tsum_prod⟩ :=
    tsum_pi_fin_prod_aux (fun i k ↦ (c i) ^ k / (Nat.factorial k : ℂ)) hnorm_summ
  have h_term_summ : Summable termC := h_term_norm_summ.of_norm
  have h_fib : ∀ x₀ : G, (∑' x : Fin S.card → ℕ, if ρ x = x₀ then termC x else 0) =
      (((∑' x : Fin S.card → ℕ, if ρ x = x₀ then
        ∏ i : Fin S.card, (t * (abelianProbMeasure hμ).real {(e i).1}) ^ (x i) /
          (Nat.factorial (x i) : ℝ)
        else 0 : ℝ) : ℂ) * (χ (Multiplicative.ofAdd x₀) : ℂ)) := fun x₀ ↦ by
    have h_summ_real : Summable fun x : Fin S.card → ℕ ↦
        if ρ x = x₀ then
          ∏ i : Fin S.card, (t * (abelianProbMeasure hμ).real {(e i).1}) ^ (x i) /
            (Nat.factorial (x i) : ℝ)
        else 0 := by
      refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) h_term_norm_summ
      · split_ifs
        · refine Finset.prod_nonneg fun i _ ↦ ?_
          rw [abelianProbMeasure_real_singleton]
          exact div_nonneg (pow_nonneg (mul_nonneg ht (hμ.nonneg _)) _) (Nat.cast_nonneg _)
        · exact le_rfl
      · split_ifs
        · refine le_of_eq ?_
          have hnorm_eq : ∀ i : Fin S.card,
              (t * (abelianProbMeasure hμ).real {(e i).1}) ^ (x i) /
                (Nat.factorial (x i) : ℝ) =
                ‖(c i) ^ (x i) / (Nat.factorial (x i) : ℂ)‖ := fun i ↦ by
            rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_real,
              norm_char_eq_one, mul_one,
              Real.norm_of_nonneg (mul_nonneg ht (hμ.nonneg _)),
              abelianProbMeasure_real_singleton]
          simp_rw [hnorm_eq]
          rw [norm_prod]
        · exact norm_nonneg _
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    split_ifs with hρ
    · subst hρ
      have hchar_prod : (χ (Multiplicative.ofAdd (ρ x)) : ℂ) =
          ∏ i : Fin S.card, (χ (Multiplicative.ofAdd (e i).1) : ℂ) ^ (x i) := by
        have h1 : χ (Multiplicative.ofAdd (ρ x)) =
            ∏ i : Fin S.card, χ (Multiplicative.ofAdd (e i).1) ^ (x i) := by
          simp only [ρ, ofAdd_sum, map_prod, ofAdd_nsmul, map_pow]
        rw [h1]
        exact map_prod (Units.coeHom ℂ) _ _ |>.trans
          (Finset.prod_congr rfl fun i _ ↦ by simp)
      rw [Complex.ofReal_prod, hchar_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [abelianProbMeasure_real_singleton, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_natCast, c, mul_pow]
      ring
    · simp
  have h_sum_eq : ∑ x₀ : G, (ν x₀ : ℂ) * (χ (Multiplicative.ofAdd x₀) : ℂ) =
      (Real.exp (-t) : ℂ) * ∑' x : Fin S.card → ℕ, termC x := by
    have hpt : ∀ x₀ : G, (ν x₀ : ℂ) * (χ (Multiplicative.ofAdd x₀) : ℂ) =
        (Real.exp (-t) : ℂ) *
          ∑' x : Fin S.card → ℕ, if ρ x = x₀ then termC x else 0 := by
      intro x₀
      dsimp [ν]
      rw [abelianWalkPoissLaw_real_singleton_eq_exp_tsum (abelianProbMeasure hμ) ht x₀,
        Complex.ofReal_mul, mul_assoc, h_fib x₀]
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    have h_summ_g : ∀ x₀ : G, Summable fun x : Fin S.card → ℕ ↦
        if ρ x = x₀ then termC x else 0 := fun x₀ ↦ by
      refine h_term_norm_summ.of_norm_bounded_eventually ?_
      filter_upwards with x
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    rw [← Summable.tsum_finsetSum (fun x₀ _ ↦ h_summ_g x₀)]
    refine tsum_congr fun x ↦ ?_
    simp only [eq_comm (a := ρ x), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h_prod_exp : (∏ i : Fin S.card, ∑' k : ℕ, (c i) ^ k / (Nat.factorial k : ℂ)) =
      Complex.exp ((t : ℂ) * abelianFourier μ χ) := by
    have h_each : ∀ i : Fin S.card,
        (∑' k : ℕ, (c i) ^ k / (Nat.factorial k : ℂ)) = Complex.exp (c i) := fun i ↦ by
      have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c i)).tsum_eq
      rw [← Complex.exp_eq_exp_ℂ] at h1
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h1
    simp_rw [h_each, ← Complex.exp_sum]
    congr 1
    have h_sum_c : ∑ i : Fin S.card, c i = (t : ℂ) *
        ∑ s ∈ abelianWalkSupport μ, (μ s : ℂ) * (χ (Multiplicative.ofAdd s) : ℂ) := by
      simp only [c, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      have hcoe :
          ∑ i : Fin S.card, (μ (e i).1 : ℂ) * (χ (Multiplicative.ofAdd (e i).1) : ℂ) =
            ∑ s : S, (μ s.1 : ℂ) * (χ (Multiplicative.ofAdd s.1) : ℂ) :=
        Fintype.sum_equiv S.equivFin.symm _ _ (fun _ ↦ rfl)
      rw [hcoe,
        Finset.sum_coe_sort S (fun s ↦ (μ s : ℂ) * (χ (Multiplicative.ofAdd s) : ℂ))]
      dsimp only [S]
      rw [measureSupport_abelianProbMeasure hμ]
    rw [h_sum_c, abelianFourier_def]
    congr 1
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    rw [mem_abelianWalkSupport_iff] at hs
    have h0 : μ s = 0 := le_antisymm (not_lt.mp hs) (hμ.nonneg s)
    simp [h0]
  rw [h_sum_eq, h_tsum_prod, h_prod_exp, Complex.ofReal_exp, Complex.ofReal_neg,
    ← Complex.exp_add, fourier_abelianWalkLaw]
  congr 1
  ring

/-- The Poisson-mixture walk law `@abelianWalkPoissLaw` agrees with `abelianWalkMeasure`
for all `t ≥ 0`. -/
theorem abelianWalkPoissLaw_eq_abelianWalkMeasure [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    @abelianWalkPoissLaw G _ _ ⊤ (abelianProbMeasure hμ) t = abelianWalkMeasure hμ ht := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
    PMF.toMeasure.isProbabilityMeasure _
  let _instProb2 : IsProbabilityMeasure (abelianWalkMeasure hμ ht) :=
    PMF.toMeasure.isProbabilityMeasure _
  refine Measure.ext_iff_singleton.mpr fun g ↦ ?_
  have h1 : (abelianWalkPoissLaw (abelianProbMeasure hμ) t).real {g} =
      (abelianWalkMeasure hμ ht).real {g} := by
    rw [abelianWalkPoissLaw_real_singleton_eq_abelianWalkLaw hμ ht g,
      abelianWalkMeasure_real_singleton]
  rw [← ENNReal.ofReal_toReal
      (measure_ne_top (abelianWalkPoissLaw (abelianProbMeasure hμ) t) {g}),
    ← ENNReal.ofReal_toReal (measure_ne_top (abelianWalkMeasure hμ ht) {g})]
  exact congrArg ENNReal.ofReal h1

theorem abelianWalkEntropy_eq_shannonEntropy_abelianWalkPoissLaw [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkEntropy μ t =
      @shannonEntropy G _ ⊤ (@abelianWalkPoissLaw G _ _ ⊤ (abelianProbMeasure hμ) t) := by
  let _instMS : MeasurableSpace G := ⊤
  rw [abelianWalkEntropy_def, shannonEntropy_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [abelianWalkPoissLaw_real_singleton_eq_abelianWalkLaw hμ ht g, Real.negMulLog, neg_mul]

theorem abelianWalkVarentropy_eq_varentropy_abelianWalkPoissLaw [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkVarentropy hμ ht =
      @varentropy G ⊤ (@abelianWalkPoissLaw G _ _ ⊤ (abelianProbMeasure hμ) t) := by
  let _instMS : MeasurableSpace G := ⊤
  rw [abelianWalkVarentropy_def, abelianWalkPoissLaw_eq_abelianWalkMeasure hμ ht,
    InformationTheory.varentropy_def, varentropy_def, variance]
  congr 1

/-- Derivative of `abelianWalkEntropy μ` at any `t > 0`. -/
theorem abelianWalkEntropy_hasDerivAt [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (abelianWalkEntropy μ)
      (∑ s : G, μ s * ∑ g : G,
        (abelianWalkLaw μ t (g + s) - abelianWalkLaw μ t g -
          abelianWalkLaw μ t g * Real.log (abelianWalkLaw μ t (g + s) / abelianWalkLaw μ t g)))
      t := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hd := abelianWalk_entropy_hasDerivAt (abelianProbMeasure hμ) ht
  have hev :
      (fun τ ↦ shannonEntropy (abelianWalkPoissLaw (abelianProbMeasure hμ) τ)) =ᶠ[nhds t]
        abelianWalkEntropy μ := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact (abelianWalkEntropy_eq_shannonEntropy_abelianWalkPoissLaw hμ hτ.le).symm
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp_rw [abelianProbMeasure_real_singleton,
    abelianWalkPoissLaw_real_singleton_eq_abelianWalkLaw hμ ht.le]

/-- Universal IDI (`\label{th:IDI}`) expressed in terms of `abelianWalkVarentropy`,
`abelianWalkEntropy`, and `abelianWalkMinProb`. -/
theorem abelianWalkVarentropy_le_psiIDI_mul_deriv [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 < t) :
    abelianWalkVarentropy hμ ht.le ≤
      (550 * t * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t)))) *
        deriv (abelianWalkEntropy μ) t := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianProbMeasure hμ) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hidi := abelianWalk_universal_idi (abelianProbMeasure hμ) ht
  have hev :
      (fun τ ↦ shannonEntropy (abelianWalkPoissLaw (abelianProbMeasure hμ) τ)) =ᶠ[nhds t]
        abelianWalkEntropy μ := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact (abelianWalkEntropy_eq_shannonEntropy_abelianWalkPoissLaw hμ hτ.le).symm
  rw [← abelianWalkVarentropy_eq_varentropy_abelianWalkPoissLaw hμ ht.le,
    psiIDI_abelianProbMeasure hμ t, hev.deriv_eq] at hidi
  exact hidi

theorem deriv_abelianWalkEntropy_nonneg [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv (abelianWalkEntropy μ) t := by
  have hidi := abelianWalkVarentropy_le_psiIDI_mul_deriv hμ ht
  have hv : 0 ≤ abelianWalkVarentropy hμ ht.le := by
    let _instMS : MeasurableSpace G := ⊤
    rw [abelianWalkVarentropy_def]
    exact InformationTheory.varentropy_nonneg _
  have hpsi : 0 < 550 * t * max 1 (Real.log (1 / (abelianWalkMinProb μ hμ * t))) :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact nonneg_of_mul_nonneg_right (hv.trans hidi) hpsi

private lemma continuous_finset_sum_real {ι α : Type*} (s : Finset ι) (f : ι → ℝ → α)
    [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuous_abelianWalkEntropy [AddCommGroup G] [DecidableEq G] (μ : G → ℝ) :
    Continuous (abelianWalkEntropy μ) := by
  have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • abelianWalkGenerator μ)) :=
    Matrix.continuous_exp_smul (abelianWalkGenerator μ)
  have hlaw : ∀ g : G, Continuous (fun t : ℝ ↦ abelianWalkLaw μ t g) := fun g ↦ by
    simp only [abelianWalkLaw_def, Matrix.vecMul, dotProduct]
    exact continuous_finset_sum_real Finset.univ _ fun y _ ↦
      continuous_const.mul ((continuous_apply g).comp ((continuous_apply y).comp hexp))
  rw [show abelianWalkEntropy μ =
      fun t ↦ ∑ g : G, Real.negMulLog (abelianWalkLaw μ t g) from rfl]
  exact continuous_finset_sum_real Finset.univ _ fun g _ ↦
    Real.continuous_negMulLog.comp (hlaw g)

theorem abelianWalkEntropy_le_log_card [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    abelianWalkEntropy μ t ≤ Real.log (Fintype.card G : ℝ) := by
  have hlaw := isProbDist_abelianWalkLaw hμ ht
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ g : G,
      abelianWalkLaw μ t g - (Fintype.card G : ℝ)⁻¹ ≤
        abelianWalkLaw μ t g * Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹) := by
    intro g
    rcases eq_or_lt_of_le (hlaw.nonneg g) with h0 | hpos
    · rw [← h0]; linarith [inv_nonneg.mpr hcard.le]
    · have hlog : -Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹) ≤
          (Fintype.card G : ℝ)⁻¹ / abelianWalkLaw μ t g - 1 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hcard) hpos)
        conv_lhs at h1 => rw [← inv_div, Real.log_inv]
        exact h1
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have h1 : abelianWalkLaw μ t g * ((Fintype.card G : ℝ)⁻¹ / abelianWalkLaw μ t g - 1) =
          (Fintype.card G : ℝ)⁻¹ - abelianWalkLaw μ t g := by
        field_simp [hpos.ne']
      linarith
  have hsum : 0 ≤ ∑ g : G,
      abelianWalkLaw μ t g * Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹) := by
    calc (0 : ℝ) = ∑ g : G, (abelianWalkLaw μ t g - (Fintype.card G : ℝ)⁻¹) := by
          simp only [Finset.sum_sub_distrib, hlaw.sum_eq_one, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [mul_inv_cancel₀ hcard.ne', sub_self]
      _ ≤ ∑ g : G, abelianWalkLaw μ t g *
            Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹) :=
          Finset.sum_le_sum fun g _ ↦ hterm g
  have hrew : ∑ g : G, abelianWalkLaw μ t g *
        Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹) =
      Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ t := by
    have hpt : ∀ g : G, abelianWalkLaw μ t g *
          Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹) =
        - Real.negMulLog (abelianWalkLaw μ t g) +
          abelianWalkLaw μ t g * Real.log (Fintype.card G : ℝ) := fun g ↦ by
      rcases eq_or_lt_of_le (hlaw.nonneg g) with h0 | hpos
      · simp [← h0, Real.negMulLog]
      · rw [div_inv_eq_mul, Real.log_mul hpos.ne' hcard.ne', Real.negMulLog]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      hlaw.sum_eq_one, one_mul, abelianWalkEntropy_def]
    ring
  linarith

theorem kl_uniform_eq_log_card_sub_entropy [AddCommGroup G] [DecidableEq G]
    {μ : G → ℝ} (hμ : IsProbDist μ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ g : G, abelianWalkLaw μ t g *
        Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹)) =
      Real.log (Fintype.card G : ℝ) - abelianWalkEntropy μ t := by
  have hlaw := isProbDist_abelianWalkLaw hμ ht
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ g : G, abelianWalkLaw μ t g *
        Real.log (abelianWalkLaw μ t g / (Fintype.card G : ℝ)⁻¹) =
      - Real.negMulLog (abelianWalkLaw μ t g) +
        abelianWalkLaw μ t g * Real.log (Fintype.card G : ℝ) := fun g ↦ by
    rcases eq_or_lt_of_le (hlaw.nonneg g) with h0 | hpos
    · simp [← h0, Real.negMulLog]
    · rw [div_inv_eq_mul, Real.log_mul hpos.ne' hcard.ne', Real.negMulLog]
      ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    hlaw.sum_eq_one, one_mul, abelianWalkEntropy_def]
  ring

end UniversalIDIBridge

/-! ### 2. Non-reversible Salez varentropy mixing-window bound -/

section NonReversibleSalez

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
private lemma natCard_linearChar_multiplicative [Finite G] :
    Nat.card (Multiplicative G →* ℂˣ) = Nat.card (ConjClasses (Multiplicative G)) := by
  have hdeg1 : ∀ i : Fin (Nat.card (ConjClasses (Multiplicative G))),
      TauCeti.characterDegree ℂ i = 1 :=
    (TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one
      (k := ℂ) (G := Multiplicative G)).mp inferInstance
  rw [Nat.card_congr (TauCeti.linearCharEquivDegreeOneIndex ℂ (Multiplicative G)),
    Nat.card_congr (Equiv.subtypeUnivEquiv hdeg1), Nat.card_fin]

omit [Fintype G] in
private lemma complex_linear_map_apply (T : ℂ →ₗ[ℂ] ℂ) (c : ℂ) : T c = c * T 1 := by
  simpa [smul_eq_mul] using map_smul T c (1 : ℂ)

omit [Fintype G] in
private lemma linearMap_complex_trace_eq (T : ℂ →ₗ[ℂ] ℂ) :
    LinearMap.trace ℂ ℂ T = T 1 := by
  have hT : T = T 1 • LinearMap.id := LinearMap.ext fun x ↦ by
    rw [complex_linear_map_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm]
  conv_lhs => rw [hT]
  rw [map_smul, LinearMap.trace_id, smul_eq_mul, Module.finrank_self, Nat.cast_one, mul_one]

omit [Fintype G] in
private lemma finite_linearChar_multiplicative [Finite G] :
    Finite (Multiplicative G →* ℂˣ) := by
  have hdeg1 : ∀ i : Fin (Nat.card (ConjClasses (Multiplicative G))),
      TauCeti.characterDegree ℂ i = 1 :=
    (TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one
      (k := ℂ) (G := Multiplicative G)).mp inferInstance
  have e := (TauCeti.linearCharEquivDegreeOneIndex ℂ (Multiplicative G)).trans
    (Equiv.subtypeUnivEquiv hdeg1)
  exact Finite.of_equiv _ e.symm

omit [Fintype G] in
private lemma char_eq_star_neg [Finite G] (χ : Multiplicative G →* ℂˣ)
    (m : Multiplicative G) :
    (χ m : ℂ) =
      starRingEnd ℂ (χ (Multiplicative.ofAdd (-Multiplicative.toAdd m)) : ℂ) := by
  have hmul :
      (χ (Multiplicative.ofAdd (-Multiplicative.toAdd m)) : ℂ) * (χ m : ℂ) = 1 := by
    rw [ofAdd_neg, ← Units.val_mul, ← map_mul]; simp
  have hconj := Complex.mul_conj' (χ (Multiplicative.ofAdd (-Multiplicative.toAdd m)) : ℂ)
  rw [norm_char_eq_one, Complex.ofReal_one, one_pow] at hconj
  exact mul_left_cancel₀ (Units.ne_zero _) (by rw [hmul, hconj])

private lemma sum_nontrivial_char_eq_zero {χ : Multiplicative G →* ℂˣ} (hχ : χ ≠ 1) :
    ∑ x : G, (χ (Multiplicative.ofAdd x) : ℂ) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : G, (χ (Multiplicative.ofAdd g) : ℂ) ≠ 1 := by
    by_contra! hall
    apply hχ
    exact MonoidHom.ext fun m ↦ Units.ext (by simpa using hall (Multiplicative.toAdd m))
  have hmul : (χ (Multiplicative.ofAdd g) : ℂ) * ∑ x : G, (χ (Multiplicative.ofAdd x) : ℂ) =
      ∑ x : G, (χ (Multiplicative.ofAdd x) : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun x ↦ ?_
    simp [ofAdd_add, map_mul]
  exact mul_right_injective₀ (sub_ne_zero.mpr hg) (by linear_combination hmul)

private lemma plancherel_sum_sq_real [Fintype (Multiplicative G →* ℂˣ)]
    (f : G → ℝ) :
    (Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 =
      ∑ χ : Multiplicative G →* ℂˣ,
        ‖∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 := by
  classical
  let ρ : (Multiplicative G →* ℂˣ) → Representation ℂ (Multiplicative G) ℂ :=
    fun χ ↦ Representation.ofLinearCharacter χ
  have hind : Pairwise fun χ ψ ↦ IsEmpty ((ρ χ).Equiv (ρ ψ)) := fun χ ψ hne ↦
    ⟨fun e ↦ hne (MonoidHom.ext fun g ↦ Units.ext (by
      simpa [ρ] using congrFun (Representation.char_iso e) g))⟩
  have hcard : Nat.card (Multiplicative G →* ℂˣ) =
      Nat.card (ConjClasses (Multiplicative G)) := natCard_linearChar_multiplicative
  let fc : Multiplicative G → ℂ := fun m ↦ (f (Multiplicative.toAdd m) : ℂ)
  have hbil := TauCeti.plancherel_bilinear ρ hind hcard fc (fun m ↦ star (fc m⁻¹))
  have hGne : (Fintype.card (Multiplicative G) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhs : (Fintype.card (Multiplicative G) : ℂ) * ∑ m : Multiplicative G,
      fc m * star (fc (m⁻¹)⁻¹) =
      (((Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    · exact_mod_cast Fintype.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)
    · refine Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative G ≃ G) _ _ fun m ↦ ?_
      simp [fc, sq]
  have hft_fc : ∀ χ : Multiplicative G →* ℂˣ,
      TauCeti.fourierTransform fc (ρ χ) (1 : ℂ) =
        ∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) := fun χ ↦ by
    rw [TauCeti.fourierTransform_apply]
    refine (Fintype.sum_equiv (Multiplicative.ofAdd : G ≃ Multiplicative G)
      (fun x ↦ (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))
      (fun m ↦ fc m • ρ χ m (1 : ℂ)) fun x ↦ ?_).symm
    simp [ρ, fc, smul_eq_mul, mul_comm]
  have hft_star : ∀ χ : Multiplicative G →* ℂˣ,
      TauCeti.fourierTransform (fun m ↦ star (fc m⁻¹)) (ρ χ) (1 : ℂ) =
        star (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)) := fun χ ↦ by
    rw [TauCeti.fourierTransform_apply, star_sum]
    refine Fintype.sum_equiv ((Equiv.inv (Multiplicative G)).trans
      (Multiplicative.toAdd : Multiplicative G ≃ G)) _ _ fun m ↦ ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, toAdd_inv, ρ, fc,
      Representation.ofLinearCharacter_apply, smul_eq_mul, mul_one, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← char_eq_star_neg χ m, mul_comm]
  have hrhs : ∑ χ : Multiplicative G →* ℂˣ, (Module.finrank ℂ ℂ : ℂ) *
        LinearMap.trace ℂ ℂ
          (TauCeti.fourierTransform fc (ρ χ) ∘ₗ
            TauCeti.fourierTransform (fun m ↦ star (fc m⁻¹)) (ρ χ)) =
      ((∑ χ : Multiplicative G →* ℂˣ,
        ‖∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Module.finrank_self, Nat.cast_one, one_mul, linearMap_complex_trace_eq,
      LinearMap.comp_apply, hft_star χ, complex_linear_map_apply, hft_fc χ, mul_comm,
      Complex.star_def]
    exact Complex.mul_conj' (∑ x : G, (f x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ))
  exact Complex.ofReal_injective (by
    rw [← hlhs, hbil, mul_inv_cancel_left₀ hGne, hrhs])

/-- Non-reversible $L^2$-variance decay along the abelian walk semigroup:
`Var(g ⋆ μ_s) ≤ exp(-2 * gap(μ) * s) * Var(g)` for every `g : G → ℝ` and `s ≥ 0`. -/
theorem abelianVar_abelianConv_abelianWalkLaw_le [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) {s : ℝ} (hs : 0 ≤ s) (g : G → ℝ) :
    abelianVar (abelianConv g (abelianWalkLaw μ s)) ≤
      Real.exp (-2 * abelianWalkSpectralGap μ * s) * abelianVar g := by
  classical
  have _instFin : Finite (Multiplicative G →* ℂˣ) := finite_linearChar_multiplicative
  let _instFintype : Fintype (Multiplicative G →* ℂˣ) := Fintype.ofFinite _
  let gs := abelianConv g (abelianWalkLaw μ s)
  let m : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x
  have hsum_gs : ∑ x : G, gs x = ∑ x : G, g x := by
    simp only [gs, abelianConv_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_sum,
      Fintype.sum_equiv (Equiv.subRight y) (fun x ↦ abelianWalkLaw μ s (x - y))
        (fun z ↦ abelianWalkLaw μ s z) (fun _ ↦ rfl),
      sum_abelianWalkLaw_eq_one hμ s, mul_one]
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hg0_sum : ∑ x : G, (g x - m) = 0 := by
    simp only [m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard.ne']
    ring
  have hgs0_sum : ∑ x : G, (gs x - m) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum_gs]
    simpa [Finset.sum_sub_distrib] using hg0_sum
  have hpl_g := plancherel_sum_sq_real (fun x ↦ g x - m)
  have hpl_gs := plancherel_sum_sq_real (fun x ↦ gs x - m)
  have hfour_gs : ∀ χ : Multiplicative G →* ℂˣ,
      ‖∑ x : G, ((gs x - m : ℝ) : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 ≤
        Real.exp (-2 * abelianWalkSpectralGap μ * s) *
          ‖∑ x : G, ((g x - m : ℝ) : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ)‖ ^ 2 := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      have h0_gs : ∑ x : G, ((gs x - m : ℝ) : ℂ) *
          ((1 : Multiplicative G →* ℂˣ) (Multiplicative.ofAdd x) : ℂ) = 0 := by
        simp only [MonoidHom.one_apply, Units.val_one, mul_one, ← Complex.ofReal_sum]
        rw [hgs0_sum, Complex.ofReal_zero]
      have h0_g : ∑ x : G, ((g x - m : ℝ) : ℂ) *
          ((1 : Multiplicative G →* ℂˣ) (Multiplicative.ofAdd x) : ℂ) = 0 := by
        simp only [MonoidHom.one_apply, Units.val_one, mul_one, ← Complex.ofReal_sum]
        rw [hg0_sum, Complex.ofReal_zero]
      rw [h0_gs, h0_g, norm_zero, sq, zero_mul, mul_zero]
    · have hsub_gs : ∑ x : G, ((gs x - m : ℝ) : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) =
          ∑ x : G, (gs x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) := by
        simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_nontrivial_char_eq_zero hχ, mul_zero, sub_zero]
      have hsub_g : ∑ x : G, ((g x - m : ℝ) : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) =
          ∑ x : G, (g x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) := by
        simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_nontrivial_char_eq_zero hχ, mul_zero, sub_zero]
      have hconv_four : ∑ x : G, (gs x : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) =
          (∑ y : G, (g y : ℂ) * (χ (Multiplicative.ofAdd y) : ℂ)) *
            ∑ z : G, (abelianWalkLaw μ s z : ℂ) * (χ (Multiplicative.ofAdd z) : ℂ) := by
        simp_rw [gs, abelianConv_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_)
        simp only [Equiv.subRight_apply]
        rw [show x = y + (x - y) by abel, ofAdd_add, map_mul, Units.val_mul]
        simp only [add_sub_cancel_left]
        ring
      rw [hsub_gs, hsub_g, hconv_four, fourier_abelianWalkLaw, norm_mul, mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hgap_le := abelianWalkSpectralGap_le_one_sub_re_abelianFourier hμ hχ
      have hre : ((s : ℂ) * (abelianFourier μ χ - 1)).re =
          -s * (1 - (abelianFourier μ χ).re) := by
        simp [Complex.mul_re]; ring
      rw [hre]
      push_cast
      nlinarith
  have hsum_ineq : (Fintype.card G : ℝ) * ∑ x : G, (gs x - m) ^ 2 ≤
      Real.exp (-2 * abelianWalkSpectralGap μ * s) *
        ((Fintype.card G : ℝ) * ∑ x : G, (g x - m) ^ 2) := by
    rw [hpl_gs, hpl_g, Finset.mul_sum]
    exact Finset.sum_le_sum fun χ _ ↦ hfour_gs χ
  have hvar_gs : abelianVar gs = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (gs x - m) ^ 2 := by
    rw [← abelianVar_sub_const gs m, abelianVar_eq_sum_sq_of_sum_eq_zero hgs0_sum]
  have hvar_g : abelianVar g = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g x - m) ^ 2 := by
    rw [← abelianVar_sub_const g m, abelianVar_eq_sum_sq_of_sum_eq_zero hg0_sum]
  rw [hvar_gs, hvar_g]
  have hdiv := div_le_div_of_nonneg_right hsum_ineq (sq_nonneg (Fintype.card G : ℝ))
  field_simp [hcard.ne'] at hdiv ⊢
  linarith

private lemma sum_compl_abelianWalk_trunc_le [DecidableEq G] {μ : G → ℝ}
    (hμ : IsProbDist μ) {t₀ ε : ℝ} (ht₀ : 0 ≤ t₀) (hε₀ : 0 < ε) :
    let μ₀ : G → ℝ := abelianWalkLaw μ t₀
    let L : G → ℝ := fun x ↦ Real.log (μ₀ x / (Fintype.card G : ℝ)⁻¹)
    let a : ℝ := (∑ x : G, μ₀ x * L x) +
      Real.sqrt (2 * abelianWalkVarentropy hμ ht₀ / ε)
    ∑ x ∈ (Finset.univ.filter fun x ↦ L x ≤ a)ᶜ, μ₀ x ≤ ε / 2 := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianWalkMeasure hμ ht₀) :=
    PMF.toMeasure.isProbabilityMeasure _
  let μ₀_meas := abelianWalkMeasure hμ ht₀
  let π := @PMF.toMeasure G ⊤ (PMF.uniformFintype G)
  have hμ₀_real : ∀ x : G, μ₀_meas.real {x} = abelianWalkLaw μ t₀ x := fun x ↦
    abelianWalkMeasure_real_singleton hμ ht₀ x
  have hπ_real : ∀ x : G, π.real {x} = (Fintype.card G : ℝ)⁻¹ := fun x ↦ by
    rw [Measure.real,
      (PMF.uniformFintype G).toMeasure_apply_singleton x (measurableSet_singleton x),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  intro μ₀ L a
  let v : ℝ := abelianWalkVarentropy hμ ht₀
  let H : ℝ := ∑ x : G, μ₀ x * L x
  let A : Finset G := Finset.univ.filter fun x ↦ L x ≤ a
  have hL_mean : μ₀_meas[L] = H := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, hμ₀_real x]
  have hAc_sub : ((Aᶜ : Finset G) : Set G) ⊆ {x : G | a < L x} := fun x hx ↦ by
    simpa [A] using Finset.mem_coe.mp hx
  have hmeas_Ac :
      ENNReal.ofReal (∑ x ∈ Aᶜ, μ₀ x) = μ₀_meas ((Aᶜ : Finset G) : Set G) := by
    rw [← Finset.sum_congr rfl (fun x _ ↦ hμ₀_real x), sum_measureReal_singleton,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ₀_meas _)]
  have hvar_eq : Var[L; μ₀_meas] = v := by
    dsimp only [v]
    rw [abelianWalkVarentropy_eq_relVarentropy hμ ht₀, InformationTheory.relVarentropy_def]
    refine variance_congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [L]
    rw [hμ₀_real x, hπ_real x]
  have hv_nn : 0 ≤ v := by
    dsimp only [v]
    rw [abelianWalkVarentropy_def]
    exact InformationTheory.varentropy_nonneg _
  by_cases hv : v = 0
  · have hevar0 : eVar[L; μ₀_meas] = 0 := by
      rw [← ofReal_variance (MemLp.of_discrete (μ := μ₀_meas) (f := L)), hvar_eq, hv,
        ENNReal.ofReal_zero]
    have hae : L =ᵐ[μ₀_meas] fun _ ↦ H := by
      rw [← hL_mean]; exact (evariance_eq_zero_iff Measurable.of_discrete.aemeasurable).mp hevar0
    have hnull : μ₀_meas {x : G | a < L x} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hae
      have hlt : H < L x := by simpa [a, H, v, hv] using hx
      exact hlt.ne'
    have hle : ENNReal.ofReal (∑ x ∈ Aᶜ, μ₀ x) ≤ ENNReal.ofReal (ε / 2) :=
      hmeas_Ac.symm ▸ (measure_mono hAc_sub).trans (hnull.le.trans bot_le)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv)
    set c := Real.sqrt (2 * v / ε)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hcheb := meas_ge_le_variance_div_sq (MemLp.of_discrete (μ := μ₀_meas) (f := L)) hc_pos
    have hsub : {x : G | a < L x} ⊆ {x : G | c ≤ |L x - μ₀_meas[L]|} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hL_mean]
      exact (show c < L x - H by dsimp [a, H, v, c] at hx ⊢; linarith).le.trans (le_abs_self _)
    have hdiv_eq : Var[L; μ₀_meas] / c ^ 2 = ε / 2 := by
      rw [hvar_eq, Real.sq_sqrt (by positivity)]; field_simp [hε₀.ne', hv_pos.ne']
    have hle : ENNReal.ofReal (∑ x ∈ Aᶜ, μ₀ x) ≤ ENNReal.ofReal (ε / 2) := by
      rw [hmeas_Ac, ← hdiv_eq]
      exact (measure_mono (hAc_sub.trans hsub)).trans hcheb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

/-- **Non-reversible Salez varentropy window bound**: for any irreducible abelian walk on a
nontrivial finite abelian group `G`, if `d(t₀) ≤ 1 - ε` at `t₀ ≥ 0` with `ε ∈ (0, 1)`,
then `t_mix(ε) - t₀ ≤`
`(1 / gap) * ((1 / 2) log(2 / ε) + log(1 / ε) + sqrt(2 * Varent(X_{t₀}) / ε))`
(for `gap = abelianWalkSpectralGap μ`). -/
theorem abelianWalkMixTime_sub_le_of_varentropy [DecidableEq G] [Nontrivial G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (hirr : IsIrreducibleAbelianWalk μ)
    {t₀ ε : ℝ} (ht₀ : 0 ≤ t₀) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (htv : abelianWalkDist μ t₀ ≤ 1 - ε) :
    abelianWalkMixTime μ ε - t₀ ≤
      (1 / abelianWalkSpectralGap μ) *
        ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
          Real.sqrt (2 * abelianWalkVarentropy hμ ht₀ / ε)) := by
  let _instMS : MeasurableSpace G := ⊤
  let _instMSC : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let _instProb : IsProbabilityMeasure (abelianWalkMeasure hμ ht₀) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hγ : 0 < abelianWalkSpectralGap μ := abelianWalkSpectralGap_pos_of_isIrreducible hμ hirr
  let s : ℝ := (1 / abelianWalkSpectralGap μ) *
    ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
      Real.sqrt (2 * abelianWalkVarentropy hμ ht₀ / ε))
  have hlog2_pos : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
  have hlog1_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 hε₁)
  have hs_nn : 0 ≤ s := mul_nonneg (one_div_nonneg.mpr hγ.le) (by positivity)
  suffices hdist : abelianWalkDist μ (t₀ + s) ≤ ε from
    sub_le_iff_le_add'.mpr (abelianWalkMixTime_le_of_le (add_nonneg ht₀ hs_nn) hdist)
  let μ₀ : G → ℝ := abelianWalkLaw μ t₀
  have hμ₀ : IsProbDist μ₀ := isProbDist_abelianWalkLaw hμ ht₀
  let μ₀_meas := abelianWalkMeasure hμ ht₀
  let π := @PMF.toMeasure G ⊤ (PMF.uniformFintype G)
  have hμ₀_real : ∀ x : G, μ₀_meas.real {x} = μ₀ x := fun x ↦
    abelianWalkMeasure_real_singleton hμ ht₀ x
  have hπ_real : ∀ x : G, π.real {x} = (Fintype.card G : ℝ)⁻¹ := fun x ↦ by
    rw [Measure.real,
      (PMF.uniformFintype G).toMeasure_apply_singleton x (measurableSet_singleton x),
      PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hπ_pos : ∀ x : G, 0 < π.real {x} := fun x ↦ by rw [hπ_real]; exact inv_pos.mpr hcard
  let v := abelianWalkVarentropy hμ ht₀
  let L : G → ℝ := fun x ↦ Real.log (μ₀ x / (Fintype.card G : ℝ)⁻¹)
  let H : ℝ := ∑ x : G, μ₀ x * L x
  let a : ℝ := H + Real.sqrt (2 * v / ε)
  let A : Finset G := Finset.univ.filter fun x ↦ L x ≤ a
  have hkl : H ≤ Real.log (2 / ε) + Real.sqrt (2 * v / ε) := by
    have htv' : (1 / 2 : ℝ) * ∑ x : G, |μ₀_meas.real {x} - π.real {x}| ≤ 1 - ε := by
      rw [abelianWalkDist_def, tvDistVec_apply] at htv
      convert htv using 3 with x
      rw [hμ₀_real x, hπ_real x, TauCeti.uniformProb_apply]
    have hv_rel : @InformationTheory.relVarentropy G ⊤ μ₀_meas π = v :=
      (abelianWalkVarentropy_eq_relVarentropy hμ ht₀).symm
    simpa only [H, L, hμ₀_real, hπ_real, hv_rel] using
      InformationTheory.kl_le_log_add_sqrt_relVarentropy μ₀_meas π hπ_pos hε₀ hε₁ htv'
  have hAc_mass : ∑ x ∈ Aᶜ, μ₀ x ≤ ε / 2 :=
    sum_compl_abelianWalk_trunc_le hμ ht₀ hε₀
  let h₀ : G → ℝ := fun x ↦ (Fintype.card G : ℝ) * μ₀ x
  let g : G → ℝ := fun x ↦ if x ∈ A then h₀ x else 0
  let r : G → ℝ := fun x ↦ if x ∈ A then 0 else h₀ x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g, h₀]; split_ifs
    · exact mul_nonneg hcard.le (hμ₀.nonneg x)
    · exact le_rfl
  have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ by
    dsimp only [r, h₀]; split_ifs
    · exact le_rfl
    · exact mul_nonneg hcard.le (hμ₀.nonneg x)
  have hg_le_exp : ∀ x, g x ≤ Real.exp a := fun x ↦ by
    dsimp only [g]; split_ifs with hx
    · rcases eq_or_lt_of_le (hμ₀.nonneg x) with h0 | hpos
      · simp [h₀, ← h0, Real.exp_nonneg]
      · have h_eq : h₀ x = μ₀ x / (Fintype.card G : ℝ)⁻¹ := by
          simp only [h₀, div_inv_eq_mul, mul_comm]
        rw [h_eq]
        exact (Real.exp_log (div_pos hpos (inv_pos.mpr hcard))).symm.trans_le
          (Real.exp_le_exp.mpr (Finset.mem_filter.mp hx).2)
    · exact (Real.exp_pos a).le
  let m : ℝ := ∑ x ∈ A, μ₀ x
  have hsum_g : (Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x = m := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A) g,
      show Finset.univ.filter (· ∈ A) = A from by ext x; simp]
    have h1 : ∑ x ∈ A, g x = ∑ x ∈ A, h₀ x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [g, hx]
    have h2 : ∑ x ∈ Finset.univ.filter (· ∉ A), g x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [g, (Finset.mem_filter.mp hx).2]
    rw [h1, h2, add_zero]
    simp only [h₀, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul, m]
  have hsum_r : (Fintype.card G : ℝ)⁻¹ * ∑ x : G, r x = 1 - m := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A) r,
      show Finset.univ.filter (· ∉ A) = Aᶜ from by ext x; simp]
    have h1 : ∑ x ∈ Finset.univ.filter (· ∈ A), r x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [r, (Finset.mem_filter.mp hx).2]
    have h2 : ∑ x ∈ Aᶜ, r x = ∑ x ∈ Aᶜ, h₀ x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [r, Finset.mem_compl.mp hx]
    rw [h1, h2, zero_add]
    simp only [h₀, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
    have htot := (Finset.sum_add_sum_compl A μ₀).trans hμ₀.sum_eq_one
    linarith
  have hm_comp : 1 - m = ∑ x ∈ Aᶜ, μ₀ x := by
    have htot := (Finset.sum_add_sum_compl A μ₀).trans hμ₀.sum_eq_one
    linarith
  have hm_comp_nn : 0 ≤ 1 - m := hm_comp ▸ Finset.sum_nonneg fun x _ ↦ hμ₀.nonneg x
  have hvar_g : abelianVar g ≤ Real.exp a := by
    have hvar_eq : abelianVar g = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g x) ^ 2 - m ^ 2 := by
      have h0 : ∑ x : G, (g x - m) = 0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hg_tot : ∑ x : G, g x = (Fintype.card G : ℝ) * m := by
          rw [← hsum_g, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
        rw [hg_tot, sub_self]
      rw [← abelianVar_sub_const g m, abelianVar_eq_sum_sq_of_sum_eq_zero h0]
      have hexp : ∑ x : G, (g x - m) ^ 2 =
          (∑ x : G, (g x) ^ 2) - 2 * m * (∑ x : G, g x) + (Fintype.card G : ℝ) * m ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have h2 : ∑ x : G, 2 * g x * m = 2 * m * ∑ x : G, g x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h2]
      rw [hexp]
      have hg_tot : ∑ x : G, g x = (Fintype.card G : ℝ) * m := by
        rw [← hsum_g, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
      rw [hg_tot]
      field_simp [hcard.ne']
      ring
    calc abelianVar g
        ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g x) ^ 2 := by linarith [sq_nonneg m]
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x * Real.exp a := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_)
            (inv_nonneg.mpr hcard.le)
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hg_le_exp x) (hg_nn x)
      _ = ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, g x) * Real.exp a := by
          rw [← Finset.sum_mul]; ring
      _ = m * Real.exp a := by rw [hsum_g]
      _ ≤ 1 * Real.exp a := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          rw [← hμ₀.sum_eq_one]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦
            hμ₀.nonneg _
      _ = Real.exp a := one_mul _
  let gs := abelianConv g (abelianWalkLaw μ s)
  let rs := abelianConv r (abelianWalkLaw μ s)
  have hsum_gs : (Fintype.card G : ℝ)⁻¹ * ∑ y : G, gs y = m := by
    rw [← hsum_g]
    congr 1
    simp only [gs, abelianConv_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum,
      Fintype.sum_equiv (Equiv.subRight x) (fun y ↦ abelianWalkLaw μ s (y - x))
        (fun z ↦ abelianWalkLaw μ s z) (fun _ ↦ rfl),
      sum_abelianWalkLaw_eq_one hμ s, mul_one]
  have hsum_rs : (Fintype.card G : ℝ)⁻¹ * ∑ y : G, rs y = 1 - m := by
    rw [← hsum_r]
    congr 1
    simp only [rs, abelianConv_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum,
      Fintype.sum_equiv (Equiv.subRight x) (fun y ↦ abelianWalkLaw μ s (y - x))
        (fun z ↦ abelianWalkLaw μ s z) (fun _ ↦ rfl),
      sum_abelianWalkLaw_eq_one hμ s, mul_one]
  have hrs_nn : ∀ y : G, 0 ≤ rs y := fun y ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hr_nn x) ((isProbDist_abelianWalkLaw hμ hs_nn).nonneg _)
  have hexp_le : Real.exp (a / 2 - abelianWalkSpectralGap μ * s) ≤ ε := by
    have ha_le : a / 2 ≤ (1 / 2 : ℝ) * Real.log (2 / ε) + Real.sqrt (2 * v / ε) := by
      dsimp only [a]; linarith
    have hγs : (1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
        Real.sqrt (2 * v / ε) ≤ abelianWalkSpectralGap μ * s := by
      have h1 := mul_le_mul_of_nonneg_left (le_refl s) hγ.le
      dsimp only [s] at h1 ⊢
      rw [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul]
    have hlog_eps : a / 2 - abelianWalkSpectralGap μ * s ≤ Real.log ε := by
      rw [show Real.log (1 / ε) = -Real.log ε by rw [one_div, Real.log_inv]] at hγs
      linarith
    exact (Real.exp_le_exp.mpr hlog_eps).trans_eq (Real.exp_log hε₀)
  have hgs_mean0 : ∑ y : G, (gs y - m) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htot : ∑ y : G, gs y = (Fintype.card G : ℝ) * m := by
      rw [← hsum_gs, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
    rw [htot, sub_self]
  have hL1_g : (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y - m| ≤ ε / 2 := by
    have hcs : ((Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y - m|) ^ 2 ≤ abelianVar gs := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G))
        (f := fun y : G ↦ |gs y - m|)
      simp only [Finset.card_univ, sq_abs] at h
      rw [← abelianVar_sub_const gs m, abelianVar_eq_sum_sq_of_sum_eq_zero hgs_mean0]
      rw [mul_pow, inv_pow]
      have h1 := div_le_div_of_nonneg_right h (sq_nonneg (Fintype.card G : ℝ))
      field_simp [hcard.ne'] at h1 ⊢
      linarith
    have hbound_sq : ((Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y - m|) ^ 2 ≤
        (Real.exp (a / 2 - abelianWalkSpectralGap μ * s)) ^ 2 := by
      calc ((Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y - m|) ^ 2
          ≤ abelianVar gs := hcs
        _ ≤ Real.exp (-2 * abelianWalkSpectralGap μ * s) * abelianVar g :=
            abelianVar_abelianConv_abelianWalkLaw_le hμ hs_nn g
        _ ≤ Real.exp (-2 * abelianWalkSpectralGap μ * s) * Real.exp a :=
            mul_le_mul_of_nonneg_left hvar_g (Real.exp_nonneg _)
        _ = (Real.exp (a / 2 - abelianWalkSpectralGap μ * s)) ^ 2 := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    have hle_exp := le_of_sq_le_sq hbound_sq (Real.exp_nonneg _)
    linarith
  have hlaw_split :
      ∀ y : G, (Fintype.card G : ℝ) * abelianWalkLaw μ (t₀ + s) y = gs y + rs y := by
    intro y
    rw [abelianWalkLaw_add, abelianConv_apply, Finset.mul_sum]
    simp only [gs, rs, abelianConv_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [g, r, h₀, μ₀]
    split_ifs <;> ring
  have htv_eq : abelianWalkDist μ (t₀ + s) =
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
        ∑ y : G, |gs y + rs y - 1| := by
    rw [abelianWalkDist_def, tvDistVec_apply, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [TauCeti.uniformProb_apply, ← hlaw_split y]
    have hdiff : abelianWalkLaw μ (t₀ + s) y - (Fintype.card G : ℝ)⁻¹ =
        (Fintype.card G : ℝ)⁻¹ *
          ((Fintype.card G : ℝ) * abelianWalkLaw μ (t₀ + s) y - 1) := by
      field_simp [hcard.ne']
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hcard)]
  have hpt_abs : ∀ y : G, |gs y + rs y - 1| ≤ |gs y - m| + rs y + (1 - m) := fun y ↦ by
    have h1 : gs y + rs y - 1 = (gs y - m) + (rs y - (1 - m)) := by ring
    rw [h1]
    calc |(gs y - m) + (rs y - (1 - m))|
        ≤ |gs y - m| + |rs y - (1 - m)| := abs_add_le _ _
      _ ≤ |gs y - m| + (|rs y| + |1 - m|) := by gcongr; exact abs_sub _ _
      _ = |gs y - m| + rs y + (1 - m) := by
          rw [abs_of_nonneg (hrs_nn y), abs_of_nonneg hm_comp_nn]; ring
  calc abelianWalkDist μ (t₀ + s)
      = (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y + rs y - 1| := htv_eq
    _ ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
          ∑ y : G, (|gs y - m| + rs y + (1 - m)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hpt_abs y)
          (mul_nonneg (by norm_num) (inv_nonneg.mpr hcard.le))
    _ = (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y - m| + (1 - m) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hrs_tot : (Fintype.card G : ℝ)⁻¹ * ∑ y : G, rs y = 1 - m := hsum_rs
        have h1m : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (1 - m)) = 1 - m := by
          rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
        calc (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
              ((∑ y : G, |gs y - m|) + (∑ y : G, rs y) + (Fintype.card G : ℝ) * (1 - m))
            = (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y - m| +
                (1 / 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ y : G, rs y) +
                (1 / 2 : ℝ) *
                  ((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (1 - m))) := by
              ring
          _ = (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ y : G, |gs y - m| + (1 - m) := by
              rw [hrs_tot, h1m]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hL1_g (by linarith)
    _ = ε := by ring

end NonReversibleSalez

end Papers.arxiv_2611_23180
