module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.MasterPrinciple

import Mathlib.Analysis.Convex.Deriv

/-!
# Rung 4: Conditionally Sub-Gaussian Lower Tail

Formalizes Rung 4 and Remark `rem:factor2` of Section 4.4 and Appendix A.7 (`hyp:subgauss`,
`cor:rung4`, `rem:factor2`) of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from
Lower-Tail Hypotheses* (`arXiv:2609.27766v1`):

* `hyp:subgauss` & `cor:rung4`: `IsSubGaussianHyp`, `rung4Majorant`, `isMajorant_rung4`,
  `rung4AggFn`, `rung4OptTilt`, `rateFun_rung4`, `rateFun_rung4_zero_var`, `rung4_typeII_bound`,
  `rung4_time_uniform_bound`, `rung4_homogeneous_stopping_time_bound`.
* `rem:factor2`: `stoppingTimeObj`, `stoppingTimeOptU`, `stoppingTimeOptTilt`,
  `stoppingTimeObj_min_and_asymptotic`.

Rung 4' (`hyp:tiltvar`, `cor:rung4p`, `rem:tiltvar`) is formalized in `RungFourPrime.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Private single-horizon helper -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma single_horizon_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    {t : ℕ} {Ct : ℝ} {Ψt : ℝ → ℝ≥0∞} (hΨ0 : Ψt 0 = 0)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hΨt : ∀ s, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, ψ k s ω ≤ Ψt s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        expNegRate (rateFun sMax Ψt (max (Ct - Real.log (1 / α)) 0)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hCt0 : Ct ≤ 0 := by
      have : (ae P₁).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P₁)
      obtain ⟨ω, hω⟩ := hCt.exists; simpa using hω
    have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
    rw [max_eq_right (by linarith), rateFun_zero, expNegRate_zero]
    refine ⟨sequentialTypeII_le_fixedHorizonTypeII P₁ E 0 hα0 hα1, ?_⟩
    rw [fixedHorizonTypeII_def, measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · have h0t : (0 : ℕ) ≠ t := ht_pos.ne
    let C' : ℕ → ℝ := fun k ↦ if k = t then Ct else 0
    let Ψ' : ℕ → ℝ → ℝ≥0∞ := fun k s ↦
      if k = 0 then 0 else if k = t then Ψt s else if s = 0 then 0 else ⊤
    have hΨ'0 : ∀ k, Ψ' k 0 = 0 := fun k ↦ by
      dsimp [Ψ']; by_cases hk0 : k = 0 <;> by_cases hkt : k = t <;> simp [hk0, hkt, hΨ0]
    have hagg : IsCombinedAggregate c sMax ψ C' Ψ' P₁ := by
      refine isCombinedAggregate_iff.mpr ⟨by simp [C', h0t], fun _ ↦ by simp [Ψ'], hΨ'0,
        fun k s hs0 hsMax ↦ ?_⟩
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · refine ae_of_all _ fun ω ↦ ?_
        have hψz : ∑ j ∈ Finset.range k, ψ j 0 ω = 0 :=
          Finset.sum_eq_zero fun j _ ↦ (isMajorant_iff.mp hψ).2.2.1 j ω
        simp [hψz, hΨ'0 k]
      · by_cases hk0 : k = 0
        · subst hk0; simp [C', Ψ', h0t]
        · by_cases hkt : k = t
          · subst hkt
            filter_upwards [hCt, hΨt s hs0 hsMax] with ω hCω hΨω
            simp only [C', Ψ', hk0, ↓reduceIte]
            exact mul_le_mul'
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCω hs0)))
              (EReal.expOrderIso.monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hΨω))
          · refine ae_of_all _ fun ω ↦ ?_
            have hΨtop : Ψ' k s = ⊤ := by simp [Ψ', hk0, hkt, hs_pos.ne']
            rw [hΨtop, EReal.coe_ennreal_top, EReal.exp_top,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
            exact le_top
    have hres := master_typeII_bound_of_combined hE hE_lt hc hψ hagg t hα0 hα1
    have hCeq : deviation C' α t = max (Ct - Real.log (1 / α)) 0 := by simp [deviation_def, C']
    have hΨeq : Ψ' t = Ψt := by ext s; simp [Ψ', ht_pos.ne']
    rwa [hCeq, hΨeq] at hres

end Helpers

/-! ### Rung 4: Conditionally sub-Gaussian lower tail (`hyp:subgauss`, `cor:rung4`) -/

section RungFour

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Conditionally sub-Gaussian lower tail** (`hyp:subgauss`, `eq:h4`): predictable nonnegative
variance proxies `σSq_n` such that `φ_n(s) ≤ σSq_n * s^2 / 2` `P₁`-a.s. for every `n` and `s ≥ 0`.
-/
def IsSubGaussianHyp (E : ℕ → Ω → ℝ≥0∞) (c σSq : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) : Prop :=
  (∀ n : ℕ, Measurable[ℱ n] (σSq n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ σSq n ω) ∧
    (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ ((σSq n ω * s ^ 2 / 2 : ℝ) : EReal))

/-- Definitional unfolding of `IsSubGaussianHyp`. -/
theorem isSubGaussianHyp_def (E : ℕ → Ω → ℝ≥0∞) (c σSq : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) :
    IsSubGaussianHyp E c σSq ℱ P₁ =
      ((∀ n : ℕ, Measurable[ℱ n] (σSq n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ σSq n ω) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s →
          ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ ((σSq n ω * s ^ 2 / 2 : ℝ) : EReal))) := by
  rfl

/-- Characterization of `IsSubGaussianHyp`. -/
@[simp]
theorem isSubGaussianHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c σSq : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} :
    IsSubGaussianHyp E c σSq ℱ P₁ ↔
      (∀ n : ℕ, Measurable[ℱ n] (σSq n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ σSq n ω) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s →
          ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ ((σSq n ω * s ^ 2 / 2 : ℝ) : EReal)) := by
  rfl

/-- Quadratic predictable majorant `ψ_n(s) = σSq_n * s^2 / 2` of Rung 4 (`cor:rung4`). -/
noncomputable def rung4Majorant (σSq : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (σSq n ω * s ^ 2 / 2)

/-- Definitional unfolding of `rung4Majorant`. -/
theorem rung4Majorant_def (σSq : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung4Majorant σSq n s ω = ENNReal.ofReal (σSq n ω * s ^ 2 / 2) := by rfl

/-- At `s = 0`, `rung4Majorant` vanishes. -/
@[simp]
theorem rung4Majorant_zero (σSq : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rung4Majorant σSq n 0 ω = 0 := by simp [rung4Majorant_def]

/-- **Rung 4 majorant** (`cor:rung4`): under `IsSubGaussianHyp`, `rung4Majorant σSq` is a
predictable majorant on `sMax = ⊤`. -/
theorem isMajorant_rung4 {E : ℕ → Ω → ℝ≥0∞} {c σSq : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} (hSG : IsSubGaussianHyp E c σSq ℱ P₁) :
    IsMajorant E c ⊤ (rung4Majorant σSq) ℱ P₁ := by
  obtain ⟨hmeas, hnn, hbd⟩ := isSubGaussianHyp_iff.mp hSG
  refine isMajorant_iff.mpr ⟨ENNReal.zero_lt_top, fun n s _ _ ↦ ?_,
    fun n ω ↦ rung4Majorant_zero σSq n ω, fun n s hs0 _ ↦ ?_⟩
  · exact ENNReal.measurable_ofReal.comp (((hmeas n).mul measurable_const).div_const 2)
  · filter_upwards [hbd n s hs0] with ω hω
    have hnn' : 0 ≤ σSq n ω * s ^ 2 / 2 :=
      div_nonneg (mul_nonneg (hnn n ω) (sq_nonneg s)) zero_le_two
    rw [rung4Majorant_def, EReal.coe_ennreal_ofReal, max_eq_left hnn']; exact hω

/-- Deterministic quadratic aggregate `Ψ(s) = V * s^2 / 2` (`cor:rung4`). -/
noncomputable def rung4AggFn (V s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (V * s ^ 2 / 2)

/-- Definitional unfolding of `rung4AggFn`. -/
theorem rung4AggFn_def (V s : ℝ) : rung4AggFn V s = ENNReal.ofReal (V * s ^ 2 / 2) := by rfl

/-- At `s = 0`, `rung4AggFn` vanishes. -/
@[simp]
theorem rung4AggFn_zero (V : ℝ) : rung4AggFn V 0 = 0 := by simp [rung4AggFn_def]

/-- Deterministic summation bound `∑_{k < t} rung4Majorant σSq k s ≤ rung4AggFn V s` from
`∑_{k < t} σSq_k ≤ V`. -/
theorem sum_rung4Majorant_le {σSq : ℕ → Ω → ℝ} {P₁ : Measure Ω} {t : ℕ} {V s : ℝ}
    (hnn : ∀ k < t, ∀ ω, 0 ≤ σSq k ω)
    (hsum : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, σSq k ω ≤ V) :
    ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, rung4Majorant σSq k s ω ≤ rung4AggFn V s := by
  filter_upwards [hsum] with ω hω
  simp_rw [rung4Majorant_def, rung4AggFn_def]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k hk ↦
    div_nonneg (mul_nonneg (hnn k (Finset.mem_range.mp hk) ω) (sq_nonneg s)) zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    ∑ k ∈ Finset.range t, σSq k ω * s ^ 2 / 2
        = (∑ k ∈ Finset.range t, σSq k ω) * (s ^ 2 / 2) := by
          rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_assoc]
    _ ≤ V * (s ^ 2 / 2) := mul_le_mul_of_nonneg_right hω (by positivity)
    _ = V * s ^ 2 / 2 := (mul_div_assoc V (s ^ 2) 2).symm

/-- Optimizing tilt `s* = x / V` of Rung 4 (`cor:rung4`). -/
noncomputable def rung4OptTilt (V x : ℝ) : ℝ :=
  x / V

/-- Definitional unfolding of `rung4OptTilt`. -/
theorem rung4OptTilt_def (V x : ℝ) : rung4OptTilt V x = x / V := by
  rfl

/-- **Rung 4 rate function and optimizing tilt** (`cor:rung4`): for `0 < V` and `0 ≤ x`,
`rateFun ⊤ (rung4AggFn V) x = ENNReal.ofReal (x^2 / (2 * V))`, attained at `s* = x / V`. -/
theorem rateFun_rung4 {V x : ℝ} (hV : 0 < V) (hx : 0 ≤ x) :
    rateFun ⊤ (rung4AggFn V) x = ENNReal.ofReal (x ^ 2 / (2 * V)) ∧
      0 ≤ rung4OptTilt V x ∧
      rung4OptTilt V x * x - (rung4AggFn V (rung4OptTilt V x)).toReal = x ^ 2 / (2 * V) := by
  have hs0 : 0 ≤ rung4OptTilt V x := div_nonneg hx hV.le
  have hval : ∀ s : ℝ, s * x - (rung4AggFn V s).toReal =
      x ^ 2 / (2 * V) - V / 2 * (s - x / V) ^ 2 := fun s ↦ by
    rw [rung4AggFn_def, ENNReal.toReal_ofReal (by positivity)]
    field_simp [hV.ne']; ring
  have hEq : rung4OptTilt V x * x - (rung4AggFn V (rung4OptTilt V x)).toReal =
      x ^ 2 / (2 * V) := by
    rw [hval, rung4OptTilt_def, sub_self]; ring
  refine ⟨le_antisymm ?_ ?_, hs0, hEq⟩
  · refine rateFun_le fun s _ _ _ ↦ ?_
    rw [hval s]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (s - x / V)])
  · rw [← hEq]
    exact le_rateFun hs0 ENNReal.ofReal_lt_top ENNReal.ofReal_ne_top

/-- Degenerate `V = 0` rate of Rung 4 (Appendix A.8): `⊤` for `0 < x` and `0` for `x = 0`. -/
theorem rateFun_rung4_zero_var {x : ℝ} (hx : 0 ≤ x) :
    rateFun ⊤ (rung4AggFn 0) x = if x = 0 then 0 else ⊤ := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · simp only [hx_pos.ne', ↓reduceIte, eq_top_iff]
    refine le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt r.toReal
    let s : ℝ := ((M : ℝ) + 1) / x
    have hs0 : 0 ≤ s := div_nonneg (by positivity) hx_pos.le
    have hle := le_rateFun (sMax := ⊤) (Ψ := rung4AggFn 0) (x := x) hs0 ENNReal.ofReal_lt_top
      (by simp [rung4AggFn_def])
    have heval : s * x - (rung4AggFn 0 s).toReal = (M : ℝ) + 1 := by
      simp [rung4AggFn_def, s, div_mul_cancel₀ _ hx_pos.ne']
    rw [heval] at hle
    have hlt_r : r < ENNReal.ofReal ((M : ℝ) + 1) := by
      rw [← ENNReal.ofReal_toReal hr.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact lt_of_lt_of_le hlt_r hle

/-- **Rung 4 type-II error bound** (`cor:rung4`, `eq:bound-rung4`): under `IsSubGaussianHyp` with
`C_t ≤ ∑_{k < t} c_k` and `∑_{k < t} σSq_k ≤ V_t` (`0 < V_t`), letting
`Δ = max (C_t - log (1 / α)) 0`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-Δ^2 / (2 * V_t))`. -/
theorem rung4_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c σSq : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hSG : IsSubGaussianHyp E c σSq ℱ P₁)
    {t : ℕ} {Ct Vt α : ℝ} (hV : 0 < Vt) (hα0 : 0 < α) (hα1 : α < 1)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hVt : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, σSq k ω ≤ Vt) :
    let Δ := max (Ct - Real.log (1 / α)) 0
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤ Real.exp (-Δ ^ 2 / (2 * Vt)) := by
  intro Δ
  have hΔ : 0 ≤ Δ := le_max_right _ _
  obtain ⟨_, hnn, _⟩ := isSubGaussianHyp_iff.mp hSG
  have hbase := single_horizon_typeII_bound hE hE_lt hc (isMajorant_rung4 hSG)
    (rung4AggFn_zero Vt) hCt (fun s _ _ ↦ sum_rung4Majorant_le (fun k _ ↦ hnn k) hVt) hα0 hα1
  obtain ⟨hrate, _, _⟩ := rateFun_rung4 hV hΔ
  refine ⟨hbase.1, ?_⟩
  have h2 := hbase.2
  rw [show max (Ct - Real.log (1 / α)) 0 = Δ from rfl, hrate,
    expNegRate_ofReal (by positivity)] at h2
  rwa [neg_div]

/-- **Rung 4 time-uniform log-wealth floor** (`cor:rung4`, `eq:unif-rung4`): for every `s > 0` and
`δ > 0`, with `P₁`-probability at least `1 - δ`, simultaneously for all `t : ℕ`,
`C_t - s * V_t / 2 - log(1 / δ) / s < log W_t`. -/
theorem rung4_time_uniform_bound {E : ℕ → Ω → ℝ≥0∞} {c σSq : ℕ → Ω → ℝ} {C V : ℕ → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hSG : IsSubGaussianHyp E c σSq ℱ P₁)
    (hC0 : C 0 = 0) (hV0 : V 0 = 0) (hV_nn : ∀ t, 0 ≤ V t)
    (hC : ∀ t, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω)
    (hV : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, σSq k ω ≤ V t)
    {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | ∀ t : ℕ,
      ((C t - s * V t / 2 - Real.log (1 / δ) / s : ℝ) : EReal) <
        ENNReal.log (wealth E t ω)} := by
  obtain ⟨_, hnn, _⟩ := isSubGaussianHyp_iff.mp hSG
  let Ψ : ℕ → ℝ → ℝ≥0∞ := fun t u ↦ rung4AggFn (V t) u
  have hagg : IsAggregate c ⊤ (rung4Majorant σSq) C Ψ P₁ := by
    refine isAggregate_iff.mpr ⟨hC0, fun u ↦ by simp [Ψ, rung4AggFn_def, hV0],
      fun t ↦ rung4AggFn_zero (V t), hC,
      fun t u _ _ ↦ sum_rung4Majorant_le (fun k _ ↦ hnn k) (hV t)⟩
  have hmaster := master_time_uniform_bound_of_combined_finite hE hE_lt hc
    (isMajorant_rung4 hSG) hagg.isCombinedAggregate hs ENNReal.ofReal_lt_top
    (fun t ↦ by simp [Ψ, rung4AggFn_def]) hδ0
  refine hmaster.trans_eq (congrArg P₁.real ?_)
  ext ω
  simp only [mem_ofPred_eq]
  refine forall_congr' fun t ↦ ?_
  have htoReal : (Ψ t s).toReal = V t * s ^ 2 / 2 := by
    dsimp [Ψ]; rw [rung4AggFn_def, ENNReal.toReal_ofReal (by have := hV_nn t; positivity)]
  have halg : C t - ((Ψ t s).toReal + Real.log (1 / δ)) / s =
      C t - s * V t / 2 - Real.log (1 / δ) / s := by
    rw [htoReal]; field_simp [hs.ne']; ring
  rw [halg]

/-- **Rung 4 homogeneous stopping-time bound** (`cor:rung4`, `eq:stop-rung4`): when `c_n ≥ c > 0`
and `σSq_n ≤ σSq` (`0 < σSq`), for `α ∈ (0, 1)` and `δ ∈ (0, 1)` with `ℓ = log (1 / α)`,
`1 - δ ≤ P₁(τ_α ≤ ⌈2 ℓ / c + 2 σSq / c^2 * log(1 / δ)⌉)`. -/
theorem rung4_homogeneous_stopping_time_bound {E : ℕ → Ω → ℝ≥0∞} {cSeq σSqSeq : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc_m : ∀ n, Measurable[ℱ n] (cSeq n)) (hSG : IsSubGaussianHyp E cSeq σSqSeq ℱ P₁)
    {c σSq α δ : ℝ} (hc : 0 < c) (hσ : 0 < σSq)
    (hc_ge : ∀ n, ∀ᵐ ω ∂P₁, c ≤ cSeq n ω)
    (hσ_le : ∀ n, ∀ᵐ ω ∂P₁, σSqSeq n ω ≤ σSq)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ℓ := Real.log (1 / α)
    1 - δ ≤ P₁.real {ω | rejectionTime E α ω ≤
      (Nat.ceil (2 * ℓ / c + 2 * σSq / c ^ 2 * Real.log (1 / δ)) : WithTop ℕ)} := by
  intro ℓ
  obtain ⟨_, hnn, _⟩ := isSubGaussianHyp_iff.mp hSG
  let C : ℕ → ℝ := fun t ↦ (t : ℝ) * c
  let Ψ : ℕ → ℝ → ℝ≥0∞ := fun t u ↦ rung4AggFn ((t : ℝ) * σSq) u
  have hC : ∀ t, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, cSeq k ω := fun t ↦ by
    have hall : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t, c ≤ cSeq k ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hc_ge k
    filter_upwards [hall] with ω hω
    simpa [C] using Finset.sum_le_sum hω
  have hV : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, σSqSeq k ω ≤ (t : ℝ) * σSq := fun t ↦ by
    have hall : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t, σSqSeq k ω ≤ σSq :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hσ_le k
    filter_upwards [hall] with ω hω
    simpa using Finset.sum_le_sum hω
  have hagg : IsAggregate cSeq ⊤ (rung4Majorant σSqSeq) C Ψ P₁ := by
    refine isAggregate_iff.mpr ⟨by simp [C], fun u ↦ by simp [Ψ, rung4AggFn_def],
      fun t ↦ rung4AggFn_zero _, hC,
      fun t u _ _ ↦ sum_rung4Majorant_le (fun k _ ↦ hnn k) (hV t)⟩
  let s : ℝ := c / σSq
  have hs_pos : 0 < s := div_pos hc hσ
  have hm := master_rejection_time_bound_of_combined hE hE_lt hc_m (isMajorant_rung4 hSG)
    hagg.isCombinedAggregate hα0 hs_pos ENNReal.ofReal_lt_top hδ0
  let Bnd : ℝ := 2 * ℓ / c + 2 * σSq / c ^ 2 * Real.log (1 / δ)
  let N : ℕ := Nat.ceil Bnd
  have hℓ_pos : 0 < ℓ := Real.log_pos ((one_lt_div hα0).mpr hα1)
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hBnd_pos : 0 < Bnd := by dsimp [Bnd]; positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hBnd_pos).ne'
  have hN_ge : Bnd ≤ (N : ℝ) := Nat.le_ceil Bnd
  have hhor : masterHorizon C Ψ α s δ ≤ (N : WithTop ℕ) := by
    refine masterHorizon_le hN1 ?_
    have hΨ_eq : (Ψ N s : EReal) = (((N : ℝ) * σSq * s ^ 2 / 2 : ℝ) : EReal) := by
      dsimp [Ψ]
      rw [rung4AggFn_def, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [hΨ_eq, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hlhs : s * Real.log (1 / α) + Real.log (1 / δ) =
        c ^ 2 / (2 * σSq) * Bnd := by
      dsimp [s, Bnd, ℓ]; field_simp [hc.ne', hσ.ne']
    have hrhs : s * C N - (N : ℝ) * σSq * s ^ 2 / 2 =
        c ^ 2 / (2 * σSq) * (N : ℝ) := by
      dsimp [s, C]; field_simp [hσ.ne']; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hN_ge (by positivity)
  refine hm.trans (measureReal_mono fun ω hω ↦ hω.trans hhor)

end RungFour

/-! ### Optimal pre-chosen tilt and the factor `2` in `eq:stop-rung4` (`rem:factor2`) -/

section FactorTwo

/-- Deterministic rejection-time objective `Θ(s) = (s ℓ + log(1 / δ)) / (s c - σSq s^2 / 2)`
(`rem:factor2`). -/
noncomputable def stoppingTimeObj (c σSq ℓ δ s : ℝ) : ℝ :=
  (s * ℓ + Real.log (1 / δ)) / (s * c - σSq * s ^ 2 / 2)

/-- Definitional unfolding of `stoppingTimeObj`. -/
theorem stoppingTimeObj_def (c σSq ℓ δ s : ℝ) :
    stoppingTimeObj c σSq ℓ δ s = (s * ℓ + Real.log (1 / δ)) / (s * c - σSq * s ^ 2 / 2) := by
  rfl

/-- Dimensionless optimal tilt `u* = (-B + √(B^2 + 2 A B)) / A` (`eq:thetamin`). -/
noncomputable def stoppingTimeOptU (A B : ℝ) : ℝ :=
  (-B + √(B ^ 2 + 2 * A * B)) / A

/-- Definitional unfolding of `stoppingTimeOptU`. -/
theorem stoppingTimeOptU_def (A B : ℝ) :
    stoppingTimeOptU A B = (-B + √(B ^ 2 + 2 * A * B)) / A := by
  rfl

/-- Optimal deterministic tilt `s* = c * u* / σSq` (`eq:thetamin`). -/
noncomputable def stoppingTimeOptTilt (c σSq ℓ δ : ℝ) : ℝ :=
  c * stoppingTimeOptU (ℓ / c) (σSq / c ^ 2 * Real.log (1 / δ)) / σSq

/-- Definitional unfolding of `stoppingTimeOptTilt`. -/
theorem stoppingTimeOptTilt_def (c σSq ℓ δ : ℝ) :
    stoppingTimeOptTilt c σSq ℓ δ =
      c * stoppingTimeOptU (ℓ / c) (σSq / c ^ 2 * Real.log (1 / δ)) / σSq := by
  rfl

/-- **Exact minimization of `Θ(s)` and `ℓ / c` asymptotics** (`rem:factor2`, `eq:thetamin`):
for `c > 0`, `σSq > 0`, `ℓ > 0`, `δ ∈ (0, 1)`, with `A = ℓ / c`,
`B = σSq / c^2 * log (1 / δ)`, `u* = stoppingTimeOptU A B`, and `s* = stoppingTimeOptTilt`,
`u* ∈ (0, 2)`, `s* ∈ (0, 2 c / σSq)`,
`Θ(s*) = (A + B / u*) / (1 - u* / 2) = A + √(2 A B + B^2) + B`,
and `Θ(s*) ≤ Θ(s)` for every `s ∈ (0, 2 c / σSq)`. -/
theorem stoppingTimeObj_min_and_asymptotic {c σSq ℓ δ : ℝ}
    (hc : 0 < c) (hσ : 0 < σSq) (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let A := ℓ / c
    let B := σSq / c ^ 2 * Real.log (1 / δ)
    let uStar := stoppingTimeOptU A B
    let sStar := stoppingTimeOptTilt c σSq ℓ δ
    0 < uStar ∧ uStar < 2 ∧
      0 < sStar ∧ sStar < 2 * c / σSq ∧
      stoppingTimeObj c σSq ℓ δ sStar = (A + B / uStar) / (1 - uStar / 2) ∧
      (A + B / uStar) / (1 - uStar / 2) = A + √(2 * A * B + B ^ 2) + B ∧
      ∀ s : ℝ, 0 < s → s < 2 * c / σSq →
        stoppingTimeObj c σSq ℓ δ sStar ≤ stoppingTimeObj c σSq ℓ δ s := by
  intro A B uStar sStar
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hA : 0 < A := div_pos hℓ hc
  have hB : 0 < B := by dsimp [B]; positivity
  set R : ℝ := √(B ^ 2 + 2 * A * B)
  have hR_sq : R ^ 2 = B ^ 2 + 2 * A * B := Real.sq_sqrt (by positivity)
  have hR_gt_B : B < R := by
    have h1 : √(B ^ 2) < R := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    rwa [Real.sqrt_sq hB.le] at h1
  have hR_lt : R < B + 2 * A := by
    have h1 : R < √((B + 2 * A) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    rwa [Real.sqrt_sq (by positivity)] at h1
  have huA : A * uStar = R - B := by
    dsimp [uStar, stoppingTimeOptU]; rw [mul_div_cancel₀ _ hA.ne']; ring
  have hu_pos : 0 < uStar := by
    dsimp [uStar, stoppingTimeOptU]; exact div_pos (by linarith) hA
  have hu_lt : uStar < 2 := by
    dsimp [uStar, stoppingTimeOptU]; rw [div_lt_iff₀ hA]; linarith
  have hu_quad : A * uStar ^ 2 + 2 * B * uStar - 2 * B = 0 := by
    have hsq : (A * uStar) ^ 2 = (R - B) ^ 2 := congrArg (· ^ 2) huA
    nlinarith [hR_sq, huA, hsq]
  have hs_eq : sStar = c * uStar / σSq := rfl
  have hs_pos : 0 < sStar := by rw [hs_eq]; positivity
  have hs_lt : sStar < 2 * c / σSq := by
    rw [hs_eq, div_lt_div_iff_of_pos_right hσ]; nlinarith
  have hobj_u : ∀ u : ℝ, 0 < u → u < 2 →
      stoppingTimeObj c σSq ℓ δ (c * u / σSq) = (A + B / u) / (1 - u / 2) := by
    intro u hu0 hu2
    rw [stoppingTimeObj_def]
    have hden1 : c * u / σSq * c - σSq * (c * u / σSq) ^ 2 / 2 =
        c ^ 2 / σSq * u * (1 - u / 2) := by field_simp [hσ.ne']
    have hnum1 : c * u / σSq * ℓ + Real.log (1 / δ) =
        c ^ 2 / σSq * u * (A + B / u) := by
      dsimp [A, B]; field_simp [hc.ne', hσ.ne', hu0.ne']
    rw [hnum1, hden1, mul_div_mul_left _ _ (by positivity)]
  have hval1 : stoppingTimeObj c σSq ℓ δ sStar = (A + B / uStar) / (1 - uStar / 2) :=
    hobj_u uStar hu_pos hu_lt
  have hval2 : (A + B / uStar) / (1 - uStar / 2) = A + √(2 * A * B + B ^ 2) + B := by
    rw [show √(2 * A * B + B ^ 2) = R by congr 1; ring, div_eq_iff (by linarith)]
    field_simp [hu_pos.ne']
    nlinarith [hu_quad, huA]
  refine ⟨hu_pos, hu_lt, hs_pos, hs_lt, hval1, hval2, fun s hs0 hs2 ↦ ?_⟩
  let u : ℝ := σSq * s / c
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu2 : u < 2 := by
    dsimp [u]; rw [div_lt_iff₀ hc]; have := (lt_div_iff₀ hσ).mp hs2; linarith
  have hs_u : c * u / σSq = s := by dsimp [u]; field_simp [hc.ne', hσ.ne']
  rw [← hs_u, hobj_u u hu0 hu2, hval1, hval2, show √(2 * A * B + B ^ 2) = R by congr 1; ring]
  have h1u_pos : 0 < 1 - u / 2 := by linarith
  have hrew : (A + B / u) / (1 - u / 2) - (A + R + B) =
      ((A + R + B) * u - (R + B)) ^ 2 / ((2 * (A + R + B) * u) * (1 - u / 2)) := by
    rw [div_sub' h1u_pos.ne', div_eq_div_iff h1u_pos.ne' (by positivity)]
    have hcalc : (A + B / u - (1 - u / 2) * (A + R + B)) * ((2 * (A + R + B) * u) * (1 - u / 2)) =
        ((A * u + (B / u) * u - (1 - u / 2) * (A + R + B) * u) * (2 * (A + R + B))) *
          (1 - u / 2) := by ring
    rw [hcalc, div_mul_cancel₀ _ hu0.ne']
    have hpoly : ((A + R + B) * u - (R + B)) ^ 2 -
        (A * u + B - (1 - u / 2) * (A + R + B) * u) * (2 * (A + R + B)) =
        R ^ 2 - (B ^ 2 + 2 * A * B) := by ring
    have hzero : ((A + R + B) * u - (R + B)) ^ 2 -
        (A * u + B - (1 - u / 2) * (A + R + B) * u) * (2 * (A + R + B)) = 0 := by
      rw [hpoly, hR_sq, sub_self]
    have heq0 : ((A + R + B) * u - (R + B)) ^ 2 =
        (A * u + B - (1 - u / 2) * (A + R + B) * u) * (2 * (A + R + B)) := sub_eq_zero.mp hzero
    rw [← heq0]
  linarith [show 0 ≤ ((A + R + B) * u - (R + B)) ^ 2 / ((2 * (A + R + B) * u) * (1 - u / 2)) by
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) h1u_pos.le)]

end FactorTwo

end Papers.arxiv_2609_27766
