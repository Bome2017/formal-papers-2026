module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.TimeSeries.MixingMoments

import PaperLib.Probability.Concentration.Bennett
import Papers.arxiv_2610_15974.RioCoupling
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Rio's Exponential Concentration Inequality for Strongly Mixing Binary Sequences

This module proves Rio's non-asymptotic exponential concentration inequality for normalized
partial sums of `{0, 1}`-valued strongly ($\alpha$-) mixing sequences unconditionally under standard
Lean axioms, establishing both the 1-indexed formulation over `Finset.Icc 1 n` and its
0-indexed companion over `Finset.range K`.

The proof proceeds in three self-contained stages:
1. A logarithmic lower bound `(u / 2) * log (1 + u) ≤ bennettRate u` for `0 ≤ u` and a
   variance-upper-bound two-sided Bennett concentration inequality for mutually independent
   centered bounded random variables.
2. A discrete Rio quantile coupling for finite sequences of bounded `ℕ`-valued random variables on
   an arbitrary probability space `(Ω, μ)`, constructed explicitly by augmenting `Ω` with
   independent uniform randomizers on `[0, 1]` and conditioning on prefix block $\sigma$-algebras.
3. Consecutive length-`q` block partitioning of `{1, …, n}`, even/odd block splitting with lag gap
   `q + 1`, and union-Markov combination at threshold `λ = (2 / 7) * δ * n`.

## Main declarations

- `Papers.«arxiv-2610.15974».measureReal_abs_avg_binary_sub_ge_le_rio`: 1-indexed Rio exponential
  tail
  bound for `{0, 1}`-valued processes over `Finset.Icc 1 n`.
- `Papers.«arxiv-2610.15974».measureReal_abs_avg_binary_range_sub_ge_le_rio`: 0-indexed Rio
  exponential
  tail bound for `{0, 1}`-valued processes over `Finset.range K`.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`, Section 2):
- `\label{lem:Rio61}`: `Papers.«arxiv-2610.15974».measureReal_abs_avg_binary_sub_ge_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_abs_avg_binary_range_sub_ge_le_rio`.

-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section BennettVarianceUpperBound

private lemma half_mul_log_one_add_le_bennettRate {u : ℝ} (hu : 0 ≤ u) :
    (u / 2) * Real.log (1 + u) ≤ bennettRate u := by
  let F : ℝ → ℝ := fun x ↦ bennettRate x - (x / 2) * Real.log (1 + x)
  have hF_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt F ((1 / 2 : ℝ) * (Real.log (1 + x) - x / (1 + x))) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := h1.log h1x.ne'
    have hrate : HasDerivAt bennettRate (Real.log (1 + x)) x := by
      have hsub := (h1.mul hlog).sub (hasDerivAt_id x)
      have hfn : bennettRate = fun y : ℝ ↦ (1 + y) * Real.log (1 + y) - y := funext bennettRate_def
      have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 = Real.log (1 + x) := by
        field_simp [h1x.ne']; ring
      rwa [hfn, ← hval]
    have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have hval : Real.log (1 + x) - ((1 / 2 : ℝ) * Real.log (1 + x) + (x / 2) * (1 / (1 + x))) =
        (1 / 2 : ℝ) * (Real.log (1 + x) - x / (1 + x)) := by ring
    exact hval ▸ hrate.sub (hhalf.mul hlog)
  have hF_mono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x (hx : 0 ≤ x) ↦ (hF_deriv x hx).continuousAt.continuousWithinAt)
      (by rw [interior_Ici]
          exact fun x (hx : 0 < x) ↦ (hF_deriv x hx.le).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro x (hx : 0 < x); rw [(hF_deriv x hx.le).deriv]
    have h1x : 0 < 1 + x := by linarith
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    rw [Real.log_inv] at hlog_inv
    have hfrac : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
    linarith
  have hF_zero : F 0 = 0 := by dsimp only [F]; rw [bennettRate_zero]; simp
  have hnn := hF_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  rw [hF_zero] at hnn; dsimp only [F] at hnn; linarith

private lemma measureReal_sum_ge_le_exp_of_variance_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ι → Ω → ℝ} (h_indep : iIndepFun U P)
    {s : Finset ι} {b V ε : ℝ} (hU : ∀ i ∈ s, MemLp (U i) 2 P)
    (hmean : ∀ i ∈ s, P[U i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, U i ω ≤ b)
    (hb_pos : 0 < b) (hV_pos : 0 < V) (hvar : ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂P ≤ V) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ i ∈ s, U i ω} ≤
      Real.exp (-(ε / (2 * b)) * Real.log (1 + b * ε / V)) := by
  set u : ℝ := b * ε / V
  have hu : 0 ≤ u := by positivity
  set t : ℝ := Real.log (1 + u) / b
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) hb_pos.le
  have hS_le : ∀ᵐ ω ∂P, ∑ i ∈ s, U i ω ≤ s.card * b := by
    filter_upwards [(Filter.eventually_all_finset s).2 hb] with ω hω
    simpa using Finset.sum_le_card_nsmul s (fun i ↦ U i ω) b hω
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, U i ω) P :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hU i hi).aestronglyMeasurable.aemeasurable
  have hvar_phi : ((∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂P) / b ^ 2) * bennettPhi (t * b) ≤
      (V / b ^ 2) * bennettPhi (t * b) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hvar (sq_nonneg b))
      (bennettPhi_nonneg (t * b))
  have hrate_step : -(V / b ^ 2) * bennettRate u ≤ -(ε / (2 * b)) * Real.log (1 + u) := by
    have hlow := mul_le_mul_of_nonneg_left (half_mul_log_one_add_le_bennettRate hu)
      (by positivity : 0 ≤ V / b ^ 2)
    have halg : (V / b ^ 2) * ((u / 2) * Real.log (1 + u)) = (ε / (2 * b)) * Real.log (1 + u) := by
      dsimp only [u]; field_simp [hb_pos.ne', hV_pos.ne']
    linarith
  calc P.real {ω | ε ≤ ∑ i ∈ s, U i ω}
      ≤ Real.exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ s, U i ω) P t :=
        measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)
    _ ≤ Real.exp (-t * ε) * Real.exp ((V / b ^ 2) * bennettPhi (t * b)) := by
        gcongr; exact (h_indep.mgf_sum_le_exp_bennettPhi hU hmean hb hb_pos ht).trans
          (Real.exp_le_exp.mpr hvar_phi)
    _ = Real.exp (-(V / b ^ 2) * bennettRate u) := by
        rw [← Real.exp_add]; congr 1
        have htb : t * b = Real.log (1 + u) := div_mul_cancel₀ _ hb_pos.ne'
        have hte : t * ε = (V / b ^ 2) * (Real.log (1 + u) * u) := by
          dsimp only [t, u]; field_simp [hb_pos.ne', hV_pos.ne']
        have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
        rw [htb, neg_mul, hte, ← hdual]; ring
    _ ≤ Real.exp (-(ε / (2 * b)) * Real.log (1 + u)) := Real.exp_le_exp.mpr hrate_step

private lemma measureReal_abs_sum_ge_le_two_mul_exp_of_variance_le {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : ι → Ω → ℝ}
    (h_indep : iIndepFun U P) {s : Finset ι} {b V ε : ℝ}
    (hU : ∀ i ∈ s, Measurable (U i)) (hmean : ∀ i ∈ s, P[U i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, |U i ω| ≤ b) (hb_pos : 0 < b) (hV_pos : 0 < V)
    (hvar : ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂P ≤ V) (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ i ∈ s, U i ω|} ≤
      2 * Real.exp (-(ε / (2 * b)) * Real.log (1 + b * ε / V)) := by
  have hL2 : ∀ i ∈ s, MemLp (U i) 2 P := fun i hi ↦
    MemLp.of_bound (hU i hi).aestronglyMeasurable b (by simpa using hb i hi)
  have h1 := measureReal_sum_ge_le_exp_of_variance_le h_indep hL2 hmean
    (fun i hi ↦ (hb i hi).mono fun _ hω ↦ (le_abs_self _).trans hω) hb_pos hV_pos hvar hε
  have hneg_indep : iIndepFun (fun i ω ↦ -U i ω) P :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have h2 := measureReal_sum_ge_le_exp_of_variance_le hneg_indep
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    (fun i hi ↦ (hb i hi).mono fun _ hω ↦ (neg_le_abs _).trans hω)
    hb_pos hV_pos (by simpa only [neg_sq] using hvar) hε
  simp only [Finset.sum_neg_distrib] at h2
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add h1 h2).trans_eq (by ring))

end BennettVarianceUpperBound

section ParityBlockRio

private lemma rio_block_sum_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ} {W : Fin s → Ω → ℕ} {m : Fin s → ℕ}
    (hW_meas : ∀ j, Measurable (W j)) (hW_le : ∀ j ω, W j ω ≤ m j)
    {b V ε η α : ℝ} (hb_pos : 0 < b) (hV_pos : 0 < V) (hε : 0 ≤ ε) (hη : 0 < η)
    (hm_le : ∀ j, (m j : ℝ) ≤ b) (hvar_le : ∑ j : Fin s, (m j : ℝ) ^ 2 ≤ V)
    (hα_le : ∀ j, alphaMixing (pastBlockSigma W j)
      (MeasurableSpace.comap (W j) inferInstance) μ ≤ α) :
    μ.real {ω | ε + η ≤ |∑ j : Fin s, ((W j ω : ℝ) - ∫ ω', (W j ω' : ℝ) ∂μ)|} ≤
      2 * Real.exp (-(ε / (2 * b)) * Real.log (1 + b * ε / V)) +
        (2 * (∑ j : Fin s, (m j : ℝ)) / η) * α := by
  let cMean : Fin s → ℝ := fun j ↦ ∫ ω, (W j ω : ℝ) ∂μ
  let U : Fin s → RioProd Ω s → ℝ := fun j p ↦ rioCoupled μ W m j p - cMean j
  have hW_int : ∀ j, Integrable (fun ω ↦ (W j ω : ℝ)) μ := fun j ↦
    Integrable.of_bound (measurable_from_top.comp (hW_meas j)).aestronglyMeasurable (m j : ℝ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (hW_le j ω))
  have hcMean_le : ∀ j, 0 ≤ cMean j ∧ cMean j ≤ (m j : ℝ) := fun j ↦
    ⟨integral_nonneg fun ω ↦ Nat.cast_nonneg (W j ω),
     (integral_mono (hW_int j) (integrable_const (m j : ℝ))
       fun ω ↦ Nat.cast_le.mpr (hW_le j ω)).trans_eq (by simp)⟩
  have hU_indep : iIndepFun U (rioProdMeasure μ s) :=
    ((iIndepFun_rioRank hW_meas hW_le).comp
      (fun j v ↦ ∑ k ∈ Finset.range (m j), if μ.real {ω | W j ω ≤ k} < v then (1 : ℝ) else 0)
      (fun j ↦ measurable_rioCoupled_fn μ W m j)).comp
      (fun j x ↦ x - cMean j) (fun _ ↦ measurable_id.sub measurable_const)
  have hU_meas : ∀ j, Measurable (U j) := fun j ↦
    (measurable_rioCoupled μ hW_meas hW_le j).sub measurable_const
  have hU_abs_mj : ∀ j p, |U j p| ≤ (m j : ℝ) := fun j p ↦ by
    have ⟨h1, h2⟩ := rioCoupled_bounds μ W m j p
    have ⟨h3, h4⟩ := hcMean_le j
    rw [abs_le]; constructor <;> dsimp only [U] <;> linarith
  have hU_mean : ∀ j, (rioProdMeasure μ s)[U j] = 0 := fun j ↦ by
    have hrc_int : Integrable (rioCoupled μ W m j) (rioProdMeasure μ s) :=
      Integrable.of_bound (measurable_rioCoupled μ hW_meas hW_le j).aestronglyMeasurable
        (m j : ℝ) (Eventually.of_forall fun p ↦ by
          have ⟨h1, h2⟩ := rioCoupled_bounds μ W m j p
          rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2)
    dsimp only [U]
    rw [integral_sub hrc_int (integrable_const (cMean j)), integral_rioCoupled_eq hW_meas hW_le j,
      integral_const, probReal_univ, one_smul, sub_self]
  have hU_var : ∑ j : Fin s, ∫ p, U j p ^ 2 ∂(rioProdMeasure μ s) ≤ V := by
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hvar_le
    have hsq_int : Integrable (fun p ↦ U j p ^ 2) (rioProdMeasure μ s) :=
      Integrable.of_bound ((hU_meas j).pow_const 2).aestronglyMeasurable ((m j : ℝ) ^ 2)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hU_abs_mj j p) 2)
    exact (integral_mono hsq_int (integrable_const _) fun p ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_abs_mj j p) 2).trans_eq (by simp)
  have hbennett := measureReal_abs_sum_ge_le_two_mul_exp_of_variance_le hU_indep
    (s := Finset.univ) (fun j _ ↦ hU_meas j) (fun j _ ↦ hU_mean j)
    (fun j _ ↦ Eventually.of_forall fun p ↦ (hU_abs_mj j p).trans (hm_le j))
    hb_pos hV_pos hU_var hε
  let E : RioProd Ω s → ℝ := fun p ↦ ∑ j : Fin s, |(W j p.1 : ℝ) - rioCoupled μ W m j p|
  have hE_int : Integrable E (rioProdMeasure μ s) :=
    integrable_finsetSum _ fun j _ ↦ integrable_abs_sub_rioCoupled hW_meas hW_le j
  have hE_mean : ∫ p, E p ∂(rioProdMeasure μ s) ≤ 2 * (∑ j : Fin s, (m j : ℝ)) * α := by
    calc ∫ p, E p ∂(rioProdMeasure μ s)
        = ∑ j : Fin s, ∫ p, |(W j p.1 : ℝ) - rioCoupled μ W m j p| ∂(rioProdMeasure μ s) :=
            integral_finsetSum _ fun j _ ↦ integrable_abs_sub_rioCoupled hW_meas hW_le j
      _ ≤ ∑ j : Fin s, 2 * (m j : ℝ) * α :=
            Finset.sum_le_sum fun j _ ↦ (integral_abs_sub_rioCoupled_le hW_meas hW_le j).trans
              (mul_le_mul_of_nonneg_left (hα_le j) (by positivity))
      _ = 2 * (∑ j : Fin s, (m j : ℝ)) * α := by
            rw [Finset.mul_sum, Finset.sum_mul]
  have hmarkov : (rioProdMeasure μ s).real {p | η ≤ E p} ≤
      (2 * (∑ j : Fin s, (m j : ℝ)) / η) * α := by
    have h2 : η * (rioProdMeasure μ s).real {p | η ≤ E p} ≤ ∫ p, E p ∂(rioProdMeasure μ s) := by
      simpa only [measureReal_def] using mul_meas_ge_le_integral_of_nonneg (μ := rioProdMeasure μ s)
        (Eventually.of_forall fun p ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hE_int η
    calc (rioProdMeasure μ s).real {p | η ≤ E p}
        ≤ (∫ p, E p ∂(rioProdMeasure μ s)) / η := (le_div_iff₀' hη).mpr h2
      _ ≤ (2 * (∑ j : Fin s, (m j : ℝ)) * α) / η := div_le_div_of_nonneg_right hE_mean hη.le
      _ = (2 * (∑ j : Fin s, (m j : ℝ)) / η) * α := by ring
  have hlift : μ.real {ω | ε + η ≤ |∑ j : Fin s, ((W j ω : ℝ) - cMean j)|} =
      (rioProdMeasure μ s).real
        {p : RioProd Ω s | ε + η ≤ |∑ j : Fin s, ((W j p.1 : ℝ) - cMean j)|} := by
    rw [show {p : RioProd Ω s | ε + η ≤ |∑ j : Fin s, ((W j p.1 : ℝ) - cMean j)|} =
        {ω | ε + η ≤ |∑ j : Fin s, ((W j ω : ℝ) - cMean j)|} ×ˢ univ by ext p; simp,
      measureReal_def, measureReal_def, rioProdMeasure_def, Measure.prod_prod, measure_univ,
      mul_one]
  have hsub : {p : RioProd Ω s | ε + η ≤ |∑ j : Fin s, ((W j p.1 : ℝ) - cMean j)|} ⊆
      {p | ε ≤ |∑ j : Fin s, U j p|} ∪ {p | η ≤ E p} := by
    intro p hp
    have hp' : ε + η ≤ |∑ j : Fin s, ((W j p.1 : ℝ) - cMean j)| := hp
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hdecomp : (∑ j : Fin s, ((W j p.1 : ℝ) - cMean j)) =
        (∑ j : Fin s, U j p) + ∑ j : Fin s, ((W j p.1 : ℝ) - rioCoupled μ W m j p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [U]; ring
    have htri : |∑ j : Fin s, ((W j p.1 : ℝ) - cMean j)| ≤ |∑ j : Fin s, U j p| + E p :=
      hdecomp ▸ (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    linarith [hnot.1, hnot.2]
  exact hlift.trans_le ((measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hbennett hmarkov)))

private noncomputable def binaryToNat (x : ℝ) : ℕ := by
  classical
  exact if x = 1 then 1 else 0

private lemma measurable_binaryToNat : Measurable binaryToNat := by
  classical
  unfold binaryToNat
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private def parityBlock (n q parity j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k ↦ (2 * j + parity) * q < k ∧ k ≤ (2 * j + parity + 1) * q)

private lemma parityBlock_card_le (n q parity j : ℕ) : (parityBlock n q parity j).card ≤ q := by
  have hsub : parityBlock n q parity j ⊆
      Finset.Ioc ((2 * j + parity) * q) ((2 * j + parity + 1) * q) := fun k hk ↦ by
    simp only [parityBlock, Finset.mem_filter, Finset.mem_Ioc] at hk ⊢; exact hk.2
  exact (Finset.card_le_card hsub).trans_eq
    ((Nat.card_Ioc _ _).trans (by rw [add_mul, one_mul, Nat.add_sub_cancel_left]))

private lemma parityBlock_disjoint (n q parity : ℕ) :
    Pairwise fun i j : ℕ ↦ Disjoint (parityBlock n q parity i) (parityBlock n q parity j) := by
  intro i j hij; rw [Finset.disjoint_left]; intro k hki hkj
  simp only [parityBlock, Finset.mem_filter] at hki hkj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := Nat.mul_le_mul_right q (show 2 * i + parity + 1 ≤ 2 * j + parity by omega); omega
  · have := Nat.mul_le_mul_right q (show 2 * j + parity + 1 ≤ 2 * i + parity by omega); omega

private lemma parityBlock_even_odd_disjoint (n q i j : ℕ) :
    Disjoint (parityBlock n q 0 i) (parityBlock n q 1 j) := by
  rw [Finset.disjoint_left]; intro k hki hkj
  simp only [parityBlock, Finset.mem_filter] at hki hkj
  by_cases hij : i ≤ j
  · have := Nat.mul_le_mul_right q (show 2 * i + 0 + 1 ≤ 2 * j + 1 by omega); omega
  · have := Nat.mul_le_mul_right q (show 2 * j + 1 + 1 ≤ 2 * i + 0 by omega); omega

private lemma parityBlock_biUnion_eq_Icc {n q : ℕ} (hq : 0 < q) :
    let r := (n + q - 1) / q
    (Finset.univ.biUnion fun j : Fin ((r + 1) / 2) ↦ parityBlock n q 0 j.1) ∪
      (Finset.univ.biUnion fun j : Fin (r / 2) ↦ parityBlock n q 1 j.1) = Finset.Icc 1 n := by
  intro r; ext k
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, parityBlock,
    Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ by rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> exact h1, fun hk ↦ ?_⟩
  let b := (k - 1) / q
  have hb_mul : b * q < k ∧ k ≤ (b + 1) * q := by
    have := Nat.div_add_mod (k - 1) q; have := Nat.mod_lt (k - 1) hq
    have : b * q ≤ k - 1 := by dsimp only [b]; rw [mul_comm]; omega
    have : k - 1 < (b + 1) * q := by dsimp only [b]; rw [add_mul, one_mul, mul_comm]; omega
    omega
  have hb_lt_r : b < r := by
    dsimp only [b, r]
    have hdiv_le := Nat.div_le_div_right (c := q) (show (k - 1) + q ≤ n + q - 1 by omega)
    rw [Nat.add_div_right _ hq] at hdiv_le; omega
  by_cases heven : b % 2 = 0
  · exact Or.inl ⟨⟨b / 2, by omega⟩, hk, by simpa [show 2 * (b / 2) + 0 = b by omega] using hb_mul⟩
  · exact Or.inr ⟨⟨b / 2, by omega⟩, hk, by simpa [show 2 * (b / 2) + 1 = b by omega] using hb_mul⟩

private lemma alphaMixing_parityBlock_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {n q parity s : ℕ} (j : Fin s) :
    let W : Fin s → Ω → ℕ :=
      fun i ω ↦ ∑ k ∈ parityBlock n q parity i.1, binaryToNat (Z k ω)
    alphaMixing (pastBlockSigma W j) (MeasurableSpace.comap (W j) inferInstance) μ ≤
      natProcessAlphaMixing Z μ (q + 1) := by
  intro W
  rcases eq_or_ne j.1 0 with hj0 | hj_ne
  · have hbot : pastBlockSigma W j = ⊥ :=
      le_antisymm (iSup₂_le fun i hi ↦ by exfalso; have : i.1 < j.1 := hi; omega) bot_le
    rw [hbot, alphaMixing_bot_left]; exact natProcessAlphaMixing_nonneg Z μ (q + 1)
  · let t : ℕ := (2 * (j.1 - 1) + parity + 1) * q
    have hpast_le : pastBlockSigma W j ≤ natPastSigma Z t := by
      refine iSup₂_le fun i hi ↦ ?_
      have hi_le : i.1 ≤ j.1 - 1 := by have : i.1 < j.1 := hi; omega
      exact (Finset.measurable_fun_sum _ fun k hk ↦
        measurable_binaryToNat.comp (measurable_natPastSigma_of_le Z (by
          simp only [parityBlock, Finset.mem_filter] at hk
          exact hk.2.2.trans (Nat.mul_le_mul_right q (by omega))))).comap_le
    have hfut_le : MeasurableSpace.comap (W j) inferInstance ≤
        natFutureSigma Z (t + (q + 1)) := by
      refine (Finset.measurable_fun_sum _ fun k hk ↦
        measurable_binaryToNat.comp (measurable_natFutureSigma_of_le Z ?_)).comap_le
      simp only [parityBlock, Finset.mem_filter] at hk
      have h1 : t + q = (2 * j.1 + parity) * q := by
        dsimp only [t]
        have h2 : 2 * (j.1 - 1) + parity + 1 + 1 = 2 * j.1 + parity := by omega
        calc (2 * (j.1 - 1) + parity + 1) * q + q
            = (2 * (j.1 - 1) + parity + 1 + 1) * q := by ring
          _ = (2 * j.1 + parity) * q := by rw [h2]
      omega
    exact (alphaMixing_mono hpast_le hfut_le).trans
      (alphaMixing_natPastSigma_natFutureSigma_le Z μ t (q + 1))

private lemma parityBlock_half_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_bin : ∀ k ω, Z k ω = 0 ∨ Z k ω = 1) {q n parity s : ℕ}
    (hq : 0 < q) (hs_le : s ≤ (n + q - 1) / q) {lam : ℝ} (hlam_pos : 0 < lam) :
    μ.real {ω | lam + (3 / 4 : ℝ) * lam ≤
        |∑ k ∈ Finset.univ.biUnion (fun j : Fin s ↦ parityBlock n q parity j.1),
          (Z k ω - ∫ ω', Z k ω' ∂μ)|} ≤
      2 * Real.exp (-(lam / (2 * (q : ℝ))) * Real.log (1 + lam / ((n : ℝ) + (q : ℝ)))) +
        (2 * (∑ j : Fin s, ((parityBlock n q parity j.1).card : ℝ)) / ((3 / 4 : ℝ) * lam)) *
          natProcessAlphaMixing Z μ (q + 1) := by
  let W : Fin s → Ω → ℕ := fun j ω ↦ ∑ k ∈ parityBlock n q parity j.1, binaryToNat (Z k ω)
  let m : Fin s → ℕ := fun j ↦ (parityBlock n q parity j.1).card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set V : ℝ := (q : ℝ) * ((n : ℝ) + (q : ℝ))
  have hV_pos : 0 < V := by positivity
  have hrq_le : (((n + q - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ (n : ℝ) + (q : ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (n + q - 1) q).trans (Nat.sub_le _ _)
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦
    Finset.measurable_fun_sum _ fun k _ ↦ measurable_binaryToNat.comp (hZ_meas k)
  have hW_le : ∀ j ω, W j ω ≤ m j := fun j ω ↦
    (Finset.sum_le_sum (g := fun _ ↦ 1) fun k _ ↦ by
      classical
      unfold binaryToNat; split_ifs <;> omega).trans_eq (by simp [m])
  have hm_le : ∀ j, (m j : ℝ) ≤ (q : ℝ) := fun j ↦
    Nat.cast_le.mpr (parityBlock_card_le n q parity j.1)
  have hvar : ∑ j : Fin s, (m j : ℝ) ^ 2 ≤ V := by
    calc ∑ j : Fin s, (m j : ℝ) ^ 2
        ≤ ∑ _j : Fin s, (q : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hm_le j) 2
      _ = (s : ℝ) * (q : ℝ) ^ 2 := by simp
      _ ≤ (((n + q - 1) / q : ℕ) : ℝ) * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs_le) (sq_nonneg _)
      _ = (((n + q - 1) / q : ℕ) : ℝ) * (q : ℝ) * (q : ℝ) := by ring
      _ ≤ ((n : ℝ) + (q : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right hrq_le hq_pos.le
      _ = V := by dsimp only [V]; ring
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦
    Integrable.of_bound (hZ_meas k).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; rcases hZ_bin k ω with h | h <;> simp [h])
  have hW_cast : ∀ j ω, (W j ω : ℝ) = ∑ k ∈ parityBlock n q parity j.1, Z k ω := fun j ω ↦ by
    dsimp only [W]; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      classical
      rcases hZ_bin k ω with h | h <;> simp [binaryToNat, h]
  have hU_eq : ∀ ω, (∑ j : Fin s, ((W j ω : ℝ) - ∫ ω', (W j ω' : ℝ) ∂μ)) =
      ∑ k ∈ Finset.univ.biUnion (fun j : Fin s ↦ parityBlock n q parity j.1),
        (Z k ω - ∫ ω', Z k ω' ∂μ) := fun ω ↦ by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hW_cast j ω, integral_congr_ae (Eventually.of_forall fun ω' ↦ hW_cast j ω'),
        integral_finsetSum _ fun k _ ↦ hZ_int k, Finset.sum_sub_distrib]
    · intro i _ j _ hij; exact parityBlock_disjoint n q parity (Fin.val_ne_of_ne hij)
  have hratio : (q : ℝ) * lam / V = lam / ((n : ℝ) + (q : ℝ)) := by
    dsimp only [V]; have hnq : (n : ℝ) + (q : ℝ) ≠ 0 := by positivity
    field_simp [hq_pos.ne', hnq]
  have hconc := rio_block_sum_concentration (μ := μ) hW_meas hW_le hq_pos hV_pos hlam_pos.le
    (by positivity : 0 < (3 / 4 : ℝ) * lam) hm_le hvar (fun j ↦ alphaMixing_parityBlock_le j)
  rw [hratio] at hconc
  convert hconc using 2
  ext ω; simp only [Set.mem_ofPred_eq, hU_eq ω]

/-- **Rio's exponential concentration inequality for `{0, 1}`-valued strongly mixing sequences**
(1-indexed form over `Finset.Icc 1 n`): for measurable `{0, 1}`-valued random variables
`(Z k)_{k : ℕ}` on a probability space `(Ω, μ)`, integers `1 < q < n`, and
`δ ≥ 7 * q / (2 * n)`, the deviation probability of the centered sample average over
`{1, …, n}` satisfies
`μ.real {ω | δ ≤ (1 / n) * |∑ k ∈ Icc 1 n, (Z k ω - ∫ Z k)|} ≤
  4 * exp (-(δ * n) / (7 * q) * log (1 + (2 / 7) * δ * n / (n + q))) +
    (28 / δ) * natProcessAlphaMixing Z μ (q + 1)`. -/
theorem measureReal_abs_avg_binary_sub_ge_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_bin : ∀ k ω, Z k ω = 0 ∨ Z k ω = 1)
    {q n : ℕ} (hq1 : 1 < q) (hqn : q < n) {δ : ℝ} (hδ : 7 * (q : ℝ) / (2 * (n : ℝ)) ≤ δ) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) *
        |∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ)|} ≤
      4 * Real.exp (-(δ * (n : ℝ)) / (7 * (q : ℝ)) *
        Real.log (1 + (2 / 7 : ℝ) * δ * (n : ℝ) / ((n : ℝ) + (q : ℝ)))) +
        (28 / δ) * natProcessAlphaMixing Z μ (q + 1) := by
  have hq_pos_nat : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set lam : ℝ := (2 / 7 : ℝ) * δ * (n : ℝ)
  have hlam_pos : 0 < lam := by positivity
  let r : ℕ := (n + q - 1) / q
  have hr_pos : 1 ≤ r := (Nat.le_div_iff_mul_le hq_pos_nat).mpr (by omega)
  let s0 : ℕ := (r + 1) / 2; let s1 : ℕ := r / 2
  have hs0_le : s0 ≤ r := by dsimp only [s0]; omega
  have hs1_le : s1 ≤ r := by dsimp only [s1]; omega
  let S0 : Finset ℕ := Finset.univ.biUnion fun j : Fin s0 ↦ parityBlock n q 0 j.1
  let S1 : Finset ℕ := Finset.univ.biUnion fun j : Fin s1 ↦ parityBlock n q 1 j.1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_biUnion_left]; intro i _
    rw [Finset.disjoint_biUnion_right]; intro j _
    exact parityBlock_even_odd_disjoint n q i.1 j.1
  have hunion : S0 ∪ S1 = Finset.Icc 1 n := parityBlock_biUnion_eq_Icc (n := n) hq_pos_nat
  have hcard_sum : (∑ j : Fin s0, ((parityBlock n q 0 j.1).card : ℝ)) +
      ∑ j : Fin s1, ((parityBlock n q 1 j.1).card : ℝ) = (n : ℝ) := by
    have hnat : (∑ j : Fin s0, (parityBlock n q 0 j.1).card) +
        ∑ j : Fin s1, (parityBlock n q 1 j.1).card = n := by
      rw [← Finset.card_biUnion fun i _ j _ hij ↦
            parityBlock_disjoint n q 0 (Fin.val_ne_of_ne hij),
          ← Finset.card_biUnion fun i _ j _ hij ↦
            parityBlock_disjoint n q 1 (Fin.val_ne_of_ne hij),
          ← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hbound0 := parityBlock_half_bound (μ := μ) hZ_meas hZ_bin (parity := 0) hq_pos_nat hs0_le
    hlam_pos
  have hbound1 := parityBlock_half_bound (μ := μ) hZ_meas hZ_bin (parity := 1) hq_pos_nat hs1_le
    hlam_pos
  have hset_sub : {ω | δ ≤ (1 / (n : ℝ)) *
        |∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ)|} ⊆
      {ω | lam + (3 / 4 : ℝ) * lam ≤ |∑ k ∈ S0, (Z k ω - ∫ ω', Z k ω' ∂μ)|} ∪
        {ω | lam + (3 / 4 : ℝ) * lam ≤ |∑ k ∈ S1, (Z k ω - ∫ ω', Z k ω' ∂μ)|} := by
    intro ω hω
    have hω' : δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ)| := hω
    have hmul : δ * (n : ℝ) ≤ |∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ)| := by
      have h1 := mul_le_mul_of_nonneg_right hω' hn_pos.le
      have h2 : (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ)| * (n : ℝ) =
          |∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ)| := by field_simp [hn_pos.ne']
      linarith
    have hlam_sum : δ * (n : ℝ) = (lam + (3 / 4 : ℝ) * lam) + (lam + (3 / 4 : ℝ) * lam) := by
      dsimp only [lam]; ring
    have hsplit : ∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ) =
        (∑ k ∈ S0, (Z k ω - ∫ ω', Z k ω' ∂μ)) + ∑ k ∈ S1, (Z k ω - ∫ ω', Z k ω' ∂μ) := by
      rw [← hunion, Finset.sum_union hdisj]
    have htri := (hsplit ▸ hmul).trans (abs_add_le _ _)
    by_contra hnot; simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [hnot.1, hnot.2]
  have hexp_eq : -(lam / (2 * (q : ℝ))) = -(δ * (n : ℝ)) / (7 * (q : ℝ)) := by
    dsimp only [lam]; field_simp [hq_pos.ne']
  have hmix_le :
      (2 * (∑ j : Fin s0, ((parityBlock n q 0 j.1).card : ℝ)) / ((3 / 4 : ℝ) * lam)) *
          natProcessAlphaMixing Z μ (q + 1) +
        (2 * (∑ j : Fin s1, ((parityBlock n q 1 j.1).card : ℝ)) / ((3 / 4 : ℝ) * lam)) *
          natProcessAlphaMixing Z μ (q + 1) ≤ (28 / δ) * natProcessAlphaMixing Z μ (q + 1) := by
    have hsum_coeff :
        2 * (∑ j : Fin s0, ((parityBlock n q 0 j.1).card : ℝ)) / ((3 / 4 : ℝ) * lam) +
          2 * (∑ j : Fin s1, ((parityBlock n q 1 j.1).card : ℝ)) / ((3 / 4 : ℝ) * lam) =
        28 / (3 * δ) := by
      rw [← add_div, ← mul_add, hcard_sum]; dsimp only [lam]
      field_simp [hδ_pos.ne', hn_pos.ne']; ring
    rw [← add_mul, hsum_coeff]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hδ_pos (by linarith))
      (natProcessAlphaMixing_nonneg Z μ (q + 1))
  calc μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, (Z k ω - ∫ ω', Z k ω' ∂μ)|}
      ≤ μ.real ({ω | lam + (3 / 4 : ℝ) * lam ≤ |∑ k ∈ S0, (Z k ω - ∫ ω', Z k ω' ∂μ)|} ∪
          {ω | lam + (3 / 4 : ℝ) * lam ≤ |∑ k ∈ S1, (Z k ω - ∫ ω', Z k ω' ∂μ)|}) :=
        measureReal_mono hset_sub
    _ ≤ μ.real {ω | lam + (3 / 4 : ℝ) * lam ≤ |∑ k ∈ S0, (Z k ω - ∫ ω', Z k ω' ∂μ)|} +
          μ.real {ω | lam + (3 / 4 : ℝ) * lam ≤ |∑ k ∈ S1, (Z k ω - ∫ ω', Z k ω' ∂μ)|} :=
        measureReal_union_le _ _
    _ ≤ _ := add_le_add hbound0 hbound1
    _ ≤ 4 * Real.exp (-(δ * (n : ℝ)) / (7 * (q : ℝ)) *
          Real.log (1 + (2 / 7 : ℝ) * δ * (n : ℝ) / ((n : ℝ) + (q : ℝ)))) +
        (28 / δ) * natProcessAlphaMixing Z μ (q + 1) := by rw [hexp_eq]; linarith

private def prependZeroProcess {Ω : Type*} (Z : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => Z k ω

private lemma natProcessAlphaMixing_prependZeroProcess_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (k : ℕ) :
    natProcessAlphaMixing (prependZeroProcess Z) μ k ≤ natProcessAlphaMixing Z μ k := by
  refine natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_
  rcases t with _ | t
  · have hbot : natPastSigma (prependZeroProcess Z) 0 = ⊥ :=
      le_antisymm (sSup_le fun _ ⟨s, hs, hm⟩ ↦ by
        obtain rfl : s = 0 := Nat.le_zero.mp hs
        rw [hm]; exact (@measurable_const ℝ Ω _ ⊥ (0 : ℝ)).comap_le) bot_le
    rw [hbot, alphaMixing_bot_left]; exact natProcessAlphaMixing_nonneg Z μ k
  · have hpast : natPastSigma (prependZeroProcess Z) (t + 1) ≤ natPastSigma Z t :=
      sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ match s with
        | 0 => (@measurable_const ℝ Ω _ (natPastSigma Z t) (0 : ℝ)).comap_le
        | s + 1 => (measurable_natPastSigma_of_le Z (Nat.le_of_succ_le_succ hs)).comap_le
    have hfut : natFutureSigma (prependZeroProcess Z) (t + 1 + k) ≤
        natFutureSigma Z (t + k) :=
      sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ match s with
        | 0 => absurd hs (by omega)
        | s + 1 => (measurable_natFutureSigma_of_le Z (by omega : t + k ≤ s)).comap_le
    exact (alphaMixing_mono hpast hfut).trans
      (alphaMixing_natPastSigma_natFutureSigma_le Z μ t k)

/-- **Rio's exponential concentration inequality for `{0, 1}`-valued strongly mixing sequences**
(0-indexed companion over `Finset.range K`): for measurable `{0, 1}`-valued random variables
`(Z k)_{k : ℕ}` on a probability space `(Ω, μ)`, integers `1 < q < K`, and
`δ ≥ 7 * q / (2 * K)`, the deviation probability of the centered sample average over
`{0, …, K - 1}` satisfies
`μ.real {ω | δ ≤ (1 / K) * |∑ l ∈ range K, (Z l ω - ∫ Z l)|} ≤
  4 * exp (-(δ * K) / (7 * q) * log (1 + (2 / 7) * δ * K / (K + q))) +
    (28 / δ) * natProcessAlphaMixing Z μ (q + 1)`. -/
theorem measureReal_abs_avg_binary_range_sub_ge_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_bin : ∀ k ω, Z k ω = 0 ∨ Z k ω = 1)
    {q K : ℕ} (hq1 : 1 < q) (hqK : q < K) {δ : ℝ} (hδ : 7 * (q : ℝ) / (2 * (K : ℝ)) ≤ δ) :
    μ.real {ω | δ ≤ (1 / (K : ℝ)) *
        |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)|} ≤
      4 * Real.exp (-(δ * (K : ℝ)) / (7 * (q : ℝ)) *
        Real.log (1 + (2 / 7 : ℝ) * δ * (K : ℝ) / ((K : ℝ) + (q : ℝ)))) +
        (28 / δ) * natProcessAlphaMixing Z μ (q + 1) := by
  have hZ'_meas : ∀ k, Measurable (prependZeroProcess Z k) := fun k ↦ by
    cases k with | zero => exact measurable_const | succ k => exact hZ_meas k
  have hZ'_bin : ∀ k ω, prependZeroProcess Z k ω = 0 ∨ prependZeroProcess Z k ω = 1 := fun k ω ↦ by
    cases k with | zero => exact Or.inl rfl | succ k => exact hZ_bin k ω
  have hsum_eq : ∀ ω, (∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)) =
      ∑ k ∈ Finset.Icc 1 K, (prependZeroProcess Z k ω - ∫ ω', prependZeroProcess Z k ω' ∂μ) :=
    fun ω ↦ (Finset.sum_nbij (fun k ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; dsimp only at heq; omega)
      (fun l hl ↦ ⟨l + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩,
        Nat.add_sub_cancel l 1⟩)
      (fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := Finset.mem_Icc.mp hk; omega
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rfl)).symm
  have h1 := measureReal_abs_avg_binary_sub_ge_le_rio (μ := μ) hZ'_meas hZ'_bin hq1 hqK hδ
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (by positivity) hδ
  have hset_eq : {ω | δ ≤ (1 / (K : ℝ)) * |∑ l ∈ Finset.range K, (Z l ω - ∫ ω', Z l ω' ∂μ)|} =
      {ω | δ ≤ (1 / (K : ℝ)) * |∑ k ∈ Finset.Icc 1 K,
        (prependZeroProcess Z k ω - ∫ ω', prependZeroProcess Z k ω' ∂μ)|} :=
    Set.ext fun ω ↦ by simp only [Set.mem_ofPred_eq, hsum_eq ω]
  rw [hset_eq]
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (natProcessAlphaMixing_prependZeroProcess_le (μ := μ) Z (q + 1)) (by positivity)))

end ParityBlockRio

end Papers.arxiv_2610_15974
