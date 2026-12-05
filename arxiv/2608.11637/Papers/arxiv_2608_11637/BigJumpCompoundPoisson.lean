module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.CenteredBigJumpWalk
public import Papers.arxiv_2608_11637.MarginalLaws

import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Compound-Poisson Big-Jump Uniform Local Asymptotics (Lemma 3.2 / `Lemma.301`)

Formalizes Lemma 3.2 (`\label{Lemma.301}`, lines 680–692 and 1447–1647) of
`arXiv:2608.11637`, giving uniform local asymptotics (`lemma_301_tendsto` = `\label{eqn.301}`)
and the one-sided fluctuation upper bound (`lemma_301_bound` = `\label{eqn.3011}`) for the
compensated big-jump compound-Poisson marginal law `bigJumpLaw ν s`.

## Main declarations

- `Papers.«arxiv-2608.11637».bigJumpLaw_real_Ioc_hasSum`
- `Papers.«arxiv-2608.11637».lemma_301_tendsto`
- `Papers.«arxiv-2608.11637».lemma_301_bound`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 3 (lines 680–692) and Section 3.2
  (lines 1447–1647): `\label{Lemma.301}`, `\label{eqn.301}`, and `\label{eqn.3011}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Series Expansion and Poisson Sum Helpers -/

private def poissonWeight (r s : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(r * s)) * (r * s) ^ n / (n.factorial : ℝ)

private lemma poissonWeight_nonneg {r s : ℝ} (hrs : 0 ≤ r * s) (n : ℕ) :
    0 ≤ poissonWeight r s n := by
  dsimp only [poissonWeight]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hrs n)) (Nat.cast_nonneg _)

private lemma hasSum_poissonWeight {r s : ℝ} (hrs : 0 ≤ r * s) :
    HasSum (poissonWeight r s) 1 := by
  have h := hasSum_pow_poissonMeasure (r * s).toNNReal (1 : ℝ)
  rw [sub_self, zero_mul, Real.exp_zero, Real.coe_toNNReal _ hrs] at h
  refine h.congr_fun fun n ↦ ?_
  dsimp only [poissonWeight]
  rw [one_pow, mul_one]

private lemma hasSum_poissonWeight_mul_nat {r s : ℝ} (hrs : 0 ≤ r * s) :
    HasSum (fun n : ℕ ↦ poissonWeight r s n * (n : ℝ)) (r * s) := by
  have hexp := (hasSum_poissonWeight hrs).mul_left (r * s)
  rw [mul_one] at hexp
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine hexp.congr_fun fun k ↦ ?_
  dsimp only [poissonWeight]
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hfac]

private lemma hasSum_poissonWeight_exp {r s : ℝ} (hrs : 0 ≤ r * s) (u : ℝ) :
    HasSum (fun n : ℕ ↦ poissonWeight r s n * Real.exp (u * (n : ℝ)))
      (Real.exp ((Real.exp u - 1) * (r * s))) := by
  have h := hasSum_pow_poissonMeasure (r * s).toNNReal (Real.exp u)
  rw [Real.coe_toNNReal _ hrs] at h
  refine h.congr_fun fun n ↦ ?_
  dsimp only [poissonWeight]
  rw [← Real.exp_nat_mul, mul_comm (n : ℝ) u]

private lemma poissonWeight_tsum_eq_integral {r s : ℝ} (hrs : 0 ≤ r * s) {g : ℕ → ℝ}
    (hg_nn : ∀ n : ℕ, 0 ≤ g n)
    (hg_sum : Summable (fun n : ℕ ↦ poissonWeight r s n * g n))
    (hg_int : Integrable g (poissonMeasure (r * s).toNNReal)) :
    ∑' n : ℕ, poissonWeight r s n * g n =
      ∫ n : ℕ, g n ∂(poissonMeasure (r * s).toNNReal) := by
  have hhas : HasSum (fun k : ℕ ↦ Real.exp (-((r * s).toNNReal : ℝ)) *
      ((r * s).toNNReal : ℝ) ^ k / (k.factorial : ℝ) * g k)
      (∑' n : ℕ, poissonWeight r s n * g n) :=
    hg_sum.hasSum.congr_fun fun k ↦ by
      dsimp only [poissonWeight]; rw [Real.coe_toNNReal _ hrs]
  have hl := lintegral_ofReal_poissonMeasure hg_nn (r * s).toNNReal hhas
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)] at hl
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nn)
    (tsum_nonneg fun n ↦ mul_nonneg (poissonWeight_nonneg hrs n) (hg_nn n))).mp hl).symm

private lemma poissonWeight_tsum_indicator_prob {r s : ℝ} (hrs : 0 ≤ r * s)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑' n : ℕ, if Q n then poissonWeight r s n else 0) =
      (poissonMeasure (r * s).toNNReal).real {n : ℕ | Q n} := by
  let g (n : ℕ) : ℝ := if Q n then 1 else 0
  have hcongr : (fun n : ℕ ↦ if Q n then poissonWeight r s n else 0) =
      fun n ↦ poissonWeight r s n * g n := by
    ext n; dsimp only [g]; split_ifs <;> simp
  have hg_sum : Summable (fun n : ℕ ↦ poissonWeight r s n * g n) :=
    (hasSum_poissonWeight hrs).summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (poissonWeight_nonneg hrs n) (by dsimp only [g]; split_ifs <;> norm_num))
      (fun n ↦ mul_le_of_le_one_right (poissonWeight_nonneg hrs n)
        (by dsimp only [g]; split_ifs <;> norm_num))
  have hg_int : Integrable g (poissonMeasure (r * s).toNNReal) :=
    Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1 (ae_of_all _ fun n ↦ by
      rw [Real.norm_of_nonneg (by dsimp only [g]; split_ifs <;> norm_num)]
      dsimp only [g]; split_ifs <;> norm_num)
  rw [hcongr, poissonWeight_tsum_eq_integral hrs
      (fun n ↦ by dsimp only [g]; split_ifs <;> norm_num) hg_sum hg_int,
    show g = ({n : ℕ | Q n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) from
      funext fun n ↦ by by_cases h : Q n <;> simp [g, h],
    integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]

private lemma poissonWeight_succ_mul_inv {r s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    poissonWeight r s (k + 1) / s = poissonWeight r s k * (r / ((k : ℝ) + 1)) := by
  dsimp only [poissonWeight]
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hs, hk1, hfac]

private lemma dirac_conv_eq_map_add' (μ : Measure ℝ) [SFinite μ] (a : ℝ) :
    Measure.dirac a ∗ μ = μ.map (fun y : ℝ ↦ y + a) := by
  rw [Measure.conv, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  congr 1; ext y; dsimp only [Function.comp_def]; exact add_comm a y

private lemma tsum_shift_le {g h : ℕ → ℝ} (hg : Summable g) (hh : Summable h)
    (hg0 : g 0 = 0) (hle : ∀ k : ℕ, g (k + 1) ≤ h k) :
    ∑' n : ℕ, g n ≤ ∑' k : ℕ, h k := by
  have hsh : Summable (fun k : ℕ ↦ g (k + 1)) := (summable_nat_add_iff 1).mpr hg
  rw [hg.tsum_eq_zero_add, hg0, zero_add]
  exact hsh.tsum_le_tsum hle hh

private lemma tendsto_enorm_zero'' {ι : Type*} {l : Filter ι} {g : ι → ℝ≥0∞}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x in l, g x ≤ ENNReal.ofReal ε) : Tendsto g l (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
    rcases eq_or_ne ε ∞ with rfl | ht; · exact Eventually.of_forall fun _ ↦ le_top
    simpa only [ENNReal.ofReal_toReal ht] using h ε.toReal (ENNReal.toReal_pos hε.ne' ht)

section BigJumpCompoundPoissonAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
  {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}

/-- Series expansion of the shifted big-jump compound-Poisson local probability mass
$\mathbf{P}(Z_s \in x + \Delta_\delta)$ as a Poisson mixture of centered big-jump random walk
local probabilities $\mathbf{P}(\widetilde{S}_n \in x - m(n - r s) + \Delta_\delta)$. -/
theorem bigJumpLaw_real_Ioc_hasSum (hX : IsCenteredLevyProcess P X σ ν)
    (hloc : SatisfiesLocalHeavyTail ν α b) {s : ℝ} (hs : 0 ≤ s) (x δ : ℝ) :
    HasSum (fun n : ℕ ↦
      Real.exp (-(ν.real (Ioi 1) * s)) * (ν.real (Ioi 1) * s) ^ n / (n.factorial : ℝ) *
        ((centeredBigJumpProbMeasure ν).convolutionPower n).real
          (Ioc (x - bigJumpMean ν * ((n : ℝ) - ν.real (Ioi 1) * s))
            (x - bigJumpMean ν * ((n : ℝ) - ν.real (Ioi 1) * s) + δ)))
      ((bigJumpLaw ν s).real (Ioc x (x + δ))) := by
  let r := ν.real (Ioi 1); let m := bigJumpMean ν; let q := bigJumpProbMeasure ν
  let : IsProbabilityMeasure q := isProbabilityMeasure_bigJumpProbMeasure hX hloc
  obtain ⟨_, _, hfin⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  let : IsFiniteMeasure (ν.restrict (Ioi 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hshift : bigJumpLaw ν s =
      (compoundPoissonMeasure (r * s).toNNReal q).map (fun y ↦ y - s * (r * m)) := by
    rw [bigJumpLaw_of_nonneg hfin hs, dirac_conv_eq_map_add', compoundPoissonSemigroup_def,
      ← bigJumpProbMeasure_real_mul_bigJumpMean_eq hX hloc]
    have hlam : ((ν.restrict (Ioi 1)) Set.univ).toNNReal * s.toNNReal = (r * s).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, Measure.restrict_apply_univ, ENNReal.coe_toNNReal_eq_toReal,
        ← measureReal_def, Real.coe_toNNReal s hs,
        Real.coe_toNNReal _ (mul_nonneg measureReal_nonneg hs)]
    rw [hlam, ← bigJumpProbMeasure_def]
    congr 1
  have hmap_real : (bigJumpLaw ν s).real (Ioc x (x + δ)) =
      (compoundPoissonMeasure (r * s).toNNReal q).real
        (Ioc (x + r * s * m) (x + r * s * m + δ)) := by
    rw [hshift, measureReal_def,
      Measure.map_apply (by fun_prop : Measurable fun y : ℝ ↦ y - s * (r * m)) measurableSet_Ioc]
    have hpre : (fun y : ℝ ↦ y - s * (r * m)) ⁻¹' Ioc x (x + δ) =
        Ioc (x + r * s * m) (x + r * s * m + δ) := by
      ext y; simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre, ← measureReal_def]
  have hs_cp := hasSum_compoundPoissonMeasure_real_apply (r * s).toNNReal q
    (Ioc (x + r * s * m) (x + r * s * m + δ))
  rw [← hmap_real, Real.coe_toNNReal (r * s) (mul_nonneg measureReal_nonneg hs)] at hs_cp
  refine hs_cp.congr_fun fun n ↦ ?_
  rw [convolutionPower_centeredBigJumpProbMeasure_real_Ioc hX hloc n]
  dsimp only [r, m, q]
  rw [show x - bigJumpMean ν * ((n : ℝ) - ν.real (Ioi 1) * s) + (n : ℝ) * bigJumpMean ν =
      x + ν.real (Ioi 1) * s * bigJumpMean ν by ring]

private def bigJumpTerm (ν : Measure ℝ) (s x δ : ℝ) (n : ℕ) : ℝ :=
  poissonWeight (ν.real (Ioi 1)) s n *
    ((centeredBigJumpProbMeasure ν).convolutionPower n).real
      (Ioc (x - bigJumpMean ν * ((n : ℝ) - ν.real (Ioi 1) * s))
        (x - bigJumpMean ν * ((n : ℝ) - ν.real (Ioi 1) * s) + δ))

private lemma bigJumpTerm_nonneg {s : ℝ} (hs : 0 ≤ s) (x δ : ℝ) (n : ℕ) :
    0 ≤ bigJumpTerm ν s x δ n :=
  mul_nonneg (poissonWeight_nonneg (mul_nonneg measureReal_nonneg hs) n) measureReal_nonneg

private lemma bigJumpTerm_zero_eq_zero (hm0 : 0 ≤ bigJumpMean ν) {s x δ : ℝ} (hs : 0 ≤ s)
    (hx : 0 < x) : bigJumpTerm ν s x δ 0 = 0 := by
  have hdir : (Measure.dirac (0 : ℝ)).real
      (Ioc (x - bigJumpMean ν * (((0 : ℕ) : ℝ) - ν.real (Ioi 1) * s))
        (x - bigJumpMean ν * (((0 : ℕ) : ℝ) - ν.real (Ioi 1) * s) + δ)) = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_notMem]
    · simp
    · intro (h : (0 : ℝ) ∈ Ioc _ _)
      have hpos : 0 < x - bigJumpMean ν * (((0 : ℕ) : ℝ) - ν.real (Ioi 1) * s) := by
        rw [Nat.cast_zero, zero_sub, mul_neg, sub_neg_eq_add]
        linarith [mul_nonneg hm0 (mul_nonneg (measureReal_nonneg (μ := ν) (s := Ioi 1)) hs)]
      exact hpos.not_gt h.1
  dsimp only [bigJumpTerm]
  rw [Measure.convolutionPower_zero, hdir, mul_zero]

private lemma tsum_bigJumpTerm_partition (hX : IsCenteredLevyProcess P X σ ν)
    (hloc : SatisfiesLocalHeavyTail ν α b) {s t x δ R : ℝ} (hs : 0 ≤ s) (hx : 0 < x)
    (hbt : 0 < b t) (hR : 1 ≤ R) (hm : 0 < bigJumpMean ν)
    (hRbx : R * b t < x / (2 * bigJumpMean ν)) :
    let r := ν.real (Ioi 1); let m := bigJumpMean ν
    (bigJumpLaw ν s).real (Ioc x (x + δ)) =
      (∑' n : ℕ, if |(n : ℝ) - r * s| ≤ R * b t then bigJumpTerm ν s x δ n else 0) +
      (∑' n : ℕ, if (n : ℝ) - r * s < -(R * b t) then bigJumpTerm ν s x δ n else 0) +
      (∑' n : ℕ, if R * b t < (n : ℝ) - r * s ∧ (n : ℝ) - r * s < x / (2 * m)
        then bigJumpTerm ν s x δ n else 0) +
      (∑' n : ℕ, if x / (2 * m) ≤ (n : ℝ) - r * s then bigJumpTerm ν s x δ n else 0) := by
  intro r m
  have hhas := bigJumpLaw_real_Ioc_hasSum hX hloc hs x δ
  have hf : Summable (bigJumpTerm ν s x δ) := hhas.summable
  rw [← hhas.tsum_eq]
  change ∑' n : ℕ, bigJumpTerm ν s x δ n = _
  let P₁ (n : ℕ) : Prop := |(n : ℝ) - r * s| ≤ R * b t
  let P₂ (n : ℕ) : Prop := (n : ℝ) - r * s < -(R * b t)
  let P₃ (n : ℕ) : Prop := R * b t < (n : ℝ) - r * s ∧ (n : ℝ) - r * s < x / (2 * m)
  let P₄ (n : ℕ) : Prop := x / (2 * m) ≤ (n : ℝ) - r * s
  have hsub (Q : ℕ → Prop) [DecidablePred Q] :
      Summable (fun n ↦ if Q n then bigJumpTerm ν s x δ n else 0) :=
    hf.of_nonneg_of_le
      (fun n ↦ by split_ifs <;> [exact bigJumpTerm_nonneg hs x δ n; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact bigJumpTerm_nonneg hs x δ n])
  have s1 := hsub P₁; have s2 := hsub P₂; have s3 := hsub P₃; have s4 := hsub P₄
  have hpart : ∀ n : ℕ, bigJumpTerm ν s x δ n =
      (if P₁ n then bigJumpTerm ν s x δ n else 0) +
      (if P₂ n then bigJumpTerm ν s x δ n else 0) +
      (if P₃ n then bigJumpTerm ν s x δ n else 0) +
      (if P₄ n then bigJumpTerm ν s x δ n else 0) := fun n ↦ by
    have hRb : 0 < R * b t := mul_pos (zero_lt_one.trans_le hR) hbt
    have hxm : 0 < x / (2 * m) := div_pos hx (mul_pos zero_lt_two hm)
    dsimp only [P₁, P₂, P₃, P₄]
    rcases le_or_gt |(n : ℝ) - r * s| (R * b t) with h1 | h1
    · have ha := abs_le.mp h1
      rw [ite_eq_left h1, ite_eq_right (not_lt.mpr ha.1),
        ite_eq_right (fun (h : R * b t < _ ∧ _) ↦ absurd h.1 (not_lt.mpr ha.2)),
        ite_eq_right (not_le.mpr (by linarith [hRbx, ha.2] : (n : ℝ) - r * s < x / (2 * m)))]
      ring
    · rcases lt_or_ge ((n : ℝ) - r * s) (-(R * b t)) with h2 | h2
      · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2,
          ite_eq_right (fun (h : R * b t < _ ∧ _) ↦ by linarith [h.1]),
          ite_eq_right (not_le.mpr (by linarith : (n : ℝ) - r * s < x / (2 * m)))]
        ring
      · have h3 : R * b t < (n : ℝ) - r * s := by
          rcases le_total 0 ((n : ℝ) - r * s) with hd | hd
          · rwa [abs_of_nonneg hd] at h1
          · linarith [abs_of_nonpos hd]
        rcases lt_or_ge ((n : ℝ) - r * s) (x / (2 * m)) with h4 | h4
        · rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_lt.mpr h2),
            ite_eq_left ⟨h3, h4⟩, ite_eq_right (not_le.mpr h4)]
          ring
        · rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_lt.mpr h2),
            ite_eq_right (fun (h : _ ∧ (n : ℝ) - r * s < x / (2 * m)) ↦ absurd h.2 (not_lt.mpr h4)),
            ite_eq_left h4]
          ring
  calc ∑' n : ℕ, bigJumpTerm ν s x δ n
      = ∑' n : ℕ, ((if P₁ n then bigJumpTerm ν s x δ n else 0) +
          (if P₂ n then bigJumpTerm ν s x δ n else 0) +
          (if P₃ n then bigJumpTerm ν s x δ n else 0) +
          (if P₄ n then bigJumpTerm ν s x δ n else 0)) := tsum_congr hpart
    _ = _ := by rw [((s1.add s2).add s3).tsum_add s4, (s1.add s2).tsum_add s3, s1.tsum_add s2]

private lemma levy_Ioc_pos_of_mem (hX : IsCenteredLevyProcess P X σ ν)
    {x δ₀ δ₁ δ : ℝ} (hx0 : 0 < x) (hνx : 0 < ν.real (Ioc x (x + δ₀))) (hδ : δ ∈ Icc δ₀ δ₁) :
    0 < ν.real (Ioc x (x + δ)) :=
  hνx.trans_le (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hδ.1 x))
    (ne_top_of_le_ne_top (hX.measure_Ioi_lt_top hx0).ne (measure_mono Ioc_subset_Ioi_self)))

private lemma scale_mul_eventually_le (hb : SatisfiesFluctuationScale P X α b)
    {K c : ℝ} (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, K * b x ≤ c * x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (hb.tendsto_div_id_zero.const_mul K).eventually (gt_mem_nhds (by simpa using hc))]
    with x hx0 hlt
  linarith [(div_lt_iff₀ hx0).mp (by simpa [mul_div_assoc] using hlt : K * b x / x < c)]

private lemma exists_scale_ratio_of_ge_mul (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₀ ≥ 1, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ x ≥ θ * t, b t ≤ C₀ * b x := by
  obtain ⟨b', hbn, hev_b', hbs', _⟩ :=
    exists_isNormalizedScale_eventuallyEq (ν := Measure.dirac 0) (zero_lt_one.trans hα.1) hb
  obtain ⟨C₀, hC₀, X_b, _, h_orv⟩ :=
    prop_204 hbn hbs'.isORegularlyVarying (η := max 1 θ⁻¹) (le_max_left _ _)
  obtain ⟨T_b, hTb⟩ := eventually_atTop.mp hev_b'
  let t₀ := max 1 (max T_b (max X_b (max (T_b / θ) (X_b / θ))))
  refine ⟨C₀, hC₀, t₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht x hx ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htTb : T_b ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hxTb : T_b ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))).trans
    hx
  have hxXb : X_b ≤ x := ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))).trans
    hx
  have ht_mem : t ∈ Ioc 0 (max 1 θ⁻¹ * x) := ⟨zero_lt_one.trans_le ht1, by
    calc t = θ⁻¹ * (θ * t) := by field_simp [hθ.ne']
      _ ≤ θ⁻¹ * x := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hθ.le)
      _ ≤ max 1 θ⁻¹ * x := mul_le_mul_of_nonneg_right (le_max_right _ _)
          ((mul_nonneg hθ.le (zero_le_one.trans ht1)).trans hx)⟩
  have h1 : b' t ≤ C₀ * b' x := (div_le_iff₀ (hbs'.pos x)).mp ((h_orv x hxXb).1 t ht_mem)
  rwa [hTb t htTb, hTb x hxTb] at h1

private lemma prop_3041_unfold (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hb : SatisfiesFluctuationScale P X α b) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ K ≥ (1 : ℝ),
      (∀ s ∈ Icc (0 : ℝ) t,
        (poissonMeasure (r * s).toNNReal).real {n : ℕ | K * b t ≤ |(n : ℝ) - r * s|} ≤ C / K) ∧
      (∀ s ∈ Ioc (0 : ℝ) t,
        ∫ n : ℕ, (if K * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0)
          ∂(poissonMeasure (r * s).toNNReal) ≤ C / K) := by
  obtain ⟨C, hC, t₀, ht₀, hbd⟩ := prop_3041 hX hα hmom hb hr
  refine ⟨C, hC, t₀, ht₀, fun t ht K hK ↦ ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hsup := hbd t ht K hK
  have hbdd1 : BddAbove (range fun s' : ℝ ↦ ⨆ (_ : s' ∈ Icc (0 : ℝ) t),
      (poissonMeasure (r * s').toNNReal).real {n : ℕ | K * b t ≤ |(n : ℝ) - r * s'|}) := by
    refine ⟨1, fun _ ⟨s', h⟩ ↦ h ▸ ?_⟩
    dsimp only
    by_cases hs' : s' ∈ Icc (0 : ℝ) t
    · rw [ciSup_pos hs']; exact (measureReal_mono (subset_univ _) (by simp)).trans_eq probReal_univ
    · simp only [hs', Real.iSup_of_isEmpty, zero_le_one]
  have hbdd2 : BddAbove (range fun s' : ℝ ↦ ⨆ (_ : s' ∈ Ioc (0 : ℝ) t), ∫ n : ℕ,
      (if K * b t ≤ |(n : ℝ) - r * s'| then (n : ℝ) / (r * s') else 0)
      ∂(poissonMeasure (r * s').toNNReal)) := by
    refine ⟨1, fun _ ⟨s', h⟩ ↦ h ▸ ?_⟩
    dsimp only
    by_cases hs' : s' ∈ Ioc (0 : ℝ) t
    · rw [ciSup_pos hs']
      have hrs_pos : 0 < r * s' := mul_pos hr hs'.1
      let lam : ℝ≥0 := (r * s').toNNReal
      have hlam : (lam : ℝ) = r * s' := Real.coe_toNNReal _ hrs_pos.le
      have h1 := integrable_natCast_rpow_poissonMeasure lam (p := 1) zero_le_one
      simp only [Real.rpow_one] at h1
      have hd1 : Integrable (fun n : ℕ ↦ (n : ℝ) / (r * s')) (poissonMeasure lam) :=
        h1.div_const (r * s')
      have hd2 : Integrable (fun n : ℕ ↦
          if K * b t ≤ |(n : ℝ) - r * s'| then (n : ℝ) / (r * s') else 0)
          (poissonMeasure lam) :=
        hd1.mono' measurable_from_nat.aestronglyMeasurable (ae_of_all _ fun n ↦ by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
          split_ifs
          · exact le_rfl
          · exact div_nonneg (Nat.cast_nonneg n) hrs_pos.le)
      calc ∫ n : ℕ, (if K * b t ≤ |(n : ℝ) - r * s'| then (n : ℝ) / (r * s') else 0)
            ∂(poissonMeasure lam)
          ≤ ∫ n : ℕ, (n : ℝ) / (r * s') ∂(poissonMeasure lam) :=
            integral_mono hd2 hd1 fun n ↦ by
              split_ifs
              · exact le_rfl
              · exact div_nonneg (Nat.cast_nonneg n) hrs_pos.le
        _ = (r * s') / (r * s') := by
            rw [integral_div, integral_natCast_poissonMeasure, hlam]
        _ = 1 := div_self hrs_pos.ne'
    · simp only [hs', Real.iSup_of_isEmpty, zero_le_one]
  have hpos1 : 0 ≤ ⨆ s' ∈ Icc (0 : ℝ) t,
      (poissonMeasure (r * s').toNNReal).real {n : ℕ | K * b t ≤ |(n : ℝ) - r * s'|} := by
    have h0 := le_ciSup hbdd1 (0 : ℝ)
    rw [ciSup_pos ⟨le_rfl, ht_pos.le⟩] at h0
    exact le_trans measureReal_nonneg h0
  have hpos2 : 0 ≤ ⨆ s' ∈ Ioc (0 : ℝ) t, ∫ n : ℕ,
      (if K * b t ≤ |(n : ℝ) - r * s'| then (n : ℝ) / (r * s') else 0)
      ∂(poissonMeasure (r * s').toNNReal) := by
    have h0 := le_ciSup hbdd2 t
    rw [ciSup_pos ⟨ht_pos, le_rfl⟩] at h0
    exact le_trans (integral_nonneg fun n ↦ by split_ifs <;> positivity) h0
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hle := le_ciSup hbdd1 s
    rw [ciSup_pos hs] at hle
    exact hle.trans (by linarith [hsup, hpos2])
  · have hle := le_ciSup hbdd2 s
    rw [ciSup_pos hs] at hle
    exact hle.trans (by linarith [hsup, hpos1])

/-! ### 2. Four-Region Bounds for `lemma_301_tendsto` ($K = 0$) -/

private lemma lemma_301_I1_bound (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ δ₀ δ₁ C₃₀₄₁ t₁ : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) (ht₁_pos : 0 < t₁)
    (ht₁_bd : ∀ t ≥ t₁, ∀ K ≥ (1 : ℝ), ∀ s ∈ Ioc (0 : ℝ) t,
      ∫ n : ℕ, (if K * b t ≤ |(n : ℝ) - ν.real (Ioi 1) * s|
        then (n : ℝ) / (ν.real (Ioi 1) * s) else 0)
        ∂(poissonMeasure (ν.real (Ioi 1) * s).toNNReal) ≤ C₃₀₄₁ / K)
    {R ε₁ : ℝ} (hR : 1 ≤ R) (hε₁ : 0 < ε₁) :
    ∀ᶠ t : ℝ in atTop, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x ≥ θ * t, ∀ δ ∈ Icc δ₀ δ₁,
      |(∑' n : ℕ, if |(n : ℝ) - ν.real (Ioi 1) * s| ≤ R * b t
          then bigJumpTerm ν s x δ n else 0) /
          (s * ν.real (Ioc x (x + δ))) - 1| ≤ C₃₀₄₁ / R + ε₁ := by
  let r := ν.real (Ioi 1); let m := bigJumpMean ν; let qc := centeredBigJumpProbMeasure ν
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hm0 : 0 ≤ m := zero_le_one.trans (bigJumpMean_ge_one hX hα hmom hloc).2
  obtain ⟨C₀, _, t_b, _, ht_b⟩ := exists_scale_ratio_of_ge_mul hα hb hθ
  let K₁ : ℝ := m * R * C₀
  have hK₁ : 0 ≤ K₁ := by positivity
  have h305 := (ENNReal.tendsto_nhds_zero.mp
    (prop_305_tendsto hX hα hb hloc hmom (div_pos hθ (mul_pos zero_lt_two hr_pos))
      hK₁ hδ₀ hδ₀₁)) (ENNReal.ofReal ε₁) (ENNReal.ofReal_pos.mpr hε₁)
  obtain ⟨N, hN_all⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and h305)
  have hN1 : 1 ≤ N := (hN_all N le_rfl).1
  have hN : ∀ n ≥ N, ⨆ x ∈ Ici (θ / (2 * r) * (n : ℝ)), ⨆ y ∈ Icc (-K₁ * b x) (K₁ * b x),
      ⨆ δ ∈ Icc δ₀ δ₁, ‖ν.real (Ioi 1) * (qc.convolutionPower n).real
        (Ioc (x - y) (x - y + δ)) / ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1‖ₑ ≤
      ENNReal.ofReal ε₁ := fun n hn ↦ (hN_all n hn).2
  have hfin_set : ∀ᶠ x : ℝ in atTop, ∀ n ∈ Finset.Ico 1 (N + 1),
      ∀ y ∈ Icc (-(K₁ + 1) * b x) ((K₁ + 1) * b x), ∀ δ ∈ Icc δ₀ δ₁,
        |r * ((bigJumpProbMeasure ν).convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
          ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1| ≤ ε₁ := by
    rw [eventually_atTop]
    have hex : ∀ n ∈ Finset.Ico 1 (N + 1), ∃ Xn : ℝ, ∀ x ≥ Xn,
        ∀ y ∈ Icc (-(K₁ + 1) * b x) ((K₁ + 1) * b x), ∀ δ ∈ Icc δ₀ δ₁,
          |r * ((bigJumpProbMeasure ν).convolutionPower n).real (Ioc (x - y) (x - y + δ)) /
            ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1| ≤ ε₁ := fun n hn ↦ by
      have h304 := (ENNReal.tendsto_nhds_zero.mp (prop_304_tendsto hX hα hb hloc
        (K := K₁ + 1) (by positivity) hδ₀ hδ₀₁ (Finset.mem_Ico.mp hn).1))
        (ENNReal.ofReal ε₁) (ENNReal.ofReal_pos.mpr hε₁)
      obtain ⟨Xn, hXn⟩ := eventually_atTop.mp h304
      refine ⟨Xn, fun x hx y hy δ hδ ↦ ?_⟩
      have hs := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp (hXn x hx)) y hy)) δ hδ
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε₁.le] at hs
    choose Xn hXn using hex
    let M : ℝ := (Finset.Ico 1 (N + 1)).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      fun n ↦ if hn : n ∈ Finset.Ico 1 (N + 1) then Xn n hn else 0
    refine ⟨M, fun x hx n hn y hy δ hδ ↦ hXn n hn x ?_ y hy δ hδ⟩
    have hle := Finset.le_sup' (fun k ↦ if hk : k ∈ Finset.Ico 1 (N + 1) then Xn k hk else 0) hn
    simp only [hn, ↓reduceDIte] at hle
    exact hle.trans hx
  obtain ⟨X_fin, hX_fin⟩ := eventually_atTop.mp hfin_set
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  obtain ⟨X_bx, hX_bx⟩ := eventually_atTop.mp
    ((hb.tendsto_atTop (zero_lt_one.trans hα.1)).eventually_ge_atTop (((N : ℝ) + 1) * m))
  filter_upwards [eventually_ge_atTop (max t₁ (max t_b (max (X_fin / θ) (max (X_ν / θ)
    (max (X_bx / θ) 1))))), scale_mul_eventually_le hb (K := R) hr_pos]
    with t ht hRbt s hs x hx δ hδ
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht_b_le : t_b ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hx0 : 0 < x := (mul_pos hθ (ht₁_pos.trans_le ht1)).trans_le hx
  have hxx_fin : X_fin ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).trans hx
  have hxx_ν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))).trans
    hx
  have hxx_bx : X_bx ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht)))))).trans hx
  have hrs_pos : 0 < r * s := mul_pos hr_pos hs.1
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_of_mem hX hx0 (hX_ν x hxx_ν) hδ
  let D : ℝ := s * ν.real (Ioc x (x + δ))
  have hD_pos : 0 < D := mul_pos hs.1 hν_pos
  have hf_sum : Summable (bigJumpTerm ν s x δ) :=
    (bigJumpLaw_real_Ioc_hasSum hX hloc hs.1.le x δ).summable
  let f₁ (n : ℕ) : ℝ := if |(n : ℝ) - r * s| ≤ R * b t then bigJumpTerm ν s x δ n else 0
  have hf₁_sum : Summable f₁ := hf_sum.of_nonneg_of_le
    (fun n ↦ by
      dsimp only [f₁]; split_ifs <;> [exact bigJumpTerm_nonneg hs.1.le x δ n; exact le_rfl])
    (fun n ↦ by
      dsimp only [f₁]; split_ifs <;> [exact le_rfl; exact bigJumpTerm_nonneg hs.1.le x δ n])
  let w (n : ℕ) : ℝ := poissonWeight r s n * ((n : ℝ) / (r * s))
  have hw_nn (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (poissonWeight_nonneg hrs_pos.le n) (div_nonneg (Nat.cast_nonneg n) hrs_pos.le)
  have hw_hasSum : HasSum w 1 := by
    have h := (hasSum_poissonWeight_mul_nat hrs_pos.le).div_const (r * s)
    rw [div_self hrs_pos.ne'] at h
    exact h.congr_fun fun n ↦ by dsimp only [w]; rw [mul_div_assoc]
  have hw_sum : Summable w := hw_hasSum.summable
  have hbt_bx : b t ≤ C₀ * b x := ht_b t ht_b_le x hx
  have hdiff_bd : ∀ n : ℕ, |f₁ n / D - w n| ≤
      ε₁ * w n + (if R * b t ≤ |(n : ℝ) - r * s| then w n else 0) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · dsimp only [f₁, w]
      have hz : bigJumpTerm ν s x δ 0 = 0 := bigJumpTerm_zero_eq_zero hm0 hs.1.le hx0
      split_ifs <;> simp [hz]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      by_cases hwin : |(n : ℝ) - r * s| ≤ R * b t
      · dsimp only [f₁]; rw [ite_eq_left hwin]
        have hy_abs : |m * ((n : ℝ) - r * s)| ≤ K₁ * b x := by
          rw [abs_mul, abs_of_nonneg hm0]
          calc m * |(n : ℝ) - r * s| ≤ m * (R * b t) := mul_le_mul_of_nonneg_left hwin hm0
            _ ≤ m * (R * (C₀ * b x)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbt_bx (by positivity)) hm0
            _ = K₁ * b x := by dsimp only [K₁]; ring
        have hy_mem : m * ((n : ℝ) - r * s) ∈ Icc (-K₁ * b x) (K₁ * b x) := by
          have := abs_le.mp hy_abs; exact ⟨by linarith, this.2⟩
        have hstep_bd : |r * (qc.convolutionPower n).real
            (Ioc (x - m * ((n : ℝ) - r * s)) (x - m * ((n : ℝ) - r * s) + δ)) /
            ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1| ≤ ε₁ := by
          by_cases hnN : N + 1 ≤ n
          · have hn_le : (n : ℝ) ≤ 2 * r * t := by
              have := (abs_le.mp hwin).2
              linarith [mul_le_mul_of_nonneg_left hs.2 hr_pos.le]
            have hx_n : θ / (2 * r) * (n : ℝ) ≤ x := by
              have h1 : θ / (2 * r) * (n : ℝ) ≤ θ / (2 * r) * (2 * r * t) :=
                mul_le_mul_of_nonneg_left hn_le (by positivity)
              have h2 : θ / (2 * r) * (2 * r * t) = θ * t := by
                dsimp only [r]; field_simp [hr_pos.ne']
              exact h1.trans (h2 ▸ hx)
            have h305n := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
              (hN n (by omega))) x hx_n)) (m * ((n : ℝ) - r * s)) hy_mem)) δ hδ
            rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε₁.le] at h305n
          · have hn_lt : n < N + 1 := not_le.mp hnN
            have hnm_le : (n : ℝ) * m ≤ b x := by
              calc (n : ℝ) * m ≤ ((N : ℝ) + 1) * m :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hn_lt.le) hm0
                _ ≤ b x := hX_bx x hxx_bx
            have hy'_mem : m * ((n : ℝ) - r * s) - (n : ℝ) * m ∈
                Icc (-(K₁ + 1) * b x) ((K₁ + 1) * b x) :=
              ⟨by linarith [hy_mem.1], by linarith [hy_mem.2, mul_nonneg hn_pos.le hm0]⟩
            have h304n := hX_fin x hxx_fin n (Finset.mem_Ico.mpr ⟨hn1, hn_lt⟩)
              (m * ((n : ℝ) - r * s) - (n : ℝ) * m) hy'_mem δ hδ
            rwa [show x - (m * ((n : ℝ) - r * s) - (n : ℝ) * m) =
                x - m * ((n : ℝ) - r * s) + (n : ℝ) * m by ring,
              ← convolutionPower_centeredBigJumpProbMeasure_real_Ioc hX hloc n] at h304n
        have hfactor : bigJumpTerm ν s x δ n / D - w n =
            w n * (r * (qc.convolutionPower n).real
              (Ioc (x - m * ((n : ℝ) - r * s)) (x - m * ((n : ℝ) - r * s) + δ)) /
              ((n : ℝ) * ν.real (Ioc x (x + δ))) - 1) := by
          dsimp only [bigJumpTerm, w, D, r, m, qc]
          field_simp [hr_pos.ne', hs.1.ne', hn_pos.ne', hν_pos.ne']
        rw [hfactor, abs_mul, abs_of_nonneg (hw_nn n)]
        exact (mul_le_mul_of_nonneg_left hstep_bd (hw_nn n)).trans
          (le_add_of_le_of_nonneg (by ring_nf; exact le_rfl)
            (by split_ifs <;> [exact hw_nn n; exact le_rfl]))
      · dsimp only [f₁]
        rw [ite_eq_right hwin, zero_div, zero_sub, abs_neg, abs_of_nonneg (hw_nn n)]
        rw [ite_eq_left (not_le.mp hwin).le]
        linarith [mul_nonneg hε₁.le (hw_nn n)]
  have htail_sum : Summable (fun n : ℕ ↦ if R * b t ≤ |(n : ℝ) - r * s| then w n else 0) :=
    hw_sum.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact hw_nn n; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact hw_nn n])
  have hrhs_sum : Summable (fun n : ℕ ↦
      ε₁ * w n + (if R * b t ≤ |(n : ℝ) - r * s| then w n else 0)) :=
    (hw_sum.mul_left ε₁).add htail_sum
  have hdiff_norm_sum : Summable (fun n : ℕ ↦ ‖f₁ n / D - w n‖) :=
    hrhs_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (Real.norm_eq_abs _).symm ▸ hdiff_bd n)
  have hsub_eq : (∑' n : ℕ, f₁ n) / D - 1 = ∑' n : ℕ, (f₁ n / D - w n) := by
    rw [← tsum_div_const, ← hw_hasSum.tsum_eq, (hf₁_sum.div_const D).tsum_sub hw_sum]
  have hnorm_le : |(∑' n : ℕ, f₁ n) / D - 1| ≤
      ε₁ + ∑' n : ℕ, (if R * b t ≤ |(n : ℝ) - r * s| then w n else 0) := by
    rw [hsub_eq, ← Real.norm_eq_abs]
    calc ‖∑' n : ℕ, (f₁ n / D - w n)‖
        ≤ ∑' n : ℕ, ‖f₁ n / D - w n‖ := norm_tsum_le_tsum_norm hdiff_norm_sum
      _ ≤ ∑' n : ℕ, (ε₁ * w n + (if R * b t ≤ |(n : ℝ) - r * s| then w n else 0)) :=
          hdiff_norm_sum.tsum_le_tsum (fun n ↦ (Real.norm_eq_abs _).symm ▸ hdiff_bd n) hrhs_sum
      _ = ε₁ + ∑' n : ℕ, (if R * b t ≤ |(n : ℝ) - r * s| then w n else 0) := by
          rw [(hw_sum.mul_left ε₁).tsum_add htail_sum, tsum_mul_left, hw_hasSum.tsum_eq, mul_one]
  have hint_tail : Integrable (fun n : ℕ ↦
      if R * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0)
      (poissonMeasure (r * s).toNNReal) := by
    have h1 := integrable_natCast_rpow_poissonMeasure (r * s).toNNReal (p := 1) zero_le_one
    simp only [Real.rpow_one] at h1
    exact (h1.div_const (r * s)).mono' measurable_from_nat.aestronglyMeasurable
      (ae_of_all _ fun n ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (Nat.cast_nonneg n) hrs_pos.le)
  have htsum_eq_int :
      (∑' n : ℕ, if R * b t ≤ |(n : ℝ) - r * s| then w n else 0) =
        ∫ n : ℕ, (if R * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0)
          ∂(poissonMeasure (r * s).toNNReal) := by
    have hcongr : (fun n : ℕ ↦ if R * b t ≤ |(n : ℝ) - r * s| then w n else 0) =
        fun n ↦ poissonWeight r s n *
          (if R * b t ≤ |(n : ℝ) - r * s| then (n : ℝ) / (r * s) else 0) := by
      ext n; dsimp only [w]; split_ifs <;> simp
    rw [hcongr]
    exact poissonWeight_tsum_eq_integral hrs_pos.le
      (fun n ↦ by split_ifs <;> positivity) (hcongr ▸ htail_sum) hint_tail
  have hint_le := ht₁_bd t ht1 R hR s hs
  linarith

private lemma lemma_301_I2_bound (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ δ₀ δ₁ C₃₀₄₁ t₁ : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) (ht₁_pos : 0 < t₁)
    (ht₁_bd : ∀ t ≥ t₁, ∀ K ≥ (1 : ℝ), ∀ s ∈ Icc (0 : ℝ) t,
      (poissonMeasure (ν.real (Ioi 1) * s).toNNReal).real
        {n : ℕ | K * b t ≤ |(n : ℝ) - ν.real (Ioi 1) * s|} ≤ C₃₀₄₁ / K) :
    ∃ C₂ > 0, ∀ R ≥ (1 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x ≥ θ * t,
      ∀ δ ∈ Icc δ₀ δ₁,
        (∑' n : ℕ, if (n : ℝ) - ν.real (Ioi 1) * s < -(R * b t)
            then bigJumpTerm ν s x δ n else 0) /
          (s * ν.real (Ioc x (x + δ))) ≤ C₂ * C₃₀₄₁ / R := by
  let r := ν.real (Ioi 1); let m := bigJumpMean ν; let qc := centeredBigJumpProbMeasure ν
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hm0 : 0 ≤ m := zero_le_one.trans (bigJumpMean_ge_one hX hα hmom hloc).2
  obtain ⟨C₃₀₅, hC₃₀₅, x₃₀₅, _, h305⟩ :=
    prop_305_bound hX hα hb hloc hmom (div_pos hθ hr_pos) le_rfl hδ₀ hδ₀₁
  obtain ⟨x₂₀₅, _, C₂₀₅, hC₂₀₅, h205⟩ :=
    prop_205_ratio_bound hX.isLevyMeasure hα hb hloc hδ₀ hδ₀₁
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  refine ⟨C₃₀₅ * C₂₀₅ * r, by positivity, fun R hR ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (max t₁ (max (x₃₀₅ / θ) (max (x₂₀₅ / θ) (X_ν / θ))))]
    with t ht s hs x hx δ hδ
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have hx0 : 0 < x := (mul_pos hθ (ht₁_pos.trans_le ht1)).trans_le hx
  have hxx_305 : x₃₀₅ ≤ x := ((div_le_iff₀' hθ).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans ht))).trans hx
  have hxx_205 : x₂₀₅ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).trans hx
  have hxx_ν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).trans hx
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_of_mem hX hx0 (hX_ν x hxx_ν) hδ
  have hbt_pos : 0 < b t := hb.pos t
  have hrs_nn : 0 ≤ r * s := mul_nonneg hr_pos.le hs.1.le
  let D : ℝ := s * ν.real (Ioc x (x + δ))
  have hD_pos : 0 < D := mul_pos hs.1 hν_pos
  have hf_sum : Summable (bigJumpTerm ν s x δ) :=
    (bigJumpLaw_real_Ioc_hasSum hX hloc hs.1.le x δ).summable
  have hsub_sum : Summable (fun n : ℕ ↦
      if (n : ℝ) - r * s < -(R * b t) then bigJumpTerm ν s x δ n else 0) :=
    hf_sum.of_nonneg_of_le
      (fun n ↦ by split_ifs <;> [exact bigJumpTerm_nonneg hs.1.le x δ n; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact bigJumpTerm_nonneg hs.1.le x δ n])
  have htail_sum : Summable (fun n : ℕ ↦
      if R * b t ≤ |(n : ℝ) - r * s| then (C₃₀₅ * C₂₀₅ * r) * poissonWeight r s n else 0) :=
    ((hasSum_poissonWeight hrs_nn).summable.mul_left _).of_nonneg_of_le
      (fun n ↦ by
        split_ifs
        · exact mul_nonneg (by positivity) (poissonWeight_nonneg hrs_nn n)
        · exact le_rfl)
      (fun n ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (poissonWeight_nonneg hrs_nn n))
  have hpt : ∀ n : ℕ, (if (n : ℝ) - r * s < -(R * b t) then bigJumpTerm ν s x δ n / D else 0) ≤
      if R * b t ≤ |(n : ℝ) - r * s|
      then (C₃₀₅ * C₂₀₅ * r) * poissonWeight r s n else 0 := fun n ↦ by
    by_cases hcond : (n : ℝ) - r * s < -(R * b t)
    · rw [ite_eq_left hcond, ite_eq_left
        (lt_abs.mpr (Or.inr (by linarith : R * b t < -((n : ℝ) - r * s)))).le]
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [bigJumpTerm_zero_eq_zero hm0 hs.1.le hx0, zero_div]
        exact mul_nonneg (by positivity) (poissonWeight_nonneg hrs_nn 0)
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hn_lt : (n : ℝ) < r * s := by
          linarith [mul_pos (zero_lt_one.trans_le hR) hbt_pos]
        let x' : ℝ := x - m * ((n : ℝ) - r * s)
        have hx'_ge_x : x ≤ x' := by
          dsimp only [x']
          linarith [mul_nonneg hm0 (by linarith : 0 ≤ -((n : ℝ) - r * s))]
        have hx'_ge_n : (θ / r) * (n : ℝ) ≤ x' := by
          calc (θ / r) * (n : ℝ) ≤ (θ / r) * (r * s) :=
                mul_le_mul_of_nonneg_left hn_lt.le (by positivity)
            _ = θ * s := by dsimp only [r]; field_simp [hr_pos.ne']
            _ ≤ θ * t := mul_le_mul_of_nonneg_left hs.2 hθ.le
            _ ≤ x := hx
            _ ≤ x' := hx'_ge_x
        have h305n := h305 n hn1 x' (max_le (hxx_305.trans hx'_ge_x) hx'_ge_n)
          δ hδ 0 ⟨by linarith [(hb.pos x').le], by linarith [(hb.pos x').le]⟩
        rw [sub_zero] at h305n
        have h205n := h205 x hxx_205 x' hx'_ge_x δ hδ
        have hν_bd : ν.real (Ioc x' (x' + δ)) ≤ C₂₀₅ * ν.real (Ioc x (x + δ)) :=
          (div_le_iff₀ hν_pos).mp h205n
        have hns : (n : ℝ) / s ≤ r := (div_le_iff₀ hs.1).mpr (by linarith)
        dsimp only [bigJumpTerm, D]
        calc poissonWeight r s n * (qc.convolutionPower n).real (Ioc x' (x' + δ)) /
              (s * ν.real (Ioc x (x + δ)))
            ≤ poissonWeight r s n * (C₃₀₅ * (n : ℝ) * ν.real (Ioc x' (x' + δ))) /
                (s * ν.real (Ioc x (x + δ))) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h305n (poissonWeight_nonneg hrs_nn n)) hD_pos.le
          _ ≤ poissonWeight r s n * (C₃₀₅ * (n : ℝ) * (C₂₀₅ * ν.real (Ioc x (x + δ)))) /
                (s * ν.real (Ioc x (x + δ))) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hν_bd (by positivity))
                  (poissonWeight_nonneg hrs_nn n)) hD_pos.le
          _ = C₃₀₅ * C₂₀₅ * ((n : ℝ) / s) * poissonWeight r s n := by
              field_simp [hs.1.ne', hν_pos.ne']
          _ ≤ (C₃₀₅ * C₂₀₅ * r) * poissonWeight r s n := by
              have hnn : 0 ≤ C₃₀₅ * C₂₀₅ * poissonWeight r s n :=
                mul_nonneg (mul_nonneg hC₃₀₅.le hC₂₀₅.le) (poissonWeight_nonneg hrs_nn n)
              nlinarith
    · rw [ite_eq_right hcond]
      split_ifs
      · exact mul_nonneg (by positivity) (poissonWeight_nonneg hrs_nn n)
      · exact le_rfl
  have hsplit_eq : (∑' n : ℕ,
      if (n : ℝ) - r * s < -(R * b t) then bigJumpTerm ν s x δ n else 0) / D =
      ∑' n : ℕ, if (n : ℝ) - r * s < -(R * b t) then bigJumpTerm ν s x δ n / D else 0 := by
    rw [← tsum_div_const]
    exact tsum_congr fun n ↦ by split_ifs <;> simp
  rw [show s * ν.real (Ioc x (x + δ)) = D from rfl, hsplit_eq]
  calc ∑' n : ℕ, (if (n : ℝ) - r * s < -(R * b t) then bigJumpTerm ν s x δ n / D else 0)
      ≤ ∑' n : ℕ, (if R * b t ≤ |(n : ℝ) - r * s|
          then (C₃₀₅ * C₂₀₅ * r) * poissonWeight r s n else 0) :=
        (hsub_sum.div_const D |>.congr fun n ↦ by split_ifs <;> simp).tsum_le_tsum hpt htail_sum
    _ = (C₃₀₅ * C₂₀₅ * r) * ∑' n : ℕ, (if R * b t ≤ |(n : ℝ) - r * s|
          then poissonWeight r s n else 0) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by split_ifs <;> simp
    _ = (C₃₀₅ * C₂₀₅ * r) *
          (poissonMeasure (r * s).toNNReal).real {n : ℕ | R * b t ≤ |(n : ℝ) - r * s|} := by
        rw [poissonWeight_tsum_indicator_prob hrs_nn]
    _ ≤ (C₃₀₅ * C₂₀₅ * r) * (C₃₀₄₁ / R) := by
        gcongr; exact ht₁_bd t ht1 R hR s ⟨hs.1.le, hs.2⟩
    _ = C₃₀₅ * C₂₀₅ * r * C₃₀₄₁ / R := by ring

private lemma lemma_301_I3_bound (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    ∃ C₃ > 0, ∀ R ≥ (1 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x ≥ θ * t,
      ∀ δ ∈ Icc δ₀ δ₁,
        (∑' n : ℕ, if R * b t < (n : ℝ) - ν.real (Ioi 1) * s ∧
            (n : ℝ) - ν.real (Ioi 1) * s < x / (2 * bigJumpMean ν)
          then bigJumpTerm ν s x δ n else 0) /
          (s * ν.real (Ioc x (x + δ))) ≤ C₃ * Real.exp (-R / 2) := by
  let r := ν.real (Ioi 1); let m := bigJumpMean ν; let qc := centeredBigJumpProbMeasure ν
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hm_ge1 : 1 ≤ m := (bigJumpMean_ge_one hX hα hmom hloc).2
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge1
  obtain ⟨C₀, hC₀, t_b, ht_b_pos, ht_b⟩ := exists_scale_ratio_of_ge_mul hα hb hθ
  let θ₃ : ℝ := (2 * r / θ + 1 / m)⁻¹
  have hθ₃ : 0 < θ₃ := by positivity
  obtain ⟨C₃₀₅, hC₃₀₅, x₃₀₅, hx₃₀₅, h305⟩ :=
    prop_305_bound hX hα hb hloc hmom hθ₃ le_rfl hδ₀ hδ₀₁
  let η : ℝ := (2 * m * C₀)⁻¹
  have hη : 0 < η := by positivity
  obtain ⟨x₂₀₃, hx₂₀₃, h203⟩ := prop_203 hX.isLevyMeasure hα hb hloc hη hδ₀ hδ₀₁
  obtain ⟨t₃₀₆, ht₃₀₆, C₃₀₆, hC₃₀₆, h306⟩ := prop_306 hX hα hmom hb
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  obtain ⟨t_bt1, ht_bt1⟩ := eventually_atTop.mp
    ((hb.tendsto_atTop (zero_lt_one.trans hα.1)).eventually_ge_atTop 1)
  refine ⟨C₃₀₅ * r * Real.exp (η + 1 + r * Real.exp 2 * C₃₀₆), by positivity, fun R hR ↦ ?_⟩
  let T₀ := max t_b (max t₃₀₆ (max t_bt1 (max (2 * x₃₀₅ / θ) (max (2 * x₂₀₃ / θ) (X_ν / θ)))))
  filter_upwards [eventually_ge_atTop (max T₀ 1)] with t ht s hs x hx δ hδ
  have htT : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  have ht_b_le : t_b ≤ t := (le_max_left _ _).trans htT
  have ht_306 : t₃₀₆ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans htT)
  have ht_bt1_le : t_bt1 ≤ t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans htT))
  have hx_305 : 2 * x₃₀₅ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans htT))))).trans
    hx
  have hx_203 : 2 * x₂₀₃ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans htT)))))).trans hx
  have hx_ν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans htT)))))).trans hx
  have hx0 : 0 < x := (mul_pos hθ ht_pos).trans_le hx
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_of_mem hX hx0 (hX_ν x hx_ν) hδ
  have hbt_ge1 : 1 ≤ b t := ht_bt1 t ht_bt1_le
  have hbt_pos : 0 < b t := zero_lt_one.trans_le hbt_ge1
  have hbx_pos : 0 < b x := hb.pos x
  have hbt_bx : b t ≤ C₀ * b x := ht_b t ht_b_le x hx
  have hrs_pos : 0 < r * s := mul_pos hr_pos hs.1
  let D : ℝ := s * ν.real (Ioc x (x + δ))
  have hD_pos : 0 < D := mul_pos hs.1 hν_pos
  let u : ℝ := (b t)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hbt_pos
  have hu_le1 : u ≤ 1 := inv_le_one_of_one_le₀ hbt_ge1
  let g (n : ℕ) : ℝ :=
    if R * b t < (n : ℝ) - r * s ∧ (n : ℝ) - r * s < x / (2 * m)
    then bigJumpTerm ν s x δ n / D else 0
  have hf_sum : Summable (bigJumpTerm ν s x δ) :=
    (bigJumpLaw_real_Ioc_hasSum hX hloc hs.1.le x δ).summable
  have hg_sum : Summable g :=
    (hf_sum.div_const D).of_nonneg_of_le
      (fun n ↦ by
        dsimp only [g]; split_ifs
        · exact div_nonneg (bigJumpTerm_nonneg hs.1.le x δ n) hD_pos.le
        · exact le_rfl)
      (fun n ↦ by
        dsimp only [g]; split_ifs
        · exact le_rfl
        · exact div_nonneg (bigJumpTerm_nonneg hs.1.le x δ n) hD_pos.le)
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have hnot : ¬(R * b t < ((0 : ℕ) : ℝ) - r * s ∧ ((0 : ℕ) : ℝ) - r * s < x / (2 * m)) := by
      intro ⟨h1, _⟩; rw [Nat.cast_zero] at h1
      linarith [mul_pos (zero_lt_one.trans_le hR) hbt_pos, hrs_pos]
    rw [ite_eq_right hnot]
  let A : ℝ := C₃₀₅ * r * Real.exp (η - R / 2 + (1 - r * s) * u)
  let h (k : ℕ) : ℝ := A * (poissonWeight r s k * Real.exp (u * (k : ℝ)))
  have hh_hasSum : HasSum h (A * Real.exp ((Real.exp u - 1) * (r * s))) :=
    (hasSum_poissonWeight_exp hrs_pos.le u).mul_left A
  have hstep : ∀ k : ℕ, g (k + 1) ≤ h k := fun k ↦ by
    by_cases hcond : R * b t < ((k + 1 : ℕ) : ℝ) - r * s ∧
        ((k + 1 : ℕ) : ℝ) - r * s < x / (2 * m)
    · dsimp only [g]; rw [ite_eq_left hcond]
      let y : ℝ := m * (((k + 1 : ℕ) : ℝ) - r * s)
      have hy_lo : 0 < y := mul_pos hm_pos
        (lt_trans (mul_pos (zero_lt_one.trans_le hR) hbt_pos) hcond.1)
      have hy_hi : y < x / 2 := by
        dsimp only [y]
        have := (lt_div_iff₀ (mul_pos zero_lt_two hm_pos)).mp hcond.2
        linarith
      let x' : ℝ := x - y
      have hx'_ge_half : x / 2 ≤ x' := by dsimp only [x']; linarith
      have hx'_ge_x305 : x₃₀₅ ≤ x' := by linarith
      have hkn_le_x : ((k + 1 : ℕ) : ℝ) ≤ (r / θ + 1 / (2 * m)) * x := by
        have hrs_x : r * s ≤ (r / θ) * x := by
          calc r * s ≤ r * t := mul_le_mul_of_nonneg_left hs.2 hr_pos.le
            _ = (r / θ) * (θ * t) := by field_simp [hθ.ne']
            _ ≤ (r / θ) * x := mul_le_mul_of_nonneg_left hx (by positivity)
        have hdiff_x : ((k + 1 : ℕ) : ℝ) - r * s < 1 / (2 * m) * x := by
          linarith [hcond.2, show x / (2 * m) = 1 / (2 * m) * x by ring]
        linarith
      have hx'_ge_θ3 : θ₃ * ((k + 1 : ℕ) : ℝ) ≤ x' := by
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ (2 * r / θ + 1 / m) * x' := by
          calc ((k + 1 : ℕ) : ℝ) ≤ (r / θ + 1 / (2 * m)) * x := hkn_le_x
            _ ≤ (r / θ + 1 / (2 * m)) * (2 * x') :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (2 * r / θ + 1 / m) * x' := by ring
        calc θ₃ * ((k + 1 : ℕ) : ℝ) ≤ θ₃ * ((2 * r / θ + 1 / m) * x') :=
              mul_le_mul_of_nonneg_left h2 hθ₃.le
          _ = x' := by
              dsimp only [θ₃]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have h305k := h305 (k + 1) (Nat.succ_pos k) x' (max_le hx'_ge_x305 hx'_ge_θ3)
        δ hδ 0 ⟨by linarith [(hb.pos x').le], by linarith [(hb.pos x').le]⟩
      rw [sub_zero] at h305k
      have h203k := h203 x (by linarith) y ⟨hy_lo.le, hy_hi.le⟩ δ hδ
      have hη_exp : η * (y / b x + 1) ≤ (((k + 1 : ℕ) : ℝ) - r * s) * u - R / 2 + η := by
        have h1 : y / b x ≤ m * C₀ * (((k + 1 : ℕ) : ℝ) - r * s) / b t := by
          rw [div_le_div_iff₀ hbx_pos hbt_pos]
          dsimp only [y]
          have hd0 : 0 ≤ ((k + 1 : ℕ) : ℝ) - r * s := by
            linarith [mul_pos (zero_lt_one.trans_le hR) hbt_pos, hcond.1]
          calc m * (((k + 1 : ℕ) : ℝ) - r * s) * b t
              ≤ m * (((k + 1 : ℕ) : ℝ) - r * s) * (C₀ * b x) :=
                mul_le_mul_of_nonneg_left hbt_bx (mul_nonneg hm_pos.le hd0)
            _ = m * C₀ * (((k + 1 : ℕ) : ℝ) - r * s) * b x := by ring
        have h2 : η * (y / b x + 1) ≤ (((k + 1 : ℕ) : ℝ) - r * s) / (2 * b t) + η := by
          calc η * (y / b x + 1)
              ≤ η * (m * C₀ * (((k + 1 : ℕ) : ℝ) - r * s) / b t + 1) :=
                mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hη.le
            _ = (((k + 1 : ℕ) : ℝ) - r * s) / (2 * b t) + η := by
                dsimp only [η]
                field_simp [hm_pos.ne', (zero_lt_one.trans_le hC₀).ne', hbt_pos.ne']
        have h3 : 0 ≤ (((k + 1 : ℕ) : ℝ) - r * s - R * b t) / (2 * b t) :=
          div_nonneg (by linarith [hcond.1]) (by positivity)
        calc η * (y / b x + 1)
            ≤ (((k + 1 : ℕ) : ℝ) - r * s) / (2 * b t) + η := h2
          _ ≤ (((k + 1 : ℕ) : ℝ) - r * s) / (2 * b t) +
                (((k + 1 : ℕ) : ℝ) - r * s - R * b t) / (2 * b t) + η := by linarith
          _ = (((k + 1 : ℕ) : ℝ) - r * s) * u - R / 2 + η := by
              dsimp only [u]; field_simp [hbt_pos.ne']; ring
      have hwt := poissonWeight_succ_mul_inv hs.1.ne' k (r := r)
      have hν_bd : ν.real (Ioc x' (x' + δ)) ≤
          Real.exp ((((k + 1 : ℕ) : ℝ) - r * s) * u - R / 2 + η) * ν.real (Ioc x (x + δ)) :=
        (div_le_iff₀ hν_pos).mp (h203k.trans (Real.exp_le_exp.mpr hη_exp))
      calc bigJumpTerm ν s x δ (k + 1) / D
          = (poissonWeight r s (k + 1) / s) *
              ((qc.convolutionPower (k + 1)).real (Ioc x' (x' + δ)) /
                ν.real (Ioc x (x + δ))) := by
            dsimp only [bigJumpTerm, D, r, qc, m, x', y]; ring
        _ ≤ (poissonWeight r s (k + 1) / s) *
              (C₃₀₅ * ((k + 1 : ℕ) : ℝ) *
                Real.exp ((((k + 1 : ℕ) : ℝ) - r * s) * u - R / 2 + η)) := by
            refine mul_le_mul_of_nonneg_left ?_
              (div_nonneg (poissonWeight_nonneg hrs_pos.le (k + 1)) hs.1.le)
            refine (div_le_iff₀ hν_pos).mpr (h305k.trans ?_)
            calc C₃₀₅ * ((k + 1 : ℕ) : ℝ) * ν.real (Ioc x' (x' + δ))
                ≤ C₃₀₅ * ((k + 1 : ℕ) : ℝ) *
                    (Real.exp ((((k + 1 : ℕ) : ℝ) - r * s) * u - R / 2 + η) *
                      ν.real (Ioc x (x + δ))) :=
                  mul_le_mul_of_nonneg_left hν_bd (by positivity)
              _ = _ := by ring
        _ = h k := by
            rw [hwt]; dsimp only [h, A]
            have hcast : (((k + 1 : ℕ) : ℝ) - r * s) * u - R / 2 + η =
                (η - R / 2 + (1 - r * s) * u) + u * (k : ℝ) := by push_cast; ring
            rw [hcast, Real.exp_add]
            have hkn : (r / ((k : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) = r := by
              push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
            calc poissonWeight r s k * (r / ((k : ℝ) + 1)) *
                  (C₃₀₅ * ((k + 1 : ℕ) : ℝ) *
                    (Real.exp (η - R / 2 + (1 - r * s) * u) * Real.exp (u * (k : ℝ))))
                = C₃₀₅ * (r / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ)) *
                    Real.exp (η - R / 2 + (1 - r * s) * u) *
                    (poissonWeight r s k * Real.exp (u * (k : ℝ))) := by ring
              _ = _ := by rw [hkn]
    · dsimp only [g]; rw [ite_eq_right hcond]
      exact mul_nonneg (by dsimp only [A]; positivity)
        (mul_nonneg (poissonWeight_nonneg hrs_pos.le k) (Real.exp_pos _).le)
  have htsum_le : ∑' n : ℕ, g n ≤ A * Real.exp ((Real.exp u - 1) * (r * s)) :=
    (tsum_shift_le hg_sum hh_hasSum.summable hg0 hstep).trans_eq hh_hasSum.tsum_eq
  have hsplit_eq : (∑' n : ℕ, if R * b t < (n : ℝ) - r * s ∧ (n : ℝ) - r * s < x / (2 * m)
      then bigJumpTerm ν s x δ n else 0) / D = ∑' n : ℕ, g n := by
    rw [← tsum_div_const]; exact tsum_congr fun n ↦ by dsimp only [g]; split_ifs <;> simp
  have hexp_u := exp_sub_one_sub_le_of_le (u := u) (M := 1) zero_le_one hu_le1
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hexp_u
  have hmin_sq : min |u| (u ^ 2) ≤ u ^ 2 := min_le_right _ _
  have hmgf_bd : (Real.exp u - 1 - u) * (r * s) ≤ r * Real.exp 2 * C₃₀₆ := by
    have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
    calc (Real.exp u - 1 - u) * (r * s)
        ≤ (Real.exp 2 * u ^ 2) * (r * t) :=
          mul_le_mul (hexp_u.trans (mul_le_mul_of_nonneg_left hmin_sq (Real.exp_pos 2).le))
            (mul_le_mul_of_nonneg_left hs.2 hr_pos.le) hrs_pos.le (by positivity)
      _ = r * Real.exp 2 * (t / (b t) ^ 2) := by
          dsimp only [u]; rw [inv_pow]; ring
      _ ≤ r * Real.exp 2 * C₃₀₆ := by
          gcongr
          exact (le_add_of_nonneg_right (mul_nonneg ht_pos.le (integral_nonneg fun _ ↦
            le_min (sq_nonneg _) (abs_nonneg _)))).trans (h306 t ht_306)
  rw [show s * ν.real (Ioc x (x + δ)) = D from rfl, hsplit_eq]
  refine htsum_le.trans ?_
  dsimp only [A]
  rw [mul_assoc, ← Real.exp_add, mul_assoc (C₃₀₅ * r), ← Real.exp_add]
  have hcomb : (η - R / 2 + (1 - r * s) * u) + (Real.exp u - 1) * (r * s) ≤
      (η + 1 + r * Real.exp 2 * C₃₀₆) + (-R / 2) := by
    calc (η - R / 2 + (1 - r * s) * u) + (Real.exp u - 1) * (r * s)
        = η + u + (Real.exp u - 1 - u) * (r * s) - R / 2 := by ring
      _ ≤ η + 1 + r * Real.exp 2 * C₃₀₆ - R / 2 := by linarith
      _ = (η + 1 + r * Real.exp 2 * C₃₀₆) + (-R / 2) := by ring
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomb) (mul_nonneg hC₃₀₅.le hr_pos.le)

private lemma lemma_301_I4_bound (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) {ε₄ : ℝ} (hε₄ : 0 < ε₄) :
    ∀ᶠ t : ℝ in atTop, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x ≥ θ * t, ∀ δ ∈ Icc δ₀ δ₁,
      (∑' n : ℕ, if x / (2 * bigJumpMean ν) ≤ (n : ℝ) - ν.real (Ioi 1) * s
          then bigJumpTerm ν s x δ n else 0) /
        (s * ν.real (Ioc x (x + δ))) ≤ ε₄ := by
  let r := ν.real (Ioi 1); let m := bigJumpMean ν; let qc := centeredBigJumpProbMeasure ν
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hm_ge1 : 1 ≤ m := (bigJumpMean_ge_one hX hα hmom hloc).2
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge1
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  let u : ℝ := min 1 (θ / (4 * m * r * Real.exp 2))
  have hu_pos : 0 < u := lt_min zero_lt_one (by positivity)
  have hu_le1 : u ≤ 1 := min_le_left _ _
  obtain ⟨C₂₀₂, hC₂₀₂, x₂₀₂, _, h202⟩ :=
    prop_202 hX.isLevyMeasure hα hb hloc hδ₀
  have hpow_lim : Tendsto (fun x : ℝ ↦ C₂₀₂ * x ^ (-1 / α)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hα0)).const_mul C₂₀₂
  obtain ⟨X_α, hX_α⟩ := eventually_atTop.mp
    (hpow_lim.eventually (Iic_mem_nhds (by positivity : 0 < u / (8 * m))))
  have hlim_exp : Tendsto (fun t : ℝ ↦ 2 * r * Real.exp (-(u / (8 * m)) * (θ * t)))
      atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((tendsto_id.const_mul_atTop hθ).const_mul_atTop
        (by positivity : 0 < u / (8 * m))))).const_mul (2 * r)
    simpa [Function.comp_def, mul_assoc, neg_mul] using h1
  obtain ⟨T_A, hT_A⟩ := eventually_atTop.mp (hlim_exp.eventually_le_const hε₄)
  obtain ⟨C₃₀₄, hC₃₀₄, x₃₀₄, _, h304⟩ :=
    prop_304_bound hX hα hb hloc (K := 1) zero_le_one hδ₀ hδ₀₁ (ρ := 1 / 2) (by norm_num)
  have hgeom_lim : Tendsto (fun K : ℕ ↦ (3 / 2 * r * C₃₀₄) * (4 * (3 / 4 : ℝ) ^ K))
      atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)).const_mul 4
    simpa using ht.const_mul (3 / 2 * r * C₃₀₄)
  obtain ⟨K₀, hK₀⟩ := (hgeom_lim.eventually_le_const hε₄).exists
  obtain ⟨X_bx, hX_bx⟩ := eventually_atTop.mp ((hb.tendsto_atTop hα0).eventually_ge_atTop (m / 2))
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  let T₀ := max T_A (max (x₂₀₂ / θ) (max (X_α / θ) (max (x₃₀₄ / θ) (max (X_bx / θ)
    (max (X_ν / θ) (max (((K₀ : ℝ) + 1) * (2 * m) / θ) 1))))))
  filter_upwards [eventually_ge_atTop T₀] with t ht s hs x hx δ hδ
  have htT_A : T_A ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))))))
  have hx0 : 0 < x := (mul_pos hθ ht_pos).trans_le hx
  have hx_202 : x₂₀₂ ≤ x := ((div_le_iff₀' hθ).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans ht))).trans hx
  have hx_α : X_α ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).trans hx
  have hx_304 : x₃₀₄ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))).trans hx
  have hx_bx : X_bx ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht)))))).trans hx
  have hx_ν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))))).trans hx
  have hx_K0 : ((K₀ : ℝ) + 1) * (2 * m) ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))))))).trans
    hx
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_of_mem hX hx0 (hX_ν x hx_ν) hδ
  have hrs_pos : 0 < r * s := mul_pos hr_pos hs.1
  let D : ℝ := s * ν.real (Ioc x (x + δ))
  have hD_pos : 0 < D := mul_pos hs.1 hν_pos
  have hf_sum : Summable (bigJumpTerm ν s x δ) :=
    (bigJumpLaw_real_Ioc_hasSum hX hloc hs.1.le x δ).summable
  have hsub_sum : Summable (fun n : ℕ ↦
      if x / (2 * m) ≤ (n : ℝ) - r * s then bigJumpTerm ν s x δ n else 0) :=
    hf_sum.of_nonneg_of_le
      (fun n ↦ by split_ifs <;> [exact bigJumpTerm_nonneg hs.1.le x δ n; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact bigJumpTerm_nonneg hs.1.le x δ n])
  rcases le_or_gt (1 / (2 * r)) s with hs_ge | hs_lt
  · have h_mgf := hasSum_poissonWeight_exp hrs_pos.le u
    let c := Real.exp (-u * (x / (2 * m)) - u * (r * s))
    have hpt : ∀ n : ℕ, (if x / (2 * m) ≤ (n : ℝ) - r * s then bigJumpTerm ν s x δ n else 0) ≤
        c * (poissonWeight r s n * Real.exp (u * (n : ℝ))) := fun n ↦ by
      by_cases hcond : x / (2 * m) ≤ (n : ℝ) - r * s
      · rw [ite_eq_left hcond]
        have h1 : 1 ≤ Real.exp (u * ((n : ℝ) - r * s - x / (2 * m))) :=
          Real.one_le_exp (mul_nonneg hu_pos.le (by linarith))
        have hpr : ((centeredBigJumpProbMeasure ν).convolutionPower n).real
            (Ioc (x - m * ((n : ℝ) - r * s)) (x - m * ((n : ℝ) - r * s) + δ)) ≤ 1 := by
          let : IsProbabilityMeasure (centeredBigJumpProbMeasure ν) :=
            isProbabilityMeasure_centeredBigJumpProbMeasure hX hloc
          exact (measureReal_mono (subset_univ _) (by simp)).trans_eq probReal_univ
        calc bigJumpTerm ν s x δ n
            ≤ poissonWeight r s n := by
              dsimp only [bigJumpTerm]
              exact mul_le_of_le_one_right (poissonWeight_nonneg hrs_pos.le n) hpr
          _ ≤ poissonWeight r s n * Real.exp (u * ((n : ℝ) - r * s - x / (2 * m))) :=
              le_mul_of_one_le_right (poissonWeight_nonneg hrs_pos.le n) h1
          _ = c * (poissonWeight r s n * Real.exp (u * (n : ℝ))) := by
              dsimp only [c]
              rw [show u * ((n : ℝ) - r * s - x / (2 * m)) =
                (-u * (x / (2 * m)) - u * (r * s)) + u * (n : ℝ) by ring, Real.exp_add]
              ring
      · rw [ite_eq_right hcond]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (poissonWeight_nonneg hrs_pos.le n) (Real.exp_pos _).le)
    have htsum_bd : (∑' n : ℕ, if x / (2 * m) ≤ (n : ℝ) - r * s
        then bigJumpTerm ν s x δ n else 0) ≤ Real.exp (-(u / (4 * m)) * x) := by
      have h1 := hsub_sum.tsum_le_tsum hpt (h_mgf.summable.mul_left c)
      rw [tsum_mul_left, h_mgf.tsum_eq] at h1
      refine h1.trans ?_
      dsimp only [c]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hexp_u := exp_sub_one_sub_le_of_le (u := u) (M := 1) zero_le_one hu_le1
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at hexp_u
      have hmin_sq : min |u| (u ^ 2) ≤ u ^ 2 := min_le_right _ _
      have hrs_x : r * s ≤ (r / θ) * x := by
        calc r * s ≤ r * t := mul_le_mul_of_nonneg_left hs.2 hr_pos.le
          _ = (r / θ) * (θ * t) := by field_simp [hθ.ne']
          _ ≤ (r / θ) * x := mul_le_mul_of_nonneg_left hx (by positivity)
      have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
      have hbd1 : (Real.exp u - 1 - u) * (r * s) ≤ (Real.exp 2 * u ^ 2 * (r / θ)) * x :=
        calc (Real.exp u - 1 - u) * (r * s)
            ≤ (Real.exp 2 * u ^ 2) * ((r / θ) * x) :=
              mul_le_mul (hexp_u.trans (mul_le_mul_of_nonneg_left hmin_sq (Real.exp_pos 2).le))
                hrs_x hrs_pos.le (by positivity)
          _ = (Real.exp 2 * u ^ 2 * (r / θ)) * x := by ring
      have hu_bound : Real.exp 2 * (r / θ) * u ≤ 1 / (4 * m) := by
        have hmin2 : u ≤ θ / (4 * m * r * Real.exp 2) := min_le_right _ _
        calc Real.exp 2 * (r / θ) * u
            ≤ Real.exp 2 * (r / θ) * (θ / (4 * m * r * Real.exp 2)) :=
              mul_le_mul_of_nonneg_left hmin2 (by positivity)
          _ = 1 / (4 * m) := by
              calc Real.exp 2 * (r / θ) * (θ / (4 * m * r * Real.exp 2))
                  = (θ / θ) * (r / r) * (Real.exp 2 / Real.exp 2) * (1 / (4 * m)) := by ring
                _ = 1 * 1 * 1 * (1 / (4 * m)) := by
                    rw [div_self hθ.ne', div_self hr_pos.ne', div_self (Real.exp_pos 2).ne']
                _ = 1 / (4 * m) := by ring
      calc -u * (x / (2 * m)) - u * (r * s) + (Real.exp u - 1) * (r * s)
          = (Real.exp u - 1 - u) * (r * s) - u * (x / (2 * m)) := by ring
        _ ≤ (Real.exp 2 * u ^ 2 * (r / θ)) * x - u * (x / (2 * m)) := by linarith [hbd1]
        _ = u * (Real.exp 2 * (r / θ) * u - 1 / (2 * m)) * x := by ring
        _ ≤ u * (1 / (4 * m) - 1 / (2 * m)) * x := by gcongr
        _ = -(u / (4 * m)) * x := by ring
    have h202_x := h202 x hx_202 (ENNReal.ofReal δ) (ENNReal.ofReal_le_ofReal hδ.1)
    rw [localWindow_ofReal_of_nonneg x (hδ₀.le.trans hδ.1)] at h202_x
    have hpow_le : C₂₀₂ * x ^ (1 - 1 / α) ≤ (u / (8 * m)) * x := by
      calc C₂₀₂ * x ^ (1 - 1 / α)
          = C₂₀₂ * (x ^ (-1 / α) * x) := by
            rw [sub_eq_add_neg, add_comm, Real.rpow_add hx0, Real.rpow_one, neg_div]
        _ = (C₂₀₂ * x ^ (-1 / α)) * x := by ring
        _ ≤ (u / (8 * m)) * x := mul_le_mul_of_nonneg_right (hX_α x hx_α) hx0.le
    have hs_inv : s⁻¹ ≤ 2 * r := (inv_le_iff_one_le_mul₀ hs.1).mpr
      (by have := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hs_ge; linarith)
    calc (∑' n : ℕ, if x / (2 * m) ≤ (n : ℝ) - r * s then bigJumpTerm ν s x δ n else 0) / D
        = s⁻¹ * (∑' n : ℕ, if x / (2 * m) ≤ (n : ℝ) - r * s
            then bigJumpTerm ν s x δ n else 0) * (ν.real (Ioc x (x + δ)))⁻¹ := by
          dsimp only [D]; ring
      _ ≤ (2 * r) * Real.exp (-(u / (4 * m)) * x) * Real.exp (C₂₀₂ * x ^ (1 - 1 / α)) := by
          have htsum_nn : 0 ≤ ∑' n : ℕ,
              if x / (2 * m) ≤ (n : ℝ) - r * s then bigJumpTerm ν s x δ n else 0 :=
            tsum_nonneg fun n ↦ by
              split_ifs <;> [exact bigJumpTerm_nonneg hs.1.le x δ n; exact le_rfl]
          have hinv_le : (ν.real (Ioc x (x + δ)))⁻¹ ≤ Real.exp (C₂₀₂ * x ^ (1 - 1 / α)) :=
            (inv_le_iff_one_le_mul₀ hν_pos).mpr (by
              have h1 := mul_le_mul_of_nonneg_left h202_x
                (Real.exp_pos (C₂₀₂ * x ^ (1 - 1 / α))).le
              rwa [← Real.exp_add, show C₂₀₂ * x ^ (1 - 1 / α) + -C₂₀₂ * x ^ (1 - 1 / α) = 0
                by ring, Real.exp_zero] at h1)
          exact mul_le_mul (mul_le_mul hs_inv htsum_bd htsum_nn (by positivity)) hinv_le
            (inv_nonneg.mpr hν_pos.le) (by positivity)
      _ = 2 * r * Real.exp (-(u / (4 * m)) * x + C₂₀₂ * x ^ (1 - 1 / α)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 2 * r * Real.exp (-(u / (8 * m)) * x) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          calc -(u / (4 * m)) * x + C₂₀₂ * x ^ (1 - 1 / α)
              ≤ -(u / (4 * m)) * x + (u / (8 * m)) * x := add_le_add le_rfl hpow_le
            _ = -(u / (8 * m)) * x := by ring
      _ ≤ 2 * r * Real.exp (-(u / (8 * m)) * (θ * t)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_mul, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left hx (by positivity))
      _ ≤ ε₄ := hT_A t htT_A
  · let g (n : ℕ) : ℝ :=
      if x / (2 * m) ≤ (n : ℝ) - r * s then bigJumpTerm ν s x δ n / D else 0
    have hg_sum : Summable g :=
      (hsub_sum.div_const D).congr fun n ↦ by dsimp only [g]; split_ifs <;> simp
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have hnot : ¬(x / (2 * m) ≤ ((0 : ℕ) : ℝ) - r * s) := fun h ↦ by
        have hx2m : 0 < x / (2 * m) := div_pos hx0 (mul_pos zero_lt_two hm_pos)
        linarith [hrs_pos]
      rw [ite_eq_right hnot]
    let C := 3 / 2 * r * C₃₀₄
    let h (k : ℕ) : ℝ := if K₀ ≤ k then C * (3 / 4 : ℝ) ^ k else 0
    have hgeom_sum : Summable (fun k : ℕ ↦ C * (3 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
    have hh_sum : Summable h :=
      hgeom_sum.of_nonneg_of_le (fun k ↦ by dsimp only [h]; split_ifs <;> positivity)
        (fun k ↦ by dsimp only [h]; split_ifs <;> [exact le_rfl; positivity])
    have hstep : ∀ k : ℕ, g (k + 1) ≤ h k := fun k ↦ by
      by_cases hcond : x / (2 * m) ≤ ((k + 1 : ℕ) : ℝ) - r * s
      · have hk_ge : K₀ ≤ k := by
          have hk1 : (K₀ : ℝ) + 1 ≤ x / (2 * m) :=
            (le_div_iff₀ (mul_pos zero_lt_two hm_pos)).mpr hx_K0
          have hk_real : (K₀ : ℝ) < (k : ℝ) + 1 := by push_cast at hcond; linarith
          have : K₀ < k + 1 := by exact_mod_cast hk_real
          omega
        dsimp only [g, h]; rw [ite_eq_left hcond, ite_eq_left hk_ge]
        have hrs_half : r * s < 1 / 2 := (lt_div_iff₀' hr_pos).mp (by
          calc s < 1 / (2 * r) := hs_lt
            _ = (1 / 2) / r := by ring)
        have hmem_y : -(m * r * s) ∈ Icc (-1 * b x) (1 * b x) := by
          have hmrs_bd : m * r * s ≤ m / 2 := by nlinarith [hm_pos]
          have hm_bx : m / 2 ≤ b x := hX_bx x hx_bx
          exact ⟨by linarith, by linarith [mul_nonneg hm_pos.le hrs_pos.le, hb.pos x]⟩
        have h304n := h304 (k + 1) (Nat.succ_pos k) x hx_304 δ hδ (-(m * r * s)) hmem_y
        rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, sub_neg_eq_add] at h304n
        have hconv_eq : ((centeredBigJumpProbMeasure ν).convolutionPower (k + 1)).real
            (Ioc (x - m * (((k + 1 : ℕ) : ℝ) - r * s))
              (x - m * (((k + 1 : ℕ) : ℝ) - r * s) + δ)) =
            ((bigJumpProbMeasure ν).convolutionPower (k + 1)).real
              (Ioc (x + m * r * s) (x + m * r * s + δ)) := by
          rw [convolutionPower_centeredBigJumpProbMeasure_real_Ioc hX hloc (k + 1)]
          congr 2 <;> ring
        have hwt := poissonWeight_succ_mul_inv hs.1.ne' k (r := r)
        have hk1_le : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hwt_le : poissonWeight r s (k + 1) / s ≤ r * (1 / 2 : ℝ) ^ k := by
          rw [hwt]
          have hexp1 : Real.exp (-(r * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
          have hpw_le : poissonWeight r s k ≤ (1 / 2 : ℝ) ^ k := by
            dsimp only [poissonWeight]
            calc Real.exp (-(r * s)) * (r * s) ^ k / (k.factorial : ℝ)
                ≤ Real.exp (-(r * s)) * (r * s) ^ k :=
                  div_le_self (mul_nonneg (Real.exp_pos _).le (pow_nonneg hrs_pos.le k)) hfac1
              _ ≤ 1 * (1 / 2 : ℝ) ^ k :=
                  mul_le_mul hexp1 (pow_le_pow_left₀ hrs_pos.le hrs_half.le k)
                    (pow_nonneg hrs_pos.le k) zero_le_one
              _ = (1 / 2 : ℝ) ^ k := one_mul _
          calc poissonWeight r s k * (r / ((k : ℝ) + 1))
              ≤ poissonWeight r s k * r :=
                mul_le_mul_of_nonneg_left (div_le_self hr_pos.le hk1_le)
                  (poissonWeight_nonneg hrs_pos.le k)
            _ ≤ (1 / 2 : ℝ) ^ k * r := mul_le_mul_of_nonneg_right hpw_le hr_pos.le
            _ = r * (1 / 2 : ℝ) ^ k := mul_comm _ _
        calc bigJumpTerm ν s x δ (k + 1) / D
            = (poissonWeight r s (k + 1) / s) *
                (((centeredBigJumpProbMeasure ν).convolutionPower (k + 1)).real
                  (Ioc (x - m * (((k + 1 : ℕ) : ℝ) - r * s))
                    (x - m * (((k + 1 : ℕ) : ℝ) - r * s) + δ)) / ν.real (Ioc x (x + δ))) := by
              dsimp only [bigJumpTerm, D, r, m]; ring
          _ ≤ (r * (1 / 2 : ℝ) ^ k) * (C₃₀₄ * (3 / 2 : ℝ) ^ (k + 1)) := by
              gcongr; rw [hconv_eq]; exact (div_le_iff₀ hν_pos).mpr h304n
          _ = C * (3 / 4 : ℝ) ^ k := by
              dsimp only [C]; rw [pow_succ]
              calc r * (1 / 2 : ℝ) ^ k * (C₃₀₄ * ((3 / 2 : ℝ) ^ k * (3 / 2)))
                  = (3 / 2 * r * C₃₀₄) * ((1 / 2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k) := by ring
                _ = 3 / 2 * r * C₃₀₄ * (3 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      · dsimp only [g, h]; rw [ite_eq_right hcond]; split_ifs <;> positivity
    have hsplit_eq : (∑' n : ℕ, if x / (2 * m) ≤ (n : ℝ) - r * s
        then bigJumpTerm ν s x δ n else 0) / D = ∑' n : ℕ, g n := by
      rw [← tsum_div_const]; exact tsum_congr fun n ↦ by dsimp only [g]; split_ifs <;> simp
    have htail_eq : ∑' k : ℕ, h k = C * (4 * (3 / 4 : ℝ) ^ K₀) := by
      rw [← hh_sum.sum_add_tsum_nat_add K₀]
      have hzero : ∑ k ∈ Finset.range K₀, h k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        dsimp only [h]; rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hk))]
      have hshift : (fun m : ℕ ↦ h (m + K₀)) =
          fun m : ℕ ↦ (C * (3 / 4 : ℝ) ^ K₀) * (3 / 4 : ℝ) ^ m := by
        ext m; dsimp only [h]; rw [ite_eq_left (Nat.le_add_left K₀ m), pow_add]; ring
      rw [hzero, zero_add, hshift, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    rw [show s * ν.real (Ioc x (x + δ)) = D from rfl, hsplit_eq]
    exact (tsum_shift_le hg_sum hh_sum hg0 hstep).trans (htail_eq.le.trans hK₀)

private lemma lemma_301_tendsto_zero (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    Tendsto (fun t : ℝ ↦ ⨆ s ∈ Ioc (0 : ℝ) t, ⨆ x ∈ Ici (θ * t), ⨆ δ ∈ Icc δ₀ δ₁,
      ‖(bigJumpLaw ν s).real (Ioc x (x + δ)) / (s * ν.real (Ioc x (x + δ))) - 1‖ₑ)
      atTop (𝓝 0) := by
  let r := ν.real (Ioi 1); let m := bigJumpMean ν
  obtain ⟨hr_pos, _, _⟩ := bigJumpMeasure_Ioi_one_pos hX hloc
  have hm_ge1 : 1 ≤ m := (bigJumpMean_ge_one hX hα hmom hloc).2
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge1
  obtain ⟨C₃₀₄₁, hC₃₀₄₁, t₁, ht₁_pos, ht₁_bd⟩ := prop_3041_unfold hX hα hmom hb hr_pos
  obtain ⟨C₂, hC₂, hI₂⟩ := lemma_301_I2_bound hX hα hb hloc hmom hθ hδ₀ hδ₀₁ ht₁_pos
    fun t ht K hK ↦ (ht₁_bd t ht K hK).1
  obtain ⟨C₃, hC₃, hI₃⟩ := lemma_301_I3_bound hX hα hb hloc hmom hθ hδ₀ hδ₀₁
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  refine tendsto_enorm_zero'' fun ε hε ↦ ?_
  have hlim_exp : Tendsto (fun R : ℝ ↦ C₃ * Real.exp (-R / 2)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const two_pos))).const_mul C₃
    simpa [Function.comp_def, neg_div] using h1
  obtain ⟨R₀, hR₀⟩ := (hlim_exp.eventually_le_const (by positivity : 0 < ε / 5)).exists
  let R : ℝ := max 1 (max (5 * C₃₀₄₁ / ε) (max (5 * C₂ * C₃₀₄₁ / ε) R₀))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_I1 : C₃₀₄₁ / R ≤ ε / 5 := (div_le_iff₀ (zero_lt_one.trans_le hR1)).mpr (by
    have h1 : 5 * C₃₀₄₁ / ε ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith [(div_le_iff₀ hε).mp h1])
  have hR_I2 : C₂ * C₃₀₄₁ / R ≤ ε / 5 := (div_le_iff₀ (zero_lt_one.trans_le hR1)).mpr (by
    have h1 : 5 * C₂ * C₃₀₄₁ / ε ≤ R :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    nlinarith [(div_le_iff₀ hε).mp h1])
  have hR_I3 : C₃ * Real.exp (-R / 2) ≤ ε / 5 := by
    have hR0 : R₀ ≤ R :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc C₃ * Real.exp (-R / 2) ≤ C₃ * Real.exp (-R₀ / 2) := by gcongr
      _ ≤ ε / 5 := hR₀
  have h1 := lemma_301_I1_bound hX hα hb hloc hmom hθ hδ₀ hδ₀₁ ht₁_pos
    (fun t ht K hK ↦ (ht₁_bd t ht K hK).2) hR1 (by positivity : 0 < ε / 5)
  have h2 := hI₂ R hR1
  have h3 := hI₃ R hR1
  have h4 := lemma_301_I4_bound hX hα hb hloc hmom hθ hδ₀ hδ₀₁ (by positivity : 0 < ε / 5)
  have h5 := scale_mul_eventually_le hb (K := R) (c := θ / (4 * m)) (by positivity)
  filter_upwards [eventually_ge_atTop (max (X_ν / θ) 1), h1, h2, h3, h4, h5]
    with t ht ht1 ht2 ht3 ht4 hRbt
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  refine iSup₂_le fun s hs ↦ iSup₂_le fun x hx ↦ iSup₂_le fun δ hδ ↦ ?_
  have hx0 : 0 < x := (mul_pos hθ ht_pos).trans_le hx
  have hxx_ν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans ht)).trans hx
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_of_mem hX hx0 (hX_ν x hxx_ν) hδ
  have hD_pos : 0 < s * ν.real (Ioc x (x + δ)) := mul_pos hs.1 hν_pos
  have hRbx : R * b t < x / (2 * bigJumpMean ν) := by
    have h_mul : (θ / (4 * m)) * t < (θ * t) / (2 * m) := by
      have : 0 < θ * t / (4 * m) := by positivity
      linarith [show (θ * t) / (2 * m) = (θ / (4 * m)) * t + θ * t / (4 * m) by ring]
    have h_div : (θ * t) / (2 * m) ≤ x / (2 * m) :=
      div_le_div_of_nonneg_right hx (by positivity)
    exact (hRbt.trans_lt h_mul).trans_le h_div
  have hsplit := tsum_bigJumpTerm_partition hX hloc hs.1.le hx0 (hb.pos t) hR1 hm_pos (δ := δ)
    hRbx
  dsimp only at hsplit
  rw [hsplit]
  set I₁ := ∑' n : ℕ, if |(n : ℝ) - r * s| ≤ R * b t then bigJumpTerm ν s x δ n else 0
  set I₂ := ∑' n : ℕ, if (n : ℝ) - r * s < -(R * b t) then bigJumpTerm ν s x δ n else 0
  set I₃ := ∑' n : ℕ, if R * b t < (n : ℝ) - r * s ∧ (n : ℝ) - r * s < x / (2 * m)
    then bigJumpTerm ν s x δ n else 0
  set I₄ := ∑' n : ℕ, if x / (2 * m) ≤ (n : ℝ) - r * s then bigJumpTerm ν s x δ n else 0
  set D := s * ν.real (Ioc x (x + δ))
  have hI2_nn : 0 ≤ I₂ / D := div_nonneg (tsum_nonneg fun n ↦ by
    split_ifs <;> [exact bigJumpTerm_nonneg hs.1.le x δ n; exact le_rfl]) hD_pos.le
  have hI3_nn : 0 ≤ I₃ / D := div_nonneg (tsum_nonneg fun n ↦ by
    split_ifs <;> [exact bigJumpTerm_nonneg hs.1.le x δ n; exact le_rfl]) hD_pos.le
  have hI4_nn : 0 ≤ I₄ / D := div_nonneg (tsum_nonneg fun n ↦ by
    split_ifs <;> [exact bigJumpTerm_nonneg hs.1.le x δ n; exact le_rfl]) hD_pos.le
  have hdiff : ((I₁ + I₂ + I₃ + I₄) / D - 1) = (I₁ / D - 1) + I₂ / D + I₃ / D + I₄ / D := by
    ring
  have htri : |((I₁ + I₂ + I₃ + I₄) / D - 1)| ≤
      |I₁ / D - 1| + I₂ / D + I₃ / D + I₄ / D := by
    rw [hdiff]
    have htri1 := abs_add_le ((I₁ / D - 1) + I₂ / D + I₃ / D) (I₄ / D)
    have htri2 := abs_add_le ((I₁ / D - 1) + I₂ / D) (I₃ / D)
    have htri3 := abs_add_le (I₁ / D - 1) (I₂ / D)
    rw [abs_of_nonneg hI4_nn] at htri1
    rw [abs_of_nonneg hI3_nn] at htri2
    rw [abs_of_nonneg hI2_nn] at htri3
    linarith
  have b1 := (ht1 s hs x hx δ hδ).trans (add_le_add hR_I1 le_rfl)
  have b2 := (ht2 s hs x hx δ hδ).trans hR_I2
  have b3 := (ht3 s hs x hx δ hδ).trans hR_I3
  have b4 := ht4 s hs x hx δ hδ
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Lemma 3.2(1)** (`\label{Lemma.301}`, `\label{eqn.301}`, L680–686): uniform local
large-deviation asymptotics for the compensated big-jump compound-Poisson marginal law
`bigJumpLaw ν s` over $s \in (0, t]$, $x \ge \theta t$, $|y| \le K b(x)$, and
$\delta \in [\delta_0, \delta_1]$ as $t \to \infty$. -/
theorem lemma_301_tendsto (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ K δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    Tendsto (fun t : ℝ ↦ ⨆ s ∈ Ioc (0 : ℝ) t, ⨆ x ∈ Ici (θ * t),
      ⨆ y ∈ Icc (-K * b x) (K * b x), ⨆ δ ∈ Icc δ₀ δ₁,
        ‖(bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
          (s * ν.real (Ioc x (x + δ))) - 1‖ₑ) atTop (𝓝 0) := by
  refine tendsto_enorm_zero'' fun ε hε ↦ ?_
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h0_lt := (ENNReal.tendsto_nhds_zero.mp
    (lemma_301_tendsto_zero hX hα hb hloc hmom (half_pos hθ) hδ₀ hδ₀₁))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    (scale_mul_eventually_le hb (K := K) (c := 1 / 2) (by norm_num)).and <|
    (hloc.eventually_measureReal_pos hδ₀).and <|
    prop_205_insensitivity_eventually_lt hX.isLevyMeasure hα hb hloc hK hδ₀ hδ₀₁ hη
  filter_upwards [eventually_ge_atTop (max (X₀ / θ) 1), h0_lt] with t ht h0t
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
  refine iSup₂_le fun s hs ↦ iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ ?_
  have hx_X0 : X₀ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans ht)).trans hx
  obtain ⟨hx0, hKb, hνx_pos, hins⟩ := hX₀ x hx_X0
  have hxy_half : x / 2 ≤ x - y := by linarith [hy.2]
  have hxy_mem : x - y ∈ Ici ((θ / 2) * t) := by
    change (θ / 2) * t ≤ x - y; linarith [mem_Ici.mp hx]
  have hν_x_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_of_mem hX hx0 hνx_pos hδ
  have h0_xy := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp
    ((iSup₂_le_iff.mp h0t) s hs)) (x - y) hxy_mem)) δ hδ
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at h0_xy
  have h_ins := hins y hy δ hδ
  have hν_xy_pos : 0 < ν.real (Ioc (x - y) (x - y + δ)) := by
    have hlt := (abs_lt.mp h_ins).1
    have hη1 : η ≤ 1 / 2 := min_le_right _ _
    have hdiv : 1 / 2 < ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by linarith
    exact mul_pos (by positivity) hν_x_pos |>.trans ((lt_div_iff₀ hν_x_pos).mp hdiv)
  have hid : (bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
      (s * ν.real (Ioc x (x + δ))) - 1 =
      ((bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
        (s * ν.real (Ioc (x - y) (x - y + δ))) - 1) *
        (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))) +
      (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1) := by
    field_simp [hs.1.ne', hν_x_pos.ne', hν_xy_pos.ne']; ring
  have hrat_nn : 0 ≤ ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by positivity
  have hrat_le : ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) ≤ 3 / 2 := by
    have := (abs_lt.mp h_ins).2; linarith [min_le_right (ε / 4) (1 / 2)]
  have htri : |(bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
      (s * ν.real (Ioc x (x + δ))) - 1| ≤ ε := by
    rw [hid]
    calc |(_ : ℝ) * _ + _|
        ≤ |(bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
            (s * ν.real (Ioc (x - y) (x - y + δ))) - 1| *
            |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))| +
          |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ η * (3 / 2) + η := by
          rw [abs_of_nonneg hrat_nn]
          exact add_le_add (mul_le_mul h0_xy hrat_le hrat_nn hη.le) h_ins.le
      _ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 2)]
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal htri

/-- **Lemma 3.2(2)** (`\label{Lemma.301}`, `\label{eqn.3011}`, L687–691): uniform one-sided
linear-in-$s$ upper bound on $\mathbf{P}(Z_s \in x - y + \Delta_\delta) /
(s \cdot \nu(x + \Delta_\delta))$ for all $s \in (0, t]$, $x \ge \theta t$, $y \le K b(x)$, and
$\delta \in [\delta_0, \delta_1]$. -/
theorem lemma_301_bound (hX : IsCenteredLevyProcess P X σ ν) (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    {θ K δ₀ δ₁ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) (hδ₀₁ : δ₀ ≤ δ₁) :
    ∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x ≥ θ * t,
      ∀ y ≤ K * b x, ∀ δ ∈ Icc δ₀ δ₁,
        (bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
          (s * ν.real (Ioc x (x + δ))) ≤ C := by
  have h1 := (ENNReal.tendsto_nhds_zero.mp
    (lemma_301_tendsto hX hα hb hloc hmom hθ (le_max_of_le_left hK : 0 ≤ max K 1)
      hδ₀ hδ₀₁)) (ENNReal.ofReal 1) (ENNReal.ofReal_pos.mpr zero_lt_one)
  have h2 := (ENNReal.tendsto_nhds_zero.mp
    (lemma_301_tendsto_zero hX hα hb hloc hmom hθ hδ₀ hδ₀₁))
    (ENNReal.ofReal 1) (ENNReal.ofReal_pos.mpr zero_lt_one)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp h1
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp h2
  obtain ⟨x₀, hx₀, C₀, hC₀, h205⟩ := prop_205_ratio_bound hX.isLevyMeasure hα hb hloc hδ₀ hδ₀₁
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  let t₀ := max t₁ (max t₂ (max (x₀ / θ) (max (X_ν / θ) 1)))
  refine ⟨max 2 (2 * C₀), by positivity, t₀, by positivity, fun t ht s hs x hx y hy δ hδ ↦ ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht2 : t₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))
  have hx0 : 0 < x := (mul_pos hθ ht_pos).trans_le hx
  have hx_x0 : x₀ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).trans hx
  have hx_ν : X_ν ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))).trans hx
  have hν_x_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_of_mem hX hx0 (hX_ν x hx_ν) hδ
  by_cases hy_lo : -b x ≤ y
  · have hmax1 : 1 * b x ≤ max K 1 * b x :=
      mul_le_mul_of_nonneg_right (le_max_right K 1) (hb.pos x).le
    have hy_mem : y ∈ Icc (-max K 1 * b x) (max K 1 * b x) :=
      ⟨by linarith [hmax1, hy_lo],
       hy.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (hb.pos x).le)⟩
    have hstep := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
      ((iSup₂_le_iff.mp (ht₁ t ht1)) s hs)) x hx)) y hy_mem)) δ hδ
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hstep
    exact (by linarith [(abs_le.mp hstep).2] : _ ≤ (2 : ℝ)).trans (le_max_left _ _)
  · have hy_lt : y < -b x := not_le.mp hy_lo
    have hxy_ge : x ≤ x - y := by linarith [hb.pos x]
    have hstep0 := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp (ht₂ t ht2)) s hs))
      (x - y) (hx.trans hxy_ge))) δ hδ
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hstep0
    have hle2 : (bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
        (s * ν.real (Ioc (x - y) (x - y + δ))) ≤ 2 := by linarith [(abs_le.mp hstep0).2]
    have hrat := h205 x hx_x0 (x - y) hxy_ge δ hδ
    have hν_xy_pos : 0 < ν.real (Ioc (x - y) (x - y + δ)) :=
      levy_Ioc_pos_of_mem hX (hx0.trans_le hxy_ge) (hX_ν (x - y) (hx_ν.trans hxy_ge)) hδ
    have hmul := mul_le_mul hle2 hrat (by positivity) (by norm_num)
    have hid : ((bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) /
        (s * ν.real (Ioc (x - y) (x - y + δ)))) *
        (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))) =
        (bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ)) / (s * ν.real (Ioc x (x + δ))) := by
      field_simp [hs.1.ne', hν_x_pos.ne', hν_xy_pos.ne']
    rw [hid] at hmul
    exact hmul.trans (le_max_right _ _)

end BigJumpCompoundPoissonAPI

end Papers.arxiv_2608_11637
