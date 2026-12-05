module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.DyadicSpaces
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Dyadic Borel--Cantelli Device and Deterministic Full-Series Volterra Assembly

Formalizes the dyadic first-Borel--Cantelli device and the
deterministic full-series Volterra assembly and cutoff-convergence framework used in
Theorem `thm:pathwise` (`\eqref{eq:path-uniform}`, `\eqref{eq:path-conv}`) of `arXiv:2606.26065`
("Localized Centered Second-Chaos Operators").

## Main declarations

* `Papers.arxiv_2606_26065.Triads`,
  `Papers.arxiv_2606_26065.summable_dyadicScale_triad_neg_rpow`: admissible dyadic triples
  and inverse-power dyadic triple summability.
* `Papers.arxiv_2606_26065.dyadic_borel_cantelli_device_measurable`,
  `Papers.arxiv_2606_26065.dyadic_borel_cantelli_device_measurable_of_memLp`,
  `Papers.arxiv_2606_26065.dyadic_borel_cantelli_device`,
  `Papers.arxiv_2606_26065.dyadic_borel_cantelli_device_nonneg`: simultaneous pathwise random
  constant control for countable non-independent families.
* `Papers.arxiv_2606_26065.subsetSobolevMajorant`,
  `Papers.arxiv_2606_26065.subsetBesovMajorant`,
  `Papers.arxiv_2606_26065.exists_finset_tail_majorant_lt`,
  `Papers.arxiv_2606_26065.restrictBlock`,
  `Papers.arxiv_2606_26065.opNorm_finiteShellVolterraCLM_subset_le`: subset Sobolev--Besov
  majorants, vanishing complement tails, and finite-shell operator-norm bounds.
* `Papers.arxiv_2606_26065.cauchy_finiteShellVolterraCLM`,
  `Papers.arxiv_2606_26065.assembledDeterministicCLM`,
  `Papers.arxiv_2606_26065.tendsto_finiteShellVolterraCLM_assembledDeterministicCLM`,
  `Papers.arxiv_2606_26065.norm_assembledDeterministicCLM_le`,
  `Papers.arxiv_2606_26065.norm_sub_assembledDeterministicCLM_le`,
  `Papers.arxiv_2606_26065.tendsto_assembledDeterministicCLM`,
  `Papers.arxiv_2606_26065.targetPairingCLM`,
  `Papers.arxiv_2606_26065.continuous_toSeq_eval_target`,
  `Papers.arxiv_2606_26065.abs_inner_toSeq_sub_le`,
  `Papers.arxiv_2606_26065.tendsto_inner_assembledDeterministicCLM`: deterministic full-series
  Volterra operator, uniform norm bound, general cutoff convergence, and scalar-pairing convergence.

## Source correspondence

Formalizes Lemma `lem:dyadic-BC-device` (`zgq123456.tex:1056-1075`) and the deterministic
assembly arguments of Theorem `thm:pathwise` (`zgq123456.tex:1120-1152`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26065

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### 1. Admissible Dyadic Triples and Triple Summability -/

/-- Countable subtype of admissible near-output dyadic triples
`(jN, jQ, jM) ∈ ℕ³` satisfying `IsAdmissibleTriad adm jN jQ jM`. -/
abbrev Triads (adm : DyadicAdmissibility) : Type :=
  { tr : ℕ × ℕ × ℕ // IsAdmissibleTriad adm tr.1 tr.2.1 tr.2.2 }

/-- Inverse-power summability over admissible dyadic triples: for `q > 0`,
`∑_{(N,Q,M) ∈ 𝔇} N^{-q} Q^{-q} M^{-q} < ∞`. -/
theorem summable_dyadicScale_triad_neg_rpow (adm : DyadicAdmissibility) {q : ℝ} (hq : 0 < q) :
    Summable (fun p : Triads adm ↦
      (dyadicScale p.1.1) ^ (-q) * (dyadicScale p.1.2.1) ^ (-q) *
        (dyadicScale p.1.2.2) ^ (-q)) := by
  have h1 : Summable (fun j : ℕ ↦ (dyadicScale j) ^ (-q)) := by
    refine (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (z := -q)
        (by norm_num) (by linarith))).congr fun j ↦ ?_
    rw [dyadicScale_apply, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
      mul_comm (j : ℝ) (-q), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h1_nn : 0 ≤ fun j : ℕ ↦ (dyadicScale j) ^ (-q) :=
    fun j ↦ Real.rpow_nonneg (dyadicScale_pos j).le _
  have h2 := h1.mul_of_nonneg h1 h1_nn h1_nn
  have h3 := h1.mul_of_nonneg h2 h1_nn fun p ↦ mul_nonneg (h1_nn p.1) (h1_nn p.2)
  exact (h3.congr fun p ↦ (mul_assoc _ _ _).symm).comp_injective Subtype.val_injective

/-! ### 2. Dyadic First-Borel--Cantelli Device -/

private lemma measure_lt_le_rpow_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ENNReal.ofReal (c ^ p) * P {ω | c < f ω} ≤ eLpNorm f (ENNReal.ofReal p) P ^ p := by
  have hsub : {ω | c < f ω} ⊆ {ω | ENNReal.ofReal (c ^ p) ≤ ‖f ω‖ₑ ^ p} := fun ω hω ↦ by
    change ENNReal.ofReal (c ^ p) ≤ ‖f ω‖ₑ ^ p
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hc.le (le_trans (le_of_lt hω) (le_abs_self _)) hp.le)
  have hmul := mul_meas_ge_le_pow_eLpNorm (μ := P)
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top (f := f) (ENNReal.ofReal (c ^ p))
  rw [ENNReal.toReal_ofReal hp.le] at hmul
  exact (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans hmul

private lemma exists_finset_tsum_compl_lt {ι : Type*} {a : ι → ℝ≥0∞}
    (ha : (∑' i, a i) ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s : Finset ι, (∑' i : ↑(↑s : Set ι)ᶜ, a i.1) < ε := by
  classical
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · refine ⟨∅, lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr ha)⟩
    rw [tsum_subtype (↑(∅ : Finset ι) : Set ι)ᶜ a]
    exact tsum_le_tsum fun i ↦ Set.indicator_le_self _ a i
  · have hsum : Summable (fun i : ι ↦ (a i).toReal) := ENNReal.summable_toReal ha
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε.toReal / 2)
      (half_pos (ENNReal.toReal_pos hε.ne' hε_top))
    have hlt_top : ∀ i, a i ≠ ⊤ := fun i htop ↦ ha (top_le_iff.mp (htop ▸ le_tsum a i))
    have hs_diff : (∑' i : ι, (a i).toReal) - ∑ i ∈ s, (a i).toReal < ε.toReal := by
      have hdist := hs s Subset.rfl
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith
    have hsplit : ∑' i : ↑(↑s : Set ι)ᶜ, (a i.1).toReal =
        (∑' i : ι, (a i).toReal) - ∑ i ∈ s, (a i).toReal := by
      linarith [hsum.sum_add_tsum_compl (s := s)]
    have heq : (∑' i : ↑(↑s : Set ι)ᶜ, a i.1) =
        ENNReal.ofReal ((∑' i : ι, (a i).toReal) - ∑ i ∈ s, (a i).toReal) := by
      rw [← hsplit, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
        (hsum.comp_injective Subtype.val_injective)]
      exact tsum_congr fun i ↦ (ENNReal.ofReal_toReal (hlt_top i.1)).symm
    refine ⟨s, heq ▸ ?_⟩
    rw [← ENNReal.ofReal_toReal hε_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hε_top)).mpr hs_diff

private lemma tsum_ennreal_tail_tendsto_zero {ι : Type*}
    (enc : Encodable ι) {a : ι → ℝ≥0∞} (ha : (∑' i, a i) ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ ∑' i : ι, if N ≤ enc.encode i then a i else 0) atTop (𝓝 0) := by
  classical
  refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_tsum_compl_lt ha hε
  refine ⟨s.sup enc.encode + 1, fun N hN ↦ le_trans ?_ hs.le⟩
  rw [tsum_subtype (↑s : Set ι)ᶜ a]
  refine tsum_le_tsum fun i ↦ ?_
  by_cases h1 : N ≤ enc.encode i <;> by_cases h2 : i ∈ s
  · exfalso; exact (not_le_of_gt (Nat.lt_of_le_of_lt (Finset.le_sup h2) hN)) h1
  · simp [h1, h2]
  · simp [h1]
  · simp [h1]

/-- Measurable version of the dyadic first-Borel--Cantelli device:
for any countable family `(X i)` of nonnegative measurable random variables with uniform `L^p`
bound `eLpNorm (X i) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C_p * A i)` (`A i > 0`) and losses
`L i ≥ 1` satisfying `∑ i, L i ^ (-p) < ∞`, there exist a measurable full-probability event `Ω_star`
and a measurable random variable `C_star ≥ 1` such that `X i ω ≤ C_star ω * L i * A i` for all
`ω ∈ Ω_star` and `i : ι`. No independence assumption is required. -/
theorem dyadic_borel_cantelli_device_measurable {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (_hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    {A L : ι → ℝ} (hA_pos : ∀ i, 0 < A i) (hL_ge_one : ∀ i, 1 ≤ L i)
    {p C_p : ℝ} (hp : 0 < p) (hC_p : 0 ≤ C_p)
    (hX_eLp : ∀ i, eLpNorm (X i) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C_p * A i))
    (hL_summ : Summable (fun i ↦ L i ^ (-p))) :
    ∃ Ω_star : Set Ω, MeasurableSet Ω_star ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 1 ≤ C_star ω) ∧
        ∀ ω ∈ Ω_star, ∀ i : ι, X i ω ≤ C_star ω * L i * A i := by
  classical
  let enc : Encodable ι := Encodable.ofCountable ι
  let E : ι → Set Ω := fun i ↦ {ω | L i * A i < X i ω}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦ measurableSet_lt measurable_const (hX_meas i)
  have hLA_pos : ∀ i, 0 < L i * A i :=
    fun i ↦ mul_pos (lt_of_lt_of_le zero_lt_one (hL_ge_one i)) (hA_pos i)
  have hPE_le : ∀ i, P (E i) ≤ ENNReal.ofReal (C_p ^ p * L i ^ (-p)) := fun i ↦ by
    have hLAp : 0 < (L i * A i) ^ p := Real.rpow_pos_of_pos (hLA_pos i) p
    have hm := (measure_lt_le_rpow_eLpNorm (P := P) (f := X i) (hLA_pos i) hp).trans
      (ENNReal.rpow_le_rpow (hX_eLp i) hp.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_p (hA_pos i).le) hp.le] at hm
    have hreal : (C_p * A i) ^ p = (L i * A i) ^ p * (C_p ^ p * L i ^ (-p)) := by
      rw [Real.mul_rpow hC_p (hA_pos i).le,
        Real.mul_rpow (le_trans zero_le_one (hL_ge_one i)) (hA_pos i).le,
        Real.rpow_neg (le_trans zero_le_one (hL_ge_one i))]
      have hLp_ne : (L i) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith [hL_ge_one i]) p).ne'
      field_simp
    rw [hreal, ENNReal.ofReal_mul hLAp.le] at hm
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hLAp)
      ENNReal.ofReal_ne_top).mp hm
  have hsum_PE : (∑' i : ι, P (E i)) ≠ ⊤ := ne_top_of_le_ne_top
    (hL_summ.mul_left (C_p ^ p)).tsum_ofReal_ne_top (tsum_le_tsum hPE_le)
  let G : ℕ → Set Ω := fun N ↦ ⋃ i : ι, if N ≤ enc.encode i then E i else ∅
  have hG_meas : ∀ N, MeasurableSet (G N) := fun N ↦ MeasurableSet.iUnion fun i ↦ by
    split_ifs <;> [exact hE_meas i; exact MeasurableSet.empty]
  let Ω_bad : Set Ω := ⋂ N : ℕ, G N
  have hbad_meas : MeasurableSet Ω_bad := MeasurableSet.iInter hG_meas
  have hP_bad : P Ω_bad = 0 := by
    have hle_N : ∀ N : ℕ, P Ω_bad ≤ ∑' i : ι, if N ≤ enc.encode i then P (E i) else 0 := fun N ↦
      (measure_mono (iInter_subset G N)).trans ((measure_iUnion_le _).trans (le_of_eq
        (tsum_congr fun i ↦ by split_ifs <;> simp)))
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tsum_ennreal_tail_tendsto_zero enc hsum_PE) (Eventually.of_forall hle_N)) bot_le
  let r : ι → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (X i ω / (L i * A i) - 1)
  let R : Ω → ℝ≥0∞ := fun ω ↦ ∑' i : ι, r i ω
  have hR_meas : Measurable R := Measurable.tsum fun i ↦
    ENNReal.measurable_ofReal.comp (((hX_meas i).div_const (L i * A i)).sub measurable_const)
  refine ⟨Ω_badᶜ, hbad_meas.compl, (prob_compl_eq_one_iff hbad_meas).mpr hP_bad,
    fun ω ↦ 1 + (R ω).toReal, measurable_const.add hR_meas.ennreal_toReal,
    fun _ ↦ le_add_of_nonneg_right ENNReal.toReal_nonneg, fun ω hω i ↦ ?_⟩
  have hω_ex : ∃ N : ℕ, ∀ j : ι, N ≤ enc.encode j → X j ω ≤ L j * A j := by
    by_contra hnone; push Not at hnone; apply hω
    refine mem_iInter.mpr fun N ↦ mem_iUnion.mpr ?_
    obtain ⟨j, hjN, hjlt⟩ := hnone N
    exact ⟨j, by simp [hjN, E, hjlt]⟩
  obtain ⟨N, hN⟩ := hω_ex
  have hfin_set : {j : ι | enc.encode j < N}.Finite :=
    (Set.finite_lt_nat N).preimage enc.encode_injective.injOn
  have hR_eq : R ω = ∑ j ∈ hfin_set.toFinset, r j ω := tsum_eq_sum fun j hj ↦
    ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((div_le_one (hLA_pos j)).mpr
      (hN j (not_lt.mp fun hlt ↦ hj (hfin_set.mem_toFinset.mpr hlt)))))
  have hR_ne_top : R ω ≠ ⊤ := by
    rw [hR_eq]; exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have htoReal : X i ω / (L i * A i) - 1 ≤ (R ω).toReal := by
    by_cases hpos : 0 ≤ X i ω / (L i * A i) - 1
    · have := ENNReal.toReal_mono hR_ne_top (le_tsum (fun j ↦ r j ω) i)
      rwa [ENNReal.toReal_ofReal hpos] at this
    · linarith [ENNReal.toReal_nonneg (a := R ω)]
  calc X i ω = (X i ω / (L i * A i)) * (L i * A i) := (div_mul_cancel₀ _ (hLA_pos i).ne').symm
    _ ≤ (1 + (R ω).toReal) * (L i * A i) := mul_le_mul_of_nonneg_right (by linarith) (hLA_pos i).le
    _ = (1 + (R ω).toReal) * L i * A i := by ring

/-- `MemLp` / `.toReal` formulation of `dyadic_borel_cantelli_device_measurable`. -/
theorem dyadic_borel_cantelli_device_measurable_of_memLp {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    {A L : ι → ℝ} (hA_pos : ∀ i, 0 < A i) (hL_ge_one : ∀ i, 1 ≤ L i)
    {p C_p : ℝ} (hp : 0 < p) (hC_p : 0 ≤ C_p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) P)
    (hX_Lp : ∀ i, (eLpNorm (X i) (ENNReal.ofReal p) P).toReal ≤ C_p * A i)
    (hL_summ : Summable (fun i ↦ L i ^ (-p))) :
    ∃ Ω_star : Set Ω, MeasurableSet Ω_star ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 1 ≤ C_star ω) ∧
        ∀ ω ∈ Ω_star, ∀ i : ι, X i ω ≤ C_star ω * L i * A i :=
  dyadic_borel_cantelli_device_measurable hX_nonneg hX_meas hA_pos hL_ge_one hp hC_p
    (fun i ↦ (ENNReal.ofReal_toReal (hX_mem i).eLpNorm_ne_top).symm ▸
      ENNReal.ofReal_le_ofReal (hX_Lp i)) hL_summ

private lemma ae_prob_inter_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω₀ Ω₁ : Set Ω} (hΩ₀_ae : ∀ᵐ ω ∂P, ω ∈ Ω₀)
    (hP₀ : P Ω₀ = 1) (hΩ₁_ae : ∀ᵐ ω ∂P, ω ∈ Ω₁) :
    (∀ᵐ ω ∂P, ω ∈ Ω₀ ∩ Ω₁) ∧ P (Ω₀ ∩ Ω₁) = 1 := by
  refine ⟨hΩ₀_ae.and hΩ₁_ae, le_antisymm prob_le_one ?_⟩
  have hsub : Ω₀ ⊆ (Ω₀ ∩ Ω₁) ∪ Ω₁ᶜ :=
    fun ω hω ↦ (em (ω ∈ Ω₁)).elim (fun h1 ↦ Or.inl ⟨hω, h1⟩) Or.inr
  have hnull : P Ω₁ᶜ = 0 := ae_iff.mp hΩ₁_ae
  have hle := (measure_mono (μ := P) hsub).trans (measure_union_le (Ω₀ ∩ Ω₁) Ω₁ᶜ)
  rwa [hP₀, hnull, add_zero] at hle

/-- Dyadic first-Borel--Cantelli device for `MemLp` families
`(X i)` without assuming strict `Measurable (X i)` or independence. -/
theorem dyadic_borel_cantelli_device {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    {A L : ι → ℝ} (hA_pos : ∀ i, 0 < A i) (hL_ge_one : ∀ i, 1 ≤ L i)
    {p C_p : ℝ} (hp : 0 < p) (hC_p : 0 ≤ C_p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) P)
    (hX_Lp : ∀ i, (eLpNorm (X i) (ENNReal.ofReal p) P).toReal ≤ C_p * A i)
    (hL_summ : Summable (fun i ↦ L i ^ (-p))) :
    ∃ Ω_star : Set Ω, (∀ᵐ ω ∂P, ω ∈ Ω_star) ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 1 ≤ C_star ω) ∧
        ∀ ω ∈ Ω_star, ∀ i : ι, X i ω ≤ C_star ω * L i * A i := by
  let X' : ι → Ω → ℝ := fun i ω ↦ max 0 ((hX_mem i).aestronglyMeasurable.mk (X i) ω)
  have hX_eq : ∀ i, X i =ᵐ[P] X' i := fun i ↦ by
    filter_upwards [(hX_mem i).aestronglyMeasurable.ae_eq_mk] with ω hω
    dsimp [X']; rw [← hω, max_eq_right (hX_nonneg i ω)]
  obtain ⟨Ω₀, hΩ₀_meas, hP₀, C_star, hC_meas, hC_ge, hbound⟩ :=
    dyadic_borel_cantelli_device_measurable (fun _ _ ↦ le_max_left _ _)
      (fun i ↦ measurable_const.max
        (hX_mem i).aestronglyMeasurable.stronglyMeasurable_mk.measurable)
      hA_pos hL_ge_one hp hC_p
      (fun i ↦ by
        rw [← eLpNorm_congr_ae (hX_eq i), ← ENNReal.ofReal_toReal (hX_mem i).eLpNorm_ne_top]
        exact ENNReal.ofReal_le_ofReal (hX_Lp i)) hL_summ
  let Ω_eq : Set Ω := ⋂ i : ι, {ω | X i ω = X' i ω}
  have hΩ_eq_ae : ∀ᵐ ω ∂P, ω ∈ Ω_eq := ae_iff.mpr (by
    rw [show {ω | ¬ω ∈ Ω_eq} = ⋃ i : ι, {ω | X i ω ≠ X' i ω} by ext ω; simp [Ω_eq]]
    exact measure_iUnion_null fun i ↦ ae_iff.mp (hX_eq i))
  have hΩ₀_ae : ∀ᵐ ω ∂P, ω ∈ Ω₀ := ae_iff.mpr (by
    rw [show {ω | ¬ω ∈ Ω₀} = Ω₀ᶜ from rfl,
      measure_compl hΩ₀_meas (measure_ne_top P _), measure_univ, hP₀]
    simp)
  obtain ⟨hstar_ae, hP_star⟩ := ae_prob_inter_eq_one hΩ₀_ae hP₀ hΩ_eq_ae
  refine ⟨Ω₀ ∩ Ω_eq, hstar_ae, hP_star, C_star, hC_meas, hC_ge, fun ω hω i ↦ ?_⟩
  rw [mem_iInter.mp hω.2 i]; exact hbound ω hω.1 i

/-- Nonnegative-weight wrapper for `dyadic_borel_cantelli_device`: allows `0 ≤ A i` by handling
indices with `A i = 0` via `X i =ᵐ[P] 0`. -/
theorem dyadic_borel_cantelli_device_nonneg {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    {A L : ι → ℝ} (hA_nonneg : ∀ i, 0 ≤ A i) (hL_ge_one : ∀ i, 1 ≤ L i)
    {p C_p : ℝ} (hp : 0 < p) (hC_p : 0 ≤ C_p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) P)
    (hX_Lp : ∀ i, (eLpNorm (X i) (ENNReal.ofReal p) P).toReal ≤ C_p * A i)
    (hL_summ : Summable (fun i ↦ L i ^ (-p))) :
    ∃ Ω_star : Set Ω, (∀ᵐ ω ∂P, ω ∈ Ω_star) ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 1 ≤ C_star ω) ∧
        ∀ ω ∈ Ω_star, ∀ i : ι, X i ω ≤ C_star ω * L i * A i := by
  classical
  let A' : ι → ℝ := fun i ↦ if A i = 0 then 1 else A i
  let X' : ι → Ω → ℝ := fun i ω ↦ if A i = 0 then 0 else X i ω
  obtain ⟨Ω₀, hΩ₀_ae, hP₀, C_star, hC_meas, hC_ge, hbound⟩ :=
    dyadic_borel_cantelli_device (X := X') (A := A')
      (fun i ω ↦ by dsimp [X']; split_ifs <;> [exact le_rfl; exact hX_nonneg i ω])
      (fun i ↦ by
        dsimp [A']; split_ifs with h0
        · exact zero_lt_one
        · exact lt_of_le_of_ne (hA_nonneg i) (Ne.symm h0))
      hL_ge_one hp hC_p
      (fun i ↦ by
        dsimp [X']; split_ifs
        · exact (MemLp.zero : MemLp (0 : Ω → ℝ) (ENNReal.ofReal p) P)
        · exact hX_mem i)
      (fun i ↦ by
        dsimp [X', A']; split_ifs with h0
        · change (eLpNorm (0 : Ω → ℝ) (ENNReal.ofReal p) P).toReal ≤ C_p * 1; simp [hC_p]
        · exact hX_Lp i)
      hL_summ
  have hzero_ae : ∀ i, A i = 0 → X i =ᵐ[P] 0 := fun i h0 ↦ by
    have htoReal : (eLpNorm (X i) (ENNReal.ofReal p) P).toReal = 0 :=
      le_antisymm ((hX_Lp i).trans (by simp [h0])) ENNReal.toReal_nonneg
    have heLp : eLpNorm (X i) (ENNReal.ofReal p) P = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right (hX_mem i).eLpNorm_ne_top
    exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hp)).mp heLp
  let Ω_zero : Set Ω := ⋂ i : {i : ι // A i = 0}, {ω | X i.1 ω = 0}
  have hzero_ae_set : ∀ᵐ ω ∂P, ω ∈ Ω_zero := ae_iff.mpr (by
    rw [show {ω | ¬ω ∈ Ω_zero} = ⋃ i : {i : ι // A i = 0}, {ω | X i.1 ω ≠ 0} by
      ext ω; simp [Ω_zero]]
    exact measure_iUnion_null fun i ↦ ae_iff.mp (hzero_ae i.1 i.2))
  obtain ⟨hstar_ae, hP_star⟩ := ae_prob_inter_eq_one hΩ₀_ae hP₀ hzero_ae_set
  refine ⟨Ω₀ ∩ Ω_zero, hstar_ae, hP_star, C_star, hC_meas, hC_ge, fun ω hω i ↦ ?_⟩
  by_cases h0 : A i = 0
  · have hXi : X i ω = 0 := mem_iInter.mp hω.2 ⟨i, h0⟩
    simp [hXi, h0]
  · simpa [X', A', h0] using hbound ω hω.1 i

/-! ### 3. Subset Majorants, Vanishing Tails, and Finite-Shell Bounds -/

/-- Subset Sobolev majorant `𝔖_{H, S}^{(ε)}(β, σ)` restricted to `S : Set (Triads adm)`. -/
def subsetSobolevMajorant (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps β σ : ℝ) (S : Set (Triads adm)) : ℝ≥0∞ :=
  (∑' jM : ℕ,
    (ENNReal.ofReal ((dyadicScale jM) ^ β) *
      ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
        S.indicator (fun tr : Triads adm ↦
          ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
            (dyadicScale tr.1.2.1) ^ (-σ))) ⟨(p.1.1, p.1.2, jM), p.2⟩) ^ (2 : ℝ)) ^
    ((1 : ℝ) / 2)

/-- Definitional expansion of `subsetSobolevMajorant`. -/
lemma subsetSobolevMajorant_def (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps β σ : ℝ) (S : Set (Triads adm)) :
    subsetSobolevMajorant d adm gEnv eps β σ S =
      (∑' jM : ℕ,
        (ENNReal.ofReal ((dyadicScale jM) ^ β) *
          ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
            S.indicator (fun tr : Triads adm ↦
              ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
                (dyadicScale tr.1.2.1) ^ (-σ))) ⟨(p.1.1, p.1.2, jM), p.2⟩) ^ (2 : ℝ)) ^
        ((1 : ℝ) / 2) := by
  unfold subsetSobolevMajorant; rfl

/-- On `Set.univ`, `subsetSobolevMajorant` coincides with `sobolevMajorant`. -/
@[simp]
lemma subsetSobolevMajorant_univ (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps β σ : ℝ) :
    subsetSobolevMajorant d adm gEnv eps β σ univ = sobolevMajorant d adm gEnv eps β σ := by
  simp [subsetSobolevMajorant_def, sobolevMajorant_def]

/-- Subset monotonicity of `subsetSobolevMajorant`. -/
lemma subsetSobolevMajorant_mono {d : ℕ} {adm : DyadicAdmissibility} {gEnv : ℕ → ℝ}
    {eps β σ : ℝ} {S₁ S₂ : Set (Triads adm)} (hS : S₁ ⊆ S₂) :
    subsetSobolevMajorant d adm gEnv eps β σ S₁ ≤
      subsetSobolevMajorant d adm gEnv eps β σ S₂ := by
  rw [subsetSobolevMajorant_def, subsetSobolevMajorant_def]
  exact ENNReal.rpow_le_rpow (tsum_le_tsum fun jM ↦ ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left (tsum_le_tsum fun p ↦
      Set.indicator_le_indicator_of_subset hS (fun _ ↦ bot_le) _) bot_le)
    (by norm_num)) (by norm_num)

/-- Every subset Sobolev majorant is bounded above by `sobolevMajorant`. -/
lemma subsetSobolevMajorant_le_sobolevMajorant (d : ℕ) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps β σ : ℝ) (S : Set (Triads adm)) :
    subsetSobolevMajorant d adm gEnv eps β σ S ≤ sobolevMajorant d adm gEnv eps β σ :=
  (subsetSobolevMajorant_mono (subset_univ S)).trans_eq
    (subsetSobolevMajorant_univ d adm gEnv eps β σ)

/-- Subset Besov majorant `𝔖_{B, S}^{(ε)}(ζ, σ)` restricted to `S : Set (Triads adm)`. -/
def subsetBesovMajorant (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps ζ σ : ℝ) (S : Set (Triads adm)) : ℝ≥0∞ :=
  ∑' jM : ℕ,
    ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
      ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
        S.indicator (fun tr : Triads adm ↦
          ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
            (dyadicScale tr.1.2.1) ^ (-σ))) ⟨(p.1.1, p.1.2, jM), p.2⟩

/-- Definitional expansion of `subsetBesovMajorant`. -/
lemma subsetBesovMajorant_def (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps ζ σ : ℝ) (S : Set (Triads adm)) :
    subsetBesovMajorant d adm gEnv eps ζ σ S =
      ∑' jM : ℕ,
        ENNReal.ofReal ((dyadicScale jM) ^ ζ) *
          ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
            S.indicator (fun tr : Triads adm ↦
              ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
                (dyadicScale tr.1.2.1) ^ (-σ))) ⟨(p.1.1, p.1.2, jM), p.2⟩ := by
  unfold subsetBesovMajorant; rfl

/-- On `Set.univ`, `subsetBesovMajorant` coincides with `besovMajorant`. -/
@[simp]
lemma subsetBesovMajorant_univ (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps ζ σ : ℝ) :
    subsetBesovMajorant d adm gEnv eps ζ σ univ = besovMajorant d adm gEnv eps ζ σ := by
  simp [subsetBesovMajorant_def, besovMajorant_def]

/-- Subset monotonicity of `subsetBesovMajorant`. -/
lemma subsetBesovMajorant_mono {d : ℕ} {adm : DyadicAdmissibility} {gEnv : ℕ → ℝ}
    {eps ζ σ : ℝ} {S₁ S₂ : Set (Triads adm)} (hS : S₁ ⊆ S₂) :
    subsetBesovMajorant d adm gEnv eps ζ σ S₁ ≤
      subsetBesovMajorant d adm gEnv eps ζ σ S₂ := by
  rw [subsetBesovMajorant_def, subsetBesovMajorant_def]
  exact tsum_le_tsum fun jM ↦ mul_le_mul_of_nonneg_left (tsum_le_tsum fun p ↦
    Set.indicator_le_indicator_of_subset hS (fun _ ↦ bot_le) _) bot_le

/-- Every subset Besov majorant is bounded above by `besovMajorant`. -/
lemma subsetBesovMajorant_le_besovMajorant (d : ℕ) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps ζ σ : ℝ) (S : Set (Triads adm)) :
    subsetBesovMajorant d adm gEnv eps ζ σ S ≤ besovMajorant d adm gEnv eps ζ σ :=
  (subsetBesovMajorant_mono (subset_univ S)).trans_eq
    (subsetBesovMajorant_univ d adm gEnv eps ζ σ)

private noncomputable def subsetFiberTerm (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps α σ : ℝ) (S : Set (Triads adm)) (jM : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((dyadicScale jM) ^ α) *
    ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
      S.indicator (fun tr : Triads adm ↦
        ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
          (dyadicScale tr.1.2.1) ^ (-σ))) ⟨(p.1.1, p.1.2, jM), p.2⟩

private lemma exists_finset_rpow_tail_lt {d : ℕ} (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps α σ q : ℝ) (hq : 1 ≤ q)
    (hfin : (∑' jM : ℕ, subsetFiberTerm d adm gEnv eps α σ univ jM ^ q) ≠ ⊤)
    {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset (Triads adm),
      (∑' jM : ℕ, subsetFiberTerm d adm gEnv eps α σ (F : Set (Triads adm))ᶜ jM ^ q) ^ (1 / q) ≤
        ENNReal.ofReal η := by
  classical
  let a : ℕ → ℝ≥0∞ := subsetFiberTerm d adm gEnv eps α σ univ
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨s, hs⟩ := exists_finset_tsum_compl_lt hfin
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hη) q))
  let J : ℕ := s.sup id + 1
  have ha_ne : ∀ jM, a jM ≠ ⊤ := fun jM ht ↦
    hfin (top_le_iff.mp ((ht ▸ ENNReal.top_rpow_of_pos hq_pos : a jM ^ q = ⊤) ▸
      le_tsum (fun j ↦ a j ^ q) jM))
  let u : (jM : ℕ) → {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM} → ℝ≥0∞ := fun jM p ↦
    ENNReal.ofReal ((dyadicScale jM) ^ α) *
      ENNReal.ofReal (blockProfile d gEnv eps p.1.1 p.1.2 jM * (dyadicScale p.1.2) ^ (-σ))
  have hK : ∀ jM ∈ Finset.range J,
      ∃ K : Finset {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
        (∑' p : ↑(↑K : Set {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM})ᶜ, u jM p.1) <
          ENNReal.ofReal (η / (2 * ((J : ℝ) + 1))) := fun jM _ ↦ by
    refine exists_finset_tsum_compl_lt ?_ (ENNReal.ofReal_pos.mpr (by positivity))
    simpa [a, subsetFiberTerm, u, ENNReal.tsum_mul_left] using ha_ne jM
  choose K hK using hK
  let F : Finset (Triads adm) := (Finset.range J).attach.biUnion fun jM ↦
    (K jM.1 jM.2).image fun p ↦ ⟨(p.1.1, p.1.2, jM.1), p.2⟩
  let g : ℕ → ℝ≥0∞ := subsetFiberTerm d adm gEnv eps α σ (F : Set (Triads adm))ᶜ
  have hg_head : ∀ jM ∈ Finset.range J, g jM ≤ ENNReal.ofReal (η / (2 * ((J : ℝ) + 1))) := by
    intro jM hjM
    refine le_trans ?_ (hK jM hjM).le
    rw [tsum_subtype _ (u jM)]
    change subsetFiberTerm d adm gEnv eps α σ (F : Set (Triads adm))ᶜ jM ≤ _
    rw [subsetFiberTerm, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun p ↦ ?_
    by_cases hp : p ∈ K jM hjM
    · have hinF : (⟨(p.1.1, p.1.2, jM), p.2⟩ : Triads adm) ∈ F :=
        Finset.mem_biUnion.mpr ⟨⟨jM, hjM⟩, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
      simp [Set.mem_compl_iff, hinF]
    · have hnotF : (⟨(p.1.1, p.1.2, jM), p.2⟩ : Triads adm) ∈ (F : Set (Triads adm))ᶜ := by
        intro hin
        rcases Finset.mem_biUnion.mp hin with ⟨j', _, hmem'⟩
        rcases Finset.mem_image.mp hmem' with ⟨p', hp', hpeq⟩
        have hjeq : j'.1 = jM := congrArg (fun x : Triads adm ↦ x.1.2.2) hpeq
        subst hjeq
        have hpeq' : p' = p := Subtype.ext (Prod.ext
          (congrArg (fun x : Triads adm ↦ x.1.1) hpeq)
          (congrArg (fun x : Triads adm ↦ x.1.2.1) hpeq))
        exact hp (hpeq' ▸ hp')
      simp [u, hnotF, hp]
  have hhead : (∑ jM ∈ Finset.range J, g jM ^ q) ≤ ENNReal.ofReal ((η / 2) ^ q) := by
    refine (Finset.sum_le_sum fun jM hjM ↦
      (ENNReal.rpow_le_rpow (hg_head jM hjM) hq_pos.le).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) J]
    have hJq : (J : ℝ) ≤ ((J : ℝ) + 1) ^ q :=
      (by linarith : (J : ℝ) ≤ (J : ℝ) + 1).trans (Real.self_le_rpow_of_one_le hJ1 hq)
    have hJq_pos : 0 < ((J : ℝ) + 1) ^ q := Real.rpow_pos_of_pos (by linarith) q
    rw [show η / (2 * ((J : ℝ) + 1)) = (η / 2) / ((J : ℝ) + 1) by field_simp,
      Real.div_rpow (half_pos hη).le (by linarith)]
    calc (J : ℝ) * ((η / 2) ^ q / ((J : ℝ) + 1) ^ q)
        = ((J : ℝ) / ((J : ℝ) + 1) ^ q) * (η / 2) ^ q := by ring
      _ ≤ 1 * (η / 2) ^ q :=
          mul_le_mul_of_nonneg_right ((div_le_one hJq_pos).mpr hJq)
            (Real.rpow_nonneg (by positivity) q)
      _ = (η / 2) ^ q := one_mul _
  have htail : (∑' jM : ↑(↑(Finset.range J) : Set ℕ)ᶜ, g jM.1 ^ q) ≤
      ENNReal.ofReal ((η / 2) ^ q) := by
    have hsub_c : (↑(Finset.range J) : Set ℕ)ᶜ ⊆ (↑s : Set ℕ)ᶜ := fun j hj hjs ↦
      hj (Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hjs) (by simp [J])))
    have hg_le_a : ∀ jM, g jM ≤ a jM := fun jM ↦ mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun p ↦ Set.indicator_le_indicator_of_subset (subset_univ _) (fun _ ↦ bot_le) _)
      bot_le
    calc (∑' jM : ↑(↑(Finset.range J) : Set ℕ)ᶜ, g jM.1 ^ q)
        ≤ ∑' jM : ↑(↑(Finset.range J) : Set ℕ)ᶜ, a jM.1 ^ q :=
          tsum_le_tsum fun jM ↦ ENNReal.rpow_le_rpow (hg_le_a jM.1) hq_pos.le
      _ ≤ ∑' jM : ↑(↑s : Set ℕ)ᶜ, a jM.1 ^ q := by
          rw [tsum_subtype (↑(Finset.range J) : Set ℕ)ᶜ (fun j ↦ a j ^ q),
            tsum_subtype (↑s : Set ℕ)ᶜ (fun j ↦ a j ^ q)]
          exact tsum_le_tsum fun j ↦ Set.indicator_le_indicator_of_subset hsub_c (fun _ ↦ bot_le) j
      _ ≤ ENNReal.ofReal ((η / 2) ^ q) := hs.le
  have hsum_le : (∑' jM : ℕ, g jM ^ q) ≤ ENNReal.ofReal (η ^ q) := by
    rw [← sum_add_tsum_compl (Finset.range J) (fun jM ↦ g jM ^ q)]
    refine (add_le_add hhead htail).trans ?_
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) q)
      (Real.rpow_nonneg (by positivity) q)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hhalf : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq
    calc (η / 2) ^ q + (η / 2) ^ q = 2 * ((1 / 2 : ℝ) * η) ^ q := by ring_nf
      _ = 2 * ((1 / 2 : ℝ) ^ q * η ^ q) := by rw [Real.mul_rpow (by norm_num) hη.le]
      _ ≤ 2 * ((1 / 2 : ℝ) ^ (1 : ℝ) * η ^ q) := by gcongr
      _ = η ^ q := by rw [Real.rpow_one]; ring
  refine ⟨F, (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans_eq ?_⟩
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hη.le q) (by positivity),
    ← Real.rpow_mul hη.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Existence of a finite dyadic shell `F₀ : Finset (Triads adm)` whose complement tail
majorant `T * 𝔖_{H, F₀ᶜ} + T² * 𝔖_{B, F₀ᶜ}` is arbitrarily small. -/
theorem exists_finset_tail_majorant_lt {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps β ζ σ : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F₀ : Finset (Triads adm),
      T * (subsetSobolevMajorant d adm gEnv eps β σ (F₀ : Set (Triads adm))ᶜ).toReal +
        T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ (F₀ : Set (Triads adm))ᶜ).toReal < δ := by
  let η : ℝ := δ / (2 * (T + T ^ 2 + 1))
  have hη : 0 < η := by positivity
  have ha_sq : (∑' jM : ℕ, subsetFiberTerm d adm gEnv eps β σ univ jM ^ (2 : ℝ)) ≠ ⊤ := by
    have hSob := lt_of_le_of_lt le_self_add hMaj
    rw [sobolevMajorant_def] at hSob
    simp only [subsetFiberTerm, Set.indicator_univ]
    intro heq
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at hSob; exact lt_irrefl ⊤ hSob
  have hb_ne : (∑' jM : ℕ, subsetFiberTerm d adm gEnv eps ζ σ univ jM ^ (1 : ℝ)) ≠ ⊤ := by
    have hBes := lt_of_le_of_lt le_add_self hMaj
    rw [besovMajorant_def] at hBes
    simpa [subsetFiberTerm, ENNReal.rpow_one] using hBes.ne
  obtain ⟨F_H, hFH⟩ := exists_finset_rpow_tail_lt adm gEnv eps β σ 2 (by norm_num) ha_sq hη
  obtain ⟨F_B, hFB⟩ := exists_finset_rpow_tail_lt adm gEnv eps ζ σ 1 le_rfl hb_ne hη
  refine ⟨F_H ∪ F_B, ?_⟩
  have hS_tail : subsetSobolevMajorant d adm gEnv eps β σ (↑(F_H ∪ F_B) : Set (Triads adm))ᶜ ≤
      ENNReal.ofReal η :=
    (subsetSobolevMajorant_mono (Set.compl_subset_compl.mpr
      (Finset.coe_subset.mpr Finset.subset_union_left))).trans (by
        rw [subsetSobolevMajorant_def]; simpa [subsetFiberTerm] using hFH)
  have hB_tail : subsetBesovMajorant d adm gEnv eps ζ σ (↑(F_H ∪ F_B) : Set (Triads adm))ᶜ ≤
      ENNReal.ofReal η :=
    (subsetBesovMajorant_mono (Set.compl_subset_compl.mpr
      (Finset.coe_subset.mpr Finset.subset_union_right))).trans (by
        rw [subsetBesovMajorant_def]
        simpa [subsetFiberTerm, ENNReal.rpow_one] using hFB)
  have hS_r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_tail).trans_eq (ENNReal.toReal_ofReal hη.le)
  have hB_r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_tail).trans_eq (ENNReal.toReal_ofReal hη.le)
  calc T * (subsetSobolevMajorant d adm gEnv eps β σ (↑(F_H ∪ F_B) : Set (Triads adm))ᶜ).toReal +
        T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ (↑(F_H ∪ F_B) : Set (Triads adm))ᶜ).toReal
      ≤ T * η + T ^ 2 * η := by gcongr
    _ = ((T + T ^ 2) / (T + T ^ 2 + 1)) * (δ / 2) := by dsimp [η]; field_simp
    _ ≤ 1 * (δ / 2) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
    _ < δ := by linarith

/-- Restriction of a block family `B : Triads adm → ...` to `↥(E.image Subtype.val)`. -/
def restrictBlock {d : ℕ} {T : ℝ} {adm : DyadicAdmissibility}
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (E : Finset (Triads adm)) :
    (tr : ↥(E.image Subtype.val)) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) :=
  fun tr ↦ B ⟨tr.1, by rcases Finset.mem_image.mp tr.2 with ⟨x, _, hx⟩; exact hx ▸ x.2⟩

/-- Definitional expansion of `restrictBlock`. -/
lemma restrictBlock_def {d : ℕ} {T : ℝ} {adm : DyadicAdmissibility}
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (E : Finset (Triads adm)) :
    restrictBlock B E = fun tr ↦
      B ⟨tr.1, by rcases Finset.mem_image.mp tr.2 with ⟨x, _, hx⟩; exact hx ▸ x.2⟩ := by
  unfold restrictBlock; rfl

/-- Evaluation of `restrictBlock` on a shell member `tr`. -/
lemma restrictBlock_apply {d : ℕ} {T : ℝ} {adm : DyadicAdmissibility}
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (E : Finset (Triads adm)) (tr : ↥(E.image Subtype.val))
    (htr : IsAdmissibleTriad adm tr.1.1 tr.1.2.1 tr.1.2.2) :
    restrictBlock B E tr = B ⟨tr.1, htr⟩ := by
  unfold restrictBlock; rfl

/-- Rewriting `restrictBlock B E tr = B x` when `x.1 = tr.1`. -/
lemma restrictBlock_eq {d : ℕ} {T : ℝ} {adm : DyadicAdmissibility}
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (E : Finset (Triads adm)) (tr : ↥(E.image Subtype.val)) {x : Triads adm} (hx : x.1 = tr.1) :
    restrictBlock B E tr = B x := by
  unfold restrictBlock; congr 1; exact Subtype.ext hx.symm

private lemma weighted_fiber_toReal {d : ℕ} (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps α σ : ℝ) (E : Finset (Triads adm)) (jM : ℕ) (M₀ : ℝ) :
    (dyadicScale jM) ^ α * ∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
        (M₀ * max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM)) * (dyadicScale tr.2.1) ^ (-σ) =
      M₀ * (subsetFiberTerm d adm gEnv eps α σ (E : Set (Triads adm)) jM).toReal := by
  classical
  let Fib := {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM}
  let ι_fib : Fib → Triads adm := fun p ↦ ⟨(p.1.1, p.1.2, jM), p.2⟩
  have hfin : (ι_fib ⁻¹' (E : Set (Triads adm))).Finite :=
    E.finite_toSet.preimage fun _ _ _ _ hpq ↦ Subtype.ext (Prod.ext
      (congrArg (fun x : Triads adm ↦ x.1.1) hpq) (congrArg (fun x : Triads adm ↦ x.1.2.1) hpq))
  have hfib : (∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
      max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM) * (dyadicScale tr.2.1) ^ (-σ)) =
      (∑' p : Fib, (E : Set (Triads adm)).indicator (fun tr : Triads adm ↦
        ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
          (dyadicScale tr.1.2.1) ^ (-σ))) (ι_fib p)).toReal := by
    have htsum : (∑' p : Fib, (E : Set (Triads adm)).indicator (fun tr : Triads adm ↦
        ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
          (dyadicScale tr.1.2.1) ^ (-σ))) (ι_fib p)) =
        ∑ p ∈ hfin.toFinset, (E : Set (Triads adm)).indicator (fun tr : Triads adm ↦
          ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
            (dyadicScale tr.1.2.1) ^ (-σ))) (ι_fib p) :=
      tsum_eq_sum fun p hp ↦ Set.indicator_of_notMem (by simpa [hfin.mem_toFinset] using hp) _
    rw [htsum, ENNReal.toReal_sum fun p _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp]
    refine Finset.sum_bij (fun tr htr ↦ ⟨(tr.1, tr.2.1), by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp htr).1 with ⟨x, _, hx⟩
        rw [← (Finset.mem_filter.mp htr).2, ← hx]; exact x.2⟩) ?_ ?_ ?_ ?_
    · intro tr htr
      rcases Finset.mem_image.mp (Finset.mem_filter.mp htr).1 with ⟨x, hxE, hx⟩
      have htr_x : (tr.1, tr.2.1, jM) = x.1 := by rw [← (Finset.mem_filter.mp htr).2, hx]
      have hx_eq : ι_fib ⟨(tr.1, tr.2.1), by rw [← (Finset.mem_filter.mp htr).2, ← hx]; exact x.2⟩ =
          x := Subtype.ext htr_x
      simpa [hfin.mem_toFinset, Set.mem_preimage, Finset.mem_coe, hx_eq] using hxE
    · intro tr₁ htr₁ tr₂ htr₂ heq
      exact Prod.ext (congrArg (·.1.1) heq) (Prod.ext (congrArg (·.1.2) heq)
        ((Finset.mem_filter.mp htr₁).2.trans (Finset.mem_filter.mp htr₂).2.symm))
    · intro p hp
      exact ⟨(p.1.1, p.1.2, jM), Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨ι_fib p, hfin.mem_toFinset.mp hp, rfl⟩, rfl⟩, Subtype.ext rfl⟩
    · intro tr htr
      rcases Finset.mem_image.mp (Finset.mem_filter.mp htr).1 with ⟨x, hxE, hx⟩
      have htr_x : (tr.1, tr.2.1, jM) = x.1 := by rw [← (Finset.mem_filter.mp htr).2, hx]
      have hx_eq : ι_fib ⟨(tr.1, tr.2.1), by rw [← (Finset.mem_filter.mp htr).2, ← hx]; exact x.2⟩ =
          x := Subtype.ext htr_x
      have hmem : ι_fib ⟨(tr.1, tr.2.1), by rw [← (Finset.mem_filter.mp htr).2, ← hx]; exact x.2⟩ ∈
          (E : Set (Triads adm)) := by simpa [hx_eq] using hxE
      rw [Set.indicator_of_mem hmem]
      have hsc : 0 ≤ (dyadicScale tr.2.1) ^ (-σ) := Real.rpow_nonneg (dyadicScale_pos _).le _
      by_cases hprof : 0 ≤ blockProfile d gEnv eps tr.1 tr.2.1 jM
      · rw [max_eq_right hprof, ENNReal.toReal_ofReal (mul_nonneg hprof hsc)]
      · have hle := le_of_not_ge hprof
        rw [max_eq_left hle, zero_mul,
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle hsc), ENNReal.toReal_zero]
  have hsum_eq : ∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
      (M₀ * max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM)) * (dyadicScale tr.2.1) ^ (-σ) =
      M₀ * ∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
        max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM) * (dyadicScale tr.2.1) ^ (-σ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq, hfib, subsetFiberTerm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (dyadicScale_pos jM).le _)]
  ring

/-- Operator norm bound for `finiteShellVolterraCLM` on any finite shell `E : Finset (Triads adm)`
in terms of the subset Sobolev and Besov majorants on `E`. -/
theorem opNorm_finiteShellVolterraCLM_subset_le {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (E : Finset (Triads adm))
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hB_bound : ∀ tr ∈ E, ‖B tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    ‖finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E.image Subtype.val)
        (restrictBlock B E)‖ ≤
      M₀ * (T * (subsetSobolevMajorant d adm gEnv eps β σ (E : Set (Triads adm))).toReal +
        T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ (E : Set (Triads adm))).toReal) := by
  classical
  let shell := E.image Subtype.val
  let bNorm : ℕ → ℕ → ℕ → ℝ := fun jN jQ jM ↦ M₀ * max 0 (blockProfile d gEnv eps jN jQ jM)
  have hb : ∀ tr : ↥shell, 0 ≤ bNorm tr.1.1 tr.1.2.1 tr.1.2.2 ∧
      ‖restrictBlock B E tr‖ ≤ bNorm tr.1.1 tr.1.2.1 tr.1.2.2 := fun tr ↦ by
    rcases Finset.mem_image.mp tr.2 with ⟨x, hxE, hx⟩
    refine ⟨mul_nonneg hM₀ (le_max_left _ _), ?_⟩
    rw [restrictBlock_eq B E tr hx]
    exact (hB_bound x hxE).trans (by
      dsimp [bNorm]; rw [← hx]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM₀)
  have hop := opNorm_finiteShellVolterraCLM_le (σ := σ) (β := β) (ζ := ζ) hT shell
    (restrictBlock B E) bNorm hb
  let f := subsetFiberTerm d adm gEnv eps β σ (E : Set (Triads adm))
  have hf_sum_ne : (∑' jM : ℕ, f jM ^ (2 : ℝ)) ≠ ⊤ := by
    have hlt := (subsetSobolevMajorant_le_sobolevMajorant d adm gEnv eps β σ
      (E : Set (Triads adm))).trans_lt (lt_of_le_of_lt le_self_add hMaj)
    rw [subsetSobolevMajorant_def] at hlt
    intro heq; change (∑' j : ℕ, f j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) < ⊤ at hlt
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
  have hf_ne_top : ∀ jM, f jM ≠ ⊤ := fun jM htop ↦
    hf_sum_ne (top_le_iff.mp ((htop ▸ ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2) :
      f jM ^ (2 : ℝ) = ⊤) ▸ le_tsum (fun j ↦ f j ^ (2 : ℝ)) jM))
  have hsum_sq : Summable fun jM : ℕ ↦ (f jM).toReal ^ 2 :=
    (ENNReal.summable_toReal hf_sum_ne).congr fun jM ↦ by
      rw [← ENNReal.toReal_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hSob_eq : (subsetSobolevMajorant d adm gEnv eps β σ (E : Set (Triads adm))).toReal =
      (∑' jM : ℕ, (f jM).toReal ^ 2) ^ (1 / 2 : ℝ) := by
    rw [subsetSobolevMajorant_def]
    change ((∑' jM : ℕ, f jM ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)).toReal = _
    rw [← ENNReal.toReal_rpow, show ∑' jM : ℕ, f jM ^ (2 : ℝ) =
      ENNReal.ofReal (∑' jM : ℕ, (f jM).toReal ^ 2) from by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq]
        exact tsum_congr fun jM ↦ by
          calc f jM ^ (2 : ℝ)
              = ENNReal.ofReal (f jM).toReal ^ ((2 : ℕ) : ℝ) := by
                  rw [ENNReal.ofReal_toReal (hf_ne_top jM)]; norm_num
            _ = ENNReal.ofReal (f jM).toReal ^ 2 := ENNReal.rpow_natCast _ 2
            _ = ENNReal.ofReal ((f jM).toReal ^ 2) :=
                  (ENNReal.ofReal_pow ENNReal.toReal_nonneg 2).symm,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hSob_bound :
      (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) ≤
      M₀ * (subsetSobolevMajorant d adm gEnv eps β σ (E : Set (Triads adm))).toReal := by
    have hcongr : ∑ jM ∈ shell.image (·.2.2),
        ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2 =
        M₀ ^ 2 * ∑ jM ∈ shell.image (·.2.2), (f jM).toReal ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jM _ ↦ ?_
      dsimp only [bNorm, shell]
      rw [weighted_fiber_toReal adm gEnv eps β σ E jM M₀, mul_pow]
    have hsq : _ ≤ M₀ ^ 2 * ∑' jM : ℕ, (f jM).toReal ^ 2 := hcongr.symm ▸
      mul_le_mul_of_nonneg_left (hsum_sq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (sq_nonneg M₀)
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq
      (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg M₀) (tsum_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast M₀ 2, Nat.cast_ofNat, ← Real.rpow_mul hM₀, hSob_eq]
    norm_num
  let g := subsetFiberTerm d adm gEnv eps ζ σ (E : Set (Triads adm))
  have hBes_sum_ne : (∑' jM : ℕ, g jM) ≠ ⊤ := by
    have hlt := (subsetBesovMajorant_le_besovMajorant d adm gEnv eps ζ σ
      (E : Set (Triads adm))).trans_lt (lt_of_le_of_lt le_add_self hMaj)
    rw [subsetBesovMajorant_def] at hlt; exact hlt.ne
  have hsum_g : Summable fun jM : ℕ ↦ (g jM).toReal := ENNReal.summable_toReal hBes_sum_ne
  have hg_ne_top : ∀ jM, g jM ≠ ⊤ := fun jM htop ↦ hBes_sum_ne (top_le_iff.mp (htop ▸ le_tsum g jM))
  have hBes_eq : (subsetBesovMajorant d adm gEnv eps ζ σ (E : Set (Triads adm))).toReal =
      ∑' jM : ℕ, (g jM).toReal := by
    rw [subsetBesovMajorant_def]; change (∑' jM : ℕ, g jM).toReal = _
    rw [show ∑' jM : ℕ, g jM = ENNReal.ofReal (∑' jM : ℕ, (g jM).toReal) from by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_g]
        exact tsum_congr fun jM ↦ (ENNReal.ofReal_toReal (hg_ne_top jM)).symm,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  have hBes_bound :
      (∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * bNorm tr.1 tr.2.1 tr.2.2 *
        (dyadicScale tr.2.1) ^ (-σ)) ≤
      M₀ * (subsetBesovMajorant d adm gEnv eps ζ σ (E : Set (Triads adm))).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := shell) (t := shell.image (·.2.2))
      (g := (·.2.2)) (f := fun tr ↦ (dyadicScale tr.2.2) ^ ζ * bNorm tr.1 tr.2.1 tr.2.2 *
        (dyadicScale tr.2.1) ^ (-σ)) (fun tr htr ↦ Finset.mem_image_of_mem (·.2.2) htr)]
    have hfib : ∀ jM ∈ shell.image (·.2.2),
        (∑ tr ∈ shell with tr.2.2 = jM, (dyadicScale tr.2.2) ^ ζ * bNorm tr.1 tr.2.1 tr.2.2 *
          (dyadicScale tr.2.1) ^ (-σ)) = M₀ * (g jM).toReal := fun jM _ ↦ by
      have h1 : (∑ tr ∈ shell with tr.2.2 = jM,
            (dyadicScale tr.2.2) ^ ζ * bNorm tr.1 tr.2.1 tr.2.2 *
              (dyadicScale tr.2.1) ^ (-σ)) =
          (dyadicScale jM) ^ ζ * ∑ tr ∈ shell with tr.2.2 = jM,
            bNorm tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tr htr ↦ ?_
        rw [(Finset.mem_filter.mp htr).2]; ring
      rw [h1]; dsimp only [bNorm, shell]; exact weighted_fiber_toReal adm gEnv eps ζ σ E jM M₀
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, hBes_eq]
    exact mul_le_mul_of_nonneg_left
      (hsum_g.sum_le_tsum _ fun _ _ ↦ ENNReal.toReal_nonneg) hM₀
  refine hop.trans ((add_le_add (mul_le_mul_of_nonneg_left hSob_bound hT)
    (mul_le_mul_of_nonneg_left hBes_bound (sq_nonneg T))).trans_eq (by ring))

/-! ### 4. Full-Series Deterministic Volterra Assembly and Cutoff Convergence -/

private lemma subsetSobolevMajorant_toReal_mono {d : ℕ} {adm : DyadicAdmissibility} {gEnv : ℕ → ℝ}
    {eps β ζ σ : ℝ}
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    {S₁ S₂ : Set (Triads adm)} (hS : S₁ ⊆ S₂) :
    (subsetSobolevMajorant d adm gEnv eps β σ S₁).toReal ≤
      (subsetSobolevMajorant d adm gEnv eps β σ S₂).toReal :=
  ENNReal.toReal_mono ((subsetSobolevMajorant_le_sobolevMajorant d adm gEnv eps β σ S₂).trans_lt
    (lt_of_le_of_lt le_self_add hMaj)).ne (subsetSobolevMajorant_mono hS)

private lemma subsetBesovMajorant_toReal_mono {d : ℕ} {adm : DyadicAdmissibility} {gEnv : ℕ → ℝ}
    {eps β ζ σ : ℝ}
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    {S₁ S₂ : Set (Triads adm)} (hS : S₁ ⊆ S₂) :
    (subsetBesovMajorant d adm gEnv eps ζ σ S₁).toReal ≤
      (subsetBesovMajorant d adm gEnv eps ζ σ S₂).toReal :=
  ENNReal.toReal_mono ((subsetBesovMajorant_le_besovMajorant d adm gEnv eps ζ σ S₂).trans_lt
    (lt_of_le_of_lt le_add_self hMaj)).ne (subsetBesovMajorant_mono hS)

private lemma dyadicTargetSpace_ext_toSeq {d : ℕ} {T β ζ : ℝ}
    {u₁ u₂ : DyadicTargetSpace d T β ζ}
    (h : ∀ jM : ℕ, ∀ t ∈ Icc (0 : ℝ) T, u₁.toSeq jM t = u₂.toSeq jM t) :
    u₁ = u₂ := by
  refine DyadicTargetSpace.ext (ContinuousMap.ext fun t ↦ lp.ext (funext fun jM ↦ ?_))
  have h1 := h jM t.1 t.2
  rw [u₁.toSeq_of_mem t.2, u₂.toSeq_of_mem t.2] at h1
  have hsm := congrArg ((dyadicScale jM) ^ β • ·) h1
  rwa [smul_smul, smul_smul, ← Real.rpow_add (dyadicScale_pos jM), add_neg_cancel,
    Real.rpow_zero, one_smul, one_smul] at hsm

private noncomputable def rawBlock {d : ℕ} {T : ℝ} {adm : DyadicAdmissibility}
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (jN jQ jM : ℕ) (t s : ℝ) : L2Freq d →L[ℝ] L2Freq d := by
  classical
  exact if h : IsAdmissibleTriad adm jN jQ jM then
    if ht : (t, s) ∈ TimeSimplex T then B ⟨(jN, jQ, jM), h⟩ ⟨(t, s), ht⟩ else 0
  else 0

private lemma finiteShellVolterraCLM_toSeq_raw {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} (E : Finset (Triads adm))
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E.image Subtype.val)
        (restrictBlock B E) w).toSeq jM t =
      ∑ tr ∈ (E.image Subtype.val) with tr.2.2 = jM,
        ∫ s in Ioc (0 : ℝ) t, rawBlock B tr.1 tr.2.1 jM t s (w.toSeq tr.2.1 s) := by
  classical
  rw [finiteShellVolterraCLM_toSeq_eq hT (E.image Subtype.val) (restrictBlock B E)
    (rawBlock B) (fun tr u ↦ by
      rcases Finset.mem_image.mp tr.2 with ⟨x, _, hx⟩
      have h_adm : IsAdmissibleTriad adm tr.1.1 tr.1.2.1 tr.1.2.2 := hx ▸ x.2
      dsimp [rawBlock]
      split_ifs with h1
      · rw [restrictBlock_eq B E tr hx]
        congr 2; exact Subtype.ext hx.symm
      · exact False.elim (h1 u.2)) w jM ht, finiteShellVolterraOp_apply]

private lemma integrableOn_rawBlock {d : ℕ} {T σ : ℝ} {adm : DyadicAdmissibility}
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (w : DyadicSourceSpace d T σ) (jN jQ jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun s ↦ rawBlock B jN jQ jM t s (w.toSeq jQ s)) (Ioc (0 : ℝ) t) volume := by
  classical
  rcases Set.mem_Icc.mp ht with ⟨ht0, htT⟩
  by_cases h_adm : IsAdmissibleTriad adm jN jQ jM
  · let p : ℝ → ↥(Icc (0 : ℝ) t) := Set.projIcc 0 t ht0
    let g : ℝ → L2Freq d := fun s ↦
      B ⟨(jN, jQ, jM), h_adm⟩ ⟨(t, (p s).1),
        mem_timeSimplex_iff.mpr ⟨(Set.mem_Icc.mp (p s).2).1, (Set.mem_Icc.mp (p s).2).2, htT⟩⟩
        (w.toSeq jQ (p s).1)
    have hp_cont : Continuous fun s ↦ (p s).1 := continuous_subtype_val.comp continuous_projIcc
    have hg_cont : Continuous g :=
      ((B ⟨(jN, jQ, jM), h_adm⟩).continuous.comp ((continuous_const.prodMk hp_cont).subtype_mk
        fun s ↦ mem_timeSimplex_iff.mpr
          ⟨(Set.mem_Icc.mp (p s).2).1, (Set.mem_Icc.mp (p s).2).2, htT⟩)).clm_apply
        ((w.continuous_toSeq_on jQ).comp (hp_cont.subtype_mk fun s ↦
          ⟨(Set.mem_Icc.mp (p s).2).1, (Set.mem_Icc.mp (p s).2).2.trans htT⟩))
    refine (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioc
    have hs' := Set.mem_Ioc.mp hs
    have hmem : (t, s) ∈ TimeSimplex T := mem_timeSimplex_iff.mpr ⟨hs'.1.le, hs'.2, htT⟩
    dsimp [g, p, rawBlock]
    split_ifs
    have hps : (p s).1 = s := congrArg Subtype.val (Set.projIcc_of_mem ht0 ⟨hs'.1.le, hs'.2⟩)
    congr 1
    · exact congrArg (B ⟨(jN, jQ, jM), h_adm⟩) (Subtype.ext (Prod.ext rfl hps))
    · rw [hps]
  · refine (integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) t)).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioc
    dsimp [rawBlock]; split_ifs; simp

private lemma finiteShellVolterraCLM_sdiff {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} {E₁ E₂ : Finset (Triads adm)} (hsub : E₁ ⊆ E₂)
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) :
    finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E₂.image Subtype.val)
        (restrictBlock B E₂) -
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E₁.image Subtype.val)
        (restrictBlock B E₁) =
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT ((E₂ \ E₁).image Subtype.val)
        (restrictBlock B (E₂ \ E₁)) := by
  ext1 w; refine dyadicTargetSpace_ext_toSeq fun jM t ht ↦ ?_
  rw [sub_apply, DyadicTargetSpace.toSeq_sub,
    finiteShellVolterraCLM_toSeq_raw hT E₂ B w jM ht,
    finiteShellVolterraCLM_toSeq_raw hT E₁ B w jM ht,
    finiteShellVolterraCLM_toSeq_raw hT (E₂ \ E₁) B w jM ht]
  have himg : (E₂ \ E₁).image Subtype.val = E₂.image Subtype.val \ E₁.image Subtype.val :=
    Finset.image_sdiff E₂ E₁ Subtype.val_injective
  have hfilt : (E₂.image Subtype.val).filter (·.2.2 = jM) =
      (E₁.image Subtype.val).filter (·.2.2 = jM) ∪
        ((E₂ \ E₁).image Subtype.val).filter (·.2.2 = jM) := by
    rw [himg, ← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.image_subset_image hsub)]
  have hdisj : Disjoint ((E₁.image Subtype.val).filter (·.2.2 = jM))
      (((E₂ \ E₁).image Subtype.val).filter (·.2.2 = jM)) := by
    rw [himg]; exact Finset.disjoint_filter_filter disjoint_sdiff_self_right
  rw [hfilt, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma finiteShellVolterraCLM_sub_blocks {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} (E : Finset (Triads adm))
    (B₁ B₂ : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) :
    finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E.image Subtype.val)
        (restrictBlock B₁ E) -
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E.image Subtype.val)
        (restrictBlock B₂ E) =
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E.image Subtype.val)
        (restrictBlock (B₁ - B₂) E) := by
  ext1 w; refine dyadicTargetSpace_ext_toSeq fun jM t ht ↦ ?_
  rw [sub_apply, DyadicTargetSpace.toSeq_sub,
    finiteShellVolterraCLM_toSeq_raw hT E B₁ w jM ht,
    finiteShellVolterraCLM_toSeq_raw hT E B₂ w jM ht,
    finiteShellVolterraCLM_toSeq_raw hT E (B₁ - B₂) w jM ht, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  rw [← integral_sub (integrableOn_rawBlock B₁ w tr.1 tr.2.1 jM ht)
    (integrableOn_rawBlock B₂ w tr.1 tr.2.1 jM ht)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  dsimp [rawBlock]; split_ifs <;> simp

/-- Along `atTop : Filter (Finset (Triads adm))`, the finite-shell Volterra operators form a
Cauchy family in `DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ`. -/
theorem cauchy_finiteShellVolterraCLM {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hB_bound : ∀ tr : Triads adm, ‖B tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    Cauchy (Filter.map (fun F : Finset (Triads adm) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock B F)) atTop) := by
  classical
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun δ hδ ↦ ?_⟩
  obtain ⟨F₀, hF₀⟩ := exists_finset_tail_majorant_lt hT adm gEnv eps β ζ σ hMaj
    (div_pos hδ (by positivity : (0 : ℝ) < 2 * (M₀ + 1)))
  let g : Finset (Triads adm) → (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
    fun F ↦ finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
      (restrictBlock B F)
  refine ⟨g '' {F : Finset (Triads adm) | F₀ ⊆ F},
    Filter.image_mem_map (Filter.eventually_ge_atTop F₀), ?_⟩
  rintro x ⟨F₁, hF₁, rfl⟩ y ⟨F₂, hF₂, rfl⟩
  have hnorm_tail : ∀ E : Finset (Triads adm), Disjoint E F₀ → ‖g E‖ < δ / 2 := fun E hdisj ↦ by
    have hE_sub : (E : Set (Triads adm)) ⊆ (F₀ : Set (Triads adm))ᶜ :=
      fun tr htr hF ↦ Finset.disjoint_left.mp hdisj htr hF
    have hS := subsetSobolevMajorant_toReal_mono hMaj hE_sub
    have hB := subsetBesovMajorant_toReal_mono hMaj hE_sub
    calc ‖g E‖
        ≤ M₀ * (T * (subsetSobolevMajorant d adm gEnv eps β σ (E : Set (Triads adm))).toReal +
            T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ (E : Set (Triads adm))).toReal) :=
          opNorm_finiteShellVolterraCLM_subset_le hT adm gEnv eps hMaj E B hM₀
            (fun tr _ ↦ hB_bound tr)
      _ ≤ (M₀ + 1) * (T * (subsetSobolevMajorant d adm gEnv eps β σ
            (F₀ : Set (Triads adm))ᶜ).toReal +
            T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
              (F₀ : Set (Triads adm))ᶜ).toReal) := by gcongr; linarith
      _ < (M₀ + 1) * (δ / (2 * (M₀ + 1))) := mul_lt_mul_of_pos_left hF₀ (by positivity)
      _ = δ / 2 := by field_simp
  rw [dist_eq_norm, show g F₁ - g F₂ = (g F₁ - g F₀) - (g F₂ - g F₀) by abel,
    show g F₁ - g F₀ = g (F₁ \ F₀) from finiteShellVolterraCLM_sdiff hT hF₁ B,
    show g F₂ - g F₀ = g (F₂ \ F₀) from finiteShellVolterraCLM_sdiff hT hF₂ B]
  exact (norm_sub_le _ _).trans_lt (add_lt_add (hnorm_tail (F₁ \ F₀) disjoint_sdiff_self_left)
    (hnorm_tail (F₂ \ F₀) disjoint_sdiff_self_left) |>.trans_eq (add_halves δ))

/-- Deterministic full-series Volterra operator
`ℬ^∘ : \mathbb{X}_T^\sigma \to \mathbb{Y}_T^{\beta,\zeta}` defined as the operator-norm limit
of `finiteShellVolterraCLM` along `atTop : Filter (Finset (Triads adm))`. -/
def assembledDeterministicCLM {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility)
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) :
    DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  Filter.limUnder atTop (fun F : Finset (Triads adm) ↦
    finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
      (restrictBlock B F))

/-- Definitional expansion of `assembledDeterministicCLM`. -/
lemma assembledDeterministicCLM_def {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility)
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) :
    assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B =
      Filter.limUnder atTop (fun F : Finset (Triads adm) ↦
        finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
          (restrictBlock B F)) := by
  unfold assembledDeterministicCLM; rfl

/-- Convergence of finite-shell Volterra operators to `assembledDeterministicCLM`. -/
theorem tendsto_finiteShellVolterraCLM_assembledDeterministicCLM {d : ℕ} {T σ β ζ : ℝ}
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hB_bound : ∀ tr : Triads adm, ‖B tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    Tendsto (fun F : Finset (Triads adm) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock B F))
      atTop (𝓝 (assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B)) := by
  obtain ⟨L, hL⟩ := CompleteSpace.complete
    (cauchy_finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj B hM₀ hB_bound)
  have ht : Tendsto (fun F : Finset (Triads adm) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock B F)) atTop (𝓝 L) := hL
  rw [assembledDeterministicCLM_def, ht.limUnder_eq]; exact ht

/-- Uniform operator-norm bound for `assembledDeterministicCLM`. -/
theorem norm_assembledDeterministicCLM_le {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hB_bound : ∀ tr : Triads adm, ‖B tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    ‖assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B‖ ≤
      M₀ * (T * (sobolevMajorant d adm gEnv eps β σ).toReal +
        T ^ 2 * (besovMajorant d adm gEnv eps ζ σ).toReal) := by
  refine le_of_tendsto (tendsto_finiteShellVolterraCLM_assembledDeterministicCLM (σ := σ)
    (β := β) (ζ := ζ) hT adm gEnv eps hMaj B hM₀ hB_bound).norm (Eventually.of_forall fun F ↦ ?_)
  have hS : (subsetSobolevMajorant d adm gEnv eps β σ (F : Set (Triads adm))).toReal ≤
      (sobolevMajorant d adm gEnv eps β σ).toReal :=
    (subsetSobolevMajorant_univ d adm gEnv eps β σ) ▸
      subsetSobolevMajorant_toReal_mono hMaj (subset_univ (F : Set (Triads adm)))
  have hB : (subsetBesovMajorant d adm gEnv eps ζ σ (F : Set (Triads adm))).toReal ≤
      (besovMajorant d adm gEnv eps ζ σ).toReal :=
    (subsetBesovMajorant_univ d adm gEnv eps ζ σ) ▸
      subsetBesovMajorant_toReal_mono hMaj (subset_univ (F : Set (Triads adm)))
  exact (opNorm_finiteShellVolterraCLM_subset_le hT adm gEnv eps hMaj F B hM₀
    (fun tr _ ↦ hB_bound tr)).trans (by gcongr)

/-- Finite-shell plus tail-majorant difference bound for `assembledDeterministicCLM`. -/
theorem norm_sub_assembledDeterministicCLM_le {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B₁ B₂ : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (hT₁ : Tendsto (fun F : Finset (Triads adm) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock B₁ F))
      atTop (𝓝 (assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B₁)))
    (hT₂ : Tendsto (fun F : Finset (Triads adm) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock B₂ F))
      atTop (𝓝 (assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B₂)))
    (F : Finset (Triads adm)) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hdiff : ∀ tr : Triads adm, tr ∉ F →
      ‖B₁ tr - B₂ tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    ‖assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B₁ -
        assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B₂‖ ≤
      ‖finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock (B₁ - B₂) F)‖ +
        M₀ * (T * (subsetSobolevMajorant d adm gEnv eps β σ (F : Set (Triads adm))ᶜ).toReal +
          T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ (F : Set (Triads adm))ᶜ).toReal) := by
  refine le_of_tendsto (hT₁.sub hT₂).norm ?_
  filter_upwards [Filter.eventually_ge_atTop F] with E hFE
  have heq : finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E.image Subtype.val)
        (restrictBlock B₁ E) -
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (E.image Subtype.val)
        (restrictBlock B₂ E) =
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock (B₁ - B₂) F) +
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT ((E \ F).image Subtype.val)
        (restrictBlock (B₁ - B₂) (E \ F)) := by
    rw [finiteShellVolterraCLM_sub_blocks hT E B₁ B₂,
      ← eq_add_of_sub_eq' (finiteShellVolterraCLM_sdiff hT hFE (B₁ - B₂))]
  rw [heq]
  have hsub_compl : ((E \ F : Finset (Triads adm)) : Set (Triads adm)) ⊆
      (F : Set (Triads adm))ᶜ := fun tr htr hF ↦ (Finset.mem_sdiff.mp htr).2 hF
  have hS := subsetSobolevMajorant_toReal_mono hMaj hsub_compl
  have hB := subsetBesovMajorant_toReal_mono hMaj hsub_compl
  have htail := opNorm_finiteShellVolterraCLM_subset_le (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps
    hMaj (E \ F) (B₁ - B₂) hM₀ fun tr htr ↦ hdiff tr (Finset.mem_sdiff.mp htr).2
  exact (norm_add_le _ _).trans (add_le_add le_rfl (htail.trans (by gcongr)))

/-- Full-sequence / filter convergence of `assembledDeterministicCLM` under uniform block
majorization and termwise block convergence (`\eqref{eq:path-conv}`). -/
theorem tendsto_assembledDeterministicCLM {ι : Type*} {l : Filter ι} {d : ℕ} {T σ β ζ : ℝ}
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B_seq : ι → Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (B_lim : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hB_bound : ∀ a tr, ‖B_seq a tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    (hB_tend : ∀ tr : Triads adm, Tendsto (fun a ↦ B_seq a tr) l (𝓝 (B_lim tr))) :
    Tendsto (fun a ↦ assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm (B_seq a)) l
      (𝓝 (assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B_lim)) := by
  by_cases hl : l.NeBot
  · have : l.NeBot := hl
    have hBlim_bound : ∀ tr : Triads adm,
        ‖B_lim tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2 := fun tr ↦ by
      have hnorm : Tendsto (fun a ↦ ‖B_seq a tr‖) l (𝓝 ‖B_lim tr‖) := (hB_tend tr).norm
      exact le_of_tendsto hnorm (Eventually.of_forall fun a ↦ hB_bound a tr)
    have hT_lim := tendsto_finiteShellVolterraCLM_assembledDeterministicCLM (σ := σ) (β := β)
      (ζ := ζ) hT adm gEnv eps hMaj B_lim hM₀ hBlim_bound
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨F, hF⟩ := exists_finset_tail_majorant_lt hT adm gEnv eps β ζ σ hMaj
      (div_pos hδ (by positivity : (0 : ℝ) < 2 * (2 * M₀ + 1)))
    have hrest_tend : Tendsto (fun a ↦ restrictBlock (B_seq a) F) l
        (𝓝 (restrictBlock B_lim F)) := tendsto_pi_nhds.mpr fun tr ↦ by
      rcases Finset.mem_image.mp tr.2 with ⟨x, _, hx⟩
      simpa [restrictBlock_eq _ F tr hx] using hB_tend x
    have hfin_tend : Tendsto (fun a ↦
        finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
          (restrictBlock (B_seq a - B_lim) F)) l (𝓝 0) := by
      have hc := ((continuous_finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT
        (F.image Subtype.val)).continuousAt.tendsto.comp hrest_tend).sub_const
        (finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
          (restrictBlock B_lim F))
      simpa [sub_self, finiteShellVolterraCLM_sub_blocks] using hc
    have hev_fin : ∀ᶠ a in l,
        ‖finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
          (restrictBlock (B_seq a - B_lim) F)‖ < δ / 2 :=
      (Metric.tendsto_nhds.mp hfin_tend (δ / 2) (half_pos hδ)).mono fun a ha ↦ by
        simpa [dist_zero_right] using ha
    filter_upwards [hev_fin] with a ha_fin
    have hT_a := tendsto_finiteShellVolterraCLM_assembledDeterministicCLM (σ := σ) (β := β)
      (ζ := ζ) hT adm gEnv eps hMaj (B_seq a) hM₀ (hB_bound a)
    have hsub := norm_sub_assembledDeterministicCLM_le hT adm gEnv eps hMaj (B_seq a) B_lim hT_a
      hT_lim F (M₀ := 2 * M₀) (by positivity) fun tr _ ↦ (norm_sub_le _ _).trans
        ((add_le_add (hB_bound a tr) (hBlim_bound tr)).trans_eq (by ring))
    have htail_lt : (2 * M₀) * (T * (subsetSobolevMajorant d adm gEnv eps β σ
          (F : Set (Triads adm))ᶜ).toReal +
        T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
          (F : Set (Triads adm))ᶜ).toReal) < δ / 2 := by
      calc (2 * M₀) * (T * (subsetSobolevMajorant d adm gEnv eps β σ
            (F : Set (Triads adm))ᶜ).toReal +
          T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
            (F : Set (Triads adm))ᶜ).toReal)
          ≤ (2 * M₀ + 1) * (T * (subsetSobolevMajorant d adm gEnv eps β σ
              (F : Set (Triads adm))ᶜ).toReal +
            T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
              (F : Set (Triads adm))ᶜ).toReal) := by gcongr; linarith
        _ < (2 * M₀ + 1) * (δ / (2 * (2 * M₀ + 1))) := mul_lt_mul_of_pos_left hF (by positivity)
        _ = δ / 2 := by field_simp
    rw [dist_eq_norm]
    exact hsub.trans_lt ((add_lt_add ha_fin htail_lt).trans_eq (add_halves δ))
  · rw [not_neBot] at hl; subst hl; exact tendsto_bot

/-- Continuous linear scalar pairing `u ↦ ⟪u.toSeq jM t, g⟫` on `DyadicTargetSpace d T β ζ`. -/
def targetPairingCLM {d : ℕ} (T β ζ : ℝ) (jM : ℕ) (t : ℝ) (g : L2Freq d) :
    DyadicTargetSpace d T β ζ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟪u.toSeq jM t, g⟫
      map_add' := fun u₁ u₂ ↦ by simp [inner_add_left]
      map_smul' := fun c u ↦ by simp [inner_smul_left] }
    ((dyadicScale jM) ^ (-β) * ‖g‖)
    fun u ↦ by
      have hseq : ‖u.toSeq jM t‖ ≤ (dyadicScale jM) ^ (-β) * ‖u‖ := by
        by_cases ht : t ∈ Icc (0 : ℝ) T
        · rw [u.toSeq_of_mem ht, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg (dyadicScale_pos jM).le _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (dyadicScale_pos jM).le _)
          exact ((lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (u.weightedSeq ⟨t, ht⟩) jM).trans (u.weightedSeq.norm_coe_le_norm ⟨t, ht⟩)).trans
            u.norm_weightedSeq_le
        · rw [u.toSeq_of_not_mem ht, norm_zero]
          exact mul_nonneg (Real.rpow_nonneg (dyadicScale_pos jM).le _) (norm_nonneg _)
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hseq
        (norm_nonneg g)).trans_eq (by ring))

/-- Evaluation of `targetPairingCLM`. -/
@[simp, grind =]
lemma targetPairingCLM_apply {d : ℕ} (T β ζ : ℝ) (jM : ℕ) (t : ℝ) (g : L2Freq d)
    (u : DyadicTargetSpace d T β ζ) :
    targetPairingCLM T β ζ jM t g u = ⟪u.toSeq jM t, g⟫ := by
  unfold targetPairingCLM; rfl

/-- Continuity of the scalar pairing `u ↦ ⟪u.toSeq jM t, g⟫` on `DyadicTargetSpace d T β ζ`. -/
theorem continuous_toSeq_eval_target {d : ℕ} (T β ζ : ℝ) (jM : ℕ) (t : ℝ) (g : L2Freq d) :
    Continuous (fun u : DyadicTargetSpace d T β ζ ↦ ⟪u.toSeq jM t, g⟫) :=
  (targetPairingCLM T β ζ jM t g).continuous

/-- Pointwise norm estimate for the difference of two scalar pairings on `DyadicTargetSpace`. -/
theorem abs_inner_toSeq_sub_le {d : ℕ} {T β ζ : ℝ} (u₁ u₂ : DyadicTargetSpace d T β ζ)
    (jM : ℕ) (t : ℝ) (g : L2Freq d) :
    |⟪u₁.toSeq jM t, g⟫ - ⟪u₂.toSeq jM t, g⟫| ≤ (dyadicScale jM) ^ (-β) * ‖g‖ * ‖u₁ - u₂‖ := by
  have heq : ⟪u₁.toSeq jM t, g⟫ - ⟪u₂.toSeq jM t, g⟫ =
      targetPairingCLM T β ζ jM t g (u₁ - u₂) := by simp [inner_sub_left]
  rw [heq]
  have h1 : ‖targetPairingCLM T β ζ jM t g (u₁ - u₂)‖ ≤
      ((dyadicScale jM) ^ (-β) * ‖g‖) * ‖u₁ - u₂‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _
        (mul_nonneg (Real.rpow_nonneg (dyadicScale_pos jM).le _) (norm_nonneg g)) _)
      (norm_nonneg _))
  simpa [Real.norm_eq_abs] using h1

/-- Pointwise scalar-pairing convergence of finite-shell Volterra operators to
`assembledDeterministicCLM` for every fixed input `w` and output test vector `g`. -/
theorem tendsto_inner_assembledDeterministicCLM {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hB_bound : ∀ tr : Triads adm, ‖B tr‖ ≤ M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    (w : DyadicSourceSpace d T σ) (jM : ℕ) (t : ℝ) (g : L2Freq d) :
    Tendsto (fun F : Finset (Triads adm) ↦
      ⟪(finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock B F) w).toSeq jM t, g⟫)
      atTop
      (𝓝 ⟪(assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B w).toSeq jM t, g⟫) := by
  have hop := tendsto_finiteShellVolterraCLM_assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ)
    hT adm gEnv eps hMaj B hM₀ hB_bound
  have heval : Tendsto (fun F : Finset (Triads adm) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock B F) w)
      atTop (𝓝 (assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) hT adm B w)) :=
    (continuous_id.clm_apply continuous_const).continuousAt.tendsto.comp hop
  exact (continuous_toSeq_eval_target T β ζ jM t g).continuousAt.tendsto.comp heval

end Papers.arxiv_2606_26065
