module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.TessellationRegularity
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke

import Mathlib.MeasureTheory.Integral.Prod

/-! # Poisson–Laguerre Moment Identities and Inclusion Density

Formalization of the probabilistic moment identities for Poisson–Laguerre tessellations in
`arXiv:2606.02065v1`:

- `measure_cdfOfMeasure_le_le`, `measure_cdfOfMeasure_lt_le`: general sublevel-set bounds for any
  locally finite weight measure `Fmeas` (allowing atoms).
- `ofReal_exp_neg`, `toReal_expNeg_ofReal`, `kernInt`, `radialPhi`, `volume_prod_setA_eq`,
  `ennreal_point_inclusion_probability`, `point_inclusion_probability`, `ennreal_robbins_moment`,
  `robbins_moment`, `integral_pFENN_eq_one`, `integral_pF_eq_one`, `mean_cell_volume1`:
  exclusion-region measure, inclusion probability `(2)`, Robbins' theorem `(3)`, normalization of
  `pF`, and unit mean cell volume `(4)`.

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 2 (lines 224–241). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

section LevelSetBounds

/-- Measurability of `cdfOfMeasure Fmeas`. -/
lemma measurable_cdfOfMeasure (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas] :
    Measurable (cdfOfMeasure Fmeas) := cdfOfMeasure_mono.measurable

private lemma measure_cdfOfMeasure_le_inter_Ioc (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (M R : ℝ) :
    Fmeas ({h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h ≤ M} ∩ Set.Ioc 0 R) ≤
      ENNReal.ofReal M := by
  let A : Set ℝ := {h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h ≤ M} ∩ Set.Ioc 0 R
  change Fmeas A ≤ ENNReal.ofReal M
  by_cases hne : A.Nonempty
  · have hbdd : BddAbove A := ⟨R, fun _ hx ↦ hx.2.2⟩
    let s : ℝ := sSup A
    have hsub_Ioc : A ⊆ Set.Ioc 0 s := fun _ ha ↦ ⟨ha.1.1, le_csSup hbdd ha⟩
    by_cases hsA : s ∈ A
    · refine (measure_mono hsub_Ioc).trans ?_
      rw [← ennreal_ofReal_cdfOfMeasure Fmeas s]; exact ENNReal.ofReal_le_ofReal hsA.1.2
    · have hsub_Ioo : A ⊆ Set.Ioo 0 s := fun a ha ↦
        ⟨ha.1.1, lt_of_le_of_ne (le_csSup hbdd ha) fun heq ↦ hsA (heq ▸ ha)⟩
      choose b hbA hblt using fun n : ℕ ↦
        exists_lt_of_lt_csSup hne (sub_lt_self s (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      let c : ℕ → ℝ := Nat.rec (b 0) (fun n cur ↦ max cur (b (n + 1)))
      have hcA : ∀ n, c n ∈ A := fun n ↦ by
        induction n with
        | zero => exact hbA 0
        | succ n ih =>
          rcases le_total (c n) (b (n + 1)) with h | h
          · simpa [c, max_eq_right h] using hbA (n + 1)
          · simpa [c, max_eq_left h] using ih
      have hc_mono : Monotone c := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
      have hIoo_eq : Set.Ioo 0 s = ⋃ n : ℕ, Set.Ioc 0 (c n) := by
        ext y; simp only [mem_Ioo, mem_iUnion, mem_Ioc]
        refine ⟨fun ⟨hy0, hys⟩ ↦ ?_, fun ⟨n, hy0, hyc⟩ ↦ ⟨hy0, hyc.trans_lt (hsub_Ioo (hcA n)).2⟩⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hys)
        have hbc : b n ≤ c n := by cases n <;> [exact le_rfl; exact le_max_right _ _]
        exact ⟨n, hy0, by linarith [hblt n]⟩
      refine (measure_mono hsub_Ioo).trans ?_
      rw [hIoo_eq, Monotone.measure_iUnion fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (hc_mono hmn)]
      refine iSup_le fun n ↦ ?_
      rw [← ennreal_ofReal_cdfOfMeasure Fmeas (c n)]; exact ENNReal.ofReal_le_ofReal (hcA n).1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le

/-- Universal sublevel-set bound for `cdfOfMeasure Fmeas` (even when `Fmeas` has atoms). -/
lemma measure_cdfOfMeasure_le_le (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas] (M : ℝ) :
    Fmeas {h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h ≤ M} ≤ ENNReal.ofReal M := by
  let S : Set ℝ := {h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h ≤ M}
  change Fmeas S ≤ ENNReal.ofReal M
  have hcov : S = ⋃ n : ℕ, S ∩ Set.Ioc 0 ((n : ℝ) + 1) := by
    ext h; simp only [S, mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_Ioc]
    exact ⟨fun ⟨hh, hM⟩ ↦
      ⟨⌈h⌉₊, ⟨hh, hM⟩, ⟨hh, (Nat.le_ceil h).trans (by exact_mod_cast Nat.le_succ _)⟩⟩,
      fun ⟨_, hS, _⟩ ↦ hS⟩
  rw [hcov, Monotone.measure_iUnion fun _ _ hmn ↦
    Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right (by gcongr))]
  exact iSup_le fun n ↦ measure_cdfOfMeasure_le_inter_Ioc Fmeas M ((n : ℝ) + 1)

/-- Strict sublevel-set bound for `cdfOfMeasure Fmeas` (even when `Fmeas` has atoms). -/
lemma measure_cdfOfMeasure_lt_le (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas] (M : ℝ) :
    Fmeas {h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h < M} ≤ ENNReal.ofReal M :=
  (measure_mono (t := {h ∈ Set.Ioi (0 : ℝ) | cdfOfMeasure Fmeas h ≤ M})
    (Set.ofPred_subset_ofPred.mpr fun _ hh ↦ ⟨hh.1, hh.2.le⟩)).trans
    (measure_cdfOfMeasure_le_le Fmeas M)

end LevelSetBounds

section ExclusionAndRobbins

/-- Equivalence `(ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-c))`
for `0 ≤ c`. -/
lemma ofReal_exp_neg {c : ℝ} (hc : 0 ≤ c) :
    (ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-c)) := by
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ hc]; rfl

/-- Real value of `ENNReal.expNeg (ENNReal.ofReal c)` for `0 ≤ c`. -/
lemma toReal_expNeg_ofReal {c : ℝ} (hc : 0 ≤ c) :
    ((ENNReal.expNeg (ENNReal.ofReal c) : ℝ≥0) : ℝ≥0∞).toReal = Real.exp (-c) := by
  rw [ofReal_exp_neg hc, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma rpow_half_mul_nat {u : ℝ} (hu : 0 ≤ u) (d : ℕ) :
    Real.sqrt u ^ d = u ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu]; congr 1; ring

/-- Integrated tail-power kernel `∫_{(0, r² + h]} (r² + h - t)^{d/2} dF(t)` in `ℝ≥0∞`. -/
def kernInt (d : ℕ) (Fmeas : Measure ℝ) (h r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 (r ^ 2 + h), ENNReal.ofReal ((r ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas

/-- Definitional equality for `kernInt`. -/
lemma kernInt_def (d : ℕ) (Fmeas : Measure ℝ) (h r : ℝ) :
    kernInt d Fmeas h r =
      ∫⁻ t in Set.Ioc 0 (r ^ 2 + h), ENNReal.ofReal ((r ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas := by
  rfl

/-- Radial cell-inclusion kernel `exp(-κ_d * kernInt d Fmeas h r)` in `ℝ≥0∞`. -/
def radialPhi (d : ℕ) (Fmeas : Measure ℝ) (h r : ℝ) : ℝ≥0∞ :=
  (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) * kernInt d Fmeas h r) : ℝ≥0∞)

/-- Definitional equality for `radialPhi`. -/
lemma radialPhi_def (d : ℕ) (Fmeas : Measure ℝ) (h r : ℝ) :
    radialPhi d Fmeas h r =
      (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) * kernInt d Fmeas h r) : ℝ≥0∞) := by
  rfl

/-- Joint Borel measurability of `(h, r) ↦ kernInt d Fmeas h r`. -/
lemma measurable_kernInt (d : ℕ) (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] :
    Measurable fun q : ℝ × ℝ ↦ kernInt d Fmeas q.1 q.2 := by
  have hg0 : Measurable fun a : (ℝ × ℝ) × ℝ ↦
      if a.2 ∈ Set.Ioc 0 (a.1.2 ^ 2 + a.1.1)
      then ENNReal.ofReal ((a.1.2 ^ 2 + a.1.1 - a.2) ^ ((d : ℝ) / 2)) else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))) (by fun_prop) measurable_const
  have heq : (fun q : ℝ × ℝ ↦ kernInt d Fmeas q.1 q.2) =
      fun q ↦ ∫⁻ t, (if t ∈ Set.Ioc 0 (q.2 ^ 2 + q.1)
        then ENNReal.ofReal ((q.2 ^ 2 + q.1 - t) ^ ((d : ℝ) / 2)) else 0) ∂Fmeas := by
    ext1 q; simp only [kernInt_def]; rw [← lintegral_indicator measurableSet_Ioc]
    congr 1; ext1 t; split_ifs with h <;> simp [h]
  rw [heq]; exact hg0.lintegral_prod_right'

/-- Measurability of compositions with `radialPhi d Fmeas`. -/
lemma measurable_radialPhi_of {α : Type*} [MeasurableSpace α] (d : ℕ)
    (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas] {h r : α → ℝ}
    (hh : Measurable h) (hr : Measurable r) :
    Measurable fun a ↦ radialPhi d Fmeas (h a) (r a) :=
  (ENNReal.continuous_coe.measurable.comp ENNReal.measurable_expNeg).comp
    (measurable_const.mul ((measurable_kernInt d Fmeas).comp (hh.prodMk hr)))

/-- Integrability and exact integral equality for `toReal` of a `ℝ≥0∞`-measurable function with
finite `lintegral`. -/
lemma ae_integrable_toReal_of_lintegral_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0∞} (hg : Measurable g) (hfin : ∫⁻ x, g x ∂μ < ∞) :
    (fun x ↦ ENNReal.ofReal (g x).toReal) =ᵐ[μ] g ∧
      Integrable (fun x ↦ (g x).toReal) μ ∧ ∫ x, (g x).toReal ∂μ = (∫⁻ x, g x ∂μ).toReal := by
  have hae : (fun x ↦ ENNReal.ofReal (g x).toReal) =ᵐ[μ] g := by
    filter_upwards [ae_lt_top hg hfin.ne] with x hx; exact ENNReal.ofReal_toReal hx.ne
  have hint : Integrable (fun x ↦ (g x).toReal) μ := by
    refine ⟨hg.ennreal_toReal.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have heq : (fun x ↦ ‖(g x).toReal‖ₑ) =ᵐ[μ] g := by
      filter_upwards [hae] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, hx]
    rwa [lintegral_congr_ae heq]
  have hid : ∫ x, (g x).toReal ∂μ = (∫⁻ x, g x ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hg.ennreal_toReal.aestronglyMeasurable, lintegral_congr_ae hae]
  exact ⟨hae, hint, hid⟩

private lemma ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hint : Integrable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hint.aestronglyMeasurable]
    exact ENNReal.ofReal_toReal_le
  · rw [integral_undef hint, ENNReal.ofReal_zero]; exact bot_le

/-- Exact product intensity `(volume.prod Fmeas) (setA x h y)` (`main.tex` `(2)`). -/
lemma volume_prod_setA_eq {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) (setA x h y) =
      ENNReal.ofReal (unitBallVol d) *
        ∫⁻ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
          ENNReal.ofReal ((‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [Measure.prod_apply_symm (measurableSet_setA x y h)]
  have hslice (t : ℝ) : volume {z : E | (z, t) ∈ setA x h y} =
      (Set.Ioc 0 (‖y‖ ^ 2 + h)).indicator (fun t ↦ ENNReal.ofReal (unitBallVol d) *
        ENNReal.ofReal ((‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2))) t := by
    by_cases ht : t ∈ Set.Ioc 0 (‖y‖ ^ 2 + h)
    · rw [indicator_of_mem ht]
      rcases lt_or_eq_of_le ht.2 with hlt | heq
      · have hball : {z : E | (z, t) ∈ setA x h y} =
            Metric.ball (x + y) (Real.sqrt (‖y‖ ^ 2 + h - t)) := by
          ext z; simp only [mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
          rw [mem_setA_iff, norm_sub_rev (x + y) z, Real.lt_sqrt (norm_nonneg _)]
          exact and_iff_right ht.1
        rw [hball, volume_ball_eq_unitBallVol _ (Real.sqrt_nonneg _),
          rpow_half_mul_nat (sub_pos.mpr hlt).le, ENNReal.ofReal_mul (unitBallVol_pos d).le]
      · have hempty : {z : E | (z, t) ∈ setA x h y} = ∅ := by
          ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hz; rw [mem_setA_iff, heq, sub_self] at hz
          linarith [sq_nonneg ‖x + y - z‖, hz.2]
        have hd_ne : ((d : ℝ) / 2) ≠ 0 := by
          have : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d); positivity
        rw [hempty, measure_empty, heq, sub_self, Real.zero_rpow hd_ne, ENNReal.ofReal_zero,
          mul_zero]
    · rw [indicator_of_notMem ht]
      have hempty : {z : E | (z, t) ∈ setA x h y} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ht0; rw [mem_setA_iff] at ht0
        linarith [sq_nonneg ‖x + y - z‖, ht0.2,
          show ‖y‖ ^ 2 + h ≤ t by by_contra! hlt; exact ht ⟨ht0.1, hlt.le⟩]
      rw [hempty, measure_empty]
  have hvol_eq : (fun t : ℝ ↦ volume ((fun z ↦ (z, t)) ⁻¹' setA x h y)) =
      (Set.Ioc 0 (‖y‖ ^ 2 + h)).indicator (fun t ↦ ENNReal.ofReal (unitBallVol d) *
        ENNReal.ofReal ((‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2))) := funext hslice
  rw [hvol_eq, lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by fun_prop)]

/-- Finiteness of `(volume.prod Fmeas) (setA x h y)`. -/
lemma volume_prod_setA_lt_top {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) (setA x h y) < ∞ := by
  rw [volume_prod_setA_eq]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hIoc_fin : Fmeas (Set.Ioc 0 (‖y‖ ^ 2 + h)) < ∞ :=
    (Fmeas.mono (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (le_max_left (‖y‖ ^ 2 + h) 0)))).trans_lt
      isCompact_Icc.measure_lt_top
  have hbd : kernInt d Fmeas h ‖y‖ ≤
      Fmeas (Set.Ioc 0 (‖y‖ ^ 2 + h)) * ENNReal.ofReal ((max (‖y‖ ^ 2 + h) 0) ^ ((d : ℝ) / 2)) := by
    rw [kernInt, mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1, le_max_left (‖y‖ ^ 2 + h) 0])
        (by positivity))
  exact hbd.trans_lt (ENNReal.mul_lt_top hIoc_fin ENNReal.ofReal_lt_top)

/-- Integrability of `t ↦ (‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)` on `(0, ‖y‖² + h]`. -/
lemma integrableOn_setA_exponent {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    IntegrableOn (fun t ↦ (‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2))
      (Set.Ioc 0 (‖y‖ ^ 2 + h)) Fmeas := by
  have hlt : ∫⁻ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
      ‖(‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)‖ₑ ∂Fmeas < ∞ := by
    have heq : ∫⁻ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
        ‖(‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)‖ₑ ∂Fmeas = kernInt d Fmeas h ‖y‖ :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)]
    rw [heq]
    have hprod := volume_prod_setA_lt_top Fmeas 0 y h
    rw [volume_prod_setA_eq] at hprod
    rcases ENNReal.mul_lt_top_iff.mp hprod with ⟨_, hlt_int⟩ | h0 | h0
    · exact hlt_int
    · exact absurd h0 (ENNReal.ofReal_ne_zero_iff.mpr (unitBallVol_pos d))
    · dsimp only [kernInt]; rw [h0]; exact ENNReal.zero_lt_top
  exact ⟨(by fun_prop :
    Measurable fun t ↦ (‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)).aestronglyMeasurable, hlt⟩

/-- Real integral formula for `(volume.prod Fmeas) (setA x h y)`. -/
lemma volume_prod_setA_eq_ofReal {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) (setA x h y) =
      ENNReal.ofReal (unitBallVol d *
        ∫ t in Set.Ioc 0 (‖y‖ ^ 2 + h), (‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) := by
  have hint := integrableOn_setA_exponent Fmeas y h
  have heq : kernInt d Fmeas h ‖y‖ =
      ENNReal.ofReal (∫ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
        (‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) := by
    rw [kernInt, ← ofReal_integral_eq_lintegral_ofReal hint]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
  rw [volume_prod_setA_eq]
  change ENNReal.ofReal (unitBallVol d) * kernInt d Fmeas h ‖y‖ = _
  rw [heq, ← ENNReal.ofReal_mul (unitBallVol_pos d).le]

/-- Point inclusion probability `(2)` in `ℝ≥0∞`. -/
theorem ennreal_point_inclusion_probability {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    P {ω | x + y ∈ Metric.laguerreCell (N ω).support (x, h)} =
      (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
        ∫⁻ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
          ENNReal.ofReal ((‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) := by
  have hae : ({ω | x + y ∈ Metric.laguerreCell (N ω).support (x, h)} : Set Ω) =ᵐ[P]
      {ω | N ω (setA x h y) = 0} := by
    filter_upwards [ae_measure_upperHalf_compl_eq_zero hF0 hN] with ω hU
    exact mem_laguerreCell_support_add_iff_measure_setA_eq_zero hU x y h
  rw [measure_congr hae, ← Measure.voidProb_def, hN.voidProb_eq (measurableSet_setA x y h),
    volume_prod_setA_eq]

/-- Point inclusion probability `(2)` (`main.tex:230`). -/
theorem point_inclusion_probability {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    P.real {ω | x + y ∈ Metric.laguerreCell (N ω).support (x, h)} =
      Real.exp (-unitBallVol d *
        ∫ t in Set.Ioc 0 (‖y‖ ^ 2 + h), (‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas) := by
  have hnn : 0 ≤ unitBallVol d *
      ∫ t in Set.Ioc 0 (‖y‖ ^ 2 + h), (‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2) ∂Fmeas :=
    mul_nonneg (unitBallVol_pos d).le
      (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  rw [Measure.real, ennreal_point_inclusion_probability hF0 hN x y h,
    ← volume_prod_setA_eq Fmeas x y h, volume_prod_setA_eq_ofReal Fmeas x y h,
    toReal_expNeg_ofReal hnn, neg_mul]

private lemma lintegral_pow_eq_lintegral_pi {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∀ p : ℕ, (∫⁻ y, f y ∂μ) ^ p =
      ∫⁻ z : Fin p → E, ∏ i : Fin p, f (z i) ∂(Measure.pi fun _ : Fin p ↦ μ)
  | 0 => by simp
  | p + 1 => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ E) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ μ) 0).symm
    have hprod_m : Measurable fun z : Fin p → E ↦ ∏ i : Fin p, f (z i) :=
      Finset.measurable_prod _ fun i _ ↦ hf.comp (measurable_pi_apply i)
    rw [pow_succ', lintegral_pow_eq_lintegral_pi μ hf p,
      ← hmp.lintegral_comp_emb e.measurableEmbedding]
    have heq : (fun z : E × (Fin p → E) ↦ ∏ i : Fin (p + 1), f (e z i)) =
        fun z : E × (Fin p → E) ↦ f z.1 * ∏ i : Fin p, f (z.2 i) := by
      ext z; rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    change _ = ∫⁻ z : E × (Fin p → E), ∏ i : Fin (p + 1), f (e z i)
      ∂(μ.prod (Measure.pi fun _ : Fin p ↦ μ))
    rw [heq, lintegral_prod_mul hf.aemeasurable hprod_m.aemeasurable]

/-- Robbins' theorem `(3)` in `ℝ≥0∞` for any jointly measurable random set `X`. -/
theorem ennreal_robbins_moment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [SFinite P] (X : Ω → Set (EuclideanSpace ℝ (Fin d)))
    (hX : MeasurableSet {q : Ω × EuclideanSpace ℝ (Fin d) | q.2 ∈ X q.1}) (p : ℕ) :
    ∫⁻ ω, volume (X ω) ^ p ∂P =
      ∫⁻ z : Fin p → EuclideanSpace ℝ (Fin d), P {ω | ∀ i, z i ∈ X ω} := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (Ω × (Fin p → E)) := {q | ∀ i : Fin p, q.2 i ∈ X q.1}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin p, (fun q : Ω × (Fin p → E) ↦ (q.1, q.2 i)) ⁻¹'
        {r : Ω × E | r.2 ∈ X r.1} by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦
      hX.preimage (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hpow (ω : Ω) : volume (X ω) ^ p =
      ∫⁻ z : Fin p → E, S.indicator (1 : Ω × (Fin p → E) → ℝ≥0∞) (ω, z)
        ∂(Measure.pi fun _ : Fin p ↦ (volume : Measure E)) := by
    have hXω : MeasurableSet (X ω) := hX.preimage measurable_prodMk_left
    rw [← lintegral_indicator_one hXω,
      lintegral_pow_eq_lintegral_pi volume (measurable_one.indicator hXω) p]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : ∀ i : Fin p, z i ∈ X ω
    · have h1 : (ω, z) ∈ S := hz; simp [indicator_of_mem h1, hz]
    · have h1 : (ω, z) ∉ S := hz; push Not at hz; obtain ⟨i, hi⟩ := hz
      rw [indicator_of_notMem h1, Finset.prod_eq_zero (Finset.mem_univ i)]; simp [hi]
  simp_rw [hpow]
  rw [lintegral_lintegral_swap (f := fun ω z ↦ S.indicator (1 : Ω × (Fin p → E) → ℝ≥0∞) (ω, z))
    (measurable_one.indicator hS).aemeasurable, volume_pi]
  refine lintegral_congr fun z ↦ ?_
  change ∫⁻ ω, ((fun ω ↦ (ω, z)) ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) ω ∂P = _
  rw [lintegral_indicator_one (hS.preimage measurable_prodMk_right)]; rfl

/-- Real-valued Robbins' theorem `(3)` (`main.tex:234`) when the `p`-th moment is finite. -/
theorem robbins_moment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] (X : Ω → Set (EuclideanSpace ℝ (Fin d)))
    (hX : MeasurableSet {q : Ω × EuclideanSpace ℝ (Fin d) | q.2 ∈ X q.1}) (p : ℕ)
    (hfin : ∫⁻ ω, volume (X ω) ^ p ∂P < ∞) :
    Integrable (fun ω ↦ volume.real (X ω) ^ p) P ∧
      ∫ ω, volume.real (X ω) ^ p ∂P =
        (∫⁻ z : Fin p → EuclideanSpace ℝ (Fin d), P {ω | ∀ i, z i ∈ X ω}).toReal ∧
      ∫ ω, volume.real (X ω) ^ p ∂P =
        ∫ z : Fin p → EuclideanSpace ℝ (Fin d), P.real {ω | ∀ i, z i ∈ X ω} := by
  let E := EuclideanSpace ℝ (Fin d)
  have hvol_m : Measurable fun ω ↦ volume (X ω) := by
    have heq : (fun ω ↦ volume (X ω)) = fun ω ↦
        ∫⁻ y : E, {q : Ω × E | q.2 ∈ X q.1}.indicator (1 : Ω × E → ℝ≥0∞) (ω, y) := by
      ext ω
      change _ = ∫⁻ y : E,
        ((fun y ↦ (ω, y)) ⁻¹' {q : Ω × E | q.2 ∈ X q.1}).indicator (1 : E → ℝ≥0∞) y
      rw [lintegral_indicator_one (hX.preimage measurable_prodMk_left)]; rfl
    rw [heq]; exact (measurable_one.indicator hX).lintegral_prod_right'
  obtain ⟨_, hint, hid⟩ := ae_integrable_toReal_of_lintegral_lt_top (hvol_m.pow_const p) hfin
  have hreal_eq : (fun ω ↦ volume.real (X ω) ^ p) = fun ω ↦ (volume (X ω) ^ p).toReal :=
    funext fun ω ↦ (ENNReal.toReal_pow _ p).symm
  rw [← hreal_eq] at hint hid
  have hm_z : Measurable fun z : Fin p → E ↦ P {ω | ∀ i : Fin p, z i ∈ X ω} := by
    let S : Set ((Fin p → E) × Ω) := {q | ∀ i : Fin p, q.1 i ∈ X q.2}
    have hS : MeasurableSet S := by
      rw [show S = ⋂ i : Fin p, (fun q : (Fin p → E) × Ω ↦ (q.2, q.1 i)) ⁻¹'
          {r : Ω × E | r.2 ∈ X r.1} by ext; simp [S]]
      exact MeasurableSet.iInter fun i ↦
        hX.preimage (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    have heq : (fun z : Fin p → E ↦ P {ω | ∀ i : Fin p, z i ∈ X ω}) =
        fun z ↦ ∫⁻ ω, S.indicator (1 : (Fin p → E) × Ω → ℝ≥0∞) (z, ω) ∂P := by
      ext z
      change _ = ∫⁻ ω, ((fun ω ↦ (z, ω)) ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) ω ∂P
      rw [lintegral_indicator_one (hS.preimage measurable_prodMk_left)]; rfl
    rw [heq]; exact (measurable_one.indicator hS).lintegral_prod_right'
  have hid1 : ∫ ω, volume.real (X ω) ^ p ∂P =
      (∫⁻ z : Fin p → E, P {ω | ∀ i, z i ∈ X ω}).toReal := by
    rw [hid, ennreal_robbins_moment X hX p]
  refine ⟨hint, hid1, ?_⟩
  rw [hid1, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ measureReal_nonneg)
    hm_z.ennreal_toReal.aestronglyMeasurable]
  congr 1; exact lintegral_congr fun z ↦ by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]

private lemma countable_support_of_isLocallyFinite_isIntegerValued {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsLocallyFiniteMeasure μ]
    (hInt : μ.IsIntegerValued) : μ.support.Countable := by
  let E := EuclideanSpace ℝ (Fin d)
  let K (n : ℕ) : Set (E × ℝ) :=
    Metric.closedBall 0 (n + 1) ×ˢ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hcov : μ.support ⊆ ⋃ n : ℕ, μ.support ∩ K n := fun p hp ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖p.1‖ |p.2|)
    exact mem_iUnion.mpr ⟨n, hp,
      (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left ‖p.1‖ |p.2|]),
      abs_le.mp (by linarith [le_max_right ‖p.1‖ |p.2|])⟩
  refine Set.Countable.mono hcov (Set.countable_iUnion fun n ↦ Set.Finite.countable ?_)
  by_contra hinf
  have hK : μ (K n) < ∞ := ((isCompact_closedBall 0 _).prod isCompact_Icc).measure_lt_top
  obtain ⟨S, hSK, hS_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (⌊(μ (K n)).toReal⌋₊ + 1)
  have h1 : ∀ p ∈ S, (1 : ℝ≥0∞) ≤ μ {p} := fun p hp ↦ by
    have hp_ne : μ {p} ≠ 0 := by
      have hsp := (hSK hp).1
      rwa [support_eq_atoms_of_isLocallyFinite_isIntegerValued μ hInt] at hsp
    obtain ⟨k, hk⟩ := hInt.exists_eq_natCast (measurableSet_singleton p)
      isCompact_singleton.measure_lt_top
    rw [hk] at hp_ne ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hp_ne (by simp [h0])
  have hsum_le : ((S.card : ℕ) : ℝ≥0∞) ≤ μ (K n) := by
    calc ((S.card : ℕ) : ℝ≥0∞) ≤ ∑ p ∈ S, μ {p} := by
          simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum h1
      _ = μ (S : Set (E × ℝ)) := by
          rw [← measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun _ _ ↦ measurableSet_singleton _)]
          congr 1; ext x; simp
      _ ≤ μ (K n) := measure_mono fun p hp ↦ (hSK hp).2
  rw [hS_card] at hsum_le
  have hlt : μ (K n) < ((⌊(μ (K n)).toReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; conv_lhs => rw [← ENNReal.ofReal_toReal hK.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by push_cast; exact Nat.lt_floor_add_one (μ (K n)).toReal)
  exact not_lt_of_ge hsum_le hlt

private lemma measure_eq_sum_dirac_of_isSimple_isIntegerValued {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] (hInt : μ.IsIntegerValued) (hSimple : ∀ p : X, μ {p} ≤ 1)
    (hCount : μ.support.Countable) :
    μ = Measure.sum fun q : μ.support ↦ Measure.dirac q.1 := by
  classical
  have : Countable μ.support := hCount
  refine Measure.ext fun s hs ↦ ?_
  have hμs : μ s = μ (s ∩ μ.support) := by
    conv_lhs => rw [show s = (s ∩ μ.support) ∪ (s \ μ.support) by ext x; simp]
    rw [measure_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (hs.diff μ.isClosed_support.measurableSet),
      measure_mono_null (Set.sdiff_subset_compl _ _) μ.measure_compl_support, add_zero]
  have hun : s ∩ μ.support = ⋃ q : μ.support, if q.1 ∈ s then ({q.1} : Set X) else ∅ := by
    ext x; simp only [mem_inter_iff, mem_iUnion, Subtype.exists]
    refine ⟨fun ⟨hxs, hx⟩ ↦ ⟨x, hx, by simp [hxs]⟩, fun ⟨q, hq, hmem⟩ ↦ ?_⟩
    by_cases hqs : q ∈ s
    · simp only [hqs, ↓reduceIte, mem_singleton_iff] at hmem; subst hmem; exact ⟨hqs, hq⟩
    · simp [hqs] at hmem
  have hdisj : Pairwise (Function.onFun Disjoint fun q : μ.support ↦
      if q.1 ∈ s then ({q.1} : Set X) else ∅) := fun a b hab ↦ by
    by_cases ha : a.1 ∈ s <;> by_cases hb : b.1 ∈ s <;>
      simp [Function.onFun, ha, hb, Subtype.coe_ne_coe.mpr hab]
  have h1 (q : μ.support) : μ {q.1} = 1 := by
    have hne : μ {q.1} ≠ 0 := by
      have hq : q.1 ∈ {x | μ {x} ≠ 0} :=
        (support_eq_atoms_of_isLocallyFinite_isIntegerValued μ hInt) ▸ q.2
      exact hq
    obtain ⟨n, hn⟩ :=
      hInt.exists_eq_natCast (measurableSet_singleton q.1) isCompact_singleton.measure_lt_top
    refine le_antisymm (hSimple q.1) ?_
    rw [hn] at hne ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (by simp [h0])
  rw [hμs, hun, measure_iUnion hdisj (fun q ↦ by by_cases h : q.1 ∈ s <;> simp [h]),
    Measure.sum_apply _ hs]
  exact tsum_congr fun q ↦ by
    by_cases hqs : q.1 ∈ s <;> simp [hqs, h1 q, Measure.dirac_apply' _ hs]

/-- Expresses `pFENN` as an integral of the radial exclusion kernel `radialPhi`. -/
lemma pFENN_eq_lintegral_radialPhi (d : ℕ) (Fmeas : Measure ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    pFENN d Fmeas y = ∫⁻ h in Set.Ioi (0 : ℝ), radialPhi d Fmeas h ‖y‖ ∂Fmeas := by
  rw [pFENN_def]; rfl

private def closedBallVolG (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
  fun q ↦ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
    Metric.laguerreCell q.2.support q.1)

private lemma measurable_closedBallVolG (d : ℕ) : Measurable (closedBallVolG d) := by
  have heq : closedBallVolG d = fun q ↦
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ({t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
        t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1}).indicator (fun _ ↦ 1) (q.2, q.1, y)
        ∂(volume.restrict (Metric.closedBall 0 1)) := by
    ext1 q; dsimp only [closedBallVolG]
    have hCm := Metric.measurableSet_laguerreCell q.2.support q.1
    rw [Set.inter_comm, ← Measure.restrict_apply hCm, ← lintegral_indicator_one hCm]; rfl
  rw [heq]
  have hm : MeasurableSet {a : ((EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) |
      (a.1.2, a.1.1, a.2) ∈ {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
        t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1}} :=
    (measurableSet_mem_laguerreCell_support d).preimage
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  exact (measurable_one.indicator hm).lintegral_prod_right'

/-- Canonical Poisson random measure instance for `((volume : Measure _).prod Fmeas).poissonLaw`.
-/
lemma isPoissonRandomMeasure_volume_prod_poissonLaw (d : ℕ) (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] :
    TauCeti.Probability.IsPoissonRandomMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw id
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) := by
  have := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _

private lemma pFENN_lhs_closedBall {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) :
    ∫⁻ μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ),
      (∫⁻ p, closedBallVolG d (p, μ) ∂μ)
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hN₀ := isPoissonRandomMeasure_volume_prod_poissonLaw d Fmeas
  have : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw :=
    hN₀.isProbabilityMeasure
  have hae : ∀ᵐ μ ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw,
      (∫⁻ p, closedBallVolG d (p, μ) ∂μ) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    filter_upwards [ae_simple_support_and_fst_injective hF0 hN₀,
      ae_ae_unique_laguerre_minimizer hF0 hFpos hN₀]
      with μ ⟨hInt, hLF, _, hSimple, _⟩ hUniq
    dsimp only [id_eq] at hInt hLF hSimple hUniq
    have : IsLocallyFiniteMeasure μ := hLF
    have hcount := countable_support_of_isLocallyFinite_isIntegerValued μ hInt
    have : Countable μ.support := hcount
    have hmeas_gμ : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ closedBallVolG d (p, μ) :=
      (measurable_closedBallVolG d).comp (measurable_id.prodMk measurable_const)
    nth_rw 1 [measure_eq_sum_dirac_of_isSimple_isIntegerValued μ hInt hSimple hcount]
    rw [lintegral_sum_measure]
    have hterm (q : μ.support) : ∫⁻ p, closedBallVolG d (p, μ) ∂(Measure.dirac q.1) =
        ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          (Metric.laguerreCell μ.support q.1).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y := by
      have hCm := Metric.measurableSet_laguerreCell μ.support q.1
      rw [lintegral_dirac' _ hmeas_gμ]; dsimp only [closedBallVolG]
      rw [Set.inter_comm, ← Measure.restrict_apply hCm, ← lintegral_indicator_one hCm]
    simp_rw [hterm]
    rw [← lintegral_tsum fun q : μ.support ↦
      (measurable_one.indicator (Metric.measurableSet_laguerreCell μ.support q.1)).aemeasurable]
    have hae_sum :
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑' q : μ.support,
          (Metric.laguerreCell μ.support q.1).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) y) =ᵐ[
          volume.restrict (Metric.closedBall 0 1)] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [ae_restrict_of_ae hUniq] with y ⟨p, ⟨hp_supp, hp_mem⟩, hp_uniq⟩
      rw [tsum_eq_single ⟨p, hp_supp⟩ fun q hq ↦ by
        rw [indicator_of_notMem]; exact fun hqm ↦ hq (Subtype.ext (hp_uniq q.1 ⟨q.2, hqm⟩)),
        indicator_of_mem hp_mem]; rfl
    rw [lintegral_congr_ae hae_sum, lintegral_one, Measure.restrict_apply_univ]
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

private lemma pFENN_inner_add_dirac {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ∫⁻ μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ),
      closedBallVolG d (p, μ + Measure.dirac p)
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw =
      ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        radialPhi d Fmeas p.2 ‖y - p.1‖ := by
  have hN₀ := isPoissonRandomMeasure_volume_prod_poissonLaw d Fmeas
  have : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw :=
    hN₀.isProbabilityMeasure
  have heq (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
      closedBallVolG d (p, μ + Measure.dirac p) =
        ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          ({q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
            q.2 ∈ Metric.laguerreCell q.1.support p}).indicator
              (1 : Measure (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
              (μ, y) := by
    dsimp only [closedBallVolG]
    have hCm := Metric.measurableSet_laguerreCell μ.support p
    rw [laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self,
      Set.inter_comm, ← Measure.restrict_apply hCm, ← lintegral_indicator_one hCm]; rfl
  simp_rw [heq]
  have hm_set := measurableSet_mem_laguerreCell_support_pair p
  rw [lintegral_lintegral_swap (f := fun μ y ↦ ({q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
      EuclideanSpace ℝ (Fin d) | q.2 ∈ Metric.laguerreCell q.1.support p}).indicator
      (1 : Measure (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (μ, y))
    (measurable_one.indicator hm_set).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_
  change ∫⁻ μ, ((fun μ ↦ (μ, y)) ⁻¹' {q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
    EuclideanSpace ℝ (Fin d) | q.2 ∈ Metric.laguerreCell q.1.support p}).indicator
    (1 : Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞) μ
    ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw = _
  rw [lintegral_indicator_one (hm_set.preimage measurable_prodMk_right)]
  dsimp only [radialPhi, kernInt]
  have hincl := ennreal_point_inclusion_probability hF0 hN₀ p.1 (y - p.1) p.2
  simp only [add_sub_cancel, id_eq] at hincl
  exact hincl

/-- Unconditional normalization `∫⁻ y, pFENN d Fmeas y = 1` (`main.tex:236–241`). -/
theorem integral_pFENN_eq_one {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), pFENN d Fmeas y = 1 := by
  have := isFiniteMeasureOnCompacts_volume_prod (d := d) Fmeas
  have hN₀ := isPoissonRandomMeasure_volume_prod_poissonLaw d Fmeas
  have : IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw :=
    hN₀.isProbabilityMeasure
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hPhi_m : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      EuclideanSpace ℝ (Fin d) ↦ radialPhi d Fmeas q.1.2 ‖q.2 - q.1.1‖ :=
    measurable_radialPhi_of d Fmeas measurable_fst.snd
      (measurable_norm.comp (measurable_snd.sub measurable_fst.fst))
  have hPhi_u : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ radialPhi d Fmeas q.1 ‖q.2‖ :=
    measurable_radialPhi_of d Fmeas measurable_fst (measurable_norm.comp measurable_snd)
  have hm1 : Measurable fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫⁻ y in B, radialPhi d Fmeas q.2 ‖y - q.1‖ :=
    hPhi_m.lintegral_prod_right' (ν := volume.restrict B)
  have hm2 (h : ℝ) : Measurable fun q : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ radialPhi d Fmeas h ‖q.2 - q.1‖ :=
    measurable_radialPhi_of d Fmeas measurable_const
      (measurable_norm.comp (measurable_snd.sub measurable_fst))
  have hrhs :
      ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ,
        (∫⁻ μ, closedBallVolG d (p, μ + Measure.dirac p)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas).poissonLaw)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) =
        volume B * ∫⁻ u : EuclideanSpace ℝ (Fin d), pFENN d Fmeas u := by
    have hadd (p : EuclideanSpace ℝ (Fin d) × ℝ) := pFENN_inner_add_dirac Fmeas hF0 p
    simp_rw [hadd]
    calc ∫⁻ p : EuclideanSpace ℝ (Fin d) × ℝ, (∫⁻ y in B, radialPhi d Fmeas p.2 ‖y - p.1‖)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas)
        = ∫⁻ h, ∫⁻ x, (∫⁻ y in B, radialPhi d Fmeas h ‖y - x‖) ∂volume ∂Fmeas := by
          rw [lintegral_prod _ hm1.aemeasurable, lintegral_lintegral_swap hm1.aemeasurable]
      _ = ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ x, (∫⁻ y in B, radialPhi d Fmeas h ‖y - x‖) ∂volume
          ∂Fmeas := by
          rw [← lintegral_add_compl _ measurableSet_Ioi,
            show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 by ext; simp,
            setLIntegral_measure_zero _ _ hF0, add_zero]
      _ = ∫⁻ h in Set.Ioi (0 : ℝ),
          volume B * (∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d Fmeas h ‖u‖ ∂volume) ∂Fmeas :=
          setLIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by
            have hsub (y : EuclideanSpace ℝ (Fin d)) :
                ∫⁻ x, radialPhi d Fmeas h ‖y - x‖ =
                  ∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d Fmeas h ‖u‖ :=
              lintegral_sub_left_eq_self (fun u ↦ radialPhi d Fmeas h ‖u‖) y
            rw [lintegral_lintegral_swap (hm2 h).aemeasurable]
            simp_rw [hsub, setLIntegral_const, mul_comm]
      _ = volume B * ∫⁻ u : EuclideanSpace ℝ (Fin d), pFENN d Fmeas u := by
          rw [lintegral_const_mul _ hPhi_u.lintegral_prod_right',
            lintegral_lintegral_swap hPhi_u.aemeasurable]
          congr 1; exact lintegral_congr fun u ↦ (pFENN_eq_lintegral_radialPhi d Fmeas u).symm
  have hmecke := hN₀.lintegral_mecke (measurable_closedBallVolG d)
  dsimp only [id_eq] at hmecke
  have hmul : volume B * 1 = volume B * ∫⁻ u : EuclideanSpace ℝ (Fin d), pFENN d Fmeas u := by
    conv_lhs => rw [mul_one, ← pFENN_lhs_closedBall Fmeas hF0 hFpos, hmecke, hrhs]
  have hB0 : volume B ≠ 0 := by
    rw [show B = Metric.closedBall 0 1 from rfl,
      volume_closedBall_eq_unitBallVol _ zero_le_one, one_pow, mul_one]
    exact ENNReal.ofReal_ne_zero_iff.mpr (unitBallVol_pos d)
  have hBtop : volume B ≠ ∞ := by
    rw [show B = Metric.closedBall 0 1 from rfl, volume_closedBall_eq_unitBallVol _ zero_le_one]
    exact ENNReal.ofReal_ne_top
  exact ((ENNReal.mul_right_inj hB0 hBtop).mp hmul).symm

/-- Real-valued normalization `∫ y, pF d Fmeas y = 1`. -/
theorem integral_pF_eq_one {d : ℕ} [NeZero d] (Fmeas : Measure ℝ)
    [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) :
    Integrable (pF d Fmeas) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin d), pF d Fmeas y = 1 := by
  have h1 := integral_pFENN_eq_one (d := d) Fmeas hF0 hFpos
  obtain ⟨_, hint, hid⟩ := ae_integrable_toReal_of_lintegral_lt_top (measurable_pFENN d Fmeas)
    (by rw [h1]; exact ENNReal.one_lt_top)
  simp only [← pF_def] at hint hid; rw [h1, ENNReal.toReal_one] at hid; exact ⟨hint, hid⟩

/-- Expresses `∫⁻ ω, volume (laguerreCell (N ω).support (x, h))` via `radialPhi`. -/
lemma lintegral_laguerreCell_eq_lintegral_radialPhi {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P =
      ∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d Fmeas h ‖u‖ := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hX : MeasurableSet {q : Ω × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ Metric.laguerreCell (N q.1).support (x, h)} :=
    (measurableSet_mem_laguerreCell_support_pair (x, h)).preimage
      ((hN.measurable.comp measurable_fst).prodMk measurable_snd)
  rw [show ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P =
      ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ^ 1 ∂P by simp only [pow_one]]
  rw [ennreal_robbins_moment (P := P) (fun ω ↦ Metric.laguerreCell (N ω).support (x, h)) hX 1]
  let e1 := MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin d))
  have hmp1 :
      MeasurePreserving e1 (volume : Measure (Fin 1 → EuclideanSpace ℝ (Fin d))) volume := by
    rw [volume_pi]; exact MeasureTheory.measurePreserving_funUnique (volume : Measure _) (Fin 1)
  have hc1 : (fun z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
      P {ω | ∀ i : Fin 1, z i ∈ Metric.laguerreCell (N ω).support (x, h)}) =
      fun z ↦ P {ω | e1 z ∈ Metric.laguerreCell (N ω).support (x, h)} := by
    ext z; congr 2; ext ω; simp [e1]
  rw [hc1, hmp1.lintegral_comp_emb e1.measurableEmbedding
    (fun y ↦ P {ω | y ∈ Metric.laguerreCell (N ω).support (x, h)}),
    ← (measurePreserving_add_left
      (volume : Measure (EuclideanSpace ℝ (Fin d))) x).lintegral_comp_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding]
  exact lintegral_congr fun u ↦ ennreal_point_inclusion_probability hF0 hN x u h

/-- Expected cell volume identity `(4)` (`main.tex:240`). -/
theorem mean_cell_volume1 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] (hF0 : Fmeas (Set.Iic 0) = 0)
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P ∂Fmeas = 1 ∧
      IntegrableOn (fun h ↦ ∫ ω, cellVol (N ω) (x, h) ∂P) (Set.Ioi (0 : ℝ)) Fmeas ∧
      ∫ h in Set.Ioi (0 : ℝ), ∫ ω, cellVol (N ω) (x, h) ∂P ∂Fmeas = 1 := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let G : ℝ → ℝ≥0∞ := fun h ↦ ∫⁻ ω, volume (Metric.laguerreCell (N ω).support (x, h)) ∂P
  have hinner_eq (h : ℝ) : G h = ∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d Fmeas h ‖u‖ :=
    lintegral_laguerreCell_eq_lintegral_radialPhi hF0 hN x h
  have hPhi_m : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ radialPhi d Fmeas q.1 ‖q.2‖ :=
    measurable_radialPhi_of d Fmeas measurable_fst (measurable_norm.comp measurable_snd)
  have henn : ∫⁻ h in Set.Ioi (0 : ℝ), G h ∂Fmeas = 1 := by
    simp_rw [hinner_eq]; rw [lintegral_lintegral_swap hPhi_m.aemeasurable]
    calc ∫⁻ u : EuclideanSpace ℝ (Fin d), ∫⁻ h in Set.Ioi (0 : ℝ), radialPhi d Fmeas h ‖u‖ ∂Fmeas
        = ∫⁻ u : EuclideanSpace ℝ (Fin d), pFENN d Fmeas u :=
          lintegral_congr fun u ↦ (pFENN_eq_lintegral_radialPhi d Fmeas u).symm
      _ = 1 := integral_pFENN_eq_one Fmeas hF0 hFpos
  have hG_m : Measurable G := by
    rw [show G = fun h ↦ ∫⁻ u : EuclideanSpace ℝ (Fin d), radialPhi d Fmeas h ‖u‖ from
      funext hinner_eq]
    exact hPhi_m.lintegral_prod_right'
  obtain ⟨_, hintG, hidG⟩ := ae_integrable_toReal_of_lintegral_lt_top hG_m
    (by rw [henn]; exact ENNReal.one_lt_top)
  rw [henn, ENNReal.toReal_one] at hidG
  have hae_eq : (fun h : ℝ ↦ ∫ ω, cellVol (N ω) (x, h) ∂P) =ᵐ[Fmeas.restrict (Set.Ioi 0)]
      fun h ↦ (G h).toReal := by
    filter_upwards [ae_lt_top hG_m (by rw [henn]; exact ENNReal.one_ne_top)] with h hh
    have hm_ω : Measurable fun ω ↦ volume (Metric.laguerreCell (N ω).support (x, h)) :=
      (measurable_volume_laguerreCell_support d).comp (hN.measurable.prodMk measurable_const)
    obtain ⟨_, _, hω_eq⟩ := ae_integrable_toReal_of_lintegral_lt_top hm_ω hh
    simpa only [cellVol_def, Measure.real] using hω_eq
  exact ⟨henn, hintG.congr hae_eq.symm, (integral_congr_ae hae_eq).trans hidG⟩

end ExclusionAndRobbins

end Papers.arxiv_2606_02065
end
