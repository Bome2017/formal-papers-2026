module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import Papers.arxiv_2606_28940.RoadProcess
public import TauCeti.MeasureTheory.Measure.ProductKernel

import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# MPLP-PPP Global Cox Process Realization and Uniform-Mark Thinning

This module constructs the genuine global stochastic realization of the MPLP-PPP vehicular Cox
process (Definition 2 of `arXiv:2606.28940v1`) on $\mathbb{R}^2$ and proves permanence under
location-dependent $p$-thinning (used in Section III for line-of-sight detectable vehicles):

1. **MPLP directing random intensity measures**: `mplpHorizIntensity`, `mplpVertIntensity`, and
   `mplpVehicleIntensity`, with measurability, set-evaluation, Lebesgue integral formulas, and
   bounded-box finiteness.
2. **Global countable-partition Poisson kernel**: `poissonPartitionKernel` built from
   `Measure.infinitePi` and `Measure.sum`, together with its Laplace functional and the global
   `ProbabilityTheory.IsCoxProcess` theorem `isCoxProcess_compProd_poissonPartitionKernel`.
3. **Uniform-mark thinning coupling**: `addUniformMark` and `exists_mplp_cox_vehicleProcess`,
   jointly inhabiting independent MPLP roads $(\Phi_{\mathrm{h}}, \Phi_{\mathrm{v}})$, the
   vehicular Cox process $\Psi$, and its $p$-thinned Cox subprocess $\Psi_{\mathrm{th}} \le \Psi$.

## Main declarations

- `Papers.arxiv_2606_28940.mplpHorizIntensity`, `Papers.arxiv_2606_28940.mplpVertIntensity`,
  `Papers.arxiv_2606_28940.mplpVehicleIntensity`:
  random directing intensities of the MPLP-PPP vehicular process.
- `Papers.arxiv_2606_28940.planePartition`,
  `Papers.arxiv_2606_28940.poissonPartitionKernel`,
  `Papers.arxiv_2606_28940.isCoxProcess_compProd_poissonPartitionKernel`:
  countable-partition Poisson sampling Markov kernel and global Cox realization.
- `Papers.arxiv_2606_28940.addUniformMark`,
  `Papers.arxiv_2606_28940.exists_mplp_cox_vehicleProcess`:
  canonical joint inhabitation of Definition 1 (MPLP), Definition 2 (MPLP-PPP Cox process), and
  location-dependent $p$-thinning on $\mathbb{R}^2$.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section I, lines 298–320 (Definition 2: MPLP-PPP) and Section III, line 1864 (LoS thinning).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### MPLP directing intensity measures on $\mathbb{R}^2$ -/

/-- Random directing intensity measure on $\mathbb{R}^2$ along horizontal roads $\xi_{\mathrm{h}}$
with 1D vehicular density $\lambda$. -/
def mplpHorizIntensity (lamV : ℝ≥0) (ξh : Measure ℝ) : Measure (ℝ × ℝ) :=
  ξh.bind fun ρ ↦ ((lamV : ℝ≥0∞) • (volume : Measure ℝ)).map (horizEmbed ρ)

/-- Defining equation for `mplpHorizIntensity`. -/
theorem mplpHorizIntensity_def (lamV : ℝ≥0) (ξh : Measure ℝ) :
    mplpHorizIntensity lamV ξh =
      ξh.bind fun ρ ↦ ((lamV : ℝ≥0∞) • (volume : Measure ℝ)).map (horizEmbed ρ) := (rfl)

/-- Random directing intensity measure on $\mathbb{R}^2$ along vertical roads $\xi_{\mathrm{v}}$
with 1D vehicular density $\lambda$. -/
def mplpVertIntensity (lamV : ℝ≥0) (ξv : Measure ℝ) : Measure (ℝ × ℝ) :=
  ξv.bind fun ρ ↦ ((lamV : ℝ≥0∞) • (volume : Measure ℝ)).map (vertEmbed ρ)

/-- Defining equation for `mplpVertIntensity`. -/
theorem mplpVertIntensity_def (lamV : ℝ≥0) (ξv : Measure ℝ) :
    mplpVertIntensity lamV ξv =
      ξv.bind fun ρ ↦ ((lamV : ℝ≥0∞) • (volume : Measure ℝ)).map (vertEmbed ρ) := (rfl)

/-- Combined directing random intensity $\Lambda_{\mathrm{MPLP}}(\xi_{\mathrm{h}},
\xi_{\mathrm{v}}) = \Lambda_{\mathrm{h}}(\xi_{\mathrm{h}}) +
\Lambda_{\mathrm{v}}(\xi_{\mathrm{v}})$ of the MPLP-PPP Cox process on $\mathbb{R}^2$. -/
def mplpVehicleIntensity (lamV : ℝ≥0) (ξh ξv : Measure ℝ) : Measure (ℝ × ℝ) :=
  mplpHorizIntensity lamV ξh + mplpVertIntensity lamV ξv

/-- Defining equation for `mplpVehicleIntensity`. -/
theorem mplpVehicleIntensity_def (lamV : ℝ≥0) (ξh ξv : Measure ℝ) :
    mplpVehicleIntensity lamV ξh ξv =
      mplpHorizIntensity lamV ξh + mplpVertIntensity lamV ξv := (rfl)

private lemma measurable_horizLineMeasure (lamV : ℝ≥0) :
    Measurable fun ρ : ℝ ↦ ((lamV : ℝ≥0∞) • (volume : Measure ℝ)).map (horizEmbed ρ) := by
  have : SigmaFinite ((lamV : ℝ≥0∞) • (volume : Measure ℝ)) :=
    sigmaFinite_nnreal_smul_volume lamV
  have heq : Function.uncurry horizEmbed = fun p : ℝ × ℝ ↦ (p.2, p.1) := by
    ext ⟨ρ, x⟩ <;> simp [horizEmbed_def]
  exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
    (heq ▸ measurable_snd.prodMk measurable_fst)

private lemma measurable_vertLineMeasure (lamV : ℝ≥0) :
    Measurable fun ρ : ℝ ↦ ((lamV : ℝ≥0∞) • (volume : Measure ℝ)).map (vertEmbed ρ) := by
  have : SigmaFinite ((lamV : ℝ≥0∞) • (volume : Measure ℝ)) :=
    sigmaFinite_nnreal_smul_volume lamV
  have heq : Function.uncurry vertEmbed = fun p : ℝ × ℝ ↦ (p.1, p.2) := by
    ext ⟨ρ, y⟩ <;> simp [vertEmbed_def]
  exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
    (heq ▸ measurable_fst.prodMk measurable_snd)

/-- Measurability of `mplpHorizIntensity lamV` as a map `Measure ℝ → Measure (ℝ × ℝ)`. -/
@[fun_prop]
theorem measurable_mplpHorizIntensity (lamV : ℝ≥0) : Measurable (mplpHorizIntensity lamV) :=
  Measure.measurable_bind' (measurable_horizLineMeasure lamV)

/-- Measurability of `mplpVertIntensity lamV` as a map `Measure ℝ → Measure (ℝ × ℝ)`. -/
@[fun_prop]
theorem measurable_mplpVertIntensity (lamV : ℝ≥0) : Measurable (mplpVertIntensity lamV) :=
  Measure.measurable_bind' (measurable_vertLineMeasure lamV)

/-- Evaluation of `mplpHorizIntensity` on any measurable planar set $S \subseteq \mathbb{R}^2$. -/
theorem mplpHorizIntensity_apply (lamV : ℝ≥0) (ξh : Measure ℝ) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    mplpHorizIntensity lamV ξh S = ∫⁻ ρ, (lamV : ℝ≥0∞) * volume {x : ℝ | (x, ρ) ∈ S} ∂ξh := by
  rw [mplpHorizIntensity_def,
    Measure.bind_apply hS (measurable_horizLineMeasure lamV).aemeasurable]
  refine lintegral_congr fun ρ ↦ ?_
  rw [Measure.map_apply (measurable_horizEmbed ρ) hS, smul_apply, smul_eq_mul]
  have hpre : horizEmbed ρ ⁻¹' S = {x : ℝ | (x, ρ) ∈ S} := by
    ext x; simp [horizEmbed_def]
  rw [hpre]

/-- Evaluation of `mplpVertIntensity` on any measurable planar set $S \subseteq \mathbb{R}^2$. -/
theorem mplpVertIntensity_apply (lamV : ℝ≥0) (ξv : Measure ℝ) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    mplpVertIntensity lamV ξv S = ∫⁻ ρ, (lamV : ℝ≥0∞) * volume {y : ℝ | (ρ, y) ∈ S} ∂ξv := by
  rw [mplpVertIntensity_def,
    Measure.bind_apply hS (measurable_vertLineMeasure lamV).aemeasurable]
  refine lintegral_congr fun ρ ↦ ?_
  rw [Measure.map_apply (measurable_vertEmbed ρ) hS, smul_apply, smul_eq_mul]
  have hpre : vertEmbed ρ ⁻¹' S = {y : ℝ | (ρ, y) ∈ S} := by
    ext y; simp [vertEmbed_def]
  rw [hpre]

/-- Lebesgue integral formula for `mplpHorizIntensity`. -/
theorem lintegral_mplpHorizIntensity (lamV : ℝ≥0) (ξh : Measure ℝ) {f : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p ∂mplpHorizIntensity lamV ξh =
      ∫⁻ ρ, ∫⁻ x, (lamV : ℝ≥0∞) * f (x, ρ) ∂volume ∂ξh := by
  rw [mplpHorizIntensity_def,
    Measure.lintegral_bind (measurable_horizLineMeasure lamV).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun ρ ↦ ?_
  rw [lintegral_map hf (measurable_horizEmbed ρ), lintegral_smul_measure, smul_eq_mul]
  simp_rw [horizEmbed_def]
  exact (lintegral_const_mul _ (hf.comp (measurable_id.prodMk measurable_const))).symm

/-- Lebesgue integral formula for `mplpVertIntensity`. -/
theorem lintegral_mplpVertIntensity (lamV : ℝ≥0) (ξv : Measure ℝ) {f : ℝ × ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p ∂mplpVertIntensity lamV ξv =
      ∫⁻ ρ, ∫⁻ y, (lamV : ℝ≥0∞) * f (ρ, y) ∂volume ∂ξv := by
  rw [mplpVertIntensity_def,
    Measure.lintegral_bind (measurable_vertLineMeasure lamV).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun ρ ↦ ?_
  rw [lintegral_map hf (measurable_vertEmbed ρ), lintegral_smul_measure, smul_eq_mul]
  simp_rw [vertEmbed_def]
  exact (lintegral_const_mul _ (hf.comp (measurable_const.prodMk measurable_id))).symm

/-- Finiteness of `mplpHorizIntensity` on bounded measurable subsets whenever the 1D road measure
is finite on bounded intervals. -/
theorem mplpHorizIntensity_lt_top_of_subset_box {lamV : ℝ≥0} {ξh : Measure ℝ} {S : Set (ℝ × ℝ)}
    {R : ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc (-R) R ×ˢ Icc (-R) R)
    (hξ : ξh (Icc (-R) R) < ∞) :
    mplpHorizIntensity lamV ξh S < ∞ := by
  rw [mplpHorizIntensity_apply lamV ξh hS]
  have hle : (fun ρ : ℝ ↦ (lamV : ℝ≥0∞) * volume {x : ℝ | (x, ρ) ∈ S}) ≤
      (Icc (-R) R).indicator (fun _ ↦ (lamV : ℝ≥0∞) * ENNReal.ofReal (R - -R)) := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (-R) R
    · rw [indicator_of_mem hρ]
      dsimp only
      gcongr
      calc volume {x : ℝ | (x, ρ) ∈ S}
          ≤ volume (Icc (-R) R) := measure_mono fun x hx ↦ (hsub hx).1
        _ = ENNReal.ofReal (R - -R) := Real.volume_Icc
    · rw [indicator_of_notMem hρ]
      have hemp : {x : ℝ | (x, ρ) ∈ S} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx
        exact hρ (hsub hx).2
      simp [hemp]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hξ

/-- Finiteness of `mplpVertIntensity` on bounded measurable subsets whenever the 1D road measure is
finite on bounded intervals. -/
theorem mplpVertIntensity_lt_top_of_subset_box {lamV : ℝ≥0} {ξv : Measure ℝ} {S : Set (ℝ × ℝ)}
    {R : ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc (-R) R ×ˢ Icc (-R) R)
    (hξ : ξv (Icc (-R) R) < ∞) :
    mplpVertIntensity lamV ξv S < ∞ := by
  rw [mplpVertIntensity_apply lamV ξv hS]
  have hle : (fun ρ : ℝ ↦ (lamV : ℝ≥0∞) * volume {y : ℝ | (ρ, y) ∈ S}) ≤
      (Icc (-R) R).indicator (fun _ ↦ (lamV : ℝ≥0∞) * ENNReal.ofReal (R - -R)) := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (-R) R
    · rw [indicator_of_mem hρ]
      dsimp only
      gcongr
      calc volume {y : ℝ | (ρ, y) ∈ S}
          ≤ volume (Icc (-R) R) := measure_mono fun y hy ↦ (hsub hy).2
        _ = ENNReal.ofReal (R - -R) := Real.volume_Icc
    · rw [indicator_of_notMem hρ]
      have hemp : {y : ℝ | (ρ, y) ∈ S} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        exact hρ (hsub hy).1
      simp [hemp]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hξ

/-! ### Global countable-partition Poisson kernel and Cox $p$-thinning -/

/-- Canonical disjointed bounded box partition of $\mathbb{R}^2$. -/
def planePartition (n : ℕ) : Set (ℝ × ℝ) :=
  disjointed (fun k : ℕ ↦ Icc (-(k : ℝ)) k ×ˢ Icc (-(k : ℝ)) k) n

/-- Defining equation for `planePartition`. -/
theorem planePartition_def (n : ℕ) :
    planePartition n =
      disjointed (fun k : ℕ ↦ Icc (-(k : ℝ)) k ×ˢ Icc (-(k : ℝ)) k) n := (rfl)

/-- Measurability of each box in `planePartition`. -/
theorem measurableSet_planePartition (n : ℕ) : MeasurableSet (planePartition n) :=
  MeasurableSet.disjointed (fun _ ↦ measurableSet_Icc.prod measurableSet_Icc) n

/-- Pairwise disjointness of `planePartition`. -/
theorem pairwise_disjoint_planePartition : Pairwise (Disjoint on planePartition) :=
  disjoint_disjointed _

/-- Covering of $\mathbb{R}^2$ by `planePartition`. -/
theorem iUnion_planePartition : ⋃ n, planePartition n = univ := by
  simp_rw [planePartition_def]
  rw [iUnion_disjointed]
  refine eq_univ_iff_forall.mpr fun p ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (max |p.1| |p.2|)
  refine mem_iUnion.mpr ⟨n, ⟨?_, ?_⟩⟩
  · exact abs_le.mp ((le_max_left _ _).trans hn)
  · exact abs_le.mp ((le_max_right _ _).trans hn)

/-- Each piece of `planePartition` lies inside $[-n, n]^2$. -/
theorem planePartition_subset_box (n : ℕ) :
    planePartition n ⊆ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n :=
  disjointed_subset _ n

private def partitionPieceProb {X : Type*} [MeasurableSpace X] (B : ℕ → Set X) (n : ℕ)
    (μ : Measure X) : ProbabilityMeasure (Measure X) :=
  ⟨(μ.restrict (B n)).finitePoissonLawOf, inferInstance⟩

/-- **Global countable-partition Poisson sampling kernel:** for any countable measurable partition
`B : ℕ → Set X`, independently samples `finitePoissonLawOf (μ.restrict (B n))` on each piece and
superposes via `Measure.sum`, producing a global Markov kernel even when `μ univ = ∞`. -/
def poissonPartitionKernel {X : Type*} [MeasurableSpace X] (B : ℕ → Set X)
    (hB : ∀ n, MeasurableSet (B n)) : Kernel (Measure X) (Measure X) where
  toFun μ :=
    (Measure.infinitePi fun n ↦ (partitionPieceProb B n μ : Measure (Measure X))).map Measure.sum
  measurable' := by
    have hpiece (n : ℕ) : Measurable (partitionPieceProb B n) :=
      (Measure.measurable_finitePoissonLawOf.comp
        (Measure.measurable_restrict_const (hB n))).subtype_mk
    have hall : Measurable (fun μ n ↦ partitionPieceProb B n μ) := measurable_pi_iff.mpr hpiece
    exact (Measure.measurable_map Measure.sum Measure.measurable_sum).comp
      (TauCeti.MeasureTheory.measurable_infinitePi.comp hall)

/-- Defining equation for `poissonPartitionKernel`. -/
theorem poissonPartitionKernel_apply {X : Type*} [MeasurableSpace X] (B : ℕ → Set X)
    (hB : ∀ n, MeasurableSet (B n)) (μ : Measure X) :
    poissonPartitionKernel B hB μ =
      (Measure.infinitePi fun n ↦ (μ.restrict (B n)).finitePoissonLawOf).map Measure.sum :=
  (rfl)

/-- `poissonPartitionKernel` is a Markov kernel. -/
instance instIsMarkovKernelPoissonPartitionKernel {X : Type*} [MeasurableSpace X]
    (B : ℕ → Set X) (hB : ∀ n, MeasurableSet (B n)) :
    IsMarkovKernel (poissonPartitionKernel B hB) :=
  ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff Measure.measurable_sum.aemeasurable).mpr
    inferInstance⟩

private lemma sum_restrict_of_partition {X : Type*} [MeasurableSpace X] {B : ℕ → Set X}
    (hBm : ∀ n, MeasurableSet (B n)) (hBd : Pairwise (Disjoint on B))
    (hBc : ⋃ n, B n = univ) (μ : Measure X) :
    Measure.sum (fun n ↦ μ.restrict (B n)) = μ := by
  ext s hs
  rw [Measure.sum_apply _ hs]
  simp_rw [Measure.restrict_apply hs]
  have hseq : s = ⋃ n, s ∩ B n := by
    rw [← inter_iUnion, hBc, inter_univ]
  conv_rhs => rw [hseq]
  rw [measure_iUnion (fun i j hij ↦ (hBd hij).mono inter_subset_right inter_subset_right)
    fun n ↦ hs.inter (hBm n)]

/-- Laplace functional of `poissonPartitionKernel B hB μ` whenever `μ (B n) < ∞` for all `n`. -/
theorem laplaceFunctional_poissonPartitionKernel_eq {X : Type*} [MeasurableSpace X]
    {B : ℕ → Set X} (hBm : ∀ n, MeasurableSet (B n)) (hBd : Pairwise (Disjoint on B))
    (hBc : ⋃ n, B n = univ) {μ : Measure X} (hfin : ∀ n, μ (B n) < ∞)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (poissonPartitionKernel B hBm μ).laplaceFunctional id f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ) : ℝ≥0∞) := by
  let P₀ : Measure (ℕ → Measure X) :=
    Measure.infinitePi fun n ↦ (μ.restrict (B n)).finitePoissonLawOf
  have hL (n : ℕ) :
      P₀.laplaceFunctional (fun ξ ↦ ξ n) f =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂(μ.restrict (B n))) :
          ℝ≥0∞) := by
    have : IsFiniteMeasure (μ.restrict (B n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin n⟩
    have hm : Measurable fun ξ : Measure X ↦ (ENNReal.expNeg (∫⁻ x, f x ∂ξ) : ℝ≥0∞) :=
      Measure.measurable_expNeg_lintegral measurable_id hf
    calc P₀.laplaceFunctional (fun ξ ↦ ξ n) f
        = (μ.restrict (B n)).finitePoissonLawOf.laplaceFunctional id f := by
          simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
            (measurePreserving_eval_infinitePi
              (fun k ↦ (μ.restrict (B k)).finitePoissonLawOf) n).lintegral_comp hm
      _ = _ := Measure.laplaceFunctional_finitePoissonLawOf (μ.restrict (B n)) hf
  have hind : ProbabilityTheory.iIndepFun (fun n (ξ : ℕ → Measure X) ↦ ξ n) P₀ :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hsum := hind.laplaceFunctional_sum_eq_expNeg (fun n ↦ measurable_pi_apply n) hf hL
  rw [sum_restrict_of_partition hBm hBd hBc μ] at hsum
  rw [poissonPartitionKernel_apply, Measure.laplaceFunctional_map _ Measure.measurable_sum
    measurable_id hf]
  exact hsum

/-- **Global Markov-kernel Cox realization:** if `Λ : Ω → Measure X` is measurable and almost
surely finite on every partition piece `B n`, then sampling via `poissonPartitionKernel B hB`
yields a genuine global `ProbabilityTheory.IsCoxProcess` on all of `X`. -/
theorem isCoxProcess_compProd_poissonPartitionKernel {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → Set X} (hBm : ∀ n, MeasurableSet (B n)) (hBd : Pairwise (Disjoint on B))
    (hBc : ⋃ n, B n = univ) {Λ : Ω → Measure X} (hΛ : Measurable Λ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, Λ ω (B n) < ∞) :
    IsCoxProcess (P.compProd ((poissonPartitionKernel B hBm).comap Λ hΛ))
      Prod.snd (Λ ∘ Prod.fst) := by
  refine isCoxProcess_iff.mpr ⟨inferInstance, measurable_snd, hΛ.comp measurable_fst, ?_⟩
  intro h hh f hf
  have hmL : Measurable fun p : Ω × Measure X ↦
      h (Λ p.1) * (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) := by fun_prop
  have hmR : Measurable fun p : Ω × Measure X ↦
      h (Λ p.1) * (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ p.1) : ℝ≥0∞) := by
    fun_prop
  dsimp only [Function.comp_apply]
  rw [Measure.lintegral_compProd hmL, Measure.lintegral_compProd hmR]
  refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  have hlap := laplaceFunctional_poissonPartitionKernel_eq hBm hBd hBc hω hf
  rw [Measure.laplaceFunctional_def] at hlap
  simp only [id_eq] at hlap
  dsimp only
  rw [lintegral_const_mul _ (Measure.measurable_expNeg_lintegral (N := fun ξ ↦ ξ)
    measurable_id hf), Kernel.comap_apply, hlap, lintegral_const, measure_univ, mul_one]

/-- Attach an independent uniform $[0, 1]$-mark to every spatial point of a measure `μ` without
requiring `[SFinite μ]`. -/
def addUniformMark {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure (X × Icc (0 : ℝ) 1) :=
  μ.bind fun x ↦ (volume : Measure (Icc (0 : ℝ) 1)).map fun u ↦ (x, u)

/-- Defining equation for `addUniformMark`. -/
theorem addUniformMark_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    addUniformMark μ =
      μ.bind fun x ↦ (volume : Measure (Icc (0 : ℝ) 1)).map fun u ↦ (x, u) := (rfl)

private lemma measurable_mkUniformMark {X : Type*} [MeasurableSpace X] :
    Measurable fun x : X ↦ (volume : Measure (Icc (0 : ℝ) 1)).map fun u ↦ (x, u) :=
  TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry measurable_id

/-- Measurability of `addUniformMark`. -/
@[fun_prop]
theorem measurable_addUniformMark {X : Type*} [MeasurableSpace X] :
    Measurable (addUniformMark (X := X)) :=
  Measure.measurable_bind' measurable_mkUniformMark

/-- Mass of `A ×ˢ univ` under `addUniformMark μ` equals `μ A`. -/
theorem addUniformMark_prod_univ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) :
    addUniformMark μ (A ×ˢ (univ : Set (Icc (0 : ℝ) 1))) = μ A := by
  rw [addUniformMark_def, Measure.bind_apply (hA.prod MeasurableSet.univ)
    measurable_mkUniformMark.aemeasurable]
  have hcongr (x : X) :
      ((volume : Measure (Icc (0 : ℝ) 1)).map fun u ↦ (x, u)) (A ×ˢ univ) =
        A.indicator (fun _ ↦ 1) x := by
    have hm : Measurable fun u : Icc (0 : ℝ) 1 ↦ (x, u) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm (hA.prod MeasurableSet.univ)]
    by_cases hx : x ∈ A
    · have hpre : (fun u : Icc (0 : ℝ) 1 ↦ (x, u)) ⁻¹' (A ×ˢ univ) = univ := by
        ext u; simp [hx]
      rw [hpre, indicator_of_mem hx, measure_univ]
    · have hpre : (fun u : Icc (0 : ℝ) 1 ↦ (x, u)) ⁻¹' (A ×ˢ univ) = ∅ := by
        ext u; simp [hx]
      rw [hpre, indicator_of_notMem hx, measure_empty]
  simp_rw [hcongr, lintegral_indicator hA, lintegral_one]
  rw [Measure.restrict_apply_univ]

/-- Projecting `addUniformMark μ` to `X` recovers `μ`. -/
@[simp]
theorem map_fst_addUniformMark {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (addUniformMark μ).map Prod.fst = μ := by
  ext A hA
  have hpre : (Prod.fst : X × Icc (0 : ℝ) 1 → X) ⁻¹' A = A ×ˢ (univ : Set (Icc (0 : ℝ) 1)) := by
    ext ⟨x, u⟩; simp
  rw [Measure.map_apply measurable_fst hA, hpre, addUniformMark_prod_univ μ hA]

/-- Location-dependent $p$-thinning of `addUniformMark μ` yields
`μ.withDensity (ENNReal.ofReal ∘ p)`. -/
theorem map_fst_restrict_addUniformMark {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : X → ℝ} (hp : Measurable p) (hp1 : ∀ x, p x ≤ 1) :
    ((addUniformMark μ).restrict {q : X × Icc (0 : ℝ) 1 | (q.2 : ℝ) ≤ p q.1}).map Prod.fst =
      μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  let Aacc : Set (X × Icc (0 : ℝ) 1) := {q | (q.2 : ℝ) ≤ p q.1}
  have hAacc : MeasurableSet Aacc :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      (hp.comp measurable_fst)
  have hmap_vol : (volume : Measure (Icc (0 : ℝ) 1)).map Subtype.val =
      (volume : Measure ℝ).restrict (Icc 0 1) :=
    unitInterval.measurePreserving_coe.map_eq
  ext s hs
  have hpre_fst : (Prod.fst : X × Icc (0 : ℝ) 1 → X) ⁻¹' s =
      s ×ˢ (univ : Set (Icc (0 : ℝ) 1)) := by
    ext ⟨x, u⟩; simp
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    hpre_fst, addUniformMark_def,
    Measure.bind_apply ((hs.prod MeasurableSet.univ).inter hAacc)
      measurable_mkUniformMark.aemeasurable,
    withDensity_apply _ hs]
  have hcongr (x : X) :
      ((volume : Measure (Icc (0 : ℝ) 1)).map fun u ↦ (x, u)) (s ×ˢ univ ∩ Aacc) =
        s.indicator (fun z ↦ ENNReal.ofReal (p z)) x := by
    have hm : Measurable fun u : Icc (0 : ℝ) 1 ↦ (x, u) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hm ((hs.prod MeasurableSet.univ).inter hAacc)]
    by_cases hx : x ∈ s
    · have hpre : (fun u : Icc (0 : ℝ) 1 ↦ (x, u)) ⁻¹' (s ×ˢ univ ∩ Aacc) =
          Subtype.val ⁻¹' Iic (p x) := by
        ext u; simp [Aacc, hx]
      rw [hpre, ← Measure.map_apply measurable_subtype_coe measurableSet_Iic, hmap_vol,
        Measure.restrict_apply measurableSet_Iic]
      have hinter : Iic (p x) ∩ Icc (0 : ℝ) 1 = Icc 0 (p x) := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (hp1 x)⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero, indicator_of_mem hx]
    · have hpre : (fun u : Icc (0 : ℝ) 1 ↦ (x, u)) ⁻¹' (s ×ˢ univ ∩ Aacc) = ∅ := by
        ext u; simp [hx]
      rw [hpre, measure_empty, indicator_of_notMem hx]
  simp_rw [hcongr]
  rw [lintegral_indicator hs]

/-- Canonical stochastic inhabitation of the MPLP-PPP Cox process and location-dependent
$p$-thinning on $\mathbb{R}^2$: for any $\lambda_\ell, \lambda \ge 0$ and measurable retention
probability $p : \mathbb{R}^2 \to (-\infty, 1]$ (in particular $p : \mathbb{R}^2 \to [0, 1]$),
there exists a probability space $(\Omega, P)$ simultaneously supporting:
- independent MPLP road processes $\Phi_{\mathrm{h}}, \Phi_{\mathrm{v}}$,
- the global vehicular Cox process $\Psi$ on $\mathbb{R}^2$ directed by
  $\Lambda = \Lambda_{\mathrm{h}}(\Phi_{\mathrm{h}}) + \Lambda_{\mathrm{v}}(\Phi_{\mathrm{v}})$,
- the $p$-thinned Cox process $\Psi_{\mathrm{th}} \le \Psi$ directed by
  $\Lambda.\mathrm{withDensity}(\mathrm{ENNReal.ofReal} \circ p)$. -/
theorem exists_mplp_cox_vehicleProcess (lamL lamV : ℝ≥0) {p : ℝ × ℝ → ℝ}
    (hp : Measurable p) (hp1 : ∀ z, p z ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φh Φv : Ω → Measure ℝ) (Ψ Ψth : Ω → Measure (ℝ × ℝ)),
      IsProbabilityMeasure P ∧ IndepFun Φh Φv P ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φh ((lamL : ℝ≥0∞) • volume) ∧
        TauCeti.Probability.IsPoissonRandomMeasure P Φv ((lamL : ℝ≥0∞) • volume) ∧
        IsCoxProcess P Ψ (fun ω ↦ mplpVehicleIntensity lamV (Φh ω) (Φv ω)) ∧
        IsCoxProcess P Ψth
          (fun ω ↦ (mplpVehicleIntensity lamV (Φh ω) (Φv ω)).withDensity
            (fun z ↦ ENNReal.ofReal (p z))) ∧
        (∀ ω A, Ψth ω A ≤ Ψ ω A) := by
  obtain ⟨Ω₀, mΩ₀, P₀, Φh₀, Φv₀, hP₀, hind₀, hΦh₀, hΦv₀⟩ := exists_mplp_roadProcess lamL
  let Λ₀ : Ω₀ → Measure (ℝ × ℝ) := fun ω ↦ mplpVehicleIntensity lamV (Φh₀ ω) (Φv₀ ω)
  have hΛ₀ : Measurable Λ₀ :=
    (measurable_mplpHorizIntensity lamV).comp hΦh₀.measurable |>.add
      ((measurable_mplpVertIntensity lamV).comp hΦv₀.measurable)
  let B : ℕ → Set ((ℝ × ℝ) × Icc (0 : ℝ) 1) := fun n ↦ planePartition n ×ˢ univ
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦
    (measurableSet_planePartition n).prod MeasurableSet.univ
  have hBd : Pairwise (Disjoint on B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨z, _⟩ ⟨hz1, _⟩ ⟨hz2, _⟩
    exact Set.disjoint_left.mp (pairwise_disjoint_planePartition hij) hz1 hz2
  have hBc : ⋃ n, B n = univ := by
    rw [← iUnion_prod_const, iUnion_planePartition, univ_prod_univ]
  let Λm : Ω₀ → Measure ((ℝ × ℝ) × Icc (0 : ℝ) 1) := fun ω ↦ addUniformMark (Λ₀ ω)
  have hΛm : Measurable Λm := measurable_addUniformMark.comp hΛ₀
  have hfin : ∀ᵐ ω ∂P₀, ∀ n, Λm ω (B n) < ∞ := by
    have hae_h : ∀ n : ℕ, ∀ᵐ ω ∂P₀, Φh₀ ω (Icc (-(n : ℝ)) n) < ∞ := fun n ↦
      hΦh₀.ae_lt_top measurableSet_Icc
        (by rw [smul_apply, smul_eq_mul, Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    have hae_v : ∀ n : ℕ, ∀ᵐ ω ∂P₀, Φv₀ ω (Icc (-(n : ℝ)) n) < ∞ := fun n ↦
      hΦv₀.ae_lt_top measurableSet_Icc
        (by rw [smul_apply, smul_eq_mul, Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
    filter_upwards [ae_all_iff.mpr hae_h, ae_all_iff.mpr hae_v] with ω hωh hωv n
    rw [show Λm ω (B n) = Λ₀ ω (planePartition n) from
      addUniformMark_prod_univ (Λ₀ ω) (measurableSet_planePartition n)]
    rw [show Λ₀ ω (planePartition n) = mplpHorizIntensity lamV (Φh₀ ω) (planePartition n) +
        mplpVertIntensity lamV (Φv₀ ω) (planePartition n) from rfl]
    exact ENNReal.add_lt_top.mpr
      ⟨mplpHorizIntensity_lt_top_of_subset_box (measurableSet_planePartition n)
        (planePartition_subset_box n) (hωh n),
       mplpVertIntensity_lt_top_of_subset_box (measurableSet_planePartition n)
        (planePartition_subset_box n) (hωv n)⟩
  let P : Measure (Ω₀ × Measure ((ℝ × ℝ) × Icc (0 : ℝ) 1)) :=
    P₀.compProd ((poissonPartitionKernel B hBm).comap Λm hΛm)
  have hCox_marked : IsCoxProcess P Prod.snd (Λm ∘ Prod.fst) :=
    isCoxProcess_compProd_poissonPartitionKernel hBm hBd hBc hΛm hfin
  let Aacc : Set ((ℝ × ℝ) × Icc (0 : ℝ) 1) := {q | (q.2 : ℝ) ≤ p q.1}
  have hAacc : MeasurableSet Aacc :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd) (hp.comp measurable_fst)
  have hCox_fst := hCox_marked.map measurable_fst
  have hCox_acc := (hCox_marked.restrict hAacc).map measurable_fst
  have hΛ_fst : (fun ω : Ω₀ × Measure ((ℝ × ℝ) × Icc (0 : ℝ) 1) ↦
        (Λm ω.1).map Prod.fst) = fun ω ↦ Λ₀ ω.1 := by
    ext ω A
    simp only [Λm, map_fst_addUniformMark]
  have hΛ_acc : (fun ω : Ω₀ × Measure ((ℝ × ℝ) × Icc (0 : ℝ) 1) ↦
        ((Λm ω.1).restrict Aacc).map Prod.fst) =
      fun ω ↦ (Λ₀ ω.1).withDensity (fun z ↦ ENNReal.ofReal (p z)) := by
    ext ω A
    simp only [Λm, Aacc, map_fst_restrict_addUniformMark (Λ₀ ω.1) hp hp1]
  dsimp only [Function.comp_apply] at hCox_fst hCox_acc
  rw [hΛ_fst] at hCox_fst
  rw [hΛ_acc] at hCox_acc
  have hfst_map : P.map Prod.fst = P₀ := by
    change P.fst = P₀
    exact Measure.fst_compProd P₀ ((poissonPartitionKernel B hBm).comap Λm hΛm)
  have h_id_pair : IdentDistrib (fun ω ↦ (Φh₀ ω, Φv₀ ω))
      (fun p : Ω₀ × Measure ((ℝ × ℝ) × Icc (0 : ℝ) 1) ↦ (Φh₀ p.1, Φv₀ p.1)) P₀ P := by
    refine ⟨(hΦh₀.measurable.prodMk hΦv₀.measurable).aemeasurable,
      ((hΦh₀.measurable.prodMk hΦv₀.measurable).comp measurable_fst).aemeasurable, ?_⟩
    have hcomp : (fun p : Ω₀ × Measure ((ℝ × ℝ) × Icc (0 : ℝ) 1) ↦ (Φh₀ p.1, Φv₀ p.1)) =
        (fun ω ↦ (Φh₀ ω, Φv₀ ω)) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (hΦh₀.measurable.prodMk hΦv₀.measurable) measurable_fst,
      hfst_map]
  have hind : IndepFun (Φh₀ ∘ Prod.fst) (Φv₀ ∘ Prod.fst) P :=
    ProbabilityTheory.indepFun_of_identDistrib_pair hind₀ h_id_pair
  have hΦh : TauCeti.Probability.IsPoissonRandomMeasure P (Φh₀ ∘ Prod.fst)
      ((lamL : ℝ≥0∞) • volume) :=
    hΦh₀.of_identDistrib (hΦh₀.measurable.comp measurable_fst)
      (h_id_pair.comp measurable_fst)
  have hΦv : TauCeti.Probability.IsPoissonRandomMeasure P (Φv₀ ∘ Prod.fst)
      ((lamL : ℝ≥0∞) • volume) :=
    hΦv₀.of_identDistrib (hΦv₀.measurable.comp measurable_fst)
      (h_id_pair.comp measurable_snd)
  refine ⟨Ω₀ × Measure ((ℝ × ℝ) × Icc (0 : ℝ) 1), inferInstance, P,
    Φh₀ ∘ Prod.fst, Φv₀ ∘ Prod.fst,
    fun ω ↦ ω.2.map Prod.fst, fun ω ↦ (ω.2.restrict Aacc).map Prod.fst,
    inferInstance, hind, hΦh, hΦv, hCox_fst, hCox_acc, fun ω A ↦ ?_⟩
  exact Measure.map_mono Measure.restrict_le_self measurable_fst A

end Papers.arxiv_2606_28940
