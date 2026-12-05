module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Papers.arxiv_2606_26065.BorelCantelliAssembly
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.DyadicSpaces
public import Papers.arxiv_2606_26065.FiniteShellRandom

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Papers.arxiv_2606_26065.SecondChaosClosure

/-!
# Generic Dyadic `L^p` Assembly, Cutoff Convergence, and Second-Chaos Closure

Constructs the `(p)`-independent strongly measurable assembled operator `assembledChaosOp` as
the `L²(Ω; 𝕏_T^σ →L[ℝ] 𝕐_T^{β,ζ})` limit of finite-shell
Volterra operators `finiteShellVolterraRandom`, proves `L^p` (`2 ≤ p`) norm bounds and Cauchyness
along arbitrary exhausting sequences `ℱ_m ↗ 𝔇`, proves
generic cutoff convergence (`\eqref{eq:Lp-conv}`), and establishes closure of scalar pairings in any
closed `L²`-submodule stable under blockwise Volterra integration.

## Main declarations

* `Papers.arxiv_2606_26065.tendsto_atTop_of_exhausting`: exhausting shell sequence criterion.
* `Papers.arxiv_2606_26065.assembledChaosOpLp`, `Papers.arxiv_2606_26065.assembledChaosOp`:
  canonical `(p)`-independent full-series Volterra operator.
* `Papers.arxiv_2606_26065.stronglyMeasurable_assembledChaosOp`,
  `Papers.arxiv_2606_26065.measurable_norm_assembledChaosOp`,
  `Papers.arxiv_2606_26065.assembledChaosOp_ae_eq_Lp`: measurability of the full operator and
  its operator norm.
* `Papers.arxiv_2606_26065.assembledChaosOp_Lp_properties`,
  `Papers.arxiv_2606_26065.tendsto_assembledChaosOp_cutoff`: generic `L^p` (`2 ≤ p`) assembly
  bounds, exhausting-sequence Cauchyness, and cutoff convergence (`\eqref{eq:Lp-op}`,
  `\eqref{eq:Lp-conv}`).
* `Papers.arxiv_2606_26065.mem_secondChaos_assembledChaosOp`: closed-submodule transfer for
  limiting scalar pairings `ω ↦ ⟪(ℬ^∘(ω) w)_M(t), g⟫`.

## Source correspondence

Supports Section 3.2 (`\label{lem:measurable-assembly}`,
`\eqref{eq:Lp-op}`, `\eqref{eq:Lp-conv}`) of `zgq123456.tex`
(`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_26065

private lemma subsetSobolevMajorant_toReal_mono' {d : ℕ} {adm : DyadicAdmissibility}
    {gEnv : ℕ → ℝ} {eps β ζ σ : ℝ}
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    {S₁ S₂ : Set (Triads adm)} (hS : S₁ ⊆ S₂) :
    (subsetSobolevMajorant d adm gEnv eps β σ S₁).toReal ≤
      (subsetSobolevMajorant d adm gEnv eps β σ S₂).toReal :=
  ENNReal.toReal_mono
    (((subsetSobolevMajorant_mono (d := d) (gEnv := gEnv) (eps := eps) (β := β) (σ := σ)
        (subset_univ S₂)).trans_eq (subsetSobolevMajorant_univ d adm gEnv eps β σ)).trans_lt
      (lt_of_le_of_lt le_self_add hMaj)).ne
    (subsetSobolevMajorant_mono hS)

private lemma subsetBesovMajorant_toReal_mono' {d : ℕ} {adm : DyadicAdmissibility}
    {gEnv : ℕ → ℝ} {eps β ζ σ : ℝ}
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    {S₁ S₂ : Set (Triads adm)} (hS : S₁ ⊆ S₂) :
    (subsetBesovMajorant d adm gEnv eps ζ σ S₁).toReal ≤
      (subsetBesovMajorant d adm gEnv eps ζ σ S₂).toReal :=
  ENNReal.toReal_mono
    (((subsetBesovMajorant_mono (d := d) (gEnv := gEnv) (eps := eps) (ζ := ζ) (σ := σ)
        (subset_univ S₂)).trans_eq (subsetBesovMajorant_univ d adm gEnv eps ζ σ)).trans_lt
      (lt_of_le_of_lt le_add_self hMaj)).ne
    (subsetBesovMajorant_mono hS)

private lemma dist_toLp_finiteShell_le_eLpNorm {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    {f g : Ω → DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ}
    (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    dist (hf.toLp f) (hg.toLp g) ≤
      (eLpNorm (fun ω ↦ ‖f ω - g ω‖) (ENNReal.ofReal p) P).toReal := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp⟩
  rw [Lp.dist_def]
  have hsub : (⇑(hf.toLp f) - ⇑(hg.toLp g)) =ᵐ[P] (f - g) := hf.coeFn_toLp.sub hg.coeFn_toLp
  rw [eLpNorm_congr_ae hsub]
  have heq : eLpNorm (f - g) (ENNReal.ofReal p) P =
      eLpNorm (fun ω ↦ ‖f ω - g ω‖) (ENNReal.ofReal p) P :=
    (eLpNorm_norm _ (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)).symm.trans
      (eLpNorm_congr_ae (Eventually.of_forall fun ω ↦ by simp [Pi.sub_apply]))
  rw [heq]

/-- `L^p` (`2 ≤ p`) membership of `finiteShellVolterraRandom` under uniform block bounds. -/
lemma finiteShellVolterraRandom_memLp_of_bd {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {p M₀ : ℝ} (hp : 2 ≤ p) (hM₀ : 0 ≤ M₀)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal p) P)
    (hB_bd : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal p) P).toReal ≤
        M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    (E : Finset (Triads adm)) :
    MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B)
      (ENNReal.ofReal p) P :=
  (eLpNorm_finiteShellVolterraRandom_subset_le hT adm gEnv eps hMaj E B hp hM₀
    hB_meas (fun tr _ ↦ hB_mem tr) (fun tr _ ↦ hB_bd tr)).1

private lemma cauchy_finiteShell_Lp {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {p M₀ : ℝ} (hp : 2 ≤ p) (hM₀ : 0 ≤ M₀)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal p) P)
    (hB_bd : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal p) P).toReal ≤
        M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    Cauchy (Filter.map (fun E : Finset (Triads adm) ↦
      (finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B hp hM₀ hB_meas
        hB_mem hB_bd E).toLp
        (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B)) atTop) := by
  classical
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
  let hmem := finiteShellVolterraRandom_memLp_of_bd (σ := σ) (β := β) (ζ := ζ)
    hT adm gEnv eps hMaj B hp hM₀ hB_meas hB_mem hB_bd
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun δ hδ ↦ ?_⟩
  obtain ⟨F₀, hF₀⟩ := exists_finset_tail_majorant_lt hT adm gEnv eps β ζ σ hMaj
    (div_pos hδ (by positivity : (0 : ℝ) < 2 * (M₀ + 1)))
  let S (E : Finset (Triads adm)) :
      Lp (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) (ENNReal.ofReal p) P :=
    (hmem E).toLp (finiteShellVolterraRandom hT E B)
  refine ⟨S '' {E : Finset (Triads adm) | F₀ ⊆ E},
    Filter.image_mem_map (Filter.eventually_ge_atTop F₀), ?_⟩
  rintro x ⟨E₁, hE₁, rfl⟩ y ⟨E₂, hE₂, rfl⟩
  have htail_bd : ∀ E : Finset (Triads adm), F₀ ⊆ E →
      dist (S E) (S F₀) < δ / 2 := fun E hFE ↦ by
    have hdiff_eq : (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω -
          finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F₀ B ω‖) =
        fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT (E \ F₀) B ω‖ := by
      ext1 ω; rw [finiteShellVolterraRandom_sdiff hT hFE B ω]
    have hcompl : ((E \ F₀ : Finset (Triads adm)) : Set (Triads adm)) ⊆
        (F₀ : Set (Triads adm))ᶜ := fun tr htr hF ↦ (Finset.mem_sdiff.mp htr).2 hF
    have hS := subsetSobolevMajorant_toReal_mono' hMaj hcompl
    have hB := subsetBesovMajorant_toReal_mono' hMaj hcompl
    have hbd := (eLpNorm_finiteShellVolterraRandom_subset_le (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj (E \ F₀) B hp hM₀ hB_meas (fun tr _ ↦ hB_mem tr)
      (fun tr _ ↦ hB_bd tr)).2
    calc dist (S E) (S F₀)
        ≤ (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω -
            finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F₀ B ω‖)
            (ENNReal.ofReal p) P).toReal :=
          dist_toLp_finiteShell_le_eLpNorm (by linarith) (hmem E) (hmem F₀)
      _ = (eLpNorm (fun ω ↦
            ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT (E \ F₀) B ω‖)
            (ENNReal.ofReal p) P).toReal := by rw [hdiff_eq]
      _ ≤ M₀ * (T * (subsetSobolevMajorant d adm gEnv eps β σ
              ((E \ F₀ : Finset (Triads adm)) : Set (Triads adm))).toReal +
            T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
              ((E \ F₀ : Finset (Triads adm)) : Set (Triads adm))).toReal) := hbd
      _ ≤ (M₀ + 1) * (T * (subsetSobolevMajorant d adm gEnv eps β σ
              (F₀ : Set (Triads adm))ᶜ).toReal +
            T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
              (F₀ : Set (Triads adm))ᶜ).toReal) := by gcongr; linarith
      _ < (M₀ + 1) * (δ / (2 * (M₀ + 1))) := mul_lt_mul_of_pos_left hF₀ (by positivity)
      _ = δ / 2 := by field_simp
  exact (dist_triangle_right (S E₁) (S E₂) (S F₀)).trans_lt
    ((add_lt_add (htail_bd E₁ hE₁) (htail_bd E₂ hE₂)).trans_eq (add_halves δ))

private noncomputable def canonExhaustingSeq (adm : DyadicAdmissibility) :
    ℕ → Finset (Triads adm) :=
  let _ : Encodable (Triads adm) := Encodable.ofCountable (Triads adm)
  fun m ↦ (Finset.range m).biUnion fun k ↦ Option.toFinset (@Encodable.decode (Triads adm) _ k)

private lemma tendsto_canonExhaustingSeq (adm : DyadicAdmissibility) :
    Tendsto (canonExhaustingSeq adm) atTop atTop := by
  let _ : Encodable (Triads adm) := Encodable.ofCountable (Triads adm)
  refine Filter.tendsto_atTop_atTop.mpr fun F ↦ ⟨F.sup Encodable.encode + 1, fun m hm x hxF ↦ ?_⟩
  refine Finset.mem_biUnion.mpr ⟨Encodable.encode x, Finset.mem_range.mpr ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Finset.le_sup hxF) hm
  · simp [Encodable.encodek]

/-- Every exhausting sequence of finite dyadic shells tends to
`atTop : Filter (Finset (Triads adm))`. -/
lemma tendsto_atTop_of_exhausting {adm : DyadicAdmissibility}
    {ℱ : ℕ → Finset (Triads adm)} (hexh : ∀ tr : Triads adm, ∃ m : ℕ, ∀ n ≥ m, tr ∈ ℱ n) :
    Tendsto ℱ atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun F ↦ ?_
  choose m hm using hexh
  refine ⟨F.sup m, fun n hn x hxF ↦ hm x n ((Finset.le_sup hxF).trans hn)⟩

/-- Canonical `(p)`-independent `L²`-limit class in `Lp (𝕏_T^σ →L[ℝ] 𝕐_T^{β,ζ}) 2 P`. -/
def assembledChaosOpLp {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    Lp (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) 2 P :=
  Filter.limUnder atTop fun E : Finset (Triads adm) ↦
    (ENNReal.ofReal_ofNat 2 ▸ finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B
      le_rfl hM₂ hB_meas hB_mem₂ hB_bd₂ E :
        MemLp (finiteShellVolterraRandom hT E B) 2 P).toLp (finiteShellVolterraRandom hT E B)

/-- Canonical `(p)`-independent strongly measurable assembled operator `ℬ^∘_Λ(ω)`. -/
def assembledChaosOp {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    (ω : Ω) : DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  (Lp.aestronglyMeasurable
    (assembledChaosOpLp hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂)).mk _ ω

/-- Strong measurability of `assembledChaosOp`. -/
theorem stronglyMeasurable_assembledChaosOp {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    StronglyMeasurable (assembledChaosOp (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk

/-- Measurability of the operator norm `ω ↦ ‖ℬ^∘_Λ(ω)‖`. -/
theorem measurable_norm_assembledChaosOp {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    Measurable (fun ω ↦ ‖assembledChaosOp (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂ ω‖) :=
  (stronglyMeasurable_assembledChaosOp hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂
    hB_bd₂).norm.measurable

/-- `assembledChaosOp` agrees `P`-a.e. with `assembledChaosOpLp`. -/
lemma assembledChaosOp_ae_eq_Lp {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    assembledChaosOp (σ := σ) (β := β) (ζ := ζ)
        hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂ =ᵐ[P]
      assembledChaosOpLp hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂ :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

/-- Generic `L^p` (`2 ≤ p`) convergence, Cauchyness along exhausting sequences `ℱ_m ↗ 𝔇`, and
uniform operator-norm bound for `assembledChaosOp`
(`lem:measurable-assembly`, `thm:Lp-assembly`). -/
theorem assembledChaosOp_Lp_properties {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    {p M_p : ℝ} (hp : 2 ≤ p) (hM_p : 0 ≤ M_p)
    (hB_mem : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal p) P)
    (hB_bd : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal p) P).toReal ≤
        M_p * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    let B_full := assembledChaosOp (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂
    let hS_mem := finiteShellVolterraRandom_memLp_of_bd (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj B hp hM_p hB_meas hB_mem hB_bd
    MemLp B_full (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ‖B_full ω‖) (ENNReal.ofReal p) P).toReal ≤
        M_p * (T * (sobolevMajorant d adm gEnv eps β σ).toReal +
          T ^ 2 * (besovMajorant d adm gEnv eps ζ σ).toReal) ∧
      Tendsto (fun E : Finset (Triads adm) ↦
        (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω -
          B_full ω‖) (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) ∧
      (∀ (ℱ : ℕ → Finset (Triads adm)), Tendsto ℱ atTop atTop →
        CauchySeq (fun m ↦ (hS_mem (ℱ m)).toLp
          (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT (ℱ m) B))) := by
  intro _ B_full hS_mem
  have hmem₂ : ∀ E : Finset (Triads adm),
      MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B) 2 P := fun E ↦
    ENNReal.ofReal_ofNat 2 ▸ finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B
      le_rfl hM₂ hB_meas hB_mem₂ hB_bd₂ E
  have hC₂ : Cauchy (Filter.map (fun E : Finset (Triads adm) ↦
      (hmem₂ E).toLp (finiteShellVolterraRandom hT E B)) atTop) := by
    have _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
    have hC := cauchy_finiteShell_Lp (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj B le_rfl hM₂ hB_meas hB_mem₂ hB_bd₂
    have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := ENNReal.ofReal_ofNat 2
    rw [Metric.cauchy_iff] at hC ⊢
    refine ⟨inferInstance, fun δ hδ ↦ ?_⟩
    obtain ⟨t, ht, hdiam⟩ := hC.2 δ hδ
    rw [Filter.mem_map] at ht
    refine ⟨(fun E ↦ (hmem₂ E).toLp (finiteShellVolterraRandom hT E B)) ''
      {E : Finset (Triads adm) |
        (finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B le_rfl hM₂
          hB_meas hB_mem₂ hB_bd₂ E).toLp (finiteShellVolterraRandom hT E B) ∈ t},
      Filter.image_mem_map ht, ?_⟩
    rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩
    have hdist_eq :
        dist ((hmem₂ E₁).toLp (finiteShellVolterraRandom hT E₁ B))
          ((hmem₂ E₂).toLp (finiteShellVolterraRandom hT E₂ B)) =
        dist ((finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B le_rfl hM₂
          hB_meas hB_mem₂ hB_bd₂ E₁).toLp (finiteShellVolterraRandom hT E₁ B))
          ((finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B le_rfl hM₂
          hB_meas hB_mem₂ hB_bd₂ E₂).toLp (finiteShellVolterraRandom hT E₂ B)) := by
      rw [Lp.dist_def, Lp.dist_def]
      congr 1
      have h1 : eLpNorm (⇑((hmem₂ E₁).toLp (finiteShellVolterraRandom hT E₁ B)) -
            ⇑((hmem₂ E₂).toLp (finiteShellVolterraRandom hT E₂ B))) 2 P =
          eLpNorm (finiteShellVolterraRandom hT E₁ B - finiteShellVolterraRandom hT E₂ B) 2 P :=
        eLpNorm_congr_ae ((hmem₂ E₁).coeFn_toLp.sub (hmem₂ E₂).coeFn_toLp)
      have h2 : eLpNorm (⇑((finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B le_rfl hM₂
            hB_meas hB_mem₂ hB_bd₂ E₁).toLp (finiteShellVolterraRandom hT E₁ B)) -
            ⇑((finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B le_rfl hM₂
            hB_meas hB_mem₂ hB_bd₂ E₂).toLp (finiteShellVolterraRandom hT E₂ B)))
            (ENNReal.ofReal 2) P =
          eLpNorm (finiteShellVolterraRandom hT E₁ B - finiteShellVolterraRandom hT E₂ B)
            (ENNReal.ofReal 2) P :=
        eLpNorm_congr_ae
          ((finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B le_rfl hM₂
            hB_meas hB_mem₂ hB_bd₂ E₁).coeFn_toLp.sub
           (finiteShellVolterraRandom_memLp_of_bd hT adm gEnv eps hMaj B le_rfl hM₂
            hB_meas hB_mem₂ hB_bd₂ E₂).coeFn_toLp)
      rw [h1, h2, h2eq]
    rw [hdist_eq]
    exact hdiam _ hE₁ _ hE₂
  obtain ⟨L₂, hL₂⟩ := CompleteSpace.complete hC₂
  have htL₂ : Tendsto (fun E : Finset (Triads adm) ↦
      (hmem₂ E).toLp (finiteShellVolterraRandom hT E B)) atTop
      (𝓝 (assembledChaosOpLp hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂)) := by
    unfold assembledChaosOpLp
    rw [Filter.Tendsto.limUnder_eq hL₂]
    exact hL₂
  have hCp := cauchy_finiteShell_Lp (σ := σ) (β := β) (ζ := ζ)
    hT adm gEnv eps hMaj B hp hM_p hB_meas hB_mem hB_bd
  obtain ⟨Lp_lim, hLp_lim⟩ := CompleteSpace.complete hCp
  let seq := canonExhaustingSeq adm
  have hseq := tendsto_canonExhaustingSeq adm
  have ht_seq_p : Tendsto (fun m ↦ (hS_mem (seq m)).toLp
      (finiteShellVolterraRandom hT (seq m) B)) atTop (𝓝 Lp_lim) :=
    Filter.Tendsto.comp hLp_lim hseq
  have ht_seq_2 : Tendsto (fun m ↦ (hmem₂ (seq m)).toLp
      (finiteShellVolterraRandom hT (seq m) B)) atTop
      (𝓝 (assembledChaosOpLp hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂)) :=
    Filter.Tendsto.comp htL₂ hseq
  have hm_2 : TendstoInMeasure P (fun m ↦ finiteShellVolterraRandom hT (seq m) B) atTop B_full :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp ht_seq_2).congr
      (fun m ↦ (hmem₂ (seq m)).coeFn_toLp) (assembledChaosOp_ae_eq_Lp hT adm gEnv eps hMaj B M₂
        hM₂ hB_meas hB_mem₂ hB_bd₂).symm
  have hm_p : TendstoInMeasure P (fun m ↦ finiteShellVolterraRandom hT (seq m) B) atTop
      (Lp_lim : Ω → DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp ht_seq_p).congr
      (fun m ↦ (hS_mem (seq m)).coeFn_toLp) (.of_forall fun _ ↦ rfl)
  have hae_eq : B_full =ᵐ[P]
      (Lp_lim : Ω → DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
    MeasureTheory.tendstoInMeasure_ae_unique hm_2 hm_p
  have hB_mem_p : MemLp B_full (ENNReal.ofReal p) P := (Lp.memLp Lp_lim).ae_eq hae_eq.symm
  have hbound : (eLpNorm (fun ω ↦ ‖B_full ω‖) (ENNReal.ofReal p) P).toReal ≤
      M_p * (T * (sobolevMajorant d adm gEnv eps β σ).toReal +
        T ^ 2 * (besovMajorant d adm gEnv eps ζ σ).toReal) := by
    have htend_norm : Tendsto (fun m ↦ (eLpNorm (fun ω ↦
        ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT (seq m) B ω‖)
        (ENNReal.ofReal p) P).toReal) atTop
        (𝓝 (eLpNorm (fun ω ↦ ‖B_full ω‖) (ENNReal.ofReal p) P).toReal) := by
      have ht_norm_Lp : Tendsto (fun m ↦ ‖(hS_mem (seq m)).toLp
          (finiteShellVolterraRandom hT (seq m) B)‖) atTop (𝓝 ‖Lp_lim‖) := ht_seq_p.norm
      have h_eq1 : ∀ m, ‖(hS_mem (seq m)).toLp (finiteShellVolterraRandom hT (seq m) B)‖ =
          (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom hT (seq m) B ω‖)
            (ENNReal.ofReal p) P).toReal := fun m ↦ by
        rw [Lp.norm_def, eLpNorm_congr_ae (hS_mem (seq m)).coeFn_toLp,
          ← eLpNorm_norm _ (hS_mem (seq m)).aestronglyMeasurable]
      have h_eq2 : ‖Lp_lim‖ = (eLpNorm (fun ω ↦ ‖B_full ω‖) (ENNReal.ofReal p) P).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hae_eq.symm,
          ← eLpNorm_norm _ hB_mem_p.aestronglyMeasurable]
      simpa only [h_eq1, h_eq2] using ht_norm_Lp
    refine le_of_tendsto htend_norm (Eventually.of_forall fun m ↦ ?_)
    have h1 := (eLpNorm_finiteShellVolterraRandom_subset_le (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj (seq m) B hp hM_p hB_meas (fun tr _ ↦ hB_mem tr)
      (fun tr _ ↦ hB_bd tr)).2
    have hS_le : (subsetSobolevMajorant d adm gEnv eps β σ (seq m : Set (Triads adm))).toReal ≤
        (sobolevMajorant d adm gEnv eps β σ).toReal :=
      subsetSobolevMajorant_univ d adm gEnv eps β σ ▸
        subsetSobolevMajorant_toReal_mono' hMaj (subset_univ _)
    have hB_le : (subsetBesovMajorant d adm gEnv eps ζ σ (seq m : Set (Triads adm))).toReal ≤
        (besovMajorant d adm gEnv eps ζ σ).toReal :=
      subsetBesovMajorant_univ d adm gEnv eps ζ σ ▸
        subsetBesovMajorant_toReal_mono' hMaj (subset_univ _)
    exact h1.trans (by gcongr)
  have ht_toReal : Tendsto (fun E : Finset (Triads adm) ↦
      (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω -
        B_full ω‖) (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
    have ht_diff := tendsto_iff_norm_sub_tendsto_zero.mp hLp_lim
    have h_eq : ∀ E : Finset (Triads adm),
        ‖(hS_mem E).toLp (finiteShellVolterraRandom hT E B) - Lp_lim‖ =
          (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω -
            B_full ω‖) (ENNReal.ofReal p) P).toReal := fun E ↦ by
      rw [Lp.norm_def, eLpNorm_congr_ae
        ((Lp.coeFn_sub _ _).trans ((hS_mem E).coeFn_toLp.sub hae_eq.symm)),
        ← eLpNorm_norm _ ((hS_mem E).aestronglyMeasurable.sub hB_mem_p.aestronglyMeasurable)]
      rfl
    exact ht_diff.congr h_eq
  refine ⟨hB_mem_p, hbound, ht_toReal, fun ℱ hℱ ↦ (Filter.Tendsto.comp hLp_lim hℱ).cauchySeq⟩

private lemma eLpNorm_assembledChaosOp_sub_finiteShell_lt {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    {p M_p : ℝ} (hp : 2 ≤ p) (hM_p : 0 ≤ M_p)
    (hB_mem : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal p) P)
    (hB_bd : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal p) P).toReal ≤
        M_p * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    {F : Finset (Triads adm)} {δ : ℝ} (hδ : 0 < δ)
    (hF : T * (subsetSobolevMajorant d adm gEnv eps β σ (F : Set (Triads adm))ᶜ).toReal +
      T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ (F : Set (Triads adm))ᶜ).toReal <
      δ / (4 * (M_p + 1))) :
    (eLpNorm (fun ω ↦ ‖assembledChaosOp (σ := σ) (β := β) (ζ := ζ)
        hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂ ω -
      finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F B ω‖)
      (ENNReal.ofReal p) P).toReal < δ / 4 := by
  let pE := ENNReal.ofReal p
  have hpE_ge1 : (1 : ℝ≥0∞) ≤ pE := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  let B_full := assembledChaosOp (σ := σ) (β := β) (ζ := ζ)
    hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂
  let S_F := finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F B
  have hprop := assembledChaosOp_Lp_properties (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj B
    M₂ hM₂ hB_meas hB_mem₂ hB_bd₂ hp hM_p hB_mem hB_bd
  have hfull_mem : MemLp B_full pE P := hprop.1
  have hSF_mem : MemLp S_F pE P :=
    (eLpNorm_finiteShellVolterraRandom_subset_le hT adm gEnv eps hMaj F B hp hM_p
      hB_meas (fun tr _ ↦ hB_mem tr) (fun tr _ ↦ hB_bd tr)).1
  have hlim : Tendsto (fun E : Finset (Triads adm) ↦
      (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω -
        S_F ω‖) pE P).toReal) atTop
      (𝓝 (eLpNorm (fun ω ↦ ‖B_full ω - S_F ω‖) pE P).toReal) := by
    let f_diff : Finset (Triads adm) → ℝ := fun E ↦
      (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
        hT E B ω - B_full ω‖) pE P).toReal
    have hlip : ∀ E, |(eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
        hT E B ω - S_F ω‖) pE P).toReal -
        (eLpNorm (fun ω ↦ ‖B_full ω - S_F ω‖) pE P).toReal| ≤ f_diff E := fun E ↦ by
      have hE_mem := (eLpNorm_finiteShellVolterraRandom_subset_le (σ := σ) (β := β) (ζ := ζ)
        hT adm gEnv eps hMaj E B hp hM_p hB_meas (fun tr _ ↦ hB_mem tr)
        (fun tr _ ↦ hB_bd tr)).1
      have h1 : eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom hT E B ω - S_F ω‖) pE P ≤
          eLpNorm (fun ω ↦ ‖B_full ω - S_F ω‖) pE P +
          eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom hT E B ω - B_full ω‖) pE P := by
        refine (eLpNorm_mono_real (hE_mem.aestronglyMeasurable.sub
          hSF_mem.aestronglyMeasurable).norm fun ω ↦ ?_).trans (eLpNorm_add_le hpE_ge1)
        simp only [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply, Pi.sub_apply]
        calc ‖finiteShellVolterraRandom hT E B ω - S_F ω‖
            ≤ ‖finiteShellVolterraRandom hT E B ω - B_full ω‖ + ‖B_full ω - S_F ω‖ :=
              norm_sub_le_norm_sub_add_norm_sub (finiteShellVolterraRandom hT E B ω)
                (B_full ω) (S_F ω)
          _ = ‖B_full ω - S_F ω‖ + ‖finiteShellVolterraRandom hT E B ω - B_full ω‖ := add_comm _ _
      have h2 : eLpNorm (fun ω ↦ ‖B_full ω - S_F ω‖) pE P ≤
          eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom hT E B ω - S_F ω‖) pE P +
          eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom hT E B ω - B_full ω‖) pE P := by
        refine (eLpNorm_mono_real (hfull_mem.aestronglyMeasurable.sub
          hSF_mem.aestronglyMeasurable).norm fun ω ↦ ?_).trans (eLpNorm_add_le hpE_ge1)
        simp only [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply, Pi.sub_apply]
        calc ‖B_full ω - S_F ω‖
            ≤ ‖B_full ω - finiteShellVolterraRandom hT E B ω‖ +
                ‖finiteShellVolterraRandom hT E B ω - S_F ω‖ :=
              norm_sub_le_norm_sub_add_norm_sub (B_full ω)
                (finiteShellVolterraRandom hT E B ω) (S_F ω)
          _ = ‖finiteShellVolterraRandom hT E B ω - S_F ω‖ +
                ‖finiteShellVolterraRandom hT E B ω - B_full ω‖ := by
              rw [add_comm, norm_sub_rev (B_full ω)]
      have hf_ne := (hE_mem.sub hfull_mem).norm.eLpNorm_ne_top
      have h1_r : (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT E B ω - S_F ω‖) pE P).toReal ≤
          (eLpNorm (fun ω ↦ ‖B_full ω - S_F ω‖) pE P).toReal + f_diff E := by
        have h := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨(hfull_mem.sub hSF_mem).norm.eLpNorm_ne_top, hf_ne⟩) h1).trans_eq
          (ENNReal.toReal_add (hfull_mem.sub hSF_mem).norm.eLpNorm_ne_top hf_ne)
        simpa only [pE, Pi.sub_apply, f_diff] using h
      have h2_r : (eLpNorm (fun ω ↦ ‖B_full ω - S_F ω‖) pE P).toReal ≤
          (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
            hT E B ω - S_F ω‖) pE P).toReal + f_diff E := by
        have h := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨(hE_mem.sub hSF_mem).norm.eLpNorm_ne_top, hf_ne⟩) h2).trans_eq
          (ENNReal.toReal_add (hE_mem.sub hSF_mem).norm.eLpNorm_ne_top hf_ne)
        simpa only [pE, Pi.sub_apply, f_diff] using h
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hlip hprop.2.2.1)
  have hbd_ev : ∀ᶠ E : Finset (Triads adm) in atTop,
      (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
        hT E B ω - S_F ω‖) pE P).toReal ≤
        M_p * (T * (subsetSobolevMajorant d adm gEnv eps β σ
            (F : Set (Triads adm))ᶜ).toReal +
          T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
            (F : Set (Triads adm))ᶜ).toReal) := by
    filter_upwards [Filter.eventually_ge_atTop F] with E hFE
    have hsub_compl : ((E \ F : Finset (Triads adm)) : Set (Triads adm)) ⊆
        (F : Set (Triads adm))ᶜ := fun tr htr hFmem ↦ (Finset.mem_sdiff.mp htr).2 hFmem
    have hS := subsetSobolevMajorant_toReal_mono' hMaj hsub_compl
    have hB := subsetBesovMajorant_toReal_mono' hMaj hsub_compl
    have hdiff_eq : (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT E B ω - S_F ω‖) =
        fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT (E \ F) B ω‖ := by
      ext1 ω; rw [finiteShellVolterraRandom_sdiff hT hFE B ω]
    rw [hdiff_eq]
    exact (eLpNorm_finiteShellVolterraRandom_subset_le (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj (E \ F) B hp hM_p hB_meas (fun tr _ ↦ hB_mem tr)
      (fun tr _ ↦ hB_bd tr)).2.trans (by gcongr)
  refine (le_of_tendsto hlim hbd_ev).trans_lt ?_
  calc M_p * (T * (subsetSobolevMajorant d adm gEnv eps β σ
          (F : Set (Triads adm))ᶜ).toReal +
        T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
          (F : Set (Triads adm))ᶜ).toReal)
      ≤ (M_p + 1) * (T * (subsetSobolevMajorant d adm gEnv eps β σ
          (F : Set (Triads adm))ᶜ).toReal +
        T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ
          (F : Set (Triads adm))ᶜ).toReal) := by gcongr; linarith
    _ < (M_p + 1) * (δ / (4 * (M_p + 1))) := mul_lt_mul_of_pos_left hF (by positivity)
    _ = δ / 4 := by field_simp

/-- Generic `L^p` (`2 ≤ p`) cutoff convergence `\eqref{eq:Lp-conv}` for `assembledChaosOp`. -/
theorem tendsto_assembledChaosOp_cutoff {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B_seq : ℕ → Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (B_top : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ jL tr, AEStronglyMeasurable (B_seq jL tr) P)
    (hB_top_meas : ∀ tr, AEStronglyMeasurable (B_top tr) P)
    (hB_mem₂ : ∀ jL tr, MemLp (B_seq jL tr) (ENNReal.ofReal 2) P)
    (hB_top_mem₂ : ∀ tr, MemLp (B_top tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ jL tr, (eLpNorm (fun ω ↦ ‖B_seq jL tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
      M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    (hB_top_bd₂ : ∀ tr, (eLpNorm (fun ω ↦ ‖B_top tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
      M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    {p M_p : ℝ} (hp : 2 ≤ p) (hM_p : 0 ≤ M_p)
    (hB_mem : ∀ jL tr, MemLp (B_seq jL tr) (ENNReal.ofReal p) P)
    (hB_top_mem : ∀ tr, MemLp (B_top tr) (ENNReal.ofReal p) P)
    (hB_bd : ∀ jL tr, (eLpNorm (fun ω ↦ ‖B_seq jL tr ω‖) (ENNReal.ofReal p) P).toReal ≤
      M_p * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    (hB_top_bd : ∀ tr, (eLpNorm (fun ω ↦ ‖B_top tr ω‖) (ENNReal.ofReal p) P).toReal ≤
      M_p * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    (hB_conv : ∀ tr : Triads adm, Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun ω ↦ ‖B_seq jL tr ω - B_top tr ω‖) (ENNReal.ofReal p) P).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun ω ↦
        ‖assembledChaosOp (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj (B_seq jL) M₂ hM₂
            (hB_meas jL) (hB_mem₂ jL) (hB_bd₂ jL) ω -
          assembledChaosOp (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj B_top M₂ hM₂
            hB_top_meas hB_top_mem₂ hB_top_bd₂ ω‖)
        (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  classical
  let pE := ENNReal.ofReal p
  have hpE_ge1 : (1 : ℝ≥0∞) ≤ pE := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  let B_top_full := assembledChaosOp (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj B_top M₂ hM₂
    hB_top_meas hB_top_mem₂ hB_top_bd₂
  have htop_prop := assembledChaosOp_Lp_properties (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj
    B_top M₂ hM₂ hB_top_meas hB_top_mem₂ hB_top_bd₂ hp hM_p hB_top_mem hB_top_bd
  have htop_mem : MemLp B_top_full pE P := htop_prop.1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨F, hF⟩ := exists_finset_tail_majorant_lt hT adm gEnv eps β ζ σ hMaj
    (div_pos hδ (by positivity : (0 : ℝ) < 4 * (M_p + 1)))
  let shell := F.image Subtype.val
  let K_F : ℝ :=
    T * (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
      (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) +
    T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ) + 1
  have hKF_pos : 0 < K_F := by
    have h1 : 0 ≤ T * (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β *
        ∑ tr ∈ shell with tr.2.2 = jM, (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) :=
      mul_nonneg hT (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    have h2 : 0 ≤ T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ) :=
      mul_nonneg (sq_nonneg T) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Real.rpow_nonneg (dyadicScale_pos _).le _) (Real.rpow_nonneg (dyadicScale_pos _).le _))
    dsimp [K_F]; linarith
  let η : ℝ := δ / (2 * K_F)
  have hη : 0 < η := by positivity
  have hconv_fin : ∀ᶠ jL : ℕ in atTop, ∀ tr ∈ F,
      (eLpNorm (fun ω ↦ ‖B_seq jL tr ω - B_top tr ω‖) pE P).toReal ≤ η :=
    (Finset.eventually_all (I := F)).2 fun tr _ ↦ by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hB_conv tr) η hη
      refine eventually_atTop.mpr ⟨M, fun jL hjL ↦ ?_⟩
      have h := hM jL hjL
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
      exact h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hconv_fin
  refine ⟨N, fun jL hjL ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  let B_jL_full := assembledChaosOp (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj
    (B_seq jL) M₂ hM₂ (hB_meas jL) (hB_mem₂ jL) (hB_bd₂ jL)
  have hjL_prop := assembledChaosOp_Lp_properties (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps
    hMaj (B_seq jL) M₂ hM₂ (hB_meas jL) (hB_mem₂ jL) (hB_bd₂ jL) hp hM_p (hB_mem jL) (hB_bd jL)
  have hjL_mem : MemLp B_jL_full pE P := hjL_prop.1
  let S_jL := finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F (B_seq jL)
  let S_top := finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F B_top
  have hSjL_mem : MemLp S_jL pE P :=
    (eLpNorm_finiteShellVolterraRandom_subset_le hT adm gEnv eps hMaj F (B_seq jL) hp hM_p
      (hB_meas jL) (fun tr _ ↦ hB_mem jL tr) (fun tr _ ↦ hB_bd jL tr)).1
  have hStop_mem : MemLp S_top pE P :=
    (eLpNorm_finiteShellVolterraRandom_subset_le hT adm gEnv eps hMaj F B_top hp hM_p
      hB_top_meas (fun tr _ ↦ hB_top_mem tr) (fun tr _ ↦ hB_top_bd tr)).1
  have htail_jL : (eLpNorm (fun ω ↦ ‖B_jL_full ω - S_jL ω‖) pE P).toReal < δ / 4 :=
    eLpNorm_assembledChaosOp_sub_finiteShell_lt hT adm gEnv eps hMaj (B_seq jL) M₂ hM₂
      (hB_meas jL) (hB_mem₂ jL) (hB_bd₂ jL) hp hM_p (hB_mem jL) (hB_bd jL) hδ hF
  have htail_top : (eLpNorm (fun ω ↦ ‖B_top_full ω - S_top ω‖) pE P).toReal < δ / 4 :=
    eLpNorm_assembledChaosOp_sub_finiteShell_lt hT adm gEnv eps hMaj B_top M₂ hM₂
      hB_top_meas hB_top_mem₂ hB_top_bd₂ hp hM_p hB_top_mem hB_top_bd hδ hF
  have hfin_lt : (eLpNorm (fun ω ↦ ‖S_jL ω - S_top ω‖) pE P).toReal < δ / 2 := by
    have hdiff : (fun ω ↦ ‖S_jL ω - S_top ω‖) =
        fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT F (fun tr ω' ↦ B_seq jL tr ω' - B_top tr ω') ω‖ := by
      ext1 ω; rw [finiteShellVolterraRandom_sub_blocks hT F (B_seq jL) B_top ω]
    rw [hdiff]
    have hbd := (eLpNorm_finiteShellVolterraRandom_le_weights (σ := σ) (β := β) (ζ := ζ)
      hT F (fun tr ω' ↦ B_seq jL tr ω' - B_top tr ω') hp
      (fun tr ↦ (hB_meas jL tr).sub (hB_top_meas tr))
      (fun tr _ ↦ (hB_mem jL tr).sub (hB_top_mem tr))
      (fun _ _ _ ↦ η) (fun tr htr ↦ ⟨hη.le, hN jL hjL tr htr⟩)).2
    have h1_alg :
        (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          η * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) =
        η * (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq : ∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β *
            ∑ tr ∈ shell with tr.2.2 = jM, η * (dyadicScale tr.2.1) ^ (-σ)) ^ 2 =
          η ^ 2 * ∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β *
            ∑ tr ∈ shell with tr.2.2 = jM, (dyadicScale tr.2.1) ^ (-σ)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jM _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_pow]; congr 1; ring
      rw [hsq, Real.mul_rpow (sq_nonneg η) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Real.rpow_natCast η 2, Nat.cast_ofNat, ← Real.rpow_mul hη.le]
      norm_num
    have h2_alg :
        ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * η * (dyadicScale tr.2.1) ^ (-σ) =
        η * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun tr _ ↦ by ring
    refine (hbd : (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
        hT F (fun tr ω' ↦ B_seq jL tr ω' - B_top tr ω') ω‖) pE P).toReal ≤ _).trans_lt ?_
    rw [h1_alg, h2_alg]
    calc T * (η * (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β *
            ∑ tr ∈ shell with tr.2.2 = jM, (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ)) +
          T ^ 2 * (η * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ))
        < η * K_F := by dsimp [K_F]; nlinarith
      _ = δ / 2 := by dsimp [η]; field_simp [hKF_pos.ne']
  have htri : eLpNorm (fun ω ↦ ‖B_jL_full ω - B_top_full ω‖) pE P ≤
      eLpNorm (fun ω ↦ ‖B_jL_full ω - S_jL ω‖) pE P +
        eLpNorm (fun ω ↦ ‖S_jL ω - S_top ω‖) pE P +
        eLpNorm (fun ω ↦ ‖B_top_full ω - S_top ω‖) pE P := by
    refine (eLpNorm_mono_real (hjL_mem.aestronglyMeasurable.sub
      htop_mem.aestronglyMeasurable).norm fun ω ↦ ?_).trans
      ((eLpNorm_add_le hpE_ge1).trans (add_le_add (eLpNorm_add_le hpE_ge1) le_rfl))
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖B_jL_full ω - B_top_full ω‖
        = ‖(B_jL_full ω - S_jL ω) + (S_jL ω - S_top ω) + (S_top ω - B_top_full ω)‖ := by
          congr 1; abel
      _ ≤ ‖(B_jL_full ω - S_jL ω) + (S_jL ω - S_top ω)‖ + ‖S_top ω - B_top_full ω‖ :=
          norm_add_le _ _
      _ ≤ ‖B_jL_full ω - S_jL ω‖ + ‖S_jL ω - S_top ω‖ + ‖B_top_full ω - S_top ω‖ := by
          rw [norm_sub_rev (S_top ω) (B_top_full ω)]
          exact add_le_add (norm_add_le _ _) le_rfl
  have hSdiff_mem : MemLp (fun ω ↦ ‖S_jL ω - S_top ω‖) pE P := (hSjL_mem.sub hStop_mem).norm
  have htri_r : (eLpNorm (fun ω ↦ ‖B_jL_full ω - B_top_full ω‖) pE P).toReal ≤
      (eLpNorm (fun ω ↦ ‖B_jL_full ω - S_jL ω‖) pE P).toReal +
        (eLpNorm (fun ω ↦ ‖S_jL ω - S_top ω‖) pE P).toReal +
        (eLpNorm (fun ω ↦ ‖B_top_full ω - S_top ω‖) pE P).toReal := by
    have h := (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨(hjL_mem.sub hSjL_mem).norm.eLpNorm_lt_top, hSdiff_mem.eLpNorm_lt_top⟩,
      (htop_mem.sub hStop_mem).norm.eLpNorm_lt_top⟩).ne htri).trans_eq (by
      rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr
          ⟨(hjL_mem.sub hSjL_mem).norm.eLpNorm_lt_top, hSdiff_mem.eLpNorm_lt_top⟩).ne
          (htop_mem.sub hStop_mem).norm.eLpNorm_ne_top,
        ENNReal.toReal_add (hjL_mem.sub hSjL_mem).norm.eLpNorm_ne_top
          hSdiff_mem.eLpNorm_ne_top])
    simpa only [Pi.sub_apply] using h
  exact htri_r.trans_lt (by linarith)

/-- Second-chaos closure helper for scalar pairings `ω ↦ ⟪(B_full ω w).toSeq jM t, g⟫`. -/
theorem mem_secondChaos_assembledChaosOp {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0 ≤ T) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem₂ : ∀ tr : Triads adm, MemLp (B tr) (ENNReal.ofReal 2) P)
    (hB_bd₂ : ∀ tr : Triads adm,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal 2) P).toReal ≤
        M₂ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2)
    {S : Submodule ℝ (Lp ℝ 2 P)} (hS : IsClosed (S : Set (Lp ℝ 2 P)))
    (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (g : L2Freq d)
    (hpt : ∀ tr : Triads adm, ∀ s (hs : s ∈ Icc (0 : ℝ) t),
      ∃ hm : MemLp (fun ω ↦ ⟪B tr ω ⟨(t, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, ht.2⟩⟩
          (DyadicSourceSpace.coordCLM tr.1.2.1 w ⟨s, ⟨hs.1, hs.2.trans ht.2⟩⟩), g⟫) 2 P,
        hm.toLp _ ∈ S) :
    let B_full := assembledChaosOp (σ := σ) (β := β) (ζ := ζ)
      hT adm gEnv eps hMaj B M₂ hM₂ hB_meas hB_mem₂ hB_bd₂
    ∃ hInt : MemLp (fun ω ↦ ⟪(B_full ω w).toSeq jM t, g⟫) 2 P,
      hInt.toLp _ ∈ S := by
  classical
  intro B_full
  have hprop := assembledChaosOp_Lp_properties (σ := σ) (β := β) (ζ := ζ) hT adm gEnv eps hMaj B
    M₂ hM₂ hB_meas hB_mem₂ hB_bd₂ le_rfl hM₂ hB_mem₂ hB_bd₂
  have hfull_mem : MemLp B_full 2 P := by simpa [ENNReal.ofReal_ofNat] using hprop.1
  let evalW : (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) →L[ℝ] ℝ :=
    (targetPairingCLM T β ζ jM t g).comp
      (ContinuousLinearMap.apply ℝ (DyadicTargetSpace d T β ζ) w)
  have hInt : MemLp (fun ω ↦ ⟪(B_full ω w).toSeq jM t, g⟫) 2 P := by
    simpa [evalW, targetPairingCLM_apply, Function.comp_def] using evalW.comp_memLp' hfull_mem
  refine ⟨hInt, ?_⟩
  let term : Triads adm → Ω → ℝ := fun tr ω ↦
    ⟪volterraKernelIntegral hT (B tr ω) (DyadicSourceSpace.coordCLM tr.1.2.1 w) ⟨t, ht⟩, g⟫
  have hterm_mem : ∀ tr : Triads adm, ∃ hm : MemLp (term tr) 2 P, hm.toLp _ ∈ S := fun tr ↦
    mem_closed_submodule_Lp_of_volterraKernelIntegral hT hS (B tr)
      (by simpa [ENNReal.ofReal_ofNat] using hB_mem₂ tr)
      (DyadicSourceSpace.coordCLM tr.1.2.1 w) ht g (hpt tr)
  choose hm_tr hin_tr using hterm_mem
  have hsum_mem : ∀ s : Finset (Triads adm),
      ∃ hm : MemLp (fun ω ↦ ∑ tr ∈ s, term tr ω) 2 P, hm.toLp _ ∈ S := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have hm0 : MemLp (fun ω : Ω ↦ ∑ tr ∈ (∅ : Finset (Triads adm)), term tr ω) 2 P := by
        simp
      refine ⟨hm0, ?_⟩
      have h0 : hm0.toLp _ = 0 :=
        Lp.ext (hm0.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 P).symm)
      exact h0 ▸ S.zero_mem
    | @insert tr s htrs ih =>
      obtain ⟨hm_s, hin_s⟩ := ih
      have hm_ins : MemLp (fun ω ↦ ∑ x ∈ insert tr s, term x ω) 2 P := by
        have hadd : MemLp (term tr + fun ω ↦ ∑ x ∈ s, term x ω) 2 P := (hm_tr tr).add hm_s
        refine hadd.ae_eq (.of_forall fun ω ↦ ?_)
        simp [Finset.sum_insert htrs, Pi.add_apply]
      refine ⟨hm_ins, ?_⟩
      have heq : hm_ins.toLp _ = (hm_tr tr).toLp (term tr) + hm_s.toLp _ := by
        refine Lp.ext ?_
        filter_upwards [hm_ins.coeFn_toLp,
          Lp.coeFn_add ((hm_tr tr).toLp (term tr)) (hm_s.toLp _),
          (hm_tr tr).coeFn_toLp, hm_s.coeFn_toLp] with ω h0 hadd h1 h2
        rw [h0, hadd, Pi.add_apply, h1, h2, Finset.sum_insert htrs]
      exact heq ▸ S.add_mem (hin_tr tr) hin_s
  have hshell_mem : ∀ F : Finset (Triads adm),
      ∃ hm : MemLp (fun ω ↦ ⟪(finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT F B ω w).toSeq jM t, g⟫) 2 P, hm.toLp _ ∈ S := fun F ↦ by
    obtain ⟨hm_f, hin_f⟩ := hsum_mem (F.filter (·.1.2.2 = jM))
    have heq_f : (fun ω ↦ ⟪(finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT F B ω w).toSeq jM t, g⟫) =
        fun ω ↦ ∑ tr ∈ F with tr.1.2.2 = jM, term tr ω := by
      ext1 ω
      rw [finiteShellVolterraRandom_toSeq_eq hT F B ω w jM ht, sum_inner]
    have hm_F : MemLp (fun ω ↦ ⟪(finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT F B ω w).toSeq jM t, g⟫) 2 P :=
      hm_f.ae_eq (.of_forall fun ω ↦ (congrFun heq_f ω).symm)
    have htoLp_eq : hm_F.toLp _ = hm_f.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [hm_F.coeFn_toLp, hm_f.coeFn_toLp] with ω h1 h2
      rw [h1, h2, congrFun heq_f ω]
    exact ⟨hm_F, htoLp_eq ▸ hin_f⟩
  choose hm_F hin_F using hshell_mem
  have htend_Lp : Tendsto (fun F : Finset (Triads adm) ↦ (hm_F F).toLp _) atTop
      (𝓝 (hInt.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ F : Finset (Triads adm),
        ‖(hm_F F).toLp _ - hInt.toLp _‖ ≤
          ‖evalW‖ * (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
            hT F B ω - B_full ω‖) (ENNReal.ofReal 2) P).toReal := fun F ↦ by
      have hsub_mem : MemLp (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT F B ω - B_full ω‖) (ENNReal.ofReal 2) P :=
        ((eLpNorm_finiteShellVolterraRandom_subset_le hT adm gEnv eps hMaj F B le_rfl hM₂
          hB_meas (fun tr _ ↦ hB_mem₂ tr) (fun tr _ ↦ hB_bd₂ tr)).1.sub
            (by simpa [ENNReal.ofReal_ofNat] using hfull_mem)).norm
      have hdist : ‖(hm_F F).toLp _ - hInt.toLp _‖ =
          (eLpNorm (fun ω ↦ evalW (finiteShellVolterraRandom hT F B ω - B_full ω))
            2 P).toReal := by
        rw [Lp.norm_def,
          eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hm_F F).coeFn_toLp.sub hInt.coeFn_toLp))]
        congr 1; refine eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
        simp [evalW, targetPairingCLM_apply, inner_sub_left]
      have hmono : eLpNorm (fun ω ↦ evalW (finiteShellVolterraRandom hT F B ω - B_full ω)) 2 P ≤
          eLpNorm (fun ω ↦ ‖evalW‖ *
            ‖finiteShellVolterraRandom hT F B ω - B_full ω‖) (ENNReal.ofReal 2) P := by
        rw [ENNReal.ofReal_ofNat]
        refine eLpNorm_mono_real ((evalW.continuous.comp_aestronglyMeasurable
          ((eLpNorm_finiteShellVolterraRandom_subset_le hT adm gEnv eps hMaj F B le_rfl hM₂
            hB_meas (fun tr _ ↦ hB_mem₂ tr) (fun tr _ ↦ hB_bd₂ tr)).1.aestronglyMeasurable.sub
            hfull_mem.aestronglyMeasurable))) fun ω ↦ ?_
        exact evalW.le_opNorm _
      have hsm : eLpNorm (fun ω ↦ ‖evalW‖ *
            ‖finiteShellVolterraRandom hT F B ω - B_full ω‖) (ENNReal.ofReal 2) P =
          ENNReal.ofReal ‖evalW‖ * eLpNorm (fun ω ↦
            ‖finiteShellVolterraRandom hT F B ω - B_full ω‖) (ENNReal.ofReal 2) P := by
        rw [show (fun ω ↦ ‖evalW‖ * ‖finiteShellVolterraRandom hT F B ω - B_full ω‖) =
          ‖evalW‖ • fun ω ↦ ‖finiteShellVolterraRandom hT F B ω - B_full ω‖ from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
      rw [hdist]
      calc (eLpNorm (fun ω ↦ evalW (finiteShellVolterraRandom hT F B ω - B_full ω)) 2 P).toReal
          ≤ (ENNReal.ofReal ‖evalW‖ * eLpNorm (fun ω ↦
              ‖finiteShellVolterraRandom hT F B ω - B_full ω‖) (ENNReal.ofReal 2) P).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsub_mem.eLpNorm_ne_top)
              (hmono.trans_eq hsm)
        _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
    have hlim0 : Tendsto (fun F : Finset (Triads adm) ↦
        ‖evalW‖ * (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          hT F B ω - B_full ω‖) (ENNReal.ofReal 2) P).toReal) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hprop.2.2.1
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim0
  exact hS.mem_of_tendsto htend_Lp (Eventually.of_forall hin_F)

end Papers.arxiv_2606_26065
