module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "By Law, Every Zero-Mean
   Risk Is the Difference of Two Equally Distributed Risks", arXiv:2607.05460 (v1),
   https://arxiv.org/abs/2607.05460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2607_05460.Coupling

import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Regularity Preservation for the Circle-Rotation Coupling ($\mathcal{L}^\infty$ and
$\mathcal{M}^\infty$)

We formalize Footnote 1 of `arXiv:2607.05460v1`, verifying that when $P_{(X, Y)} = \nu$ is
Whitmeyer's circle-rotation coupling of a mean-zero risk $f$, the components $X$ and $Y$ inherit
membership in $\mathcal{L}^\infty$ (essential boundedness) and in $\mathcal{M}^\infty$ (finiteness
of all moments $\mathbb{E}[|Z|^r] < \infty$ for $r \ge 1$), together with the explicit moment
identity
\[
  \mathbb{E}[|Y|^r] = \frac{1}{a(r + 1)} \left[
    \mu_-((0, \infty)) \int_{(0, \infty)} x^{r + 1} \, \mu_+(dx) +
    \mu_+((0, \infty)) \int_{(0, \infty)} y^{r + 1} \, \mu_-(dy)
  \right]
\]
when $a > 0$, and $X = Y = 0$ a.s. when $a = 0$.

## Main declarations

- `Papers.«arxiv-2607.05460».HasAllMoments`: membership in $\mathcal{M}^\infty$, i.e.,
  $\mathbb{E}[|Z|^r] < \infty$ for every real $r \ge 1$ (together with `AEMeasurable`).
- `Papers.«arxiv-2607.05460».hasAllMoments_iff_forall_memLp`: equivalence between
  `HasAllMoments Z P` and $\bigcap_{1 \le r < \infty} L^r(P)$ via Mathlib's `MemLp`.
- `Papers.«arxiv-2607.05460».ae_eq_zero_of_map_eq_couplingMeasure_of_posFirstMoment_eq_zero`:
  if $a = 0$ and $P_{(X, Y)} = \nu$, then $X = Y = 0$ almost surely.
- `Papers.«arxiv-2607.05460».couplingMeasure_Icc_prod_Icc_eq_one`: if $\mu([-M, M]) = 1$ with
  $0 \le M$, then $\nu([-M, M] \times [-M, M]) = 1$.
- `Papers.«arxiv-2607.05460».memLp_top_of_map_eq_couplingMeasure`: if $f \in \mathcal{L}^\infty(P)$
  has mean zero and $P_{(X, Y)} = \nu$, then $X, Y \in \mathcal{L}^\infty(P)$.
- `Papers.«arxiv-2607.05460».integral_abs_rpow_snd_couplingMeasure`: exact formula for
  $\int |y|^r \, d\nu$ when $a > 0$ and $r \ge 1$.
- `Papers.«arxiv-2607.05460».hasAllMoments_of_map_eq_couplingMeasure`: if
  $f \in \mathcal{M}^\infty(P)$ has mean zero and $P_{(X, Y)} = \nu$, then
  $X, Y \in \mathcal{M}^\infty(P)$.
- `Papers.«arxiv-2607.05460».integral_abs_rpow_eq_of_map_eq_couplingMeasure`: exact formula for
  $\mathbb{E}[|X|^r] = \mathbb{E}[|Y|^r]$ on $(S, P)$ when $a > 0$ and $r \ge 1$.

## Source correspondence

- `zeromeanrisks.tex`, lines 59–69 (`arXiv:2607.05460v1`),
  Footnote 1: verification of $X = Y = 0$ a.s. when $a = 0$, preservation of $\mathcal{L}^\infty$
  and $\mathcal{M}^\infty$, and the closed-form moment identity (lines 60–67).
-/

public section

namespace Papers.arxiv_2607_05460

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Membership of a real-valued random variable $Z$ in $\mathcal{M}^\infty(P)$: $Z$ is
$P$-almost-everywhere measurable and $|Z|^r$ is $P$-integrable for every real exponent $r \ge 1$. -/
def HasAllMoments {S : Type*} [MeasurableSpace S] (Z : S → ℝ) (P : Measure S) : Prop :=
  AEMeasurable Z P ∧ ∀ r : ℝ, 1 ≤ r → Integrable (fun ω ↦ |Z ω| ^ r) P

theorem hasAllMoments_def {S : Type*} [MeasurableSpace S] (Z : S → ℝ) (P : Measure S) :
    HasAllMoments Z P ↔ AEMeasurable Z P ∧ ∀ r : ℝ, 1 ≤ r → Integrable (fun ω ↦ |Z ω| ^ r) P :=
  Iff.rfl

@[simp]
theorem hasAllMoments_iff {S : Type*} [MeasurableSpace S] {Z : S → ℝ} {P : Measure S} :
    HasAllMoments Z P ↔ AEMeasurable Z P ∧ ∀ r : ℝ, 1 ≤ r → Integrable (fun ω ↦ |Z ω| ^ r) P :=
  Iff.rfl

/-- `HasAllMoments` implies `Integrable Z P`. -/
theorem HasAllMoments.integrable {S : Type*} [MeasurableSpace S] {Z : S → ℝ} {P : Measure S}
    (hZ : HasAllMoments Z P) : Integrable Z P := by
  have h1 := hZ.2 1 le_rfl
  simp only [Real.rpow_one, ← Real.norm_eq_abs] at h1
  exact (integrable_norm_iff hZ.1.aestronglyMeasurable).mp h1

/-- Characterization of $\mathcal{M}^\infty(P)$ as $\bigcap_{1 \le r < \infty} L^r(P)$ via
Mathlib's `MemLp`. -/
theorem hasAllMoments_iff_forall_memLp {S : Type*} [MeasurableSpace S] {Z : S → ℝ}
    {P : Measure S} :
    HasAllMoments Z P ↔ ∀ r : ℝ, 1 ≤ r → MemLp Z (ENNReal.ofReal r) P := by
  constructor
  · rintro ⟨hZ_meas, hm⟩ r hr
    have hpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have h0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hint := hm r hr
    rw [← ENNReal.toReal_ofReal (le_trans zero_le_one hr)] at hint
    simpa [Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hZ_meas.aestronglyMeasurable h0 htop).mp
        (by simpa [Real.norm_eq_abs] using hint)
  · intro hmem
    have h1 := (hmem 1 le_rfl).aestronglyMeasurable.aemeasurable
    refine ⟨h1, fun r hr ↦ ?_⟩
    have hpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have h0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hint :=
      (integrable_norm_rpow_iff h1.aestronglyMeasurable h0 htop).mpr (hmem r hr)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (le_trans zero_le_one hr)] using hint

/-- Variant of `hasAllMoments_iff_forall_memLp` indexed by `p : ℝ≥0` with `1 ≤ p`. -/
theorem hasAllMoments_iff_forall_memLp_nnreal {S : Type*} [MeasurableSpace S] {Z : S → ℝ}
    {P : Measure S} :
    HasAllMoments Z P ↔ ∀ p : ℝ≥0, 1 ≤ p → MemLp Z p P := by
  rw [hasAllMoments_iff_forall_memLp]
  constructor
  · intro h p hp
    have hpr : (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hpr]
    exact h (p : ℝ) (by exact_mod_cast hp)
  · intro h r hr
    set p : ℝ≥0 := ⟨r, le_trans zero_le_one hr⟩
    have hp1 : (1 : ℝ≥0) ≤ p := by exact_mod_cast hr
    have hpr : ENNReal.ofReal r = (p : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [hpr]
    exact h p hp1

/-- On a finite measure space, $\mathcal{L}^\infty(P) \subseteq \mathcal{M}^\infty(P)$. -/
theorem MemLp.hasAllMoments {S : Type*} [MeasurableSpace S] {P : Measure S} [IsFiniteMeasure P]
    {Z : S → ℝ} (hZ : MemLp Z ⊤ P) : HasAllMoments Z P :=
  hasAllMoments_iff_forall_memLp.mpr fun _ _ ↦ hZ.mono_exponent le_top

/-- Identically distributed random variables share membership in $\mathcal{M}^\infty$. -/
theorem IdentDistrib.hasAllMoments_iff {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {X : S → ℝ} {Y : T → ℝ} {P : Measure S} {Q : Measure T} (hXY : IdentDistrib X Y P Q) :
    HasAllMoments X P ↔ HasAllMoments Y Q := by
  constructor
  · rintro ⟨_, hm⟩
    refine ⟨hXY.aemeasurable_snd, fun r hr ↦ ?_⟩
    have hcomp : IdentDistrib (fun ω ↦ |X ω| ^ r) (fun ω ↦ |Y ω| ^ r) P Q :=
      hXY.comp (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
    exact hcomp.integrable_iff.mp (hm r hr)
  · rintro ⟨_, hm⟩
    refine ⟨hXY.aemeasurable_fst, fun r hr ↦ ?_⟩
    have hcomp : IdentDistrib (fun ω ↦ |X ω| ^ r) (fun ω ↦ |Y ω| ^ r) P Q :=
      hXY.comp (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
    exact hcomp.integrable_iff.mpr (hm r hr)

/-- Footnote 1 ($a = 0$ case): if $a = 0$, then $\nu = \delta_{(0, 0)}$, so any $(X, Y)$ with law
$\nu$ satisfies $X = Y = 0$ almost surely. -/
theorem ae_eq_zero_of_map_eq_couplingMeasure_of_posFirstMoment_eq_zero {S : Type*}
    [MeasurableSpace S] {P : Measure S} {f X Y : S → ℝ}
    (ha : posFirstMoment (P.map f) = 0)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = couplingMeasure (P.map f)) :
    (X =ᵐ[P] 0) ∧ (Y =ᵐ[P] 0) := by
  have hXY_aem : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX_meas.prodMk hY_meas
  have hX_map : P.map X = Measure.dirac 0 := by
    have hcomp : X = Prod.fst ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXY_aem,
      hXY, couplingMeasure_of_posFirstMoment_eq_zero ha, Measure.map_dirac' measurable_fst]
  have hY_map : P.map Y = Measure.dirac 0 := by
    have hcomp : Y = Prod.snd ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY_aem,
      hXY, couplingMeasure_of_posFirstMoment_eq_zero ha, Measure.map_dirac' measurable_snd]
  have hae_of_dirac : ∀ {Z : S → ℝ}, AEMeasurable Z P → P.map Z = Measure.dirac 0 → Z =ᵐ[P] 0 :=
    fun {Z} hZm hZmap ↦ by
      have hp : MeasurableSet {z : ℝ | z = 0} := by simp
      change ∀ᵐ ω ∂P, Z ω = 0
      rw [← ae_map_iff (p := fun z : ℝ ↦ z = 0) hZm hp, hZmap, ae_dirac_iff hp]
  exact ⟨hae_of_dirac hX_meas hX_map, hae_of_dirac hY_meas hY_map⟩

/-- If $\mu([-M, M]) = 1$ for a probability measure $\mu$ and $0 \le M$, then
$\mu_+((M, \infty)) = 0$ and $\mu_-((M, \infty)) = 0$. -/
theorem posPartMeasure_Ioi_eq_zero_of_measure_Icc_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hμM : μ (Icc (-M) M) = 1) :
    posPartMeasure μ (Ioi M) = 0 := by
  have hcompl : μ (Icc (-M) M)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top μ _), measure_univ, hμM, tsub_self]
  rw [posPartMeasure_apply μ measurableSet_Ioi]
  refine measure_mono_null ?_ hcompl
  rintro z ⟨hz1, _⟩
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
  exact Or.inr hz1

theorem negPartMeasure_Ioi_eq_zero_of_measure_Icc_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hμM : μ (Icc (-M) M) = 1) :
    negPartMeasure μ (Ioi M) = 0 := by
  have hcompl : μ (Icc (-M) M)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top μ _), measure_univ, hμM, tsub_self]
  rw [negPartMeasure_apply μ measurableSet_Ioi]
  refine measure_mono_null ?_ hcompl
  rintro z ⟨hz1, _⟩
  simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_Icc, not_and_or, not_le] at hz1 ⊢
  exact Or.inl (by linarith)

/-- As observed in Footnote 1 of `arXiv:2607.05460v1`, if $0 < x, y \le M$ and $u \in [-y, x)$,
then both $u$ and $R_{x, y} u$ lie in $[-M, M]$. -/
private theorem circleRotation_pair_mem_Icc_prod {x y u M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxM : x ≤ M) (hyM : y ≤ M) (hu : u ∈ Ico (-y) x) :
    (circleRotation x y u, u) ∈ Icc (-M) M ×ˢ Icc (-M) M := by
  have hrot := circleRotation_mem_Ico hx hy hu
  exact ⟨⟨by linarith [hrot.1], by linarith [hrot.2]⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩

/-- If an integrable mean-zero probability measure $\mu$ satisfies $\mu([-M, M]) = 1$ with
$0 \le M$, then its coupling measure $\nu$ satisfies $\nu([-M, M]^2) = 1$. -/
theorem couplingMeasure_Icc_prod_Icc_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) {M : ℝ} (hM : 0 ≤ M)
    (hμM : μ (Icc (-M) M) = 1) :
    couplingMeasure μ (Icc (-M) M ×ˢ Icc (-M) M) = 1 := by
  have : IsProbabilityMeasure (couplingMeasure μ) :=
    isProbabilityMeasure_couplingMeasure h_int h_zero
  suffices hcompl : couplingMeasure μ (Icc (-M) M ×ˢ Icc (-M) M)ᶜ = 0 by
    have hmeas : MeasurableSet (Icc (-M) M ×ˢ Icc (-M) M) :=
      measurableSet_Icc.prod measurableSet_Icc
    have huniv := measure_add_measure_compl (μ := couplingMeasure μ) hmeas
    rw [hcompl, add_zero, measure_univ] at huniv
    exact huniv
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-M) M ×ˢ Icc (-M) M :=
    ⟨⟨by linarith, hM⟩, ⟨by linarith, hM⟩⟩
  by_cases ha : posFirstMoment μ = 0
  · rw [couplingMeasure_of_posFirstMoment_eq_zero ha,
      Measure.dirac_apply' _ (measurableSet_Icc.prod measurableSet_Icc).compl]
    simp [hM]
  · rw [couplingMeasure_of_posFirstMoment_ne_zero ha]
    have hmeas_c : MeasurableSet (Icc (-M) M ×ˢ Icc (-M) M)ᶜ :=
      (measurableSet_Icc.prod measurableSet_Icc).compl
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hmeas_c, smul_eq_mul]
    rw [Measure.bind_apply hmeas_c measurable_rotationFiberMeasure.aemeasurable]
    have hpos_M := posPartMeasure_Ioi_eq_zero_of_measure_Icc_eq_one hμM
    have hneg_M := negPartMeasure_Ioi_eq_zero_of_measure_Icc_eq_one hμM
    have hae_le_pos : ∀ᵐ x ∂posPartMeasure μ, 0 < x ∧ x ≤ M := by
      have hle : ∀ᵐ x ∂posPartMeasure μ, x ≤ M := by
        rw [ae_iff]
        have hset : {a : ℝ | ¬ a ≤ M} = Ioi M := by
          ext a
          simp
        rw [hset]
        exact hpos_M
      exact (ae_pos_posPartMeasure μ).and hle
    have hae_le_neg : ∀ᵐ y ∂negPartMeasure μ, 0 < y ∧ y ≤ M := by
      have hle : ∀ᵐ y ∂negPartMeasure μ, y ≤ M := by
        rw [ae_iff]
        have hset : {a : ℝ | ¬ a ≤ M} = Ioi M := by
          ext a
          simp
        rw [hset]
        exact hneg_M
      exact (ae_pos_negPartMeasure μ).and hle
    have hp : MeasurableSet {p : ℝ × ℝ | (0 < p.1 ∧ p.1 ≤ M) ∧ (0 < p.2 ∧ p.2 ≤ M)} :=
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    have hae_prod :
        ∀ᵐ p ∂(posPartMeasure μ).prod (negPartMeasure μ),
          (0 < p.1 ∧ p.1 ≤ M) ∧ (0 < p.2 ∧ p.2 ≤ M) := by
      rw [Measure.ae_prod_iff_ae_ae hp]
      exact hae_le_pos.mono fun _ hx ↦ hae_le_neg.mono fun _ hy ↦ ⟨hx, hy⟩
    have hzero_ae :
        (fun p : ℝ × ℝ ↦ rotationFiberMeasure p (Icc (-M) M ×ˢ Icc (-M) M)ᶜ) =ᵐ[
            (posPartMeasure μ).prod (negPartMeasure μ)] fun _ ↦ 0 := by
      refine hae_prod.mono fun p hp' ↦ ?_
      rcases p with ⟨x, y⟩
      rcases hp' with ⟨⟨hx0, hxM⟩, ⟨hy0, hyM⟩⟩
      dsimp only
      have hpair : Measurable fun u : ℝ ↦ (circleRotation x y u, u) :=
        (measurable_circleRotation_apply x y).prodMk measurable_id
      rw [rotationFiberMeasure_of_pos hx0 hy0, Measure.map_apply hpair hmeas_c,
        Measure.restrict_apply (hpair hmeas_c)]
      have hempty :
          (fun u : ℝ ↦ (circleRotation x y u, u)) ⁻¹' (Icc (-M) M ×ˢ Icc (-M) M)ᶜ ∩
              Ico (-y) x = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro hnot hu
        exact False.elim (hnot (circleRotation_pair_mem_Icc_prod hx0 hy0 hxM hyM hu))
      rw [hempty, measure_empty]
    rw [lintegral_congr_ae hzero_ae, lintegral_const, zero_mul, mul_zero]
    simp [hM]

/-- Footnote 1 ($\mathcal{L}^\infty$ preservation): if $f \in \mathcal{L}^\infty(P)$ has mean zero
and $(X, Y)$ has joint law $\nu = \mathrm{couplingMeasure}(P_f)$, then both $X$ and $Y$ belong to
$\mathcal{L}^\infty(P)$. -/
theorem memLp_top_of_map_eq_couplingMeasure {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {f X Y : S → ℝ}
    (hf : MemLp f ⊤ P) (h_zero : ∫ ω, f ω ∂P = 0)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = couplingMeasure (P.map f)) :
    MemLp X ⊤ P ∧ MemLp Y ⊤ P := by
  have hf_aem : AEMeasurable f P := hf.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_aem).mpr inferInstance
  have hf_int : Integrable f P := hf.integrable le_top
  have hμ_int : Integrable id (P.map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf_aem).mpr hf_int
  have hμ_zero : ∫ z, z ∂P.map f = 0 := by
    change ∫ z : ℝ, id z ∂P.map f = 0
    rw [integral_map hf_aem aestronglyMeasurable_id]
    exact h_zero
  set M : ℝ := max 0 (eLpNormEssSup f P).toReal
  have hM_nonneg : 0 ≤ M := le_max_left 0 _
  have htop : eLpNormEssSup f P ≠ ⊤ :=
    (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top).ne
  have hf_ae_le : ∀ᵐ ω ∂P, |f ω| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := P)] with ω hω
    have hle : |f ω| ≤ (eLpNormEssSup f P).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal htop, ← Real.eNorm_eq_ofReal_abs]
      exact hω
    exact hle.trans (le_max_right 0 _)
  have hμM : P.map f (Icc (-M) M) = 1 := by
    rw [Measure.map_apply_of_aemeasurable hf_aem measurableSet_Icc]
    set g : S → ℝ := hf_aem.mk f
    have hmeas_g : MeasurableSet (g ⁻¹' Icc (-M) M) :=
      hf_aem.measurable_mk measurableSet_Icc
    have hae_set : f ⁻¹' Icc (-M) M =ᵐ[P] g ⁻¹' Icc (-M) M := by
      filter_upwards [hf_aem.ae_eq_mk] with ω hω
      dsimp only [g]
      simp only [mem_preimage, hω]
    have hae_g : ∀ᵐ ω ∂P, ω ∈ g ⁻¹' Icc (-M) M := by
      filter_upwards [hf_ae_le, hf_aem.ae_eq_mk] with ω hω hmk
      dsimp only [g]
      rw [mem_preimage, ← hmk]
      exact abs_le.mp hω
    have hcompl_g : P (g ⁻¹' Icc (-M) M)ᶜ = 0 := ae_iff.mp hae_g
    have huniv_g := measure_add_measure_compl (μ := P) hmeas_g
    rw [hcompl_g, add_zero, measure_univ] at huniv_g
    rw [measure_congr hae_set]
    exact huniv_g
  have hνM : couplingMeasure (P.map f) (Icc (-M) M ×ˢ Icc (-M) M) = 1 :=
    couplingMeasure_Icc_prod_Icc_eq_one hμ_int hμ_zero hM_nonneg hμM
  have hXY_aem : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX_meas.prodMk hY_meas
  have hP_box : P ((fun ω ↦ (X ω, Y ω)) ⁻¹' (Icc (-M) M ×ˢ Icc (-M) M)) = 1 := by
    rw [← Measure.map_apply_of_aemeasurable hXY_aem (measurableSet_Icc.prod measurableSet_Icc), hXY]
    exact hνM
  set hpair_mk : S → ℝ × ℝ := hXY_aem.mk (fun ω ↦ (X ω, Y ω))
  have hmeas_box : MeasurableSet (hpair_mk ⁻¹' (Icc (-M) M ×ˢ Icc (-M) M)) :=
    hXY_aem.measurable_mk (measurableSet_Icc.prod measurableSet_Icc)
  have hae_box_set :
      (fun ω ↦ (X ω, Y ω)) ⁻¹' (Icc (-M) M ×ˢ Icc (-M) M) =ᵐ[P]
        hpair_mk ⁻¹' (Icc (-M) M ×ˢ Icc (-M) M) := by
    filter_upwards [hXY_aem.ae_eq_mk] with ω hω
    dsimp only [hpair_mk]
    simp only [mem_preimage, hω]
  rw [measure_congr hae_box_set] at hP_box
  have hcompl_box : P (hpair_mk ⁻¹' (Icc (-M) M ×ˢ Icc (-M) M))ᶜ = 0 := by
    rw [measure_compl hmeas_box (measure_ne_top P _), measure_univ, hP_box, tsub_self]
  have hae_box : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ Icc (-M) M ×ˢ Icc (-M) M := by
    have hae_mk : ∀ᵐ ω ∂P, ω ∈ hpair_mk ⁻¹' (Icc (-M) M ×ˢ Icc (-M) M) :=
      ae_iff.mp hcompl_box
    filter_upwards [hae_mk, hXY_aem.ae_eq_mk] with ω hω hmk
    dsimp only [hpair_mk] at hω
    rwa [mem_preimage, ← hmk] at hω
  refine ⟨memLp_top_of_bound hX_meas.aestronglyMeasurable M ?_,
    memLp_top_of_bound hY_meas.aestronglyMeasurable M ?_⟩
  · filter_upwards [hae_box] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hω.1
  · filter_upwards [hae_box] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hω.2

/-- Set integral of $|u|^r$ over $[-y, x)$ for $x, y > 0$ and $r \ge 0$ equals
$\frac{x^{r + 1} + y^{r + 1}}{r + 1}$. -/
private theorem lintegral_abs_rpow_Ico {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) :
    ∫⁻ u in Ico (-y) x, ENNReal.ofReal (|u| ^ r) ∂volume =
      ENNReal.ofReal ((x ^ (r + 1) + y ^ (r + 1)) / (r + 1)) := by
  have hcont : Continuous fun u : ℝ ↦ |u| ^ r :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hr
  have hint_on : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Ico (-y) x) volume :=
    hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ico (-y) x)] fun u : ℝ ↦ |u| ^ r :=
    Filter.Eventually.of_forall fun u ↦ Real.rpow_nonneg (abs_nonneg u) r
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg]
  congr 1
  rw [MeasureTheory.integral_Ico_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -y) (b := 0) (c := x)
    (hcont.intervalIntegrable (-y) 0) (hcont.intervalIntegrable 0 x)
  rw [← hsplit]
  have hleft : (∫ u in (-y)..0, |u| ^ r) = y ^ (r + 1) / (r + 1) := by
    have hcongr : (∫ u in (-y)..0, |u| ^ r) = ∫ u in (-y)..0, (-u) ^ r := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonpos hu.2]
    rw [hcongr, intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ u ^ r), neg_zero, neg_neg,
      integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ (r + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero]
  have hright : (∫ u in (0 : ℝ)..x, |u| ^ r) = x ^ (r + 1) / (r + 1) := by
    have hcongr : (∫ u in (0 : ℝ)..x, |u| ^ r) = ∫ u in (0 : ℝ)..x, u ^ r := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hx.le] at hu
      rw [abs_of_nonneg hu.1]
    rw [hcongr, integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ (r + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero]
  rw [hleft, hright]
  ring

/-- When $f \in \mathcal{M}^\infty(P)$, both $\int_{(0, \infty)} x^{r + 1} \, \mu_+(dx)$ and
$\int_{(0, \infty)} y^{r + 1} \, \mu_-(dy)$ are finite for every $r \ge 0$. -/
theorem integrable_rpow_add_one_posPartMeasure {μ : Measure ℝ}
    (h_int : ∀ s : ℝ, 1 ≤ s → Integrable (fun z : ℝ ↦ |z| ^ s) μ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ x ^ (r + 1)) (posPartMeasure μ) := by
  have hs : Integrable (fun z : ℝ ↦ |z| ^ (r + 1)) μ := h_int (r + 1) (by linarith)
  have hres : Integrable (fun x : ℝ ↦ |x| ^ (r + 1)) (posPartMeasure μ) := by
    rw [posPartMeasure_def]
    exact hs.restrict
  refine hres.congr ?_
  filter_upwards [ae_pos_posPartMeasure μ] with x hx
  rw [abs_of_pos hx]

theorem integrable_rpow_add_one_negPartMeasure {μ : Measure ℝ}
    (h_int : ∀ s : ℝ, 1 ≤ s → Integrable (fun z : ℝ ↦ |z| ^ s) μ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun y : ℝ ↦ y ^ (r + 1)) (negPartMeasure μ) := by
  have hs : Integrable (fun z : ℝ ↦ |z| ^ (r + 1)) μ := h_int (r + 1) (by linarith)
  have hres : Integrable (fun y : ℝ ↦ |y| ^ (r + 1)) (negPartMeasure μ) := by
    rw [negPartMeasure_def,
      integrable_map_measure
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable)
        measurable_neg.aemeasurable]
    simpa [Function.comp_def, abs_neg] using hs.restrict
  refine hres.congr ?_
  filter_upwards [ae_pos_negPartMeasure μ] with y hy
  rw [abs_of_pos hy]

/-- Moment identity from Footnote 1 of `arXiv:2607.05460v1`: for an integrable mean-zero law
$\mu$ with $a > 0$, all $r \ge 1$ moments under $\mu$ being finite, the second-coordinate $r$-th
moment under $\nu$ is finite and satisfies
\[
  \int_{\mathbb{R}^2} |v|^r \, \nu(d(u, v)) =
    \frac{1}{a(r + 1)} \left[
      \mu_-((0, \infty)) \int_{(0, \infty)} x^{r + 1} \, \mu_+(dx) +
      \mu_+((0, \infty)) \int_{(0, \infty)} y^{r + 1} \, \mu_-(dy)
    \right].
\] -/
theorem integral_abs_rpow_snd_couplingMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) (ha : 0 < posFirstMoment μ)
    (hM : ∀ s : ℝ, 1 ≤ s → Integrable (fun z : ℝ ↦ |z| ^ s) μ) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun q : ℝ × ℝ ↦ |q.2| ^ r) (couplingMeasure μ) ∧
      ∫ q : ℝ × ℝ, |q.2| ^ r ∂couplingMeasure μ =
        (posFirstMoment μ * (r + 1))⁻¹ *
          ((negPartMeasure μ (Ioi 0)).toReal * ∫ x, x ^ (r + 1) ∂posPartMeasure μ +
            (posPartMeasure μ (Ioi 0)).toReal * ∫ y, y ^ (r + 1) ∂negPartMeasure μ) := by
  have : IsProbabilityMeasure (couplingMeasure μ) :=
    isProbabilityMeasure_couplingMeasure h_int h_zero
  have hr0 : 0 ≤ r := by linarith
  have hcont : Continuous fun q : ℝ × ℝ ↦ |q.2| ^ r :=
    (continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hr0
  have hint_pos : Integrable (fun x : ℝ ↦ x ^ (r + 1)) (posPartMeasure μ) :=
    integrable_rpow_add_one_posPartMeasure hM hr0
  have hint_neg : Integrable (fun y : ℝ ↦ y ^ (r + 1)) (negPartMeasure μ) :=
    integrable_rpow_add_one_negPartMeasure hM hr0
  have hpos_univ : posPartMeasure μ (Ioi 0) = posPartMeasure μ univ := by
    have hdiff := measure_add_measure_compl (μ := posPartMeasure μ)
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    have hc : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext x; simp
    rw [hc, posPartMeasure_Iic_zero, add_zero] at hdiff
    exact hdiff
  have hneg_univ : negPartMeasure μ (Ioi 0) = negPartMeasure μ univ := by
    have hdiff := measure_add_measure_compl (μ := negPartMeasure μ)
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    have hc : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext y; simp
    rw [hc, negPartMeasure_Iic_zero, add_zero] at hdiff
    exact hdiff
  have hlint_pos :
      ∫⁻ x, ENNReal.ofReal (x ^ (r + 1)) ∂posPartMeasure μ =
        ENNReal.ofReal (∫ x, x ^ (r + 1) ∂posPartMeasure μ) := by
    have hnn : 0 ≤ᵐ[posPartMeasure μ] fun x : ℝ ↦ x ^ (r + 1) :=
      (ae_pos_posPartMeasure μ).mono fun x hx ↦ Real.rpow_nonneg hx.le (r + 1)
    exact (ofReal_integral_eq_lintegral_ofReal hint_pos hnn).symm
  have hlint_neg :
      ∫⁻ y, ENNReal.ofReal (y ^ (r + 1)) ∂negPartMeasure μ =
        ENNReal.ofReal (∫ y, y ^ (r + 1) ∂negPartMeasure μ) := by
    have hnn : 0 ≤ᵐ[negPartMeasure μ] fun y : ℝ ↦ y ^ (r + 1) :=
      (ae_pos_negPartMeasure μ).mono fun y hy ↦ Real.rpow_nonneg hy.le (r + 1)
    exact (ofReal_integral_eq_lintegral_ofReal hint_neg hnn).symm
  have ha_ne : posFirstMoment μ ≠ 0 := ha.ne'
  have hlint_eq :
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|q.2| ^ r) ∂couplingMeasure μ =
        ENNReal.ofReal
          ((posFirstMoment μ * (r + 1))⁻¹ *
            ((negPartMeasure μ (Ioi 0)).toReal * ∫ x, x ^ (r + 1) ∂posPartMeasure μ +
              (posPartMeasure μ (Ioi 0)).toReal * ∫ y, y ^ (r + 1) ∂negPartMeasure μ)) := by
    rw [couplingMeasure_of_posFirstMoment_ne_zero ha_ne]
    have hm_rpow : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.2| ^ r) :=
      ENNReal.measurable_ofReal.comp hcont.measurable
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm_rpow]
    have h0_pow : (|((0 : ℝ), (0 : ℝ)).2| ^ r) = 0 := by
      simp [Real.zero_rpow (by linarith : r ≠ 0)]
    rw [h0_pow, ENNReal.ofReal_zero]
    simp only [smul_eq_mul, mul_zero, zero_add]
    rw [Measure.lintegral_bind measurable_rotationFiberMeasure.aemeasurable hm_rpow.aemeasurable]
    have hfiber_ae :
        (fun p : ℝ × ℝ ↦ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|q.2| ^ r) ∂rotationFiberMeasure p) =ᵐ[
            (posPartMeasure μ).prod (negPartMeasure μ)]
          fun p : ℝ × ℝ ↦
            ENNReal.ofReal (p.1 ^ (r + 1) / (r + 1)) +
              ENNReal.ofReal (p.2 ^ (r + 1) / (r + 1)) := by
      have hp : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd)
      have hae_pos :
          ∀ᵐ p ∂(posPartMeasure μ).prod (negPartMeasure μ), 0 < p.1 ∧ 0 < p.2 := by
        rw [Measure.ae_prod_iff_ae_ae hp]
        exact (ae_pos_posPartMeasure μ).mono fun _ hx ↦
          (ae_pos_negPartMeasure μ).mono fun _ hy ↦ ⟨hx, hy⟩
      refine hae_pos.mono fun p hp' ↦ ?_
      rcases p with ⟨x, y⟩
      rcases hp' with ⟨hx, hy⟩
      dsimp only
      have hpair : Measurable fun u : ℝ ↦ (circleRotation x y u, u) :=
        (measurable_circleRotation_apply x y).prodMk measurable_id
      rw [rotationFiberMeasure_of_pos hx hy, lintegral_map hm_rpow hpair]
      conv_lhs =>
        rw [lintegral_abs_rpow_Ico hx hy hr0,
          ENNReal.ofReal_div_of_pos (by linarith : 0 < r + 1),
          ENNReal.ofReal_add (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _),
          ENNReal.add_div]
      rw [← ENNReal.ofReal_div_of_pos (by linarith : 0 < r + 1),
        ← ENNReal.ofReal_div_of_pos (by linarith : 0 < r + 1)]
    rw [lintegral_congr_ae hfiber_ae]
    have hm_x : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (r + 1) / (r + 1)) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_fst.pow_const (r + 1)).div_const (r + 1)))
    rw [lintegral_add_left (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (r + 1) / (r + 1))) hm_x]
    have hp_pos : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    have hae_pos :
        ∀ᵐ p ∂(posPartMeasure μ).prod (negPartMeasure μ), 0 < p.1 ∧ 0 < p.2 := by
      rw [Measure.ae_prod_iff_ae_ae hp_pos]
      exact (ae_pos_posPartMeasure μ).mono fun _ hx ↦
        (ae_pos_negPartMeasure μ).mono fun _ hy ↦ ⟨hx, hy⟩
    have hm_pow : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ (r + 1)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (r + 1))
    have hprod1 :
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 ^ (r + 1) / (r + 1))
            ∂(posPartMeasure μ).prod (negPartMeasure μ) =
          negPartMeasure μ (Ioi 0) *
            (ENNReal.ofReal (∫ x, x ^ (r + 1) ∂posPartMeasure μ) / ENNReal.ofReal (r + 1)) := by
      have hcongr :
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (r + 1) / (r + 1))) =ᵐ[
              (posPartMeasure μ).prod (negPartMeasure μ)]
            fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (r + 1)) / ENNReal.ofReal (r + 1) :=
        hae_pos.mono fun _ _ ↦ ENNReal.ofReal_div_of_pos (by linarith)
      rw [lintegral_congr_ae hcongr]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_prod
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (r + 1)) * (ENNReal.ofReal (r + 1))⁻¹)
        ((ENNReal.measurable_ofReal.comp
          (measurable_fst.pow_const (r + 1))).mul_const _).aemeasurable]
      simp only [lintegral_const]
      rw [lintegral_mul_const _ (hm_pow.mul_const _),
        lintegral_mul_const _ hm_pow, hlint_pos, hneg_univ, mul_comm]
    have hprod2 :
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.2 ^ (r + 1) / (r + 1))
            ∂(posPartMeasure μ).prod (negPartMeasure μ) =
          posPartMeasure μ (Ioi 0) *
            (ENNReal.ofReal (∫ y, y ^ (r + 1) ∂negPartMeasure μ) / ENNReal.ofReal (r + 1)) := by
      have hcongr :
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (r + 1) / (r + 1))) =ᵐ[
              (posPartMeasure μ).prod (negPartMeasure μ)]
            fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (r + 1)) / ENNReal.ofReal (r + 1) :=
        hae_pos.mono fun _ _ ↦ ENNReal.ofReal_div_of_pos (by linarith)
      rw [lintegral_congr_ae hcongr]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_prod
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (r + 1)) * (ENNReal.ofReal (r + 1))⁻¹)
        ((ENNReal.measurable_ofReal.comp
          (measurable_snd.pow_const (r + 1))).mul_const _).aemeasurable]
      simp only [lintegral_const]
      rw [lintegral_mul_const _ hm_pow, hlint_neg, hpos_univ, mul_comm]
    rw [hprod1, hprod2]
    have hpos_ne_top : posPartMeasure μ (Ioi 0) ≠ ⊤ := measure_ne_top _ _
    have hneg_ne_top : negPartMeasure μ (Ioi 0) ≠ ⊤ := measure_ne_top _ _
    have hr_pos : 0 < r + 1 := by linarith
    have hpos_int_nn : 0 ≤ ∫ x, x ^ (r + 1) ∂posPartMeasure μ :=
      integral_nonneg_of_ae ((ae_pos_posPartMeasure μ).mono fun x hx ↦ Real.rpow_nonneg hx.le _)
    have hneg_int_nn : 0 ≤ ∫ y, y ^ (r + 1) ∂negPartMeasure μ :=
      integral_nonneg_of_ae ((ae_pos_negPartMeasure μ).mono fun y hy ↦ Real.rpow_nonneg hy.le _)
    have h_alg :
        (posFirstMoment μ * (r + 1))⁻¹ *
          ((negPartMeasure μ (Ioi 0)).toReal * ∫ x, x ^ (r + 1) ∂posPartMeasure μ +
            (posPartMeasure μ (Ioi 0)).toReal * ∫ y, y ^ (r + 1) ∂negPartMeasure μ) =
        (posFirstMoment μ)⁻¹ * ((negPartMeasure μ (Ioi 0)).toReal *
          ((∫ x, x ^ (r + 1) ∂posPartMeasure μ) / (r + 1))) +
        (posFirstMoment μ)⁻¹ * ((posPartMeasure μ (Ioi 0)).toReal *
          ((∫ y, y ^ (r + 1) ∂negPartMeasure μ) / (r + 1))) := by
      generalize ∫ x, x ^ (r + 1) ∂posPartMeasure μ = A
      generalize ∫ y, y ^ (r + 1) ∂negPartMeasure μ = B
      rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hterm1_nn :
        0 ≤ (posFirstMoment μ)⁻¹ * ((negPartMeasure μ (Ioi 0)).toReal *
          ((∫ x, x ^ (r + 1) ∂posPartMeasure μ) / (r + 1))) :=
      mul_nonneg (inv_nonneg.mpr ha.le)
        (mul_nonneg ENNReal.toReal_nonneg (div_nonneg hpos_int_nn hr_pos.le))
    have hterm2_nn :
        0 ≤ (posFirstMoment μ)⁻¹ * ((posPartMeasure μ (Ioi 0)).toReal *
          ((∫ y, y ^ (r + 1) ∂negPartMeasure μ) / (r + 1))) :=
      mul_nonneg (inv_nonneg.mpr ha.le)
        (mul_nonneg ENNReal.toReal_nonneg (div_nonneg hneg_int_nn hr_pos.le))
    rw [h_alg, ENNReal.ofReal_add hterm1_nn hterm2_nn,
      ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_div_of_pos hr_pos, ENNReal.ofReal_div_of_pos hr_pos,
      ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_toReal hpos_ne_top, ENNReal.ofReal_toReal hneg_ne_top, mul_add]
  have hfinite : (∫⁻ q : ℝ × ℝ, ‖|q.2| ^ r‖ₑ ∂couplingMeasure μ) < ⊤ := by
    have hcongr :
        (fun q : ℝ × ℝ ↦ ‖|q.2| ^ r‖ₑ) = fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.2| ^ r) := by
      ext q
      exact Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg q.2) r)
    rw [hcongr, hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hint_q : Integrable (fun q : ℝ × ℝ ↦ |q.2| ^ r) (couplingMeasure μ) :=
    ⟨hcont.aestronglyMeasurable, hfinite⟩
  refine ⟨hint_q, ?_⟩
  have hnn_q : 0 ≤ᵐ[couplingMeasure μ] fun q : ℝ × ℝ ↦ |q.2| ^ r :=
    Filter.Eventually.of_forall fun q ↦ Real.rpow_nonneg (abs_nonneg q.2) r
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_q hnn_q
  rw [hlint_eq] at hofReal
  have hpos_int_nn : 0 ≤ ∫ x, x ^ (r + 1) ∂posPartMeasure μ :=
    integral_nonneg_of_ae ((ae_pos_posPartMeasure μ).mono fun x hx ↦ Real.rpow_nonneg hx.le _)
  have hneg_int_nn : 0 ≤ ∫ y, y ^ (r + 1) ∂negPartMeasure μ :=
    integral_nonneg_of_ae ((ae_pos_negPartMeasure μ).mono fun y hy ↦ Real.rpow_nonneg hy.le _)
  have hrhs_nn :
      0 ≤ (posFirstMoment μ * (r + 1))⁻¹ *
        ((negPartMeasure μ (Ioi 0)).toReal * ∫ x, x ^ (r + 1) ∂posPartMeasure μ +
          (posPartMeasure μ (Ioi 0)).toReal * ∫ y, y ^ (r + 1) ∂negPartMeasure μ) :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg ha.le (by linarith)))
      (add_nonneg (mul_nonneg ENNReal.toReal_nonneg hpos_int_nn)
        (mul_nonneg ENNReal.toReal_nonneg hneg_int_nn))
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_q) hrhs_nn).mp hofReal

/-- Footnote 1 ($\mathcal{M}^\infty$ preservation): if $f \in \mathcal{M}^\infty(P)$ has mean zero
and $(X, Y)$ has joint law $\nu = \mathrm{couplingMeasure}(P_f)$, then both $X$ and $Y$ belong to
$\mathcal{M}^\infty(P)$. -/
theorem hasAllMoments_of_map_eq_couplingMeasure {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {f X Y : S → ℝ}
    (hf : HasAllMoments f P) (h_zero : ∫ ω, f ω ∂P = 0)
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = couplingMeasure (P.map f)) :
    HasAllMoments X P ∧ HasAllMoments Y P := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.1).mpr inferInstance
  have hf_int : Integrable f P := hf.integrable
  have hμ_int : Integrable id (P.map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf.1).mpr hf_int
  have hμ_zero : ∫ z, z ∂P.map f = 0 := by
    change ∫ z : ℝ, id z ∂P.map f = 0
    rw [integral_map hf.1 aestronglyMeasurable_id]
    exact h_zero
  have hM_law : ∀ s : ℝ, 1 ≤ s → Integrable (fun z : ℝ ↦ |z| ^ s) (P.map f) := fun s hs ↦ by
    rw [integrable_map_measure
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable) hf.1]
    exact hf.2 s hs
  have hY_law : HasLaw Y ((couplingMeasure (P.map f)).map Prod.snd) P := by
    refine ⟨hY_meas, ?_⟩
    rw [← hXY, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hX_meas.prodMk hY_meas)]
    rfl
  have hX_law : HasLaw X ((couplingMeasure (P.map f)).map Prod.fst) P := by
    refine ⟨hX_meas, ?_⟩
    rw [← hXY, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hX_meas.prodMk hY_meas)]
    rfl
  have hXY_id : IdentDistrib X Y P P := by
    refine hX_law.identDistrib ?_
    rw [map_fst_couplingMeasure_eq_map_snd]
    exact hY_law
  have hY_moments : HasAllMoments Y P := by
    refine ⟨hY_meas, fun r hr ↦ ?_⟩
    by_cases ha : posFirstMoment (P.map f) = 0
    · have hP_Y : P.map Y = Measure.dirac 0 := by
        rw [hY_law.map_eq, couplingMeasure_of_posFirstMoment_eq_zero ha,
          Measure.map_dirac' measurable_snd]
      have h_id_Y : IdentDistrib Y (fun _ : ℝ ↦ (0 : ℝ)) P (Measure.dirac 0) :=
        ⟨hY_meas, aemeasurable_const, by rw [hP_Y, Measure.map_const, measure_univ, one_smul]⟩
      have h_comp : IdentDistrib (fun ω ↦ |Y ω| ^ r) (fun _ : ℝ ↦ |(0 : ℝ)| ^ r)
          P (Measure.dirac 0) :=
        h_id_Y.comp (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
      exact h_comp.integrable_iff.mpr (integrable_const _)
    · have ha_pos : 0 < posFirstMoment (P.map f) :=
        lt_of_le_of_ne (posFirstMoment_nonneg (P.map f)) (Ne.symm ha)
      have hint_nu :=
        (integral_abs_rpow_snd_couplingMeasure hμ_int hμ_zero ha_pos hM_law hr).1
      rw [← hXY] at hint_nu
      have hcomp_eq :
          (fun q : ℝ × ℝ ↦ |q.2| ^ r) ∘ (fun ω : S ↦ (X ω, Y ω)) = fun ω : S ↦ |Y ω| ^ r := rfl
      rw [← hcomp_eq]
      exact (integrable_map_measure
        (((continuous_abs.comp continuous_snd).rpow_const fun _ ↦
          Or.inr (by linarith)).aestronglyMeasurable)
        (hX_meas.prodMk hY_meas)).mp hint_nu
  exact ⟨IdentDistrib.hasAllMoments_iff hXY_id |>.mpr hY_moments, hY_moments⟩

/-- Moment identity on $(S, P)$ from Footnote 1 of `arXiv:2607.05460v1`: when $a > 0$,
$f \in \mathcal{M}^\infty(P)$, and $P_{(X, Y)} = \nu$, both $|X|^r$ and $|Y|^r$ are
$P$-integrable for all $r \ge 1$ and satisfy
\[
  \mathbb{E}[|X|^r] = \mathbb{E}[|Y|^r] =
    \frac{1}{a(r + 1)} \left[
      \mu_-((0, \infty)) \int_0^\infty x^{r + 1} \, \mu_+(dx) +
      \mu_+((0, \infty)) \int_0^\infty y^{r + 1} \, \mu_-(dy)
    \right].
\] -/
theorem integral_abs_rpow_eq_of_map_eq_couplingMeasure {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {f X Y : S → ℝ}
    (hf : HasAllMoments f P) (h_zero : ∫ ω, f ω ∂P = 0)
    (ha : 0 < posFirstMoment (P.map f))
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = couplingMeasure (P.map f))
    {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun ω ↦ |X ω| ^ r) P ∧
      Integrable (fun ω ↦ |Y ω| ^ r) P ∧
      ∫ ω, |X ω| ^ r ∂P = ∫ ω, |Y ω| ^ r ∂P ∧
      ∫ ω, |Y ω| ^ r ∂P =
        (posFirstMoment (P.map f) * (r + 1))⁻¹ *
          ((negPartMeasure (P.map f) (Ioi 0)).toReal *
              ∫ x in Ioi 0, x ^ (r + 1) ∂posPartMeasure (P.map f) +
            (posPartMeasure (P.map f) (Ioi 0)).toReal *
              ∫ y in Ioi 0, y ^ (r + 1) ∂negPartMeasure (P.map f)) := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.1).mpr inferInstance
  have hμ_int : Integrable id (P.map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf.1).mpr hf.integrable
  have hμ_zero : ∫ z, z ∂P.map f = 0 := by
    change ∫ z : ℝ, id z ∂P.map f = 0
    rw [integral_map hf.1 aestronglyMeasurable_id]
    exact h_zero
  have hM_law : ∀ s : ℝ, 1 ≤ s → Integrable (fun z : ℝ ↦ |z| ^ s) (P.map f) := fun s hs ↦ by
    rw [integrable_map_measure
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable) hf.1]
    exact hf.2 s hs
  obtain ⟨_, h_nu_eq⟩ := integral_abs_rpow_snd_couplingMeasure hμ_int hμ_zero ha hM_law hr
  obtain ⟨hX_all, hY_all⟩ :=
    hasAllMoments_of_map_eq_couplingMeasure hf h_zero hX_meas hY_meas hXY
  have hX_law : HasLaw X ((couplingMeasure (P.map f)).map Prod.fst) P := by
    refine ⟨hX_meas, ?_⟩
    rw [← hXY, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hX_meas.prodMk hY_meas)]
    rfl
  have hY_law : HasLaw Y ((couplingMeasure (P.map f)).map Prod.snd) P := by
    refine ⟨hY_meas, ?_⟩
    rw [← hXY, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hX_meas.prodMk hY_meas)]
    rfl
  have hXY_id : IdentDistrib X Y P P := by
    refine hX_law.identDistrib ?_
    rw [map_fst_couplingMeasure_eq_map_snd]
    exact hY_law
  have h_pow_id : IdentDistrib (fun ω ↦ |X ω| ^ r) (fun ω ↦ |Y ω| ^ r) P P :=
    hXY_id.comp (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hY_int_eq : ∫ ω, |Y ω| ^ r ∂P = ∫ q : ℝ × ℝ, |q.2| ^ r ∂couplingMeasure (P.map f) := by
    have hcont : Continuous fun q : ℝ × ℝ ↦ |q.2| ^ r :=
      (continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by linarith)
    have hcomp_eq : (fun q : ℝ × ℝ ↦ |q.2| ^ r) ∘ (fun ω : S ↦ (X ω, Y ω)) =
        fun ω : S ↦ |Y ω| ^ r := rfl
    rw [← hXY, integral_map (hX_meas.prodMk hY_meas) hcont.aestronglyMeasurable]
  refine ⟨hX_all.2 r hr, hY_all.2 r hr, h_pow_id.integral_eq, ?_⟩
  rw [hY_int_eq, h_nu_eq, setIntegral_Ioi_posPartMeasure, setIntegral_Ioi_negPartMeasure]

end Papers.arxiv_2607_05460
