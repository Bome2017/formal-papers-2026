module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.Assumptions

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Regular Dense Subclasses for `arXiv:2608.19717v1`

Formalizes the density results in Section 7 of `arXiv:2608.19717v1` (`main.tex` lines 1872–2016):
1. Density of `𝒜 := separableOpenIntervalSpan T (compactFourierFunSet E ℂ)` in `L_{p,q}` and
   `L_{p,q,loc}` (`\eqref{20230220 30}`; the paper writes `L_{p,q}` with outer temporal exponent
   `p` and inner spatial exponent `q`, matching `weightedMixedELpNorm q p`).
2. Density of `(1 / √w) 𝒜` (`invSqrtWeightSpan T w`) in `L_{2,loc}(w)` (`Corollary \ref{dense
   cor}`, Part 1), and the sharp repaired density theorem for strong source compatibility
   (`\eqref{20260401 01}`) under `Assumption \ref{main as 3}` (see `DenseCorCounterexample.lean` for
   the counterexample showing `\eqref{20260811 01}` alone is insufficient).

## Main declarations

* `Papers.«arxiv-2608.19717».memMixedLp_swap_of_mem_compactFourierSpan`,
  `Papers.«arxiv-2608.19717».memWeightedMixedLp_of_mem_compactFourierSpan`,
  `Papers.«arxiv-2608.19717».memWeightedMixedLpLoc_of_mem_compactFourierSpan`,
  `Papers.«arxiv-2608.19717».exists_mem_compactFourierSpan_weightedMixedELpNorm_sub_lt`,
  `Papers.«arxiv-2608.19717».exists_mem_compactFourierSpan_weightedMixedELpNorm_sub_lt_loc`,
  `Papers.«arxiv-2608.19717».exists_seq_mem_compactFourierSpan_tendstoWeightedMixedLpLoc`.
* `Papers.«arxiv-2608.19717».invSqrtWeightSpan`,
  `Papers.«arxiv-2608.19717».invSqrtWeightSpan_subset_memWeightedMixedLpLoc`,
  `Papers.«arxiv-2608.19717».exists_mem_invSqrtWeightSpan_weightedMixedELpNorm_sub_lt_loc`,
  `Papers.«arxiv-2608.19717».exists_seq_mem_invSqrtWeightSpan_tendstoWeightedMixedLpLoc`.
* `Papers.«arxiv-2608.19717».invSqrtWeightSpan_subset_strongSourceCompatible`,
  `Papers.«arxiv-2608.19717».exists_mem_strongSourceCompatible_sub_lt_loc`,
  `Papers.«arxiv-2608.19717».exists_seq_mem_strongSourceCompatible_tendstoWeightedMixedLpLoc`.

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{20230220 30}` (Section 7 first theorem): `exists_mem_compactFourierSpan_*`,
    `exists_seq_mem_compactFourierSpan_tendstoWeightedMixedLpLoc`.
  * `\label{dense cor}` Part 1: `invSqrtWeightSpan`,
    `invSqrtWeightSpan_subset_memWeightedMixedLpLoc`,
    `exists_mem_invSqrtWeightSpan_weightedMixedELpNorm_sub_lt_loc`,
    `exists_seq_mem_invSqrtWeightSpan_tendstoWeightedMixedLpLoc`.
  * `\label{dense cor}` Part 2 (repaired under `Assumption \ref{main as 3}`):
    `invSqrtWeightSpan_subset_strongSourceCompatible`,
    `exists_mem_strongSourceCompatible_sub_lt_loc`,
    `exists_seq_mem_strongSourceCompatible_tendstoWeightedMixedLpLoc`.

## Formalization notes

See `Papers/arxiv-2608.19717/DenseCorCounterexample.lean` and `Papers/arxiv-2608.19717/README.md`
regarding the missing `Assumption \ref{main as 3}` hypothesis in the statement of
`Corollary \ref{dense cor}` Part 2.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ENNReal SchwartzMap

namespace Papers.arxiv_2608_19717

private lemma eNorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma eq_of_sq_eq_ennreal {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  have h' : a ^ (2 : ℝ) = b ^ (2 : ℝ) := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using h
  exact le_antisymm ((ENNReal.rpow_le_rpow_iff zero_lt_two).mp h'.le)
    ((ENNReal.rpow_le_rpow_iff zero_lt_two).mp h'.symm.le)

private lemma setLIntegral_le_sqrt_mul_lintegral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) {g : α → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S)) :
    ∫⁻ x in S, g x ∂μ ≤ (μ S) ^ (1 / 2 : ℝ) * (∫⁻ x in S, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  have hhc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (f := fun _ ↦ (1 : ℝ≥0∞)) (μ.restrict S) hhc
    measurable_const.aemeasurable hg
  simpa only [Pi.mul_apply, one_mul, one_div, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] using hh

private lemma schwartz_finset_sum_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → 𝓢(E, ℂ)) (x : E) :
    ((∑ i ∈ s, f i : 𝓢(E, ℂ)) x) = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

section DensityOfTestTensorSpan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Joint measurability of elements in `separableOpenIntervalSpan T (compactFourierFunSet E ℂ)`. -/
theorem aestronglyMeasurable_compactFourierSpan (μ : Measure ℝ) {T q : ℝ≥0∞}
    {g : ℝ × E → ℂ} (hg : g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ)) :
    AEStronglyMeasurable g (μ.prod volume) :=
  aestronglyMeasurable_of_mem_separableOpenIntervalSpan μ
    (fun _ hφ ↦ (memLp_of_mem_compactFourierFunSet q hφ).aestronglyMeasurable) hg

/-- Every element of `separableOpenIntervalSpan T (compactFourierFunSet E ℂ)` belongs to the
canonical unweighted mixed-norm space
`MemMixedLp (g ∘ Prod.swap) q p volume (volume.restrict (IooENN T))` for all `1 ≤ p, q ≤ ∞`. -/
theorem memMixedLp_swap_of_mem_compactFourierSpan {T p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {g : ℝ × E → ℂ} (hg : g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ)) :
    MemMixedLp (g ∘ Prod.swap) q p volume (volume.restrict (IooENN T)) := by
  let μT := volume.restrict (IooENN T)
  rcases mem_separableOpenIntervalSpan_compactFourierFunSet_iff.mp hg with
    ⟨n, a, b, φ, _, _, rfl⟩
  let term : Fin n → E × ℝ → ℂ :=
    fun i z ↦ (Ioo (a i) (b i)).indicator (fun _ ↦ φ i z.1) z.2
  have hterm : ∀ i : Fin n, MemMixedLp (term i) q p volume μT := by
    intro i
    have hm : AEStronglyMeasurable (term i) (volume.prod μT) := by
      rw [show term i = ((univ : Set E) ×ˢ Ioo (a i) (b i)).indicator (fun z : E × ℝ ↦ φ i z.1)
        from funext fun ⟨x, t⟩ ↦ by by_cases ht : t ∈ Ioo (a i) (b i) <;> simp [term, ht]]
      exact (φ i).continuous.aestronglyMeasurable.comp_fst.indicator
        (MeasurableSet.univ.prod measurableSet_Ioo)
    refine ⟨hm, ?_⟩
    rw [eMixedLpNorm_def, show (fun t : ℝ ↦ eLpNorm (fun x : E ↦ term i (x, t)) q volume) =
        (Ioo (a i) (b i)).indicator (fun _ ↦ eLpNorm (φ i : E → ℂ) q volume) from
      funext fun t ↦ by by_cases ht : t ∈ Ioo (a i) (b i) <;> simp [term, ht]]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
      ((eLpNorm_indicator_const_le (eLpNorm (φ i : E → ℂ) q volume) p
        measurableSet_Ioo.nullMeasurableSet).trans_lt ?_)
    rw [eNorm_eq_self]; exact ENNReal.mul_lt_top ((φ i).memLp q volume).eLpNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_Ioo_lt_top.ne)
  suffices h : ∀ s : Finset (Fin n),
      MemMixedLp (fun z : E × ℝ ↦ ∑ i ∈ s, term i z) q p volume μT from h Finset.univ
  classical
  intro s; induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun z : E × ℝ ↦ ∑ i ∈ (∅ : Finset (Fin n)), term i z) = 0 := by ext; simp
    exact h0 ▸ MemMixedLp.zero
  | insert j s hjs ih =>
    have hadd : (fun z : E × ℝ ↦ ∑ i ∈ insert j s, term i z) =
        term j + fun z : E × ℝ ↦ ∑ i ∈ s, term i z :=
      funext fun z ↦ Finset.sum_insert hjs
    exact hadd ▸ (hterm j).add hq hp ih

/-- Every element of `separableOpenIntervalSpan T (compactFourierFunSet E ℂ)` lies in
`MemWeightedMixedLp q p (volume.restrict (IooENN T)) (fun _ ↦ 1)` for `1 ≤ p ≤ ∞` and
`1 ≤ q < ∞`. -/
theorem memWeightedMixedLp_of_mem_compactFourierSpan {T p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    {g : ℝ × E → ℂ} (hg : g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ)) :
    MemWeightedMixedLp q p (volume.restrict (IooENN T)) (fun _ ↦ 1) g := by
  let μT := volume.restrict (IooENN T)
  have hg_meas := aestronglyMeasurable_compactFourierSpan (q := q) μT hg
  refine ⟨hg_meas, ?_⟩
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow (zero_lt_one.trans_le hq).ne' hq_top
    aemeasurable_const hg_meas]
  have hswap := (memMixedLp_swap_of_mem_compactFourierSpan hp hq hg).2
  rw [eMixedLpNorm_swap] at hswap
  refine lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae (hg_meas.prodMk_left.mono fun t ht ↦ ?_)))
    hswap
  simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
  exact eLpNorm_eNorm (fun x ↦ g (t, x)) ht

/-- Every element of `separableOpenIntervalSpan T (compactFourierFunSet E ℂ)` lies in
`MemWeightedMixedLpLoc T q p (fun _ ↦ 1)` for `1 ≤ p ≤ ∞` and `1 ≤ q < ∞`. -/
theorem memWeightedMixedLpLoc_of_mem_compactFourierSpan {T p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    {g : ℝ × E → ℂ} (hg : g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ)) :
    MemWeightedMixedLpLoc T q p (fun _ ↦ 1) g := fun T' hT' ↦ by
  have hg_glob := memWeightedMixedLp_of_mem_compactFourierSpan hp hq hq_top hg
  have hμ_le : volume.restrict (Ioo 0 T') ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  exact ⟨hg_glob.1.mono_measure (Measure.prod_mono hμ_le le_rfl),
    (weightedMixedELpNorm_mono_measure q p hμ_le _ g).trans_lt hg_glob.2⟩

/-- **Global mixed-norm density of `separableOpenIntervalSpan T (compactFourierFunSet E ℂ)`**:
approximates any `f ∈ MemWeightedMixedLp q p (volume.restrict (IooENN T)) (fun _ ↦ 1)`
arbitrarily closely in `weightedMixedELpNorm q p` for `1 ≤ p, q < ∞`. -/
theorem exists_mem_compactFourierSpan_weightedMixedELpNorm_sub_lt
    {T p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {f : ℝ × E → ℂ} (hf : MemWeightedMixedLp q p (volume.restrict (IooENN T)) (fun _ ↦ 1) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ),
      weightedMixedELpNorm q p (volume.restrict (IooENN T)) (fun _ ↦ 1) (f - g) <
        ENNReal.ofReal ε := by
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ⟨0, zero_mem_separableOpenIntervalSpan 0 _, ?_⟩
    rw [weightedMixedELpNorm_def, show volume.restrict (IooENN 0) = 0 by simp [IooENN_zero],
      eLpNorm_measure_zero]; exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨g, hg_span, hg_lt⟩ :=
    exists_mem_separableOpenIntervalSpan_compactFourier_eMixedLpNorm_sub_lt
      (pos_iff_ne_zero.mpr hT0) hp_top hq_top hf.1
      ((weightedMixedELpNorm_one_eq_eMixedLpNorm_swap q p _ f).symm ▸ hf.2) hε
  exact ⟨g, hg_span, by rwa [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap]⟩

/-- **Local mixed-norm density of `separableOpenIntervalSpan T (compactFourierFunSet E ℂ)`**:
on `(0, T')` (`T' ∈ IooENN T`), approximates any
`f ∈ MemWeightedMixedLp q p (volume.restrict (Ioo 0 T')) (fun _ ↦ 1)` arbitrarily closely in
`weightedMixedELpNorm q p` for `1 ≤ p, q < ∞`. -/
theorem exists_mem_compactFourierSpan_weightedMixedELpNorm_sub_lt_loc
    {T : ℝ≥0∞} {T' : ℝ} (hT' : T' ∈ IooENN T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {f : ℝ × E → ℂ} (hf : MemWeightedMixedLp q p (volume.restrict (Ioo 0 T')) (fun _ ↦ 1) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ),
      weightedMixedELpNorm q p (volume.restrict (Ioo 0 T')) (fun _ ↦ 1) (f - g) <
        ENNReal.ofReal ε := by
  obtain ⟨g, _, hg_span, hg_lt⟩ :=
    exists_mem_separableOpenIntervalSpan_compactFourier_eMixedLpNorm_sub_lt_loc
      hT'.1 hT'.2 hp_top hq_top hf.1
      ((weightedMixedELpNorm_one_eq_eMixedLpNorm_swap q p _ f).symm ▸ hf.2) hε
  exact ⟨g, hg_span, by rwa [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap]⟩

/-- **Sequential local mixed-norm density of
`separableOpenIntervalSpan T (compactFourierFunSet E ℂ)`**: every
`f ∈ MemWeightedMixedLpLoc T q p (fun _ ↦ 1)` (`1 ≤ p, q < ∞`) is the
`TendstoWeightedMixedLpLoc` limit of a sequence in
`separableOpenIntervalSpan T (compactFourierFunSet E ℂ)`. -/
theorem exists_seq_mem_compactFourierSpan_tendstoWeightedMixedLpLoc
    {T p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {f : ℝ × E → ℂ} (hf : MemWeightedMixedLpLoc T q p (fun _ ↦ 1) f) :
    ∃ g : ℕ → ℝ × E → ℂ,
      (∀ n : ℕ, g n ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ)) ∧
      TendstoWeightedMixedLpLoc T q p (fun _ ↦ 1) g f := by
  rcases eq_or_ne T 0 with rfl | hT0
  · exact ⟨fun _ ↦ 0, fun _ ↦ zero_mem_separableOpenIntervalSpan 0 _,
      hf, fun _ ↦ memWeightedMixedLpLoc_zero _ _ _ _, fun _ hT' ↦ by simp [IooENN_zero] at hT'⟩
  obtain ⟨g, hg_span, hg_tend⟩ :=
    exists_seq_mem_separableOpenIntervalSpan_compactFourier_tendsto_loc
      (pos_iff_ne_zero.mpr hT0) hp_top hq_top (fun T' h0 hT' ↦ (hf T' ⟨h0, hT'⟩).1)
      fun T' h0 hT' ↦ (weightedMixedELpNorm_one_eq_eMixedLpNorm_swap q p _ f).symm ▸
        (hf T' ⟨h0, hT'⟩).2
  refine ⟨g, hg_span, hf,
    fun n ↦ memWeightedMixedLpLoc_of_mem_compactFourierSpan Fact.out Fact.out hq_top (hg_span n),
    fun T' hT' ↦ (hg_tend T' hT'.1 hT'.2).congr fun n ↦ ?_⟩
  exact (weightedMixedELpNorm_one_eq_eMixedLpNorm_swap q p _ (f - g n)).symm

end DensityOfTestTensorSpan

section InvSqrtWeightSpan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The scaled test span of functions `(t, x) ↦ (Real.sqrt (w t) : ℂ)⁻¹ * g (t, x)` with
`g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ)`. -/
@[expose]
def invSqrtWeightSpan (T : ℝ≥0∞) (w : ℝ → ℝ) : Set (ℝ × E → ℂ) :=
  {u | ∃ g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ),
    u = fun p : ℝ × E ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p}

/-- Definitional unfolding of `invSqrtWeightSpan`. -/
theorem invSqrtWeightSpan_def (T : ℝ≥0∞) (w : ℝ → ℝ) :
    invSqrtWeightSpan (E := E) T w =
      {u | ∃ g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ),
        u = fun p : ℝ × E ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p} := rfl

@[simp, grind =]
theorem mem_invSqrtWeightSpan {T : ℝ≥0∞} {w : ℝ → ℝ} {u : ℝ × E → ℂ} :
    u ∈ invSqrtWeightSpan T w ↔
      ∃ g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ),
        u = fun p : ℝ × E ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p := Iff.rfl

private lemma aestronglyMeasurable_sqrt_mul {μ : Measure ℝ} {w : ℝ → ℝ} (hw : AEMeasurable w μ)
    {f : ℝ × E → ℂ} (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable (fun p : ℝ × E ↦ (Real.sqrt (w p.1) : ℂ) * f p) (μ.prod volume) :=
  ((Complex.continuous_ofReal.measurable.comp
    Real.continuous_sqrt.measurable).comp_aemeasurable hw.comp_fst).aestronglyMeasurable.mul hf

private lemma aestronglyMeasurable_inv_sqrt_mul {μ : Measure ℝ} {w : ℝ → ℝ} (hw : AEMeasurable w μ)
    {g : ℝ × E → ℂ} (hg : AEStronglyMeasurable g (μ.prod volume)) :
    AEStronglyMeasurable (fun p : ℝ × E ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p) (μ.prod volume) :=
  ((measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
    Real.continuous_sqrt.measurable)).comp_aemeasurable hw.comp_fst).aestronglyMeasurable.mul hg

private lemma weightedMixedELpNorm_eq_one_sqrt_mul {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ t ∂μ, 0 < w t)
    {u : ℝ × E → ℂ} (hu : AEStronglyMeasurable u (μ.prod volume)) :
    weightedMixedELpNorm 2 2 μ (fun p : ℝ × E ↦ w p.1) u =
      weightedMixedELpNorm 2 2 μ (fun _ ↦ 1) (fun p : ℝ × E ↦ (Real.sqrt (w p.1) : ℂ) * u p) := by
  refine eq_of_sq_eq_ennreal ?_
  rw [weightedMixedELpNorm_two_two_time_weight_sq hw_meas hu,
    weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const
      (aestronglyMeasurable_sqrt_mul hw_meas hu)]
  refine lintegral_congr_ae (hw_pos.mono fun t hwt ↦ ?_); dsimp only
  have hsq_pos : 0 < Real.sqrt (w t) := Real.sqrt_pos.mpr hwt
  rw [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul,
    ← lintegral_const_mul' (ENNReal.ofReal (max (w t) 0)) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [max_eq_left hwt.le, eNorm_mul, mul_pow, eNorm_ofReal_of_nonneg hsq_pos.le,
    ← ENNReal.ofReal_pow hsq_pos.le, Real.sq_sqrt hwt.le]

/-- **Inclusion `(1 / √w) 𝒜 ⊆ L_{2,loc}(w)`**: under `IsQuasiDecreasingWeight`, every element
of `invSqrtWeightSpan T w` belongs to `MemWeightedMixedLpLoc T 2 2 (fun p ↦ w p.1)`. -/
theorem invSqrtWeightSpan_subset_memWeightedMixedLpLoc {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    (hw : IsQuasiDecreasingWeight T w Nw) :
    invSqrtWeightSpan T w ⊆
      {f : ℝ × E → ℂ | MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f} := by
  rintro u ⟨g, hg_span, rfl⟩ T' hT'
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hg_loc := memWeightedMixedLpLoc_of_mem_compactFourierSpan (E := E) one_le_two one_le_two
    ENNReal.ofNat_ne_top hg_span T' hT'
  have hw_m := hw.aemeasurable.mono_measure hμ_le; have hw_p := ae_mono hμ_le hw.ae_pos
  have hum := aestronglyMeasurable_inv_sqrt_mul hw_m hg_loc.1
  refine ⟨hum, ?_⟩
  have hae : (fun p : ℝ × E ↦ (Real.sqrt (w p.1) : ℂ) * (((Real.sqrt (w p.1) : ℂ)⁻¹) * g p)) =ᵐ[
      μT'.prod volume] g :=
    ((Measure.quasiMeasurePreserving_fst (μ := μT') (ν := (volume : Measure E))).ae hw_p).mono
      fun p hp ↦ by
        dsimp only; rw [← mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'), one_mul]
  rw [weightedMixedELpNorm_eq_one_sqrt_mul hw_m hw_p hum, weightedMixedELpNorm_congr_ae hae]
  exact hg_loc.2

private lemma weightedMixedELpNorm_sub_invSqrtWeight_eq {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ t ∂μ, 0 < w t) {f g : ℝ × E → ℂ}
    (hf : AEStronglyMeasurable f (μ.prod volume)) (hg : AEStronglyMeasurable g (μ.prod volume)) :
    weightedMixedELpNorm 2 2 μ (fun p : ℝ × E ↦ w p.1)
        (f - fun p : ℝ × E ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p) =
      weightedMixedELpNorm 2 2 μ (fun _ ↦ 1)
        ((fun p : ℝ × E ↦ (Real.sqrt (w p.1) : ℂ) * f p) - g) := by
  rw [weightedMixedELpNorm_eq_one_sqrt_mul hw_meas hw_pos
    (hf.sub (aestronglyMeasurable_inv_sqrt_mul hw_meas hg))]
  refine weightedMixedELpNorm_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := (volume : Measure E))).ae hw_pos] with p hp
  simp only [Pi.sub_apply]; rw [mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'), one_mul]

/-- **Local density of `(1 / √w) 𝒜`**: under `IsQuasiDecreasingWeight`, any function
`f ∈ L_{2}((0, T') × E, w)` (`T' ∈ IooENN T`) is approximated arbitrarily closely in the
weighted `L^2((0, T') × E, w)` norm by elements of `invSqrtWeightSpan T w`. -/
theorem exists_mem_invSqrtWeightSpan_weightedMixedELpNorm_sub_lt_loc
    {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} (hw : IsQuasiDecreasingWeight T w Nw)
    {T' : ℝ} (hT' : T' ∈ IooENN T) {f : ℝ × E → ℂ}
    (hf : MemWeightedMixedLp 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ invSqrtWeightSpan T w,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) (f - u) <
        ENNReal.ofReal ε := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hμ_le : volume.restrict (Ioo 0 T') ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hw_m := hw.aemeasurable.mono_measure hμ_le; have hw_p := ae_mono hμ_le hw.ae_pos
  have hf_sqrt : MemWeightedMixedLp 2 2 (volume.restrict (Ioo 0 T')) (fun _ ↦ 1)
      (fun p : ℝ × E ↦ (Real.sqrt (w p.1) : ℂ) * f p) := ⟨aestronglyMeasurable_sqrt_mul hw_m hf.1,
    by rw [← weightedMixedELpNorm_eq_one_sqrt_mul hw_m hw_p hf.1]; exact hf.2⟩
  obtain ⟨g, hg_span, hg_lt⟩ := exists_mem_compactFourierSpan_weightedMixedELpNorm_sub_lt_loc hT'
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hf_sqrt hε
  refine ⟨fun p : ℝ × E ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p, ⟨g, hg_span, rfl⟩, ?_⟩
  rwa [weightedMixedELpNorm_sub_invSqrtWeight_eq hw_m hw_p hf.1
    (aestronglyMeasurable_compactFourierSpan (q := 2) _ hg_span)]

/-- **Sequential local density of `(1 / √w) 𝒜`**: under `IsQuasiDecreasingWeight`, every
`f ∈ L_{2,loc}((0, T) × E, w)` is the `TendstoWeightedMixedLpLoc` limit of a sequence in
`invSqrtWeightSpan T w`. -/
theorem exists_seq_mem_invSqrtWeightSpan_tendstoWeightedMixedLpLoc
    {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} (hw : IsQuasiDecreasingWeight T w Nw) {f : ℝ × E → ℂ}
    (hf : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f) :
    ∃ u : ℕ → ℝ × E → ℂ, (∀ n : ℕ, u n ∈ invSqrtWeightSpan T w) ∧
      TendstoWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u f := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hf_sqrt : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1)
      (fun p : ℝ × E ↦ (Real.sqrt (w p.1) : ℂ) * f p) := fun T' hT' ↦ by
    have hμ_le : volume.restrict (Ioo 0 T') ≤ volume.restrict (IooENN T) :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    have hw_m := hw.aemeasurable.mono_measure hμ_le; have hw_p := ae_mono hμ_le hw.ae_pos
    exact ⟨aestronglyMeasurable_sqrt_mul hw_m (hf T' hT').1,
      by rw [← weightedMixedELpNorm_eq_one_sqrt_mul hw_m hw_p (hf T' hT').1]; exact (hf T' hT').2⟩
  obtain ⟨g, hg_span, hg_tend⟩ := exists_seq_mem_compactFourierSpan_tendstoWeightedMixedLpLoc
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top hf_sqrt
  refine ⟨fun n p ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g n p, fun n ↦ ⟨g n, hg_span n, rfl⟩, hf,
    fun n ↦ invSqrtWeightSpan_subset_memWeightedMixedLpLoc hw ⟨g n, hg_span n, rfl⟩,
    fun T' hT' ↦ (hg_tend.2.2 T' hT').congr fun n ↦ ?_⟩
  have hμ_le : volume.restrict (Ioo 0 T') ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  exact (weightedMixedELpNorm_sub_invSqrtWeight_eq (hw.aemeasurable.mono_measure hμ_le)
    (ae_mono hμ_le hw.ae_pos) (hf T' hT').1
    (aestronglyMeasurable_compactFourierSpan (q := 2) _ (hg_span n))).symm

end InvSqrtWeightSpan

section RepairedDenseCor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Inclusion `(1 / √w) 𝒜 ⊆ L_{2,loc}(w) ∩ ℱ⁻¹ L_{1,loc} ∩ {f | IsStrongSourceCompatible T ψ
f}`**: under `IsQuasiDecreasingWeight` and `IsWeightCompatibleLocallyIntegrableSymbol`,
`invSqrtWeightSpan T w` consists of strong-source-compatible functions in
`L_{2,loc}(w) ∩ ℱ⁻¹ L_{1,loc}`. -/
theorem invSqrtWeightSpan_subset_strongSourceCompatible {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    (hw : IsQuasiDecreasingWeight T w Nw) {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ : IsWeightCompatibleLocallyIntegrableSymbol T w ψ) :
    invSqrtWeightSpan T w ⊆
      {f : ℝ × E → ℂ |
        MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f ∧
        MemInvFourierLOneLoc T f ∧
        IsStrongSourceCompatible T ψ f} := by
  rintro u hu_span; refine ⟨invSqrtWeightSpan_subset_memWeightedMixedLpLoc hw hu_span, ?_⟩
  rcases eq_or_ne T 0 with rfl | hT0
  · exact ⟨fun _ hT' ↦ by simp [IooENN_zero] at hT', fun _ hT' ↦ by simp [IooENN_zero] at hT'⟩
  have hT : 0 < T := pos_iff_ne_zero.mpr hT0
  rcases hu_span with ⟨g, hg_span, rfl⟩
  let u : ℝ × E → ℂ := fun p ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p
  obtain ⟨a₀, b₀, ha₀_pos, hab₀, hb₀_T, _, n, a, b, f_sp, hab, hf_sp, hg_eq⟩ :=
    exists_time_support_subset_Ioo_of_mem_separableOpenIntervalSpan hT hg_span
  choose φ hφ_supp hφ_coe using fun i : Fin n ↦ hf_sp i
  let r_i : Fin n → ℝ := fun i ↦ ((hφ_supp i).isBounded.subset_ball 0).choose
  let R : ℝ := 1 + ∑ i : Fin n, (max (r_i i) 0 + 1)
  have hR_pos : 0 < R := by positivity
  have hR_supp : ∀ i : Fin n, ∀ ξ ∉ Metric.ball (0 : E) R,
      bochnerFourier (φ i : E → ℂ) ξ = 0 := fun i ξ hξ ↦ by
    by_contra hne
    have hmem_b := ((hφ_supp i).isBounded.subset_ball 0).choose_spec
      (subset_tsupport _ (Function.mem_support.mpr hne))
    have hi : max (r_i i) 0 + 1 ≤ ∑ j : Fin n, (max (r_i j) 0 + 1) :=
      Finset.single_le_sum (f := fun j ↦ max (r_i j) 0 + 1) (fun j _ ↦ by positivity)
        (Finset.mem_univ i)
    exact hξ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hmem_b).trans_le
      (by linarith [le_max_left (r_i i) 0])))
  let M_i : Fin n → ℝ := fun i ↦
    (SchwartzMap.seminorm ℝ 0 0) (SchwartzMap.bochnerFourierCLM E ℂ (φ i))
  have hM_bound : ∀ i : Fin n, ∀ ξ : E, ‖bochnerFourier (φ i : E → ℂ) ξ‖ ≤ M_i i := fun i ξ ↦ by
    simpa only [pow_zero, one_mul, SchwartzMap.bochnerFourierCLM_apply] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ (SchwartzMap.bochnerFourierCLM E ℂ (φ i)) 0 ξ
  obtain ⟨c, hc_pos, hc_ae⟩ := hw.exists_ae_ge_on_Ioo ⟨ha₀_pos.trans hab₀, hb₀_T⟩
  let μT := volume.restrict (IooENN T)
  let S_time : ℝ → 𝓢(E, ℂ) := fun s ↦ ((Real.sqrt (w s) : ℂ)⁻¹) •
    ∑ i : Fin n, (if s ∈ Ioo (a i) (b i) then (1 : ℂ) else 0) • φ i
  have hu_eq_S : ∀ s : ℝ, (fun x : E ↦ u (s, x)) = (S_time s : E → ℂ) := fun s ↦ by
    ext x; dsimp only [u, S_time]
    rw [congrFun hg_eq (s, x), smul_apply, schwartz_finset_sum_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, hφ_coe i]; by_cases hs : s ∈ Ioo (a i) (b i) <;> simp [hs]
  have hu_meas : AEStronglyMeasurable u (μT.prod volume) :=
    aestronglyMeasurable_inv_sqrt_mul hw.aemeasurable
      (aestronglyMeasurable_compactFourierSpan (q := 2) μT hg_span)
  have hu_mem : ∀ᵐ s ∂μT, MemLp (fun x : E ↦ u (s, x)) 2 volume :=
    .of_forall fun s ↦ by rw [hu_eq_S s]; exact (S_time s).memLp 2 volume
  let C_u : ℝ := (Real.sqrt c)⁻¹ * ∑ i : Fin n, max (M_i i) 0
  have hC_u_nonneg : 0 ≤ C_u := by positivity
  let indB : ℝ × E → ℝ≥0∞ :=
    (Ioo a₀ b₀ ×ˢ Metric.ball (0 : E) R).indicator fun _ ↦ ENNReal.ofReal C_u
  have hindB_m : Measurable indB :=
    measurable_const.indicator (measurableSet_Ioo.prod measurableSet_ball)
  have hc_ab : ∀ᵐ s ∂μT, s ∈ Ioo a₀ b₀ → c ≤ w s :=
    ae_mono Measure.restrict_le_self ((ae_restrict_iff' measurableSet_Ioo).mp
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ha₀_pos.le) le_rfl) hc_ae))
  have hFu_bound : ∀ᵐ s ∂μT, ∀ᵐ ξ : E ∂volume,
      ‖sliceBochnerFourier μT u (s, ξ)‖ₑ ≤ indB (s, ξ) := by
    filter_upwards [sliceBochnerFourier_ae_eq_bochnerFourier hu_meas hu_mem, hc_ab] with s hs_eq hcs
    refine (hs_eq (by rw [hu_eq_S s]; exact (S_time s).integrable)).mono fun ξ hξ ↦ ?_
    dsimp only at hξ
    rw [hξ, hu_eq_S s, ← SchwartzMap.bochnerFourierCLM_apply, map_smul, map_sum, smul_apply,
      schwartz_finset_sum_apply, smul_eq_mul]
    simp_rw [map_smul, smul_apply, smul_eq_mul, SchwartzMap.bochnerFourierCLM_apply]
    by_cases hs_mem : s ∈ Ioo a₀ b₀
    · by_cases hξ_mem : ξ ∈ Metric.ball (0 : E) R
      · dsimp only [indB]
        rw [indicator_of_mem (Set.mk_mem_prod hs_mem hξ_mem), ← ofReal_norm, norm_mul]
        have hinv : ‖(Real.sqrt (w s) : ℂ)⁻¹‖ ≤ (Real.sqrt c)⁻¹ := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact inv_anti₀ (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_le_sqrt (hcs hs_mem))
        have hsum_le : ‖∑ i : Fin n, (if s ∈ Ioo (a i) (b i) then (1 : ℂ) else 0) *
            bochnerFourier (φ i : E → ℂ) ξ‖ ≤ ∑ i : Fin n, max (M_i i) 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          split_ifs
          · exact (by simpa only [one_mul] using (hM_bound i ξ).trans (le_max_left _ _))
          · simp
        exact ENNReal.ofReal_le_ofReal (mul_le_mul hinv hsum_le (norm_nonneg _) (by positivity))
      · have hz : ∑ i : Fin n, (if s ∈ Ioo (a i) (b i) then (1 : ℂ) else 0) *
            bochnerFourier (φ i : E → ℂ) ξ = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hR_supp i ξ hξ_mem, mul_zero]
        rw [hz, mul_zero, eNorm_zero]; exact bot_le
    · have hz : ∑ i : Fin n, (if s ∈ Ioo (a i) (b i) then (1 : ℂ) else 0) *
          bochnerFourier (φ i : E → ℂ) ξ = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hni : s ∉ Ioo (a i) (b i) := fun h ↦
          hs_mem ⟨(hab i).1.trans_lt h.1, h.2.trans_le (hab i).2.2⟩
        simp [hni]
      rw [hz, mul_zero, eNorm_zero]; exact bot_le
  have hL1 : MemInvFourierLOneLoc T u := fun T' hT' ↦ by
    have hμ_le : volume.restrict (Ioo 0 T') ≤ μT :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    refine ⟨hu_meas.mono_measure (Measure.prod_mono hμ_le le_rfl), ae_mono hμ_le hu_mem, ?_⟩
    have hle : ∫⁻ s in Ioo 0 T', ∫⁻ ξ : E, ‖sliceBochnerFourier μT u (s, ξ)‖ₑ ∂volume ≤
        (ENNReal.ofReal C_u * volume (Metric.ball (0 : E) R)) * volume (Ioo a₀ b₀) := by
      refine (lintegral_mono' hμ_le le_rfl).trans ((lintegral_mono_ae
        (Filter.Eventually.mono hFu_bound fun _ hs ↦ lintegral_mono_ae hs)).trans
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_))
      have h_eq : ∀ s : ℝ, ∫⁻ ξ : E, indB (s, ξ) ∂volume = (Ioo a₀ b₀).indicator
          (fun _ ↦ ENNReal.ofReal C_u * volume (Metric.ball (0 : E) R)) s := fun s ↦ by
        by_cases hs : s ∈ Ioo a₀ b₀
        · rw [indicator_of_mem hs, ← setLIntegral_const (Metric.ball (0 : E) R),
            ← lintegral_indicator measurableSet_ball]
          exact lintegral_congr fun ξ ↦ by
            by_cases hξ : ξ ∈ Metric.ball (0 : E) R <;> simp [indB, hs, hξ]
        · rw [indicator_of_notMem hs]; simp [indB, hs]
      simp_rw [h_eq, lintegral_indicator measurableSet_Ioo, setLIntegral_const]
    exact hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) measure_Ioo_lt_top)
  refine ⟨hL1, fun t ht ↦ ?_⟩
  let μt := volume.restrict (Ioo 0 t)
  have hμt_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  let F := sliceBochnerFourier μT u
  let F₀ := (aestronglyMeasurable_sliceBochnerFourier μT u).mk F
  have hF₀_m := (aestronglyMeasurable_sliceBochnerFourier μT u).stronglyMeasurable_mk.measurable
  have hF_prod : ∀ᵐ p : ℝ × E ∂μt.prod volume, ‖F p‖ₑ ≤ indB p := by
    have hnull : (μt.prod volume) {p : ℝ × E | indB p < ‖F₀ p‖ₑ} = 0 := by
      rw [Measure.measure_prod_null (measurableSet_lt hindB_m hF₀_m.eNorm)]
      filter_upwards [ae_mono hμt_le hFu_bound, Measure.ae_ae_of_ae_prod
        (ae_mono (Measure.prod_mono hμt_le le_rfl)
          (aestronglyMeasurable_sliceBochnerFourier μT u).ae_eq_mk)] with s hs1 hs2
      rw [show Prod.mk s ⁻¹' {p : ℝ × E | indB p < ‖F₀ p‖ₑ} =
          {ξ : E | ¬ ‖F₀ (s, ξ)‖ₑ ≤ indB (s, ξ)} by ext; simp [not_le]]
      exact ae_iff.mp (Filter.Eventually.mono (hs1.and hs2) fun ξ ⟨h1, h2⟩ ↦ by
        dsimp only [F₀] at *; rwa [← h2])
    have hprod_le : ∀ᵐ p : ℝ × E ∂μt.prod volume, ‖F₀ p‖ₑ ≤ indB p :=
      ae_iff.mpr (by simpa only [not_le] using hnull)
    filter_upwards [hprod_le, ae_mono (Measure.prod_mono hμt_le le_rfl)
      (aestronglyMeasurable_sliceBochnerFourier μT u).ae_eq_mk] with p hp1 hp2
    dsimp only [F]; rw [hp2]; exact hp1
  have h_swap_le : ∀ᵐ ξ : E ∂volume, ∀ᵐ s : ℝ ∂μt, ‖F (s, ξ)‖ₑ ≤ indB (s, ξ) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := μt)).quasiMeasurePreserving.ae hF_prod)
  have hI_le : ∀ᵐ ξ : E ∂volume, ∀ ρ ∈ Ioo 0 t,
      ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume ≤
        (Ioo a₀ t).indicator (fun _ ↦ ENNReal.ofReal (C_u * t)) ρ *
          (Metric.ball (0 : E) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ := by
    filter_upwards [h_swap_le] with ξ hξ ρ hρ
    have hle1 : ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume ≤ ∫⁻ s in Ioo 0 ρ, indB (s, ξ) ∂volume :=
      lintegral_mono_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hρ.2.le) le_rfl) hξ)
    by_cases hρ_mem : ρ ∈ Ioo a₀ t
    · rw [indicator_of_mem hρ_mem]; by_cases hξB : ξ ∈ Metric.ball (0 : E) R
      · rw [indicator_of_mem hξB, mul_one]
        have hle2 : ∫⁻ s in Ioo 0 ρ, indB (s, ξ) ∂volume ≤
            ∫⁻ _ in Ioo 0 t, ENNReal.ofReal C_u ∂volume :=
          (lintegral_mono fun s ↦ Set.indicator_le_self _ _ _).trans
            (lintegral_mono_set (Ioo_subset_Ioo_right hρ.2.le))
        refine hle1.trans (hle2.trans_eq ?_)
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hC_u_nonneg]
      · rw [indicator_of_notMem hξB, mul_zero]; refine hle1.trans (le_of_eq ?_)
        have h0 : ∀ s : ℝ, indB (s, ξ) = 0 := fun s ↦ indicator_of_notMem
          (fun (h : (s, ξ) ∈ Ioo a₀ b₀ ×ˢ Metric.ball (0 : E) R) ↦ hξB h.2) _
        simp [h0]
    · have hρa : ρ ≤ a₀ := le_of_not_gt fun hlt ↦ hρ_mem ⟨hlt, hρ.2⟩
      rw [indicator_of_notMem hρ_mem, zero_mul]
      refine hle1.trans (le_of_eq (le_antisymm ?_ bot_le))
      have h0 : ∀ s ∈ Ioo 0 ρ, indB (s, ξ) = 0 := fun s hs ↦ indicator_of_notMem
        (fun (h : (s, ξ) ∈ Ioo a₀ b₀ ×ˢ Metric.ball (0 : E) R) ↦
          not_lt_of_ge (hs.2.le.trans hρa) h.1.1) _
      exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        (h0 s hs).le)).trans_eq lintegral_zero
  have hpart2 : ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ : E,
      ‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume ∂volume ∂volume < ⊤ := by
    have hbd : ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ : E,
        ‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume ∂volume ∂volume ≤
        ENNReal.ofReal (C_u * t) * ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖ψ (ρ, ξ)‖ₑ ∂volume ∂volume := by
      rw [← lintegral_const_mul' (ENNReal.ofReal (C_u * t)) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ ?_)
      rw [← lintegral_const_mul' (ENNReal.ofReal (C_u * t)) _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono_ae (hI_le.mono fun ξ hξ ↦ ?_)
      have hξ1 : ‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume ≤
          ‖ψ (ρ, ξ)‖ₑ * (ENNReal.ofReal (C_u * t) *
            (Metric.ball (0 : E) R).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ) :=
        mul_le_mul_of_nonneg_left ((hξ ρ hρ).trans (mul_le_mul_of_nonneg_right
          (Set.indicator_le_self (Ioo a₀ t) (fun _ ↦ ENNReal.ofReal (C_u * t)) ρ) bot_le)) bot_le
      by_cases hξB : ξ ∈ Metric.ball (0 : E) R
      · rw [indicator_of_mem hξB, mul_one] at hξ1
        rwa [indicator_of_mem hξB, mul_comm (ENNReal.ofReal (C_u * t))]
      · simp only [indicator_of_notMem hξB, mul_zero] at hξ1 ⊢; exact hξ1
    exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ le_self_add).trans_lt (hψ t ht R hR_pos)))
  obtain ⟨C_w, _, hCw_ae⟩ := hw.exists_ae_le_on_Ioo ha₀_pos ht
  let Φ : ℝ → ℝ≥0∞ := fun ρ ↦
    (∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (ρ, ξ)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
  have hsub_at : volume.restrict (Ioo a₀ t) ≤ μT :=
    Measure.restrict_mono ((Ioo_subset_Ioo_left ha₀_pos.le).trans (Ioo_subset_IooENN ht.2.le))
      le_rfl
  have hΦ_m : AEMeasurable Φ (volume.restrict (Ioo a₀ t)) :=
    (AEMeasurable.lintegral_prod_right' ((hψ_meas.mono_measure
      (Measure.prod_mono hsub_at Measure.restrict_le_self)).eNorm.pow_const 2)).pow_const _
  have h_cs : ∫⁻ ρ in Ioo a₀ t, Φ ρ ∂volume ≤
      (volume (Ioo a₀ t)) ^ (1 / 2 : ℝ) *
        (∫⁻ ρ in Ioo a₀ t, ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (ρ, ξ)‖ₑ ^ 2 ∂volume ∂volume) ^
          (1 / 2 : ℝ) := by
    refine (setLIntegral_le_sqrt_mul_lintegral_sq volume (Ioo a₀ t) hΦ_m).trans_eq ?_
    congr 2; refine lintegral_congr fun ρ ↦ ?_
    dsimp only [Φ]; rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have h_sq_bd : ∫⁻ ρ in Ioo a₀ t, ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (ρ, ξ)‖ₑ ^ 2 ∂volume ∂volume ≤
      ENNReal.ofReal (C_w / a₀ ^ 2) * ∫⁻ ρ in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
        ‖ψ (ρ, ξ)‖ₑ ^ 2 * (ENNReal.ofReal (ρ ^ 2) / ENNReal.ofReal (max (w ρ) 0)) ∂volume
        ∂volume := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (C_w / a₀ ^ 2)) _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (Ioo_subset_Ioo_left ha₀_pos.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hsub_at hw.ae_pos, hCw_ae] with
      ρ hρ hρ_pos hρ_le
    rw [← lintegral_const_mul' (ENNReal.ofReal (C_w / a₀ ^ 2)) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_; rw [mul_left_comm]; refine le_mul_of_one_le_right bot_le ?_
    rw [max_eq_left hρ_pos.le, ← ENNReal.ofReal_div_of_pos hρ_pos,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
    calc (1 : ℝ) ≤ (C_w / w ρ) * (ρ ^ 2 / a₀ ^ 2) :=
          one_le_mul_of_one_le_of_one_le ((one_le_div hρ_pos).mpr hρ_le)
            ((one_le_div (sq_pos_of_pos ha₀_pos)).mpr (pow_le_pow_left₀ ha₀_pos.le hρ.1.le 2))
      _ = (C_w / a₀ ^ 2) * (ρ ^ 2 / w ρ) := by ring
  have hΦ_fin : ∫⁻ ρ in Ioo a₀ t, Φ ρ ∂volume < ⊤ :=
    h_cs.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_Ioo_lt_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (h_sq_bd.trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top ((lintegral_mono fun _ ↦ lintegral_mono fun _ ↦ le_add_self).trans_lt
          (hψ t ht R hR_pos)))).ne))
  have hterm1_bd : ∫⁻ ρ in Ioo 0 t, (∫⁻ ξ : E,
      (‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)
      ∂volume ≤ ENNReal.ofReal (C_u * t) * ∫⁻ ρ in Ioo a₀ t, Φ ρ ∂volume := by
    have h1 : ∀ᵐ ρ ∂μt, (∫⁻ ξ : E, (‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ)
          ∂volume) ^ (1 / 2 : ℝ) ≤
        (Ioo a₀ t).indicator (fun ρ ↦ ENNReal.ofReal (C_u * t) * Φ ρ) ρ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have h_ind_ne :
          ((Ioo a₀ t).indicator (fun _ ↦ ENNReal.ofReal (C_u * t)) ρ) ^ (2 : ℝ) ≠ ⊤ := by
        by_cases hp : ρ ∈ Ioo a₀ t
        · simp [hp]
        · simp [hp]
      have hsq_le : ∫⁻ ξ : E, (‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ)
            ∂volume ≤
          ((Ioo a₀ t).indicator (fun _ ↦ ENNReal.ofReal (C_u * t)) ρ) ^ (2 : ℝ) *
            ∫⁻ ξ in Metric.ball (0 : E) R, ‖ψ (ρ, ξ)‖ₑ ^ 2 ∂volume := by
        rw [← lintegral_const_mul' _ _ h_ind_ne, ← lintegral_indicator measurableSet_ball]
        refine lintegral_mono_ae (hI_le.mono fun ξ hξ ↦ ?_)
        have hle := ENNReal.rpow_le_rpow
          (mul_le_mul_of_nonneg_left (hξ ρ hρ) (bot_le : (0 : ℝ≥0∞) ≤ ‖ψ (ρ, ξ)‖ₑ)) zero_le_two
        refine hle.trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        by_cases hξB : ξ ∈ Metric.ball (0 : E) R
        · simp [hξB]; ring
        · simp [hξB]
      have hr : (∫⁻ ξ : E, (‖ψ (ρ, ξ)‖ₑ * ∫⁻ s in Ioo 0 ρ, ‖F (s, ξ)‖ₑ ∂volume) ^ (2 : ℝ)
            ∂volume) ^ (1 / 2 : ℝ) ≤
          (Ioo a₀ t).indicator (fun _ ↦ ENNReal.ofReal (C_u * t)) ρ * Φ ρ := by
        refine (ENNReal.rpow_le_rpow hsq_le (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      by_cases hρ_mem : ρ ∈ Ioo a₀ t <;> simpa [hρ_mem] using hr
    refine (lintegral_mono_ae h1).trans
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_)
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul' (ENNReal.ofReal (C_u * t)) _ ENNReal.ofReal_ne_top]
  exact ⟨hterm1_bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΦ_fin), hpart2⟩

/-- **Density of strong-source-compatible data**: under `IsQuasiDecreasingWeight` and
`IsWeightCompatibleLocallyIntegrableSymbol`, the subspace
`L_{2,loc}(w) ∩ ℱ⁻¹ L_{1,loc} ∩ {f | IsStrongSourceCompatible T ψ f}` is dense in
`L_{2,loc}(w)` with respect to the weighted `L^2((0, T') × E, w)` norm for every
`T' ∈ IooENN T`. -/
theorem exists_mem_strongSourceCompatible_sub_lt_loc {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    (hw : IsQuasiDecreasingWeight T w Nw) {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ : IsWeightCompatibleLocallyIntegrableSymbol T w ψ)
    {T' : ℝ} (hT' : T' ∈ IooENN T) {f : ℝ × E → ℂ}
    (hf : MemWeightedMixedLp 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ × E → ℂ,
      MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u ∧
      MemInvFourierLOneLoc T u ∧
      IsStrongSourceCompatible T ψ u ∧
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) (f - u) <
        ENNReal.ofReal ε := by
  obtain ⟨u, hu_span, hu_lt⟩ :=
    exists_mem_invSqrtWeightSpan_weightedMixedELpNorm_sub_lt_loc hw hT' hf hε
  obtain ⟨hu_loc, hu_l1, hu_compat⟩ :=
    invSqrtWeightSpan_subset_strongSourceCompatible hw hψ_meas hψ hu_span
  exact ⟨u, hu_loc, hu_l1, hu_compat, hu_lt⟩

/-- **Sequential density of strong-source-compatible data**: under `IsQuasiDecreasingWeight` and
`IsWeightCompatibleLocallyIntegrableSymbol`, every `f ∈ L_{2,loc}(w)` is the
`TendstoWeightedMixedLpLoc` limit of a sequence in
`L_{2,loc}(w) ∩ ℱ⁻¹ L_{1,loc} ∩ {f | IsStrongSourceCompatible T ψ f}`. -/
theorem exists_seq_mem_strongSourceCompatible_tendstoWeightedMixedLpLoc
    {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} (hw : IsQuasiDecreasingWeight T w Nw) {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ : IsWeightCompatibleLocallyIntegrableSymbol T w ψ)
    {f : ℝ × E → ℂ} (hf : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f) :
    ∃ u : ℕ → ℝ × E → ℂ,
      (∀ n : ℕ, MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) (u n) ∧
        MemInvFourierLOneLoc T (u n) ∧ IsStrongSourceCompatible T ψ (u n)) ∧
      TendstoWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u f := by
  obtain ⟨u, hu_span, hu_tend⟩ := exists_seq_mem_invSqrtWeightSpan_tendstoWeightedMixedLpLoc hw hf
  exact ⟨u, fun n ↦ invSqrtWeightSpan_subset_strongSourceCompatible hw hψ_meas hψ (hu_span n),
    hu_tend⟩

end RepairedDenseCor

end Papers.arxiv_2608_19717
