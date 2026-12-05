module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19058.SubshiftYProperties

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Dynamics.BirkhoffSum.Average

/-!
# Forward and Backward Generic Points on Compact Metric Spaces

This module formalizes forward and backward generic points and constructs $\mu'$-generic points
$y \in Y$ for any ergodic $\sigma$-invariant probability measure $\mu'$ supported on $Y$,
following Sections 2 and 4 of Arantha Ranu, *Failure of the Gibbs inequality for continuous
potentials* (`arXiv:2601.19058`):

1. **Generic points**: `IsForwardBackwardGeneric` (Section 2, line 154) — forward and backward
   Birkhoff averages of every continuous observable $f : X \to \mathbb{R}$ converge to
   $\int f\,d\mu'$.
2. **Shifted cylinder $\pi$-system**: `shiftedWordCyl`, `isPiSystem_range_shiftedWordCyl`, and
   `generateFrom_range_shiftedWordCyl`.
3. **Existence of generic points**: `exists_isForwardBackwardGeneric_of_ergodic` — every ergodic
   $\sigma$-invariant probability measure supported on $Y$ admits a forward and backward generic
   point $y \in Y$.

## Main declarations

- `Papers.arxiv_2601_19058.IsForwardBackwardGeneric`,
- `Papers.arxiv_2601_19058.shiftedWordCyl`,
- `Papers.arxiv_2601_19058.exists_isForwardBackwardGeneric_of_ergodic`.

## Source correspondence

Corresponds to Section 2 (line 154) and Section 4 (lines 629–633) of
`main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology Uniformity

namespace Papers.arxiv_2601_19058

/-- A point $x \in \alpha$ is *forward and backward generic* for a homeomorphism
$T : \alpha \simeqₜ \alpha$ and an invariant probability measure $\eta$ if for every continuous
observable $f : \alpha \to \mathbb{R}$, both forward and backward Birkhoff averages converge to
$\int f\,d\eta$ (Section 2, line 154). -/
def IsForwardBackwardGeneric {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (T : α ≃ₜ α) (η : Measure α) (x : α) : Prop :=
  (∀ f : α → ℝ, Continuous f →
    Tendsto (fun N ↦ birkhoffAverage ℝ T f N x) atTop (𝓝 (∫ z, f z ∂η))) ∧
  (∀ f : α → ℝ, Continuous f →
    Tendsto (fun N ↦ birkhoffAverage ℝ T.symm f N x) atTop (𝓝 (∫ z, f z ∂η)))

theorem continuous_fullShiftMap_zpow (k : ℤ) :
    Continuous ⇑(fullShiftMap.toEquiv ^ k) := by
  induction k using Int.induction_on with
  | zero => simpa using continuous_id
  | succ m ih =>
    rw [zpow_add, zpow_one]
    exact ih.comp fullShiftMap.continuous
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    exact ih.comp fullShiftMap.symm.continuous

theorem fullShiftMap_zpow_apply (k : ℤ) (z : FullShiftSpace) (q : ℤ) :
    (fullShiftMap.toEquiv ^ k) z q = z (q + k) := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one]
    change (fullShiftMap.toEquiv ^ (m : ℤ)) (fullShiftMap z) q = z (q + ((m : ℤ) + 1))
    rw [ih, fullShiftMap_apply]
    exact congrArg z (by omega)
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    change (fullShiftMap.toEquiv ^ (-(m : ℤ))) (fullShiftMap.symm z) q = z (q + (-(m : ℤ) + -1))
    rw [ih, fullShiftMap_symm_apply]
    exact congrArg z (by omega)

theorem measurePreserving_fullShiftMap_symm {η : Measure FullShiftSpace}
    (hmp : MeasurePreserving fullShiftMap η η) :
    MeasurePreserving fullShiftMap.symm η η := by
  refine ⟨fullShiftMap.symm.continuous.measurable, ?_⟩
  calc η.map fullShiftMap.symm
      = (η.map fullShiftMap).map fullShiftMap.symm := by rw [hmp.map_eq]
    _ = η.map (fullShiftMap.symm ∘ fullShiftMap) :=
          Measure.map_map fullShiftMap.symm.continuous.measurable fullShiftMap.continuous.measurable
    _ = η := by
          have hid : (⇑fullShiftMap.symm : FullShiftSpace → FullShiftSpace) ∘ fullShiftMap = id :=
            funext fun z ↦ fullShiftMap.symm_apply_apply z
          rw [hid, Measure.map_id]

theorem measure_fullShiftMap_zpow_preimage {η : Measure FullShiftSpace}
    (hmp : MeasurePreserving fullShiftMap η η) (k : ℤ) {s : Set FullShiftSpace}
    (hs : MeasurableSet s) :
    η ((fullShiftMap.toEquiv ^ k) ⁻¹' s) = η s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hpre : (fullShiftMap.toEquiv ^ ((m : ℤ) + 1)) ⁻¹' s =
        fullShiftMap ⁻¹' ((fullShiftMap.toEquiv ^ (m : ℤ)) ⁻¹' s) := by
      ext z; simp [zpow_add]
    have hmeas : MeasurableSet ((fullShiftMap.toEquiv ^ (m : ℤ)) ⁻¹' s) :=
      hs.preimage (continuous_fullShiftMap_zpow _).measurable
    rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, ih]
  | pred m ih =>
    have hmp_symm := measurePreserving_fullShiftMap_symm hmp
    have hpre : (fullShiftMap.toEquiv ^ (-(m : ℤ) - 1)) ⁻¹' s =
        fullShiftMap.symm ⁻¹' ((fullShiftMap.toEquiv ^ (-(m : ℤ))) ⁻¹' s) := by
      ext z; simp [sub_eq_add_neg, zpow_add]
    have hmeas : MeasurableSet ((fullShiftMap.toEquiv ^ (-(m : ℤ))) ⁻¹' s) :=
      hs.preimage (continuous_fullShiftMap_zpow _).measurable
    rw [hpre, hmp_symm.measure_preimage hmeas.nullMeasurableSet, ih]

private theorem ergodic_fullShiftMap_symm {η : Measure FullShiftSpace}
    (herg : Ergodic fullShiftMap η) :
    Ergodic fullShiftMap.symm η := by
  refine Ergodic.of_preimage_eq (measurePreserving_fullShiftMap_symm herg.toMeasurePreserving)
    fun s hs hpre ↦ ?_
  have hpre' : fullShiftMap ⁻¹' s = s := by
    ext z
    simp only [Set.mem_preimage]
    have h1 := Set.ext_iff.mp hpre (fullShiftMap z)
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply] at h1
    exact h1.symm
  have hae := herg.aeconst_set hs.nullMeasurableSet
    (Filter.Eventually.of_forall fun z ↦ by rw [hpre'])
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] at hae
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  exact hae

/-- Cylinder $\{z \in Z : \forall i < |w|,\, z_{a + i} = w_i\}$ shifted to start at
$a \in \mathbb{Z}$. -/
def shiftedWordCyl (a : ℤ) (w : List Bool) : Set FullShiftSpace :=
  {z : FullShiftSpace | ∀ (i : ℕ) (hi : i < w.length), z (a + (i : ℤ)) = w[i]}

theorem shiftedWordCyl_eq_preimage (a : ℤ) (w : List Bool) :
    shiftedWordCyl a w = (fullShiftMap.toEquiv ^ a) ⁻¹' wordCyl w := by
  ext z
  simp only [shiftedWordCyl, Set.mem_ofPred_eq, Set.mem_preimage, mem_wordCyl_iff,
    fullShiftMap_zpow_apply, add_comm]

theorem isClopen_shiftedWordCyl (a : ℤ) (w : List Bool) : IsClopen (shiftedWordCyl a w) := by
  rw [shiftedWordCyl_eq_preimage]
  exact (isClopen_wordCyl w).preimage (continuous_fullShiftMap_zpow a)

/-- Symmetric cylinder $\{z \in Z : \forall k < 2m + 1,\, z_{-m + k} = f(k)\}$ centered at $0$. -/
def symmCylSet (m : ℕ) (f : Fin (2 * m + 1) → Bool) : Set FullShiftSpace :=
  {z : FullShiftSpace | ∀ k : Fin (2 * m + 1), z (-(m : ℤ) + (k.1 : ℤ)) = f k}

theorem symmCylSet_def (m : ℕ) (f : Fin (2 * m + 1) → Bool) :
    symmCylSet m f =
      {z : FullShiftSpace | ∀ k : Fin (2 * m + 1), z (-(m : ℤ) + (k.1 : ℤ)) = f k} := rfl

theorem symmCylSet_eq_preimage (m : ℕ) (f : Fin (2 * m + 1) → Bool) :
    symmCylSet m f = (fullShiftMap.toEquiv ^ (-(m : ℤ))) ⁻¹' wordCyl (List.ofFn f) := by
  ext z
  simp only [symmCylSet, Set.mem_ofPred_eq, Set.mem_preimage, mem_wordCyl_iff,
    List.length_ofFn, List.getElem_ofFn, fullShiftMap_zpow_apply]
  refine ⟨fun h i hi ↦ ?_, fun h k ↦ ?_⟩
  · have h1 := h ⟨i, hi⟩
    rwa [add_comm] at h1
  · have h1 := h k.1 k.isLt
    rwa [add_comm] at h1

theorem isClopen_symmCylSet (m : ℕ) (f : Fin (2 * m + 1) → Bool) : IsClopen (symmCylSet m f) := by
  rw [symmCylSet_eq_preimage]
  exact (isClopen_wordCyl _).preimage (continuous_fullShiftMap_zpow _)

theorem isPiSystem_range_symmCylSet :
    IsPiSystem (Set.range fun p : Σ m : ℕ, Fin (2 * m + 1) → Bool ↦ symmCylSet p.1 p.2) := by
  rintro _ ⟨⟨m₁, f₁⟩, rfl⟩ _ ⟨⟨m₂, f₂⟩, rfl⟩ ⟨z₀, hz₀₁, hz₀₂⟩
  let m := max m₁ m₂
  let f : Fin (2 * m + 1) → Bool := fun k ↦ z₀ (-(m : ℤ) + (k.1 : ℤ))
  refine ⟨⟨m, f⟩, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, symmCylSet, Set.mem_ofPred_eq, f]
  refine ⟨fun h ↦ ⟨fun k₁ ↦ ?_, fun k₂ ↦ ?_⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
  · have hm1 : m₁ ≤ m := le_max_left _ _
    have hnonneg : 0 ≤ -(m₁ : ℤ) + (k₁.1 : ℤ) + (m : ℤ) := by omega
    have hlt : (-(m₁ : ℤ) + (k₁.1 : ℤ) + (m : ℤ)).toNat < 2 * m + 1 := by
      have := k₁.isLt; zify [hnonneg]; omega
    let idx : Fin (2 * m + 1) := ⟨(-(m₁ : ℤ) + (k₁.1 : ℤ) + (m : ℤ)).toNat, hlt⟩
    have hidx_eq : -(m : ℤ) + (idx.1 : ℤ) = -(m₁ : ℤ) + (k₁.1 : ℤ) := by
      dsimp only [idx]; rw [Int.toNat_of_nonneg hnonneg]; ring
    calc z (-(m₁ : ℤ) + (k₁.1 : ℤ)) = z (-(m : ℤ) + (idx.1 : ℤ)) := congrArg z hidx_eq.symm
      _ = z₀ (-(m : ℤ) + (idx.1 : ℤ)) := h idx
      _ = z₀ (-(m₁ : ℤ) + (k₁.1 : ℤ)) := congrArg z₀ hidx_eq
      _ = f₁ k₁ := hz₀₁ k₁
  · have hm2 : m₂ ≤ m := le_max_right _ _
    have hnonneg : 0 ≤ -(m₂ : ℤ) + (k₂.1 : ℤ) + (m : ℤ) := by omega
    have hlt : (-(m₂ : ℤ) + (k₂.1 : ℤ) + (m : ℤ)).toNat < 2 * m + 1 := by
      have := k₂.isLt; zify [hnonneg]; omega
    let idx : Fin (2 * m + 1) := ⟨(-(m₂ : ℤ) + (k₂.1 : ℤ) + (m : ℤ)).toNat, hlt⟩
    have hidx_eq : -(m : ℤ) + (idx.1 : ℤ) = -(m₂ : ℤ) + (k₂.1 : ℤ) := by
      dsimp only [idx]; rw [Int.toNat_of_nonneg hnonneg]; ring
    calc z (-(m₂ : ℤ) + (k₂.1 : ℤ)) = z (-(m : ℤ) + (idx.1 : ℤ)) := congrArg z hidx_eq.symm
      _ = z₀ (-(m : ℤ) + (idx.1 : ℤ)) := h idx
      _ = z₀ (-(m₂ : ℤ) + (k₂.1 : ℤ)) := congrArg z₀ hidx_eq
      _ = f₂ k₂ := hz₀₂ k₂
  · by_cases hk1 : -(m₁ : ℤ) ≤ -(m : ℤ) + (k.1 : ℤ) ∧ -(m : ℤ) + (k.1 : ℤ) ≤ (m₁ : ℤ)
    · have hnonneg : 0 ≤ -(m : ℤ) + (k.1 : ℤ) + (m₁ : ℤ) := by omega
      have hlt : (-(m : ℤ) + (k.1 : ℤ) + (m₁ : ℤ)).toNat < 2 * m₁ + 1 := by
        zify [hnonneg]; omega
      let idx : Fin (2 * m₁ + 1) := ⟨(-(m : ℤ) + (k.1 : ℤ) + (m₁ : ℤ)).toNat, hlt⟩
      have hidx_eq : -(m₁ : ℤ) + (idx.1 : ℤ) = -(m : ℤ) + (k.1 : ℤ) := by
        dsimp only [idx]; rw [Int.toNat_of_nonneg hnonneg]; ring
      calc z (-(m : ℤ) + (k.1 : ℤ)) = z (-(m₁ : ℤ) + (idx.1 : ℤ)) := congrArg z hidx_eq.symm
        _ = f₁ idx := h1 idx
        _ = z₀ (-(m₁ : ℤ) + (idx.1 : ℤ)) := (hz₀₁ idx).symm
        _ = z₀ (-(m : ℤ) + (k.1 : ℤ)) := congrArg z₀ hidx_eq
    · have hk2 : -(m₂ : ℤ) ≤ -(m : ℤ) + (k.1 : ℤ) ∧ -(m : ℤ) + (k.1 : ℤ) ≤ (m₂ : ℤ) := by
        have hk_bound : -(m : ℤ) ≤ -(m : ℤ) + (k.1 : ℤ) ∧ -(m : ℤ) + (k.1 : ℤ) ≤ (m : ℤ) := by
          have := k.isLt; omega
        dsimp only [m] at hk_bound
        rcases max_cases m₁ m₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
      have hnonneg : 0 ≤ -(m : ℤ) + (k.1 : ℤ) + (m₂ : ℤ) := by omega
      have hlt : (-(m : ℤ) + (k.1 : ℤ) + (m₂ : ℤ)).toNat < 2 * m₂ + 1 := by
        zify [hnonneg]; omega
      let idx : Fin (2 * m₂ + 1) := ⟨(-(m : ℤ) + (k.1 : ℤ) + (m₂ : ℤ)).toNat, hlt⟩
      have hidx_eq : -(m₂ : ℤ) + (idx.1 : ℤ) = -(m : ℤ) + (k.1 : ℤ) := by
        dsimp only [idx]; rw [Int.toNat_of_nonneg hnonneg]; ring
      calc z (-(m : ℤ) + (k.1 : ℤ)) = z (-(m₂ : ℤ) + (idx.1 : ℤ)) := congrArg z hidx_eq.symm
        _ = f₂ idx := h2 idx
        _ = z₀ (-(m₂ : ℤ) + (idx.1 : ℤ)) := (hz₀₂ idx).symm
        _ = z₀ (-(m : ℤ) + (k.1 : ℤ)) := congrArg z₀ hidx_eq

theorem generateFrom_range_symmCylSet :
    (inferInstance : MeasurableSpace FullShiftSpace) =
      MeasurableSpace.generateFrom
        (Set.range fun p : Σ m : ℕ, Fin (2 * m + 1) → Bool ↦ symmCylSet p.1 p.2) := by
  refine le_antisymm ?_ ?_
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a, s, _, rfl⟩
    let m : ℕ := a.natAbs
    have ha_nonneg : 0 ≤ a + (m : ℤ) := by dsimp only [m]; have := Int.natCast_natAbs a; omega
    have ha_lt : (a + (m : ℤ)).toNat < 2 * m + 1 := by
      dsimp only [m]; have := Int.natCast_natAbs a; zify [ha_nonneg]; omega
    let idx : Fin (2 * m + 1) := ⟨(a + (m : ℤ)).toNat, ha_lt⟩
    have hidx_eq : -(m : ℤ) + (idx.1 : ℤ) = a := by
      dsimp only [idx]; rw [Int.toNat_of_nonneg ha_nonneg]; ring
    have hpre : (fun z : FullShiftSpace ↦ z a) ⁻¹' s =
        ⋃ (f : Fin (2 * m + 1) → Bool) (_ : f idx ∈ s), symmCylSet m f := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, symmCylSet, Set.mem_ofPred_eq]
      refine ⟨fun hza ↦ ?_, fun ⟨f, hfs, hzf⟩ ↦ ?_⟩
      · refine ⟨fun k ↦ z (-(m : ℤ) + (k.1 : ℤ)), ?_, fun _ ↦ rfl⟩
        dsimp only
        rwa [hidx_eq]
      · have h0 := hzf idx
        rw [hidx_eq] at h0
        rwa [h0]
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable _) fun f _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨⟨m, f⟩, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨m, f⟩, rfl⟩
    exact (isClopen_symmCylSet m f).isClosed.measurableSet

private theorem birkhoffAverage_sub_le_of_dist_le {α : Type*} (T : α → α) (f g : α → ℝ)
    {c : ℝ} (hfg : ∀ z, |f z - g z| ≤ c) {N : ℕ} (hN : 0 < N) (x : α) :
    |birkhoffAverage ℝ T f N x - birkhoffAverage ℝ T g N x| ≤ c := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_inv, Nat.abs_cast]
  have hsum : |∑ k ∈ Finset.range N, (f ((T^[k]) x) - g ((T^[k]) x))| ≤ (N : ℝ) * c :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hfg _).trans (by simp)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hN_pos.ne' c)

/-- Every ergodic $\sigma$-invariant probability measure supported on $Y$ admits a forward and
backward generic point $y \in Y$. -/
theorem exists_isForwardBackwardGeneric_of_ergodic {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η)
    (hηY : η subshiftY.carrier = 1) :
    ∃ y ∈ subshiftY.carrier, IsForwardBackwardGeneric fullShiftMap η y := by
  have herg_symm := ergodic_fullShiftMap_symm herg
  have hae_Y : ∀ᵐ y ∂η, y ∈ subshiftY.carrier := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (μ := η) subshiftY.isClosed.measurableSet).mpr hηY
  have hae_cyl : ∀ (T : FullShiftSpace ≃ₜ FullShiftSpace), Ergodic T η →
      ∀ᵐ y ∂η, ∀ p : ℤ × List Bool,
        Tendsto (fun N ↦ birkhoffAverage ℝ T
          ((shiftedWordCyl p.1 p.2).indicator (1 : FullShiftSpace → ℝ)) N y) atTop
          (𝓝 (∫ z, (shiftedWordCyl p.1 p.2).indicator (1 : FullShiftSpace → ℝ) z ∂η)) := by
    intro T hT
    rw [ae_all_iff]
    intro p
    have hcont := (isClopen_shiftedWordCyl p.1 p.2).continuous_indicator
      (continuous_const (y := (1 : ℝ)))
    exact hT.ae_tendsto_birkhoffAverage_integral
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨y, hyY, hfwd_cyl, hbwd_cyl⟩ :=
    (hae_Y.and ((hae_cyl fullShiftMap herg).and (hae_cyl fullShiftMap.symm herg_symm))).exists
  have happrox : ∀ (T : FullShiftSpace → FullShiftSpace)
      (hcyl_lim : ∀ p : ℤ × List Bool,
        Tendsto (fun N ↦ birkhoffAverage ℝ T
          ((shiftedWordCyl p.1 p.2).indicator (1 : FullShiftSpace → ℝ)) N y) atTop
          (𝓝 (∫ z, (shiftedWordCyl p.1 p.2).indicator (1 : FullShiftSpace → ℝ) z ∂η)))
      (f : FullShiftSpace → ℝ) (hf : Continuous f),
      Tendsto (fun N ↦ birkhoffAverage ℝ T f N y) atTop (𝓝 (∫ z, f z ∂η)) := by
    intro T hcyl_lim f hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
    have hunif_mem : {p : FullShiftSpace × FullShiftSpace | dist (f p.1) (f p.2) < ε / 3} ∈
        𝓤 FullShiftSpace :=
      hunif (Metric.dist_mem_uniformity (by positivity))
    rw [Pi.uniformity, Filter.mem_iInf] at hunif_mem
    obtain ⟨I, hI_fin, U_i, hU_i, hI_eq⟩ := hunif_mem
    let m : ℕ := hI_fin.toFinset.sup Int.natAbs + 1
    let words := (Finset.univ : Finset (Fin (2 * m) → Bool))
    let wordOf : (Fin (2 * m) → Bool) → List Bool := List.ofFn
    have hlen_wordOf : ∀ u : Fin (2 * m) → Bool, (wordOf u).length = 2 * m := fun _ ↦
      List.length_ofFn
    have hget_wordOf : ∀ (u : Fin (2 * m) → Bool) (i : ℕ) (hi : i < 2 * m),
        (wordOf u)[i]'(by rw [hlen_wordOf]; exact hi) = u ⟨i, hi⟩ := fun u i hi ↦
      List.getElem_ofFn (h := by rw [List.length_ofFn]; exact hi)
    let ptOf : (Fin (2 * m) → Bool) → FullShiftSpace :=
      fun u k ↦ if hk : 0 ≤ k + (m : ℤ) ∧ (k + (m : ℤ)).toNat < 2 * m then
        u ⟨(k + (m : ℤ)).toNat, hk.2⟩ else false
    let termFn : (Fin (2 * m) → Bool) → FullShiftSpace → ℝ := fun u z ↦
      f (ptOf u) * (shiftedWordCyl (-(m : ℤ)) (wordOf u)).indicator (1 : FullShiftSpace → ℝ) z
    let g : FullShiftSpace → ℝ := fun z ↦ ∑ u ∈ words, termFn u z
    have hpt_mem : ∀ u : Fin (2 * m) → Bool, ptOf u ∈ shiftedWordCyl (-(m : ℤ)) (wordOf u) := by
      intro u i hi
      have hi_lt : i < 2 * m := by rw [← hlen_wordOf u]; exact hi
      rw [hget_wordOf u i hi_lt]
      have hnonneg : 0 ≤ -(m : ℤ) + (i : ℤ) + (m : ℤ) := by omega
      have hlt : (-(m : ℤ) + (i : ℤ) + (m : ℤ)).toNat = i := by omega
      dsimp only [ptOf]
      rw [dite_eq_left]
      · congr 1; exact Fin.ext hlt
      · exact ⟨hnonneg, by omega⟩
    have hfg_pt : ∀ z, |f z - g z| ≤ ε / 3 := by
      intro z
      let uz : Fin (2 * m) → Bool := fun i ↦ z (-(m : ℤ) + (i.1 : ℤ))
      have hz_mem : z ∈ shiftedWordCyl (-(m : ℤ)) (wordOf uz) := by
        intro i hi
        have hi_lt : i < 2 * m := by rw [← hlen_wordOf uz]; exact hi
        rw [hget_wordOf uz i hi_lt]
      have hg_val : g z = f (ptOf uz) := by
        dsimp only [g, termFn]
        rw [Finset.sum_eq_single uz]
        · rw [Set.indicator_of_mem hz_mem, Pi.one_apply, mul_one]
        · intro u _ hne
          have hnot : z ∉ shiftedWordCyl (-(m : ℤ)) (wordOf u) := fun hm ↦ hne <| funext fun i ↦ by
            have h1 := hm i.1 (by rw [hlen_wordOf u]; exact i.isLt)
            rw [hget_wordOf u i.1 i.isLt] at h1
            exact h1.symm
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ uz))
      rw [hg_val, ← Real.dist_eq]
      have hpair : (z, ptOf uz) ∈ ⋂ i : I, U_i i := by
        refine Set.mem_iInter.mpr fun ⟨i, hiI⟩ ↦ ?_
        have hi_abs : i.natAbs < m :=
          Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) (hI_fin.mem_toFinset.mpr hiI))
        have hi_nonneg : 0 ≤ i + (m : ℤ) := by have := Int.natCast_natAbs i; omega
        have hi_lt2m : (i + (m : ℤ)).toNat < 2 * m := by
          have := Int.natCast_natAbs i
          zify [hi_nonneg]
          omega
        let idx : Fin (2 * m) := ⟨(i + (m : ℤ)).toNat, hi_lt2m⟩
        have hidx_eq : -(m : ℤ) + (idx.1 : ℤ) = i := by
          dsimp only [idx]
          rw [Int.toNat_of_nonneg hi_nonneg]
          ring
        have hpt_idx := hpt_mem uz idx.1 (by rw [hlen_wordOf uz]; exact idx.isLt)
        have heq_i : z i = ptOf uz i := by
          calc z i = z (-(m : ℤ) + (idx.1 : ℤ)) := congrArg z hidx_eq.symm
            _ = uz idx := rfl
            _ = (wordOf uz)[idx.1]'(by rw [hlen_wordOf uz]; exact idx.isLt) :=
                (hget_wordOf uz idx.1 idx.isLt).symm
            _ = ptOf uz (-(m : ℤ) + (idx.1 : ℤ)) := hpt_idx.symm
            _ = ptOf uz i := congrArg (ptOf uz) hidx_eq
        obtain ⟨V, hV_unif, hV_sub⟩ := Filter.mem_comap.mp (hU_i ⟨i, hiI⟩)
        refine hV_sub ?_
        change (z i, ptOf uz i) ∈ V
        rw [heq_i]
        exact refl_mem_uniformity hV_unif
      have hmem_set : (z, ptOf uz) ∈
          {p : FullShiftSpace × FullShiftSpace | dist (f p.1) (f p.2) < ε / 3} :=
        hI_eq.symm ▸ hpair
      exact hmem_set.le
    have hterm_int : ∀ u : Fin (2 * m) → Bool, Integrable (termFn u) η := fun u ↦ by
      have hcont := (isClopen_shiftedWordCyl (-(m : ℤ)) (wordOf u)).continuous_indicator
        (continuous_const (y := (1 : ℝ)))
      exact (hcont.const_mul (f (ptOf u))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_sum_aux : ∀ s : Finset (Fin (2 * m) → Bool),
        Integrable (fun z ↦ ∑ u ∈ s, termFn u z) η ∧
        ∫ z, (∑ u ∈ s, termFn u z) ∂η = ∑ u ∈ s, ∫ z, termFn u z ∂η := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hterm_int a).add ih.1, by rw [integral_add (hterm_int a) ih.1, ih.2]⟩
    have hint_g' : ∫ z, g z ∂η = ∑ u ∈ words, f (ptOf u) *
        ∫ z, (shiftedWordCyl (-(m : ℤ)) (wordOf u)).indicator (1 : FullShiftSpace → ℝ) z ∂η := by
      rw [(hint_sum_aux words).2]
      exact Finset.sum_congr rfl fun u _ ↦ integral_const_mul _ _
    have hint_diff : |∫ z, f z ∂η - ∫ z, g z ∂η| ≤ ε / 3 := by
      have hint_f : Integrable f η :=
        hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hint_g_int : Integrable g η := (hint_sum_aux words).1
      rw [← integral_sub hint_f hint_g_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ z, ‖f z - g z‖ ∂η
          ≤ ∫ _z, ε / 3 ∂η :=
            integral_mono (hint_f.sub hint_g_int).norm (integrable_const _) fun z ↦ by
              simpa [Real.norm_eq_abs] using hfg_pt z
        _ = ε / 3 := by simp
    have hg_lim : Tendsto (fun N ↦ birkhoffAverage ℝ T g N y) atTop (𝓝 (∫ z, g z ∂η)) := by
      have havg_eq : (fun N ↦ birkhoffAverage ℝ T g N y) = fun N ↦
          ∑ u ∈ words, f (ptOf u) * birkhoffAverage ℝ T
            ((shiftedWordCyl (-(m : ℤ)) (wordOf u)).indicator (1 : FullShiftSpace → ℝ)) N y := by
        ext N
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, g, termFn, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [havg_eq, hint_g']
      induction words using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul (hcyl_lim (-(m : ℤ), wordOf a))).add ih
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 3) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hN)
    have h1 := birkhoffAverage_sub_le_of_dist_le T f g hfg_pt hN1 y
    have h2 := hN₀ N (le_of_max_le_left hN)
    rw [Real.dist_eq] at h2 ⊢
    linarith [abs_sub_le (birkhoffAverage ℝ T f N y) (birkhoffAverage ℝ T g N y) (∫ z, f z ∂η),
      abs_sub_le (birkhoffAverage ℝ T g N y) (∫ z, g z ∂η) (∫ z, f z ∂η),
      show |∫ z, g z ∂η - ∫ z, f z ∂η| = |∫ z, f z ∂η - ∫ z, g z ∂η| by rw [abs_sub_comm]]
  exact ⟨y, hyY, happrox fullShiftMap hfwd_cyl, happrox fullShiftMap.symm hbwd_cyl⟩

end Papers.arxiv_2601_19058
