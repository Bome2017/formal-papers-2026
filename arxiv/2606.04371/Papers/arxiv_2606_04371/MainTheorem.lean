module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyin Wang, "Primitive inhomogeneous
   approximation for fixed non-singular frequencies", arXiv:2606.04371,
   https://arxiv.org/abs/2606.04371. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04371.FullMeasure
public import Papers.arxiv_2606_04371.Targets

/-!
# Fixed-Cube Proposition and Main Theorem

This module formalizes Section 5 and Theorem 1.1 of Xueyin Wang's paper *"Primitive inhomogeneous
approximation for fixed non-singular frequencies"* (`arXiv:2606.04371`, `arXiv math.DS (2026)`),
combining the full-measure shrinking-target limsup theorem on `[0, 1)^d` (`Targets`) with the
full-measure property of `NonSingularFreq d` (`FullMeasure`), and verifying non-vacuity on the
intended domain.

## Main declarations

- **Non-vacuous `liminf = 0` helpers**: `liminf_eq_zero_of_nonneg_of_forall_frequently_lt`,
  `liminf_ennreal_eq_zero_of_forall_frequently_lt`.
- **Orbit nullity**: `volume_singleton_eq_zero_of_one_le`, `volume_orbitSet_eq_zero`.
- **Fixed fundamental cube proposition**: `ae_frequently_primApproxDist_intCast_add_lt`,
  `ae_frequently_exists_prim_intCast_add_lt`,
  `ae_liminf_ennreal_primApproxDist_intCast_add_eq_zero`,
  `ae_liminf_primApproxDist_intCast_add_eq_zero`.
- **Main theorem on Euclidean space**: `ae_frequently_primApproxDist_lt`,
  `ae_frequently_exists_prim_lt`, `ae_liminf_ennreal_primApproxDist_eq_zero`,
  `ae_liminf_primApproxDist_eq_zero`.
- **Full measure and intended-domain non-vacuity**: `nonempty_nonSingularFreq`,
  `ae_ae_liminf_primApproxDist_eq_zero`, `exists_mem_nonSingularFreq_ae_liminf_eq_zero`,
  `exists_mem_nonSingularFreq_two_ae_liminf_eq_zero`.

## Source correspondence

- Section 5 (`fixedbprop`): `ae_frequently_primApproxDist_intCast_add_lt`,
  `ae_frequently_exists_prim_intCast_add_lt`,
  `ae_liminf_ennreal_primApproxDist_intCast_add_eq_zero`,
  `ae_liminf_primApproxDist_intCast_add_eq_zero`.
- Section 1 (`mainthm`) & Section 5 (Proof of `mainthm`): `ae_frequently_primApproxDist_lt`,
  `ae_frequently_exists_prim_lt`, `ae_liminf_ennreal_primApproxDist_eq_zero`,
  `ae_liminf_primApproxDist_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_04371

open Filter MeasureTheory
open scoped ENNReal

/-! ### Non-vacuous `liminf = 0` helpers -/

section LiminfHelpers

/-- If `u : ℕ → ℝ` is nonnegative and visits `(0, ε)` infinitely often for every `ε > 0`, then
`Filter.liminf u Filter.atTop = 0`. -/
theorem liminf_eq_zero_of_nonneg_of_forall_frequently_lt {u : ℕ → ℝ} (hu : ∀ n : ℕ, 0 ≤ u n)
    (hfreq : ∀ ε > 0, ∃ᶠ n in Filter.atTop, u n < ε) :
    Filter.liminf u Filter.atTop = 0 := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u := by
    refine ⟨1, fun b hb ↦ ?_⟩
    rw [Filter.eventually_map] at hb
    obtain ⟨n, hbn, hn1⟩ := (hb.and_frequently (hfreq 1 zero_lt_one)).exists
    exact hbn.trans hn1.le
  have hbd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu)⟩
  have hge : 0 ≤ Filter.liminf u Filter.atTop :=
    Filter.le_liminf_of_le hcob (Filter.Eventually.of_forall hu)
  have hle : Filter.liminf u Filter.atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ h ↦ h.le) hbd
  exact le_antisymm hle hge

/-- If `u : ℕ → ℝ` visits `(-∞, ε)` infinitely often for every `ε > 0`, then the `ℝ≥0∞`-valued
`Filter.liminf` of `ENNReal.ofReal (u n)` equals `0`. -/
theorem liminf_ennreal_eq_zero_of_forall_frequently_lt {u : ℕ → ℝ}
    (hfreq : ∀ ε > 0, ∃ᶠ n in Filter.atTop, u n < ε) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop = 0 := by
  have hle : ∀ k : ℕ,
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hfreq_k : ∃ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal (u n) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      (hfreq (1 / ((k : ℝ) + 1)) (by positivity)).mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.le
    exact Filter.liminf_le_of_frequently_le' hfreq_k
  have htend_real : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have htend :
      Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle))
    bot_le

end LiminfHelpers

/-! ### Orbit nullity -/

section OrbitNullity

/-- For `1 ≤ d`, every singleton `{x}` in `Fin d → ℝ` has Lebesgue measure zero. -/
theorem volume_singleton_eq_zero_of_one_le {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    volume ({x} : Set (Fin d → ℝ)) = 0 :=
  measure_mono_null (fun _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl)
    (PaperLib.MeasureTheory.volume_coord_eq_zero ⟨0, hd⟩ (x ⟨0, hd⟩))

/-- For `1 ≤ d`, the countable orbit `{fractVec (n • α) : n ∈ ℕ}` has Lebesgue measure zero. -/
theorem volume_orbitSet_eq_zero {d : ℕ} (hd : 1 ≤ d) (α : Fin d → ℝ) :
    volume (Set.range (fun n : ℕ ↦ fractVec ((n : ℝ) • α))) = 0 := by
  have : NullSingletonClass (volume : Measure (Fin d → ℝ)) :=
    ⟨fun x ↦ volume_singleton_eq_zero_of_one_le hd x⟩
  exact (Set.countable_range _).measure_zero volume

end OrbitNullity

/-! ### Fixed fundamental cube proposition -/

section FixedCubeProp

/-- For a non-singular frequency `α` in dimension `2 ≤ d` and fixed `b : Fin d → ℤ`, for
almost every `η ∈ unitCube d` and every `ε > 0`, infinitely many `n : ℕ` satisfy
`n ^ (1 / d) * primApproxDist α (b + η) n < ε`. -/
theorem ae_frequently_primApproxDist_intCast_add_lt {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) (b : Fin d → ℤ) :
    ∀ᵐ η : Fin d → ℝ ∂(volume.restrict (unitCube d)),
      ∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          primApproxDist α ((fun i ↦ (b i : ℝ)) + η) n < ε := by
  obtain ⟨c₀, N, hG⟩ := hα.2
  let τ : ℕ → ℝ := fun k ↦ (c₀ / 16) / ((k : ℝ) + 1)
  have hτ_pos : ∀ k : ℕ, 0 < τ k := fun k ↦ div_pos (div_pos hG.pos (by norm_num)) (by positivity)
  have hτ_lt : ∀ k : ℕ, τ k < c₀ / 8 := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : τ k ≤ c₀ / 16 := div_le_self (div_pos hG.pos (by norm_num)).le h1
    linarith [hG.pos]
  have hτ_tend : Filter.Tendsto τ Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have h_limsup :
      ∀ᵐ η : Fin d → ℝ ∂(volume.restrict (unitCube d)), ∀ k : ℕ,
        η ∈ Filter.limsup
          (fun j : ℕ ↦ shrinkingTarget α b (N j) (targetRadius d (τ k) (N j)))
          Filter.atTop :=
    ae_all_iff.mpr fun k ↦
      ae_mem_limsup_shrinkingTarget_unitCube_of_mem_nonSingularFreq
        hd hα hG b (hτ_pos k) (hτ_lt k)
  let orb : Set (Fin d → ℝ) := Set.range (fun n : ℕ ↦ fractVec ((n : ℝ) • α))
  have horb_null : volume orb = 0 := volume_orbitSet_eq_zero (by omega : 1 ≤ d) α
  have h_not_orb : ∀ᵐ η : Fin d → ℝ ∂(volume.restrict (unitCube d)), η ∉ orb := by
    rw [ae_iff]
    simp only [not_not]
    exact le_antisymm ((Measure.restrict_le_self _).trans horb_null.le) bot_le
  filter_upwards [h_limsup, h_not_orb] with η hη_lim hη_orb
  intro ε hε
  rw [Filter.frequently_atTop]
  intro M₀
  obtain ⟨k, hk⟩ := (hτ_tend.eventually (gt_mem_nhds hε)).exists
  have hev_n : ∀ n ∈ Finset.Ico 1 M₀, ∀ᶠ j : ℕ in Filter.atTop,
      targetRadius d (τ k) (N j) ≤ dist η (fractVec ((n : ℝ) • α)) := by
    intro n _
    have hdist_pos : 0 < dist η (fractVec ((n : ℝ) • α)) :=
      dist_pos.mpr fun heq ↦ hη_orb ⟨n, heq.symm⟩
    exact ((tendsto_targetRadius_zero (by omega : 1 ≤ d) hG (τ k)).eventually
      (gt_mem_nhds hdist_pos)).mono fun _ h ↦ h.le
  have hev : ∀ᶠ j : ℕ in Filter.atTop, ∀ n ∈ Finset.Ico 1 M₀,
      targetRadius d (τ k) (N j) ≤ dist η (fractVec ((n : ℝ) • α)) := by
    rw [Filter.eventually_all_finset]
    exact hev_n
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨j, hj_ge, hj_mem⟩ :=
    Filter.frequently_atTop.mp (Filter.mem_limsup_iff_frequently_mem.mp (hη_lim k)) J₀
  obtain ⟨n, hn1, hnN, hnP, hn_box⟩ := mem_shrinkingTarget_iff.mp hj_mem
  have hr_pos : 0 < targetRadius d (τ k) (N j) := targetRadius_pos (hτ_pos k) (hG.one_le j)
  have hdist_lt : dist η (fractVec ((n : ℝ) • α)) < targetRadius d (τ k) (N j) :=
    ((mem_targetBox_iff_dist hr_pos).mp hn_box).2
  have hn_not_Ico : n ∉ Finset.Ico 1 M₀ := fun hmem ↦
    not_lt.mpr (hJ₀ j hj_ge n hmem) hdist_lt
  have hn_ge : M₀ ≤ n := by
    rw [Finset.mem_Ico] at hn_not_Ico
    omega
  have hprim : primApproxDist α ((fun i ↦ (b i : ℝ)) + η) n ≤ targetRadius d (τ k) (N j) := by
    refine (primApproxDist_intCast_add_le_of_mem_primitiveSet hnP).trans ?_
    rw [← dist_eq_norm]
    exact hdist_lt.le
  have hpow_le : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (N j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) (by positivity)
  have hmul_inv :
      (N j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add (hG.pos_natCast j),
      show (1 : ℝ) / (d : ℝ) + -(1 : ℝ) / (d : ℝ) = 0 by ring, Real.rpow_zero]
  have hbound :
      (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α ((fun i ↦ (b i : ℝ)) + η) n ≤ τ k := by
    calc
      (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α ((fun i ↦ (b i : ℝ)) + η) n
          ≤ (N j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * targetRadius d (τ k) (N j) :=
            mul_le_mul hpow_le hprim (primApproxDist_nonneg _ _ _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = τ k * ((N j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by
            rw [targetRadius_def]
            ring
      _ = τ k := by rw [hmul_inv, mul_one]
  exact ⟨n, hn_ge, hbound.trans_lt hk⟩

/-- Explicit primitive integer-vector witness version of
`ae_frequently_primApproxDist_intCast_add_lt` on the fundamental cube `unitCube d`. -/
theorem ae_frequently_exists_prim_intCast_add_lt {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) (b : Fin d → ℤ) :
    ∀ᵐ η : Fin d → ℝ ∂(volume.restrict (unitCube d)),
      ∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop,
        ∃ m : Fin d → ℤ, gcdVec n m = 1 ∧
          (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
            ‖((fun i ↦ (b i : ℝ)) + η) - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖ < ε := by
  filter_upwards [ae_frequently_primApproxDist_intCast_add_lt hd hα b] with η hη ε hε
  refine (hη ε hε).mono fun n hlt ↦ ?_
  obtain ⟨m, hm, hdist⟩ :=
    exists_mem_primApproxDist_eq (by omega : 1 ≤ d) α ((fun i ↦ (b i : ℝ)) + η) n
  exact ⟨m, hm, hdist ▸ hlt⟩

/-- `ℝ≥0∞`-valued `liminf = 0` form of the fixed fundamental cube proposition. -/
theorem ae_liminf_ennreal_primApproxDist_intCast_add_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) (b : Fin d → ℤ) :
    ∀ᵐ η : Fin d → ℝ ∂(volume.restrict (unitCube d)),
      Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal
          ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
            primApproxDist α ((fun i ↦ (b i : ℝ)) + η) n))
        Filter.atTop = 0 := by
  filter_upwards [ae_frequently_primApproxDist_intCast_add_lt hd hα b] with η hη
  exact liminf_ennreal_eq_zero_of_forall_frequently_lt hη

/-- **Fixed fundamental cube proposition**: for a non-singular frequency `α` in dimension `2 ≤ d`
and fixed `b : Fin d → ℤ`, for almost every `η ∈ unitCube d`,
`Filter.liminf (fun n ↦ n ^ (1 / d) * primApproxDist α (b + η) n) Filter.atTop = 0`. -/
theorem ae_liminf_primApproxDist_intCast_add_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) (b : Fin d → ℤ) :
    ∀ᵐ η : Fin d → ℝ ∂(volume.restrict (unitCube d)),
      Filter.liminf
        (fun n : ℕ ↦
          (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
            primApproxDist α ((fun i ↦ (b i : ℝ)) + η) n)
        Filter.atTop = 0 := by
  filter_upwards [ae_frequently_primApproxDist_intCast_add_lt hd hα b] with η hη
  exact liminf_eq_zero_of_nonneg_of_forall_frequently_lt
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (primApproxDist_nonneg _ _ _))
    hη

end FixedCubeProp

/-! ### Main theorem on `Fin d → ℝ` -/

section MainTheorem

private def GoodApproxTarget {d : ℕ} (α γ : Fin d → ℝ) : Prop :=
  (∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n < ε) ∧
  Filter.liminf
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n)
    Filter.atTop = 0 ∧
  Filter.liminf
    (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n))
    Filter.atTop = 0

private lemma ae_goodApproxTarget {d : ℕ} (hd : 2 ≤ d) {α : Fin d → ℝ}
    (hα : α ∈ NonSingularFreq d) :
    ∀ᵐ γ : Fin d → ℝ, GoodApproxTarget α γ := by
  let Bad : (Fin d → ℤ) → Set (Fin d → ℝ) := fun b ↦
    {η : Fin d → ℝ | ¬ GoodApproxTarget α ((fun i ↦ (b i : ℝ)) + η)} ∩ unitCube d
  have hBad_null : ∀ b : Fin d → ℤ, volume (Bad b) = 0 := by
    intro b
    have hae_b :
        ∀ᵐ η : Fin d → ℝ ∂(volume.restrict (unitCube d)),
          GoodApproxTarget α ((fun i ↦ (b i : ℝ)) + η) := by
      filter_upwards [ae_frequently_primApproxDist_intCast_add_lt hd hα b] with η hη
      refine ⟨hη, ?_, ?_⟩
      · exact liminf_eq_zero_of_nonneg_of_forall_frequently_lt
          (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (primApproxDist_nonneg _ _ _))
          hη
      · exact liminf_ennreal_eq_zero_of_forall_frequently_lt hη
    have hrest := ae_iff.mp hae_b
    rw [Measure.restrict_apply' (measurableSet_unitCube d)] at hrest
    exact hrest
  have hcov :
      {γ : Fin d → ℝ | ¬ GoodApproxTarget α γ} ⊆
        ⋃ b : Fin d → ℤ, (fun η : Fin d → ℝ ↦ (fun i ↦ (b i : ℝ)) + η) '' Bad b := by
    intro γ hγ
    let b : Fin d → ℤ := fun i ↦ ⌊γ i⌋
    refine Set.mem_iUnion.mpr ⟨b, fractVec γ, ?_, floor_add_fractVec γ⟩
    refine ⟨?_, fractVec_mem_unitCube γ⟩
    change ¬ GoodApproxTarget α ((fun i ↦ (b i : ℝ)) + fractVec γ)
    rwa [floor_add_fractVec γ]
  have hnull : volume {γ : Fin d → ℝ | ¬ GoodApproxTarget α γ} = 0 := by
    refine measure_mono_null hcov (measure_iUnion_null fun b ↦ ?_)
    rw [Set.image_add_left, measure_preimage_add volume (-(fun i ↦ (b i : ℝ))) (Bad b)]
    exact hBad_null b
  exact ae_iff.mpr hnull

/-- For a non-singular frequency `α` in dimension `2 ≤ d`, for Lebesgue almost every `γ : Fin d → ℝ`
and every `ε > 0`, infinitely many `n : ℕ` satisfy `n ^ (1 / d) * primApproxDist α γ n < ε`. -/
theorem ae_frequently_primApproxDist_lt {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) :
    ∀ᵐ γ : Fin d → ℝ, ∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n < ε := by
  filter_upwards [ae_goodApproxTarget hd hα] with γ hγ
  exact hγ.1

/-- Explicit primitive integer-vector witness version of `ae_frequently_primApproxDist_lt` on
`Fin d → ℝ`. -/
theorem ae_frequently_exists_prim_lt {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) :
    ∀ᵐ γ : Fin d → ℝ, ∀ ε > 0, ∃ᶠ n : ℕ in Filter.atTop,
      ∃ m : Fin d → ℤ, gcdVec n m = 1 ∧
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          ‖γ - (n : ℝ) • α + fun i ↦ (m i : ℝ)‖ < ε := by
  filter_upwards [ae_frequently_primApproxDist_lt hd hα] with γ hγ ε hε
  refine (hγ ε hε).mono fun n hlt ↦ ?_
  obtain ⟨m, hm, hdist⟩ := exists_mem_primApproxDist_eq (by omega : 1 ≤ d) α γ n
  exact ⟨m, hm, hdist ▸ hlt⟩

/-- `ℝ≥0∞`-valued `liminf = 0` form of the main primitive inhomogeneous approximation theorem. -/
theorem ae_liminf_ennreal_primApproxDist_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) :
    ∀ᵐ γ : Fin d → ℝ,
      Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n))
        Filter.atTop = 0 := by
  filter_upwards [ae_goodApproxTarget hd hα] with γ hγ
  exact hγ.2.2

/-- **Main primitive inhomogeneous approximation theorem**: for every non-singular frequency `α` in
dimension `2 ≤ d` and Lebesgue almost every `γ : Fin d → ℝ`,
`Filter.liminf (fun n ↦ n ^ (1 / d) * primApproxDist α γ n) Filter.atTop = 0`. -/
theorem ae_liminf_primApproxDist_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {α : Fin d → ℝ} (hα : α ∈ NonSingularFreq d) :
    ∀ᵐ γ : Fin d → ℝ,
      Filter.liminf
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n)
        Filter.atTop = 0 := by
  filter_upwards [ae_goodApproxTarget hd hα] with γ hγ
  exact hγ.2.1

end MainTheorem

/-! ### Combined full measure and intended-domain non-vacuity -/

section NonVacuity

/-- For every dimension `1 ≤ d`, the non-singular frequency set `NonSingularFreq d` is nonempty. -/
theorem nonempty_nonSingularFreq {d : ℕ} (hd : 1 ≤ d) : (NonSingularFreq d).Nonempty := by
  have hvol_ne : (volume : Measure (Fin d → ℝ)) ≠ 0 := by
    intro h0
    have h1 := volume_unitCube d
    rw [h0] at h1
    simp at h1
  have hne : (ae (volume : Measure (Fin d → ℝ))).NeBot := ae_neBot.mpr hvol_ne
  exact (ae_mem_nonSingularFreq hd).exists

/-- Combined full-measure conclusion in `2 ≤ d`: for Lebesgue almost every `α : Fin d → ℝ`,
`α ∈ NonSingularFreq d` and for Lebesgue almost every `γ : Fin d → ℝ`,
`Filter.liminf (fun n ↦ n ^ (1 / d) * primApproxDist α γ n) Filter.atTop = 0`. -/
theorem ae_ae_liminf_primApproxDist_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ α : Fin d → ℝ,
      α ∈ NonSingularFreq d ∧
        ∀ᵐ γ : Fin d → ℝ,
          Filter.liminf
            (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n)
            Filter.atTop = 0 := by
  filter_upwards [ae_mem_nonSingularFreq (by omega : 1 ≤ d)] with α hα
  exact ⟨hα, ae_liminf_primApproxDist_eq_zero hd hα⟩

/-- Intended-domain non-vacuity witness for every `2 ≤ d`: there exists `α ∈ NonSingularFreq d`
for which the main primitive inhomogeneous approximation conclusion holds almost everywhere. -/
theorem exists_mem_nonSingularFreq_ae_liminf_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : Fin d → ℝ, α ∈ NonSingularFreq d ∧
      ∀ᵐ γ : Fin d → ℝ,
        Filter.liminf
          (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * primApproxDist α γ n)
          Filter.atTop = 0 := by
  obtain ⟨α, hα⟩ := nonempty_nonSingularFreq (by omega : 1 ≤ d)
  exact ⟨α, hα, ae_liminf_primApproxDist_eq_zero hd hα⟩

/-- Explicit intended-domain non-vacuity witness in dimension `d = 2`. -/
theorem exists_mem_nonSingularFreq_two_ae_liminf_eq_zero :
    ∃ α : Fin 2 → ℝ, α ∈ NonSingularFreq 2 ∧
      ∀ᵐ γ : Fin 2 → ℝ,
        Filter.liminf
          (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) * primApproxDist α γ n)
          Filter.atTop = 0 := by
  simpa using exists_mem_nonSingularFreq_ae_liminf_eq_zero (d := 2) le_rfl

end NonVacuity

end Papers.arxiv_2606_04371
