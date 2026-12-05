module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.DyadicLil
public import Papers.arxiv_2605_20018.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic Filtration, Dyadic Martingales, and LIL on the Unit Cube

This module formalizes Section 3 ("Dyadic martingales") of the paper:

1. **Unit-cube probability measure and dyadic partition**: `unitCubeMeasure d` is the Lebesgue
   measure restricted to `unitCubeRd d = [0, 1)^d`, which is a probability measure. We compute
   volumes of `dyadicCubeRd n k`, characterize membership via `dyadicCellIndex n x`, establish
   disjointness, and decompose each generation-`n` cube into its `2^d` generation-`(n + 1)`
   children.
2. **Dyadic filtration and atomicity**: `dyadicFiltration d` is the filtration generated at
   generation `n` by `dyadicCubeRd n k`. Every `dyadicFiltration d n`-measurable set is a union
   of generation-`n` cubes, making each `dyadicCubeRd n k` an atom of `dyadicFiltration d n`.
3. **Dyadic martingales, quadratic variation, and LIL**: for any coefficient family
   `c : ℕ → (Fin d → ℤ) → ℝ` satisfying `IsDyadicMartingaleCoeff c`, the step process
   `dyadicStepProcess c` is a square-integrable, predictably step-bounded martingale with
   constant `√(2^d)`, its predictable quadratic variation agrees almost surely with
   `dyadicQuadVar c`, and it satisfies the finite-variation convergence / upper-LIL dichotomy.

## Source correspondence

* Section 3 (`main.tex`, lines 557–593): dyadic cubes $\mathcal{D}_n$, dyadic martingales
  $\{T_n\}$, quadratic variation `<T>_n`, finite-variation convergence, and LIL `(3.2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_20018

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Unit-cube Lebesgue probability measure and dyadic partition -/

/-- Lebesgue measure restricted to the unit cube `unitCubeRd d = [0, 1)^d`. -/
def unitCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (unitCubeRd d)

/-- Definitional equation for `unitCubeMeasure`. -/
theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = volume.restrict (unitCubeRd d) := by
  rfl

private lemma zpow_neg_natCast_eq_inv_pow (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ)⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma dyadicCubeRd_eq_preimage_dyadicCube (d n : ℕ) (k : Fin d → ℤ) :
    dyadicCubeRd n k =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' TauCeti.dyadicCube (-(n : ℤ)) k := by
  ext x
  simp only [dyadicCubeRd_def, mem_halfOpenCubeRd, mem_preimage,
    MeasurableEquiv.toLp_symm_apply, TauCeti.dyadicCube_eq_pi, mem_univ_pi,
    zpow_neg_natCast_eq_inv_pow]
  refine forall_congr' fun j ↦ ?_
  rw [show ((k j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n = (k j : ℝ) * (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n by ring]

private lemma dyadicIndex_ofLp_eq_dyadicCellIndex {d : ℕ} (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.dyadicIndex (-(n : ℤ)) x.ofLp = dyadicCellIndex n x := by
  ext j
  rw [TauCeti.dyadicIndex_apply, dyadicCellIndex_apply, zpow_neg_natCast_eq_inv_pow, inv_pow,
    div_inv_eq_mul]

/-- Measurability of `dyadicCubeRd n k` in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_dyadicCubeRd {d : ℕ} (n : ℕ) (k : Fin d → ℤ) :
    MeasurableSet (dyadicCubeRd (d := d) n k) := by
  rw [dyadicCubeRd_eq_preimage_dyadicCube]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (TauCeti.measurableSet_dyadicCube (-(n : ℤ)) k)

/-- Measurability of `unitCubeRd d` in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_unitCubeRd (d : ℕ) : MeasurableSet (unitCubeRd d) := by
  rw [unitCubeRd_def]
  exact measurableSet_dyadicCubeRd 0 0

/-- Membership in `dyadicCubeRd n k` is equivalent to `dyadicCellIndex n x = k`. -/
theorem mem_dyadicCubeRd_iff {d : ℕ} {n : ℕ} {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicCubeRd n k ↔ dyadicCellIndex n x = k := by
  rw [dyadicCubeRd_eq_preimage_dyadicCube, mem_preimage, MeasurableEquiv.toLp_symm_apply,
    TauCeti.mem_dyadicCube, dyadicIndex_ofLp_eq_dyadicCellIndex]

/-- Every point `x` belongs to the generation-`n` dyadic cube indexed by `dyadicCellIndex n x`. -/
theorem mem_dyadicCubeRd_dyadicCellIndex {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ dyadicCubeRd n (dyadicCellIndex n x) :=
  mem_dyadicCubeRd_iff.mpr rfl

/-- Distinct generation-`n` dyadic cubes are disjoint. -/
theorem dyadicCubeRd_disjoint {d : ℕ} {n : ℕ} {k k' : Fin d → ℤ} (h : k ≠ k') :
    Disjoint (dyadicCubeRd (d := d) n k) (dyadicCubeRd n k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact h ((mem_dyadicCubeRd_iff.mp hx).symm.trans (mem_dyadicCubeRd_iff.mp hx'))

/-- Lebesgue volume of `dyadicCubeRd n k`. -/
theorem volume_dyadicCubeRd (d n : ℕ) (k : Fin d → ℤ) :
    volume (dyadicCubeRd (d := d) n k) = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ d) := by
  rw [dyadicCubeRd_eq_preimage_dyadicCube]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [hmp.measure_preimage (TauCeti.measurableSet_dyadicCube (-(n : ℤ)) k).nullMeasurableSet,
    TauCeti.volume_dyadicCube, Fintype.card_fin, zpow_neg_natCast_eq_inv_pow]

/-- Lebesgue volume of `unitCubeRd d` equals `1`. -/
theorem volume_unitCubeRd (d : ℕ) : volume (unitCubeRd d) = 1 := by
  rw [unitCubeRd_def, volume_dyadicCubeRd]
  simp

/-- `unitCubeMeasure d` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) :=
  ⟨by rw [unitCubeMeasure_def, Measure.restrict_apply_univ, volume_unitCubeRd]⟩

/-- If `k` does not satisfy `∀ j, 0 ≤ k j ∧ k j < 2 ^ n`, then `dyadicCubeRd n k` is disjoint
from `unitCubeRd d`. -/
theorem disjoint_dyadicCubeRd_unitCubeRd {d n : ℕ} {k : Fin d → ℤ}
    (hk : ¬ ∀ j : Fin d, 0 ≤ k j ∧ k j < 2 ^ n) :
    Disjoint (dyadicCubeRd n k) (unitCubeRd d) := by
  rw [Set.disjoint_left]
  intro x hxk hx0
  refine hk fun j ↦ ?_
  rw [dyadicCubeRd_def, mem_halfOpenCubeRd] at hxk
  rw [unitCubeRd_def, dyadicCubeRd_def, mem_halfOpenCubeRd] at hx0
  have h1 := hxk j
  have h2 := hx0 j
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, pow_zero, zero_add] at h2
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlt1 : 0 < ((k j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by
    calc (0 : ℝ) ≤ x j := h2.1
      _ < (k j : ℝ) * (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n := h1.2
      _ = ((k j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by ring
  have hk0 : 0 ≤ k j := by
    have hpos : (0 : ℝ) < (k j : ℝ) + 1 := pos_of_mul_pos_left hlt1 hpow_pos.le
    have hneg1 : (-1 : ℤ) < k j := by exact_mod_cast (by linarith : (-1 : ℝ) < k j)
    omega
  have hlt2 : (k j : ℝ) * (2 : ℝ)⁻¹ ^ n < 1 := h1.1.trans_lt h2.2
  rw [inv_pow, mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), one_mul] at hlt2
  exact ⟨hk0, by exact_mod_cast hlt2⟩

/-- Characterization of when `dyadicCubeRd n k` is contained in `unitCubeRd d`. -/
theorem dyadicCubeRd_subset_unitCubeRd_iff {d n : ℕ} {k : Fin d → ℤ} :
    dyadicCubeRd n k ⊆ unitCubeRd d ↔ ∀ j : Fin d, 0 ≤ k j ∧ k j < 2 ^ n := by
  constructor
  · intro hsub
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ ((k i : ℝ) + 2⁻¹) * (2 : ℝ)⁻¹ ^ n)
    have hx_mem : x ∈ dyadicCubeRd n k := by
      rw [dyadicCubeRd_eq_preimage_dyadicCube, mem_preimage, MeasurableEquiv.toLp_symm_apply]
      simpa only [zpow_neg_natCast_eq_inv_pow] using
        TauCeti.centre_mem_dyadicCube (ι := Fin d) (-(n : ℤ)) k
    by_contra hnot
    exact (disjoint_dyadicCubeRd_unitCubeRd hnot).notMem_of_mem_left hx_mem (hsub hx_mem)
  · intro hk x hx
    rw [unitCubeRd_def, dyadicCubeRd_def, mem_halfOpenCubeRd]
    rw [dyadicCubeRd_def, mem_halfOpenCubeRd] at hx
    intro j
    have hxj := hx j
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, pow_zero, zero_add]
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hk0 : (0 : ℝ) ≤ k j := by exact_mod_cast (hk j).1
    have hle_succ : (k j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Int.add_one_le_iff.mpr (hk j).2
    refine ⟨(mul_nonneg hk0 hpow_pos.le).trans hxj.1, ?_⟩
    calc x j < (k j : ℝ) * (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n := hxj.2
      _ = ((k j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by ring
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_right hle_succ hpow_pos.le
      _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (by positivity)]

/-- `unitCubeMeasure d` of a dyadic cube `dyadicCubeRd n k`. -/
theorem unitCubeMeasure_dyadicCubeRd (d n : ℕ) (k : Fin d → ℤ) :
    unitCubeMeasure d (dyadicCubeRd n k) =
      if ∀ j : Fin d, 0 ≤ k j ∧ k j < 2 ^ n then ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ d) else 0 := by
  rw [unitCubeMeasure_def, Measure.restrict_apply (measurableSet_dyadicCubeRd n k)]
  by_cases hk : ∀ j : Fin d, 0 ≤ k j ∧ k j < 2 ^ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      Set.inter_eq_left.mpr (dyadicCubeRd_subset_unitCubeRd_iff.mpr hk), volume_dyadicCubeRd]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      (disjoint_dyadicCubeRd_unitCubeRd hk).inter_eq, measure_empty]

/-- Every generation-`n` dyadic cube decomposes as the union of its `2^d` generation-`(n + 1)`
children. -/
theorem dyadicCubeRd_eq_iUnion_children {d : ℕ} (n : ℕ) (k : Fin d → ℤ) :
    dyadicCubeRd n k =
      ⋃ ε : Fin d → Fin 2, dyadicCubeRd (n + 1) (fun j ↦ 2 * k j + (ε j : ℤ)) := by
  ext x
  simp only [mem_dyadicCubeRd_iff, mem_iUnion]
  constructor
  · intro hx
    have hbounds : ∀ j : Fin d, 2 * k j ≤ dyadicCellIndex (n + 1) x j ∧
        dyadicCellIndex (n + 1) x j < 2 * k j + 2 := fun j ↦ by
      have hkj : k j = ⌊x j * (2 : ℝ) ^ n⌋ := by rw [← hx, dyadicCellIndex_apply]
      have hlo : (k j : ℝ) ≤ x j * (2 : ℝ) ^ n := hkj ▸ Int.floor_le _
      have hhi : x j * (2 : ℝ) ^ n < (k j : ℝ) + 1 := hkj ▸ Int.lt_floor_add_one _
      rw [dyadicCellIndex_apply]
      refine ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩ <;>
        · push_cast; rw [pow_succ]; linarith
    refine ⟨fun j ↦ ⟨(dyadicCellIndex (n + 1) x j - 2 * k j).toNat, by
      have := hbounds j; omega⟩, ?_⟩
    ext j; have := hbounds j; simp only; omega
  · rintro ⟨ε, hε⟩
    ext j
    have hj : dyadicCellIndex (n + 1) x j = 2 * k j + (ε j : ℤ) := congrFun hε j
    rw [dyadicCellIndex_apply] at hj ⊢
    have hlo : ((2 * k j + (ε j : ℤ) : ℤ) : ℝ) ≤ x j * (2 : ℝ) ^ (n + 1) := hj ▸ Int.floor_le _
    have hhi : x j * (2 : ℝ) ^ (n + 1) < ((2 * k j + (ε j : ℤ) : ℤ) : ℝ) + 1 :=
      hj ▸ Int.lt_floor_add_one _
    push_cast at hlo hhi
    have hε0 : (0 : ℝ) ≤ (ε j : ℕ) := Nat.cast_nonneg _
    have hε1 : ((ε j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ε j).2
    rw [pow_succ] at hlo hhi
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- The `2^d` generation-`(n + 1)` children of `dyadicCubeRd n k` are pairwise disjoint. -/
theorem dyadicCubeRd_children_pairwiseDisjoint {d : ℕ} (n : ℕ) (k : Fin d → ℤ) :
    Pairwise (Function.onFun Disjoint fun ε : Fin d → Fin 2 ↦
      dyadicCubeRd (d := d) (n + 1) (fun j ↦ 2 * k j + (ε j : ℤ))) := by
  intro ε₁ ε₂ hne
  refine dyadicCubeRd_disjoint fun heq ↦ hne ?_
  ext j; have hj := congrFun heq j; omega

/-! ### 2. Dyadic filtration and atomicity -/

private lemma dyadicFiltration_step_le (d n : ℕ) :
    MeasurableSpace.generateFrom (Set.range (dyadicCubeRd (d := d) n)) ≤
      MeasurableSpace.generateFrom (Set.range (dyadicCubeRd (d := d) (n + 1))) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨k, rfl⟩
  rw [dyadicCubeRd_eq_iUnion_children n k]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩

/-- The dyadic filtration on `EuclideanSpace ℝ (Fin d)`, where generation `n` is the σ-algebra
generated by the dyadic cubes `dyadicCubeRd n k`. -/
def dyadicFiltration (d : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) where
  seq n := MeasurableSpace.generateFrom (Set.range (dyadicCubeRd (d := d) n))
  mono' _ _ hmn := by
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (dyadicFiltration_step_le d _)
  le' n := MeasurableSpace.generateFrom_le fun _ ⟨k, hk⟩ ↦ hk ▸ measurableSet_dyadicCubeRd n k

/-- Definitional characterization of `dyadicFiltration d n`. -/
theorem dyadicFiltration_apply (d n : ℕ) :
    dyadicFiltration d n = MeasurableSpace.generateFrom (Set.range (dyadicCubeRd (d := d) n)) := by
  rfl

/-- Every generation-`n` dyadic cube is measurable with respect to `dyadicFiltration d n`. -/
theorem measurableSet_dyadicCubeRd_filtration (d n : ℕ) (k : Fin d → ℤ) :
    MeasurableSet[dyadicFiltration d n] (dyadicCubeRd n k) :=
  MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩

/-- Every `dyadicFiltration d n`-measurable set is a union of generation-`n` dyadic cubes. -/
theorem measurableSet_dyadicFiltration_iff_iUnion {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    MeasurableSet[dyadicFiltration d n] S ↔
      ∃ I : Set (Fin d → ℤ), S = ⋃ k ∈ I, dyadicCubeRd n k := by
  constructor
  · intro hS
    rw [dyadicFiltration_apply] at hS
    refine MeasurableSpace.generateFrom_induction (Set.range (dyadicCubeRd (d := d) n))
      (fun S _ ↦ ∃ I : Set (Fin d → ℤ), S = ⋃ k ∈ I, dyadicCubeRd n k)
      (fun _ ⟨k, hk⟩ _ ↦ ⟨{k}, by simp [hk]⟩) ⟨∅, by simp⟩ ?_ ?_ S hS
    · rintro S _ ⟨I, rfl⟩
      refine ⟨Iᶜ, ?_⟩
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      refine ⟨fun hx ↦ ⟨dyadicCellIndex n x, fun hmem ↦ hx _ hmem
        (mem_dyadicCubeRd_dyadicCellIndex n x), mem_dyadicCubeRd_dyadicCellIndex n x⟩, ?_⟩
      rintro ⟨k, hkI, hxk⟩ k' hk'I hxk'
      exact hkI (((mem_dyadicCubeRd_iff.mp hxk).symm.trans (mem_dyadicCubeRd_iff.mp hxk')) ▸ hk'I)
    · rintro f _ hf
      choose I hI using hf
      refine ⟨⋃ m : ℕ, I m, ?_⟩
      ext x
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, ⟨m, hkI⟩, hxk⟩ ↦
        ⟨m, (hI m).symm ▸ mem_iUnion₂.mpr ⟨k, hkI, hxk⟩⟩⟩
      rw [hI m] at hm; obtain ⟨k, hkI, hxk⟩ := mem_iUnion₂.mp hm; exact ⟨k, ⟨m, hkI⟩, hxk⟩
  · rintro ⟨I, rfl⟩
    exact MeasurableSet.biUnion (to_countable I) fun k _ ↦
      measurableSet_dyadicCubeRd_filtration d n k

/-- Atomicity of `dyadicCubeRd n k` in `dyadicFiltration d n`: any `dyadicFiltration d n`-measurable
subset of `dyadicCubeRd n k` is either empty or all of `dyadicCubeRd n k`. -/
theorem eq_empty_or_eq_of_measurableSet_dyadicFiltration_subset {d n : ℕ} {k : Fin d → ℤ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet[dyadicFiltration d n] S)
    (hsub : S ⊆ dyadicCubeRd n k) :
    S = ∅ ∨ S = dyadicCubeRd n k := by
  obtain ⟨I, rfl⟩ := measurableSet_dyadicFiltration_iff_iUnion.mp hS
  by_cases hk : k ∈ I
  · exact Or.inr (le_antisymm hsub (Set.subset_biUnion_of_mem hk))
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
    obtain ⟨k', hk'I, hxk'⟩ := mem_iUnion₂.mp hx
    exact hk (((mem_dyadicCubeRd_iff.mp (hsub hx)).symm.trans
      (mem_dyadicCubeRd_iff.mp hxk')) ▸ hk'I)

/-! ### 3. Dyadic martingales, quadratic variation, and LIL -/

/-- The dyadic step process `T_n(x) = c_n(k_n(x))` associated to a coefficient family `c`. -/
def dyadicStepProcess {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c n (dyadicCellIndex n x)

/-- Definitional equation for `dyadicStepProcess`. -/
theorem dyadicStepProcess_def {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ) :
    dyadicStepProcess c n = fun x ↦ c n (dyadicCellIndex n x) := by
  rfl

/-- Pointwise evaluation of `dyadicStepProcess`. -/
@[simp]
theorem dyadicStepProcess_apply {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dyadicStepProcess c n x = c n (dyadicCellIndex n x) := by
  rfl

/-- On any cube `dyadicCubeRd n k`, `dyadicStepProcess c n` takes the constant value `c n k`. -/
theorem dyadicStepProcess_eq_of_mem_dyadicCubeRd {d n : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ)
    {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dyadicCubeRd n k) :
    dyadicStepProcess c n x = c n k := by
  rw [dyadicStepProcess_apply, mem_dyadicCubeRd_iff.mp hx]

/-- Condition (2) of Section 3: on each cube `Q ∈ 𝒟_n`, the coefficient `c n k` equals the
arithmetic mean of the `2^d` child coefficients at generation `n + 1`. -/
def IsDyadicMartingaleCoeff {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) : Prop :=
  ∀ n (k : Fin d → ℤ), (∀ j, 0 ≤ k j ∧ k j < 2 ^ n) →
    c n k = (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2, c (n + 1) (fun j ↦ 2 * k j + (ε j : ℤ))

/-- Equivalence characterization of `IsDyadicMartingaleCoeff`. -/
theorem isDyadicMartingaleCoeff_iff {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) :
    IsDyadicMartingaleCoeff c ↔
      ∀ n (k : Fin d → ℤ), (∀ j, 0 ≤ k j ∧ k j < 2 ^ n) →
        c n k = (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2, c (n + 1) (fun j ↦ 2 * k j + (ε j : ℤ)) :=
  Iff.rfl

/-- Explicit Section 3 quadratic variation `<T>_n(x)` for a dyadic step process with coefficients
`c`. -/
def dyadicQuadVar {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.range n, (2 ^ d : ℝ)⁻¹ *
    ∑ ε : Fin d → Fin 2,
      (c (k + 1) (fun j ↦ 2 * dyadicCellIndex k x j + (ε j : ℤ)) -
        c k (dyadicCellIndex k x)) ^ 2

/-- Definitional equation for `dyadicQuadVar`. -/
theorem dyadicQuadVar_def {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuadVar c n x =
      ∑ k ∈ Finset.range n, (2 ^ d : ℝ)⁻¹ *
        ∑ ε : Fin d → Fin 2,
          (c (k + 1) (fun j ↦ 2 * dyadicCellIndex k x j + (ε j : ℤ)) -
            c k (dyadicCellIndex k x)) ^ 2 := by
  rfl

/-- `dyadicQuadVar c 0 x = 0`. -/
@[simp]
theorem dyadicQuadVar_zero {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dyadicQuadVar c 0 x = 0 := by
  simp [dyadicQuadVar_def]

/-- `dyadicQuadVar c` is nondecreasing in `n`. -/
theorem monotone_dyadicQuadVar {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Monotone (fun n ↦ dyadicQuadVar c n x) := by
  intro a b hab
  dsimp only
  rw [dyadicQuadVar_def, dyadicQuadVar_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma dyadicCellIndex_bounds_of_mem_unitCubeRd {d : ℕ} (n : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCubeRd d) :
    ∀ j : Fin d, 0 ≤ dyadicCellIndex n x j ∧ dyadicCellIndex n x j < 2 ^ n := by
  have hdisj := not_disjoint_iff.mpr ⟨x, mem_dyadicCubeRd_dyadicCellIndex n x, hx⟩
  refine dyadicCubeRd_subset_unitCubeRd_iff.mp ?_
  by_contra hnsub
  exact hdisj (disjoint_dyadicCubeRd_unitCubeRd fun h ↦
    hnsub (dyadicCubeRd_subset_unitCubeRd_iff.mpr h))

private def toFinCube {d : ℕ} (n : ℕ) (k : Fin d → ℤ)
    (hk : ∀ j : Fin d, 0 ≤ k j ∧ k j < 2 ^ n) : Fin d → Fin (2 ^ n) :=
  fun j ↦ ⟨(k j).toNat, (Int.toNat_lt (hk j).1).mpr (by exact_mod_cast (hk j).2)⟩

private lemma toFinCube_cast {d : ℕ} (n : ℕ) (k : Fin d → ℤ)
    (hk : ∀ j : Fin d, 0 ≤ k j ∧ k j < 2 ^ n) :
    (fun j ↦ (toFinCube n k hk j : ℤ)) = k := by
  ext j; have := (hk j).1; simp only [toFinCube]; omega

private lemma inv_pow_succ_pow (n d : ℕ) :
    ((2 : ℝ)⁻¹ ^ (n + 1)) ^ d = ((2 : ℝ)⁻¹ ^ n) ^ d * (2 ^ d : ℝ)⁻¹ := by
  rw [pow_succ, mul_pow]; congr 1; exact inv_pow 2 d

private lemma child_cube_bounds {d n : ℕ} {k : Fin d → ℤ}
    (hk : ∀ j : Fin d, 0 ≤ k j ∧ k j < 2 ^ n) (ε : Fin d → Fin 2) :
    ∀ j : Fin d, 0 ≤ 2 * k j + (ε j : ℤ) ∧ 2 * k j + (ε j : ℤ) < 2 ^ (n + 1) := fun j ↦ by
  have hkj := hk j
  have hεj : (0 : ℤ) ≤ (ε j : ℤ) ∧ (ε j : ℤ) < 2 := ⟨by positivity, by exact_mod_cast (ε j).2⟩
  rw [pow_succ]; omega

private lemma integral_dyadicCubeRd_eq_const {d n : ℕ} {k : Fin d → ℤ}
    (hk : ∀ j, 0 ≤ k j ∧ k j < 2 ^ n) {f : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hf : ∀ x ∈ dyadicCubeRd n k, f x = v) :
    ∫ x in dyadicCubeRd n k, f x ∂(unitCubeMeasure d) = ((2 : ℝ)⁻¹ ^ n) ^ d * v := by
  rw [setIntegral_congr_fun (measurableSet_dyadicCubeRd n k) hf, setIntegral_const,
    smul_eq_mul, Measure.real, unitCubeMeasure_dyadicCubeRd,
    ite_eq_left_iff.mpr fun h ↦ absurd hk h, ENNReal.toReal_ofReal (by positivity)]

private lemma stronglyMeasurable_of_dyadicCellIndex {d : ℕ} (n : ℕ) (g : (Fin d → ℤ) → ℝ) :
    StronglyMeasurable[dyadicFiltration d n]
      (fun x : EuclideanSpace ℝ (Fin d) ↦ g (dyadicCellIndex n x)) := by
  refine Measurable.stronglyMeasurable fun s _ ↦ ?_
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ g (dyadicCellIndex n x)) ⁻¹' s =
      ⋃ k ∈ {k : Fin d → ℤ | g k ∈ s}, dyadicCubeRd n k := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop, mem_dyadicCubeRd_iff]
    exact ⟨fun hx ↦ ⟨dyadicCellIndex n x, hx, rfl⟩, fun ⟨k, hk, heq⟩ ↦ heq ▸ hk⟩
  rw [hpre]
  exact measurableSet_dyadicFiltration_iff_iUnion.mpr ⟨_, rfl⟩

private lemma memLp_of_dyadicCellIndex {d : ℕ} (n : ℕ) (g : (Fin d → ℤ) → ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ g (dyadicCellIndex n x)) 2
      (unitCubeMeasure d) := by
  have := isProbabilityMeasure_unitCubeMeasure d
  let M : ℝ := ∑ idx : Fin d → Fin (2 ^ n), |g (fun j ↦ (idx j : ℤ))|
  refine MemLp.of_bound
    ((stronglyMeasurable_of_dyadicCellIndex n g).mono
      (dyadicFiltration d |>.le n)).aestronglyMeasurable M ?_
  rw [unitCubeMeasure_def]
  filter_upwards [ae_restrict_mem (measurableSet_unitCubeRd d)] with x hx
  have hbd := dyadicCellIndex_bounds_of_mem_unitCubeRd n hx
  rw [Real.norm_eq_abs, ← toFinCube_cast n (dyadicCellIndex n x) hbd]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (g fun j ↦ (i j : ℤ)))
    (Finset.mem_univ (toFinCube n (dyadicCellIndex n x) hbd))

/-- `dyadicStepProcess c n` is strongly measurable with respect to `dyadicFiltration d n`. -/
theorem stronglyMeasurable_dyadicStepProcess {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ) :
    StronglyMeasurable[dyadicFiltration d n] (dyadicStepProcess c n) := by
  rw [dyadicStepProcess_def]
  exact stronglyMeasurable_of_dyadicCellIndex n (c n)

/-- Every dyadic step process is in `L^2(unitCubeMeasure d)` (in fact bounded on `unitCubeRd d`).
-/
theorem memLp_dyadicStepProcess {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ) :
    MemLp (dyadicStepProcess c n) 2 (unitCubeMeasure d) := by
  rw [dyadicStepProcess_def]
  exact memLp_of_dyadicCellIndex n (c n)

private lemma setIntegral_dyadicFiltration_eq_of_cube_eq {d n : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f (unitCubeMeasure d)) (hg : Integrable g (unitCubeMeasure d))
    (hcube : ∀ k : Fin d → ℤ, (∀ j, 0 ≤ k j ∧ k j < 2 ^ n) →
      ∫ x in dyadicCubeRd n k, f x ∂(unitCubeMeasure d) =
        ∫ x in dyadicCubeRd n k, g x ∂(unitCubeMeasure d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet[dyadicFiltration d n] S) :
    ∫ x in S, f x ∂(unitCubeMeasure d) = ∫ x in S, g x ∂(unitCubeMeasure d) := by
  classical
  obtain ⟨I, rfl⟩ := measurableSet_dyadicFiltration_iff_iUnion.mp hS
  let F : Finset (Fin d → ℤ) :=
    Finset.image (fun idx : Fin d → Fin (2 ^ n) ↦ fun j ↦ (idx j : ℤ)) Finset.univ
  have hF_mem : ∀ k : Fin d → ℤ, k ∈ F ↔ (∀ j, 0 ≤ k j ∧ k j < 2 ^ n) := fun k ↦ by
    simp only [F, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨idx, hidx⟩ j ↦ hidx ▸ ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (idx j).2⟩,
      fun hk ↦ ⟨toFinCube n k hk, toFinCube_cast n k hk⟩⟩
  let F₀ : Finset (Fin d → ℤ) := F.filter (fun k ↦ k ∈ I)
  let S₀ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ k ∈ F₀, dyadicCubeRd n k
  have hS_ae : (⋃ k ∈ I, dyadicCubeRd n k) =ᵐ[unitCubeMeasure d] S₀ := by
    have hsub : S₀ ⊆ ⋃ k ∈ I, dyadicCubeRd n k := fun x hx ↦ by
      obtain ⟨k, hkF₀, hxk⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨k, (Finset.mem_filter.mp hkF₀).2, hxk⟩
    have hnull1 : unitCubeMeasure d ((⋃ k ∈ I, dyadicCubeRd n k) \ S₀) = 0 := by
      have hdiff_sub : (⋃ k ∈ I, dyadicCubeRd n k) \ S₀ ⊆
          ⋃ k ∈ {k ∈ I | ¬ ∀ j, 0 ≤ k j ∧ k j < 2 ^ n}, dyadicCubeRd n k := by
        intro x ⟨hx, hx0⟩
        obtain ⟨k, hkI, hxk⟩ := mem_iUnion₂.mp hx
        refine mem_iUnion₂.mpr ⟨k, ⟨hkI, fun hbd ↦ hx0 ?_⟩, hxk⟩
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨(hF_mem k).mpr hbd, hkI⟩, hxk⟩
      refine measure_mono_null hdiff_sub
        ((measure_biUnion_null_iff (to_countable _)).mpr fun k hk ↦ ?_)
      rw [unitCubeMeasure_dyadicCubeRd, ite_eq_right_iff.mpr fun h ↦ absurd h hk.2]
    have hnull2 : unitCubeMeasure d (S₀ \ ⋃ k ∈ I, dyadicCubeRd n k) = 0 := by
      have hsub_eq : S₀ \ ⋃ k ∈ I, dyadicCubeRd n k = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.2 (hsub hx.1)
      rw [hsub_eq, measure_empty]
    exact MeasureTheory.ae_eq_set.mpr ⟨hnull1, hnull2⟩
  rw [setIntegral_congr_set hS_ae, setIntegral_congr_set hS_ae]
  have hdisj : PairwiseDisjoint (F₀ : Set (Fin d → ℤ)) (dyadicCubeRd (d := d) n) :=
    fun _ _ _ _ hne ↦ dyadicCubeRd_disjoint hne
  rw [integral_biUnion_finset F₀ (fun k _ ↦ measurableSet_dyadicCubeRd n k) hdisj
      (fun _ _ ↦ hf.integrableOn),
    integral_biUnion_finset F₀ (fun k _ ↦ measurableSet_dyadicCubeRd n k) hdisj
      (fun _ _ ↦ hg.integrableOn)]
  exact Finset.sum_congr rfl fun k hk ↦ hcube k ((hF_mem k).mp (Finset.mem_filter.mp hk).1)

private lemma condExp_of_dyadicCellIndex {d n : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f (unitCubeMeasure d))
    (g : (Fin d → ℤ) → ℝ)
    (hcube : ∀ k : Fin d → ℤ, (∀ j, 0 ≤ k j ∧ k j < 2 ^ n) →
      ∫ x in dyadicCubeRd n k, f x ∂(unitCubeMeasure d) =
        ((2 : ℝ)⁻¹ ^ n) ^ d * g k) :
    (unitCubeMeasure d)[f | dyadicFiltration d n] =ᵐ[unitCubeMeasure d]
      fun x ↦ g (dyadicCellIndex n x) := by
  have := isProbabilityMeasure_unitCubeMeasure d
  have hg_meas := stronglyMeasurable_of_dyadicCellIndex n g
  have hg_int := (memLp_of_dyadicCellIndex n g).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (dyadicFiltration d |>.le n) hf
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  intro s hs _
  refine setIntegral_dyadicFiltration_eq_of_cube_eq hg_int hf (fun k hk ↦ ?_) hs
  rw [integral_dyadicCubeRd_eq_const hk (fun x hx ↦ by rw [mem_dyadicCubeRd_iff.mp hx]), hcube k hk]

/-- When `IsDyadicMartingaleCoeff c`, `dyadicStepProcess c` is a martingale with respect to
`(dyadicFiltration d, unitCubeMeasure d)`. -/
theorem martingale_dyadicStepProcess {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℝ}
    (hc : IsDyadicMartingaleCoeff c) :
    Martingale (dyadicStepProcess c) (dyadicFiltration d) (unitCubeMeasure d) := by
  have := isProbabilityMeasure_unitCubeMeasure d
  refine martingale_nat (stronglyMeasurable_dyadicStepProcess c)
    (fun n ↦ (memLp_dyadicStepProcess c n).integrable one_le_two) fun n ↦ ?_
  have hf_int := (memLp_dyadicStepProcess c (n + 1)).integrable one_le_two
  refine (condExp_of_dyadicCellIndex hf_int (c n) fun k hk ↦ ?_).symm
  rw [dyadicCubeRd_eq_iUnion_children n k,
    integral_iUnion_fintype (fun ε ↦ measurableSet_dyadicCubeRd (n + 1) _)
      (dyadicCubeRd_children_pairwiseDisjoint n k) (fun _ ↦ hf_int.integrableOn)]
  have hchild : ∀ ε : Fin d → Fin 2,
      ∫ x in dyadicCubeRd (n + 1) (fun j ↦ 2 * k j + (ε j : ℤ)),
        dyadicStepProcess c (n + 1) x ∂(unitCubeMeasure d) =
      ((2 : ℝ)⁻¹ ^ (n + 1)) ^ d * c (n + 1) (fun j ↦ 2 * k j + (ε j : ℤ)) := fun ε ↦
    integral_dyadicCubeRd_eq_const (child_cube_bounds hk ε)
      fun x hx ↦ dyadicStepProcess_eq_of_mem_dyadicCubeRd c hx
  simp_rw [hchild, ← Finset.mul_sum]
  rw [hc n k hk, inv_pow_succ_pow, mul_assoc]

/-- Every dyadic step process `dyadicStepProcess c` is predictably step-bounded with constant
`Real.sqrt (2 ^ d)`. -/
theorem isPredictablyStepBounded_dyadicStepProcess {d : ℕ} (c : ℕ → (Fin d → ℤ) → ℝ) :
    IsPredictablyStepBounded (dyadicStepProcess c) (dyadicFiltration d) (unitCubeMeasure d)
      (Real.sqrt (2 ^ d)) := by
  have := isProbabilityMeasure_unitCubeMeasure d
  have hcard_eq : Fintype.card (Fin d → Fin 2) = 2 ^ d := by simp
  have hbranch : ∀ k : ℕ, ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ᵐ x ∂(unitCubeMeasure d), ∃ m : ℕ, x ∈ A m) ∧
      (∀ m : ℕ, 0 < unitCubeMeasure d (A m) →
        MeasurableSet[dyadicFiltration d k] (A m) ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet[dyadicFiltration d k] S →
          S ⊆ A m → unitCubeMeasure d S = 0 ∨ unitCubeMeasure d S = unitCubeMeasure d (A m)) ∧
        ∃ (B : Fin (2 ^ d) → Set (EuclideanSpace ℝ (Fin d))) (inc : Fin (2 ^ d) → ℝ),
          (∀ j : Fin (2 ^ d), MeasurableSet[dyadicFiltration d (k + 1)] (B j)) ∧
          Pairwise (Function.onFun Disjoint B) ∧
          (⋃ j : Fin (2 ^ d), B j) = A m ∧
          (∀ j : Fin (2 ^ d),
            unitCubeMeasure d (B j) = unitCubeMeasure d (A m) / ((2 ^ d : ℕ) : ℝ≥0∞)) ∧
          (∀ j : Fin (2 ^ d), ∀ᵐ x ∂((unitCubeMeasure d).restrict (B j)),
            dyadicStepProcess c (k + 1) x - dyadicStepProcess c k x = inc j)) := by
    intro k
    let eA : (Fin d → Fin (2 ^ k)) ≃ Fin ((2 ^ k) ^ d) :=
      (Fintype.equivFin (Fin d → Fin (2 ^ k))).trans (finCongr (by simp))
    let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
      if hm : m < (2 ^ k) ^ d then dyadicCubeRd k (fun j ↦ (eA.symm ⟨m, hm⟩ j : ℤ)) else ∅
    refine ⟨A, ?_, ?_⟩
    · rw [unitCubeMeasure_def]
      filter_upwards [ae_restrict_mem (measurableSet_unitCubeRd d)] with x hx
      have hbd := dyadicCellIndex_bounds_of_mem_unitCubeRd k hx
      let idx := toFinCube k (dyadicCellIndex k x) hbd
      refine ⟨(eA idx).1, ?_⟩
      simp only [A, (eA idx).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      rw [show (fun j ↦ (idx j : ℤ)) = dyadicCellIndex k x from toFinCube_cast k _ hbd]
      exact mem_dyadicCubeRd_dyadicCellIndex k x
    · intro m hm_pos
      have hm : m < (2 ^ k) ^ d := by
        by_contra hnot
        simp only [A, hnot, ↓reduceDIte, measure_empty, lt_self_iff_false] at hm_pos
      let kvec : Fin d → ℤ := fun j ↦ (eA.symm ⟨m, hm⟩ j : ℤ)
      have hAm_eq : A m = dyadicCubeRd k kvec := by simp only [A, hm, ↓reduceDIte, kvec]
      have hk_bd : ∀ j : Fin d, 0 ≤ kvec j ∧ kvec j < 2 ^ k := fun j ↦
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (eA.symm ⟨m, hm⟩ j).2⟩
      refine ⟨hAm_eq ▸ measurableSet_dyadicCubeRd_filtration d k kvec, fun S hS hsub ↦ ?_, ?_⟩
      · rw [hAm_eq] at hsub ⊢
        rcases eq_empty_or_eq_of_measurableSet_dyadicFiltration_subset hS hsub with rfl | rfl
        · exact Or.inl measure_empty
        · exact Or.inr rfl
      · let eB : Fin (2 ^ d) ≃ (Fin d → Fin 2) :=
          (finCongr hcard_eq.symm).trans (Fintype.equivFin (Fin d → Fin 2)).symm
        let B : Fin (2 ^ d) → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦
          dyadicCubeRd (k + 1) (fun i ↦ 2 * kvec i + (eB j i : ℤ))
        let inc : Fin (2 ^ d) → ℝ := fun j ↦
          c (k + 1) (fun i ↦ 2 * kvec i + (eB j i : ℤ)) - c k kvec
        refine ⟨B, inc, fun j ↦ measurableSet_dyadicCubeRd_filtration d (k + 1) _, ?_, ?_, ?_, ?_⟩
        · intro j₁ j₂ hne
          exact dyadicCubeRd_children_pairwiseDisjoint k kvec (eB.injective.ne hne)
        · rw [hAm_eq, dyadicCubeRd_eq_iUnion_children k kvec]
          dsimp only [B]
          exact eB.surjective.iUnion_comp
            (fun ε : Fin d → Fin 2 ↦ dyadicCubeRd (k + 1) fun j ↦ 2 * kvec j + (ε j : ℤ))
        · intro j
          have hchild_bd := child_cube_bounds hk_bd (eB j)
          dsimp only [B]
          rw [hAm_eq, unitCubeMeasure_dyadicCubeRd, unitCubeMeasure_dyadicCubeRd,
            ite_eq_left_iff.mpr fun h ↦ absurd hchild_bd h,
            ite_eq_left_iff.mpr fun h ↦ absurd hk_bd h]
          have hdiv : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ d = ((2 : ℝ)⁻¹ ^ k) ^ d / ((2 ^ d : ℕ) : ℝ) := by
            rw [inv_pow_succ_pow, div_eq_mul_inv]; push_cast; rfl
          rw [hdiv, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
        · intro j
          refine ae_restrict_of_forall_mem (measurableSet_dyadicCubeRd (k + 1) _) fun x hx ↦ ?_
          have hx_parent : x ∈ dyadicCubeRd k kvec :=
            (dyadicCubeRd_eq_iUnion_children k kvec).symm ▸ mem_iUnion.mpr ⟨eB j, hx⟩
          rw [dyadicStepProcess_eq_of_mem_dyadicCubeRd c hx,
            dyadicStepProcess_eq_of_mem_dyadicCubeRd c hx_parent]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    IsPredictablyStepBounded.of_uniformBranching (memLp_dyadicStepProcess c) hbranch

/-- Almost-sure equality between `predictableQuadVariation (dyadicStepProcess c)` and
`dyadicQuadVar c`. -/
theorem predictableQuadVariation_dyadicStepProcess_ae_eq {d : ℕ}
    (c : ℕ → (Fin d → ℤ) → ℝ) (n : ℕ) :
    predictableQuadVariation (dyadicStepProcess c) (dyadicFiltration d) (unitCubeMeasure d) n
      =ᵐ[unitCubeMeasure d] dyadicQuadVar c n := by
  have := isProbabilityMeasure_unitCubeMeasure d
  have hstep : ∀ k : ℕ,
      (unitCubeMeasure d)[fun x' ↦
          ‖dyadicStepProcess c (k + 1) x' - dyadicStepProcess c k x'‖ ^ 2 |
          dyadicFiltration d k]
        =ᵐ[unitCubeMeasure d]
      fun x ↦ (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        (c (k + 1) (fun j ↦ 2 * dyadicCellIndex k x j + (ε j : ℤ)) -
          c k (dyadicCellIndex k x)) ^ 2 := by
    intro k
    have hsq_int : Integrable
        (fun x' ↦ ‖dyadicStepProcess c (k + 1) x' - dyadicStepProcess c k x'‖ ^ 2)
        (unitCubeMeasure d) := by
      simpa only [Pi.sub_apply] using
        ((memLp_dyadicStepProcess c (k + 1)).sub (memLp_dyadicStepProcess c k)).integrable_norm_pow
          (by norm_num)
    refine condExp_of_dyadicCellIndex hsq_int
      (fun m ↦ (2 ^ d : ℝ)⁻¹ * ∑ ε : Fin d → Fin 2,
        (c (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ)) - c k m) ^ 2) fun m hm ↦ ?_
    rw [dyadicCubeRd_eq_iUnion_children k m,
      integral_iUnion_fintype (fun ε ↦ measurableSet_dyadicCubeRd (k + 1) _)
        (dyadicCubeRd_children_pairwiseDisjoint k m) (fun _ ↦ hsq_int.integrableOn)]
    have hchild : ∀ ε : Fin d → Fin 2,
        ∫ x' in dyadicCubeRd (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ)),
          ‖dyadicStepProcess c (k + 1) x' - dyadicStepProcess c k x'‖ ^ 2 ∂(unitCubeMeasure d) =
        ((2 : ℝ)⁻¹ ^ (k + 1)) ^ d *
          (c (k + 1) (fun j ↦ 2 * m j + (ε j : ℤ)) - c k m) ^ 2 := fun ε ↦
      integral_dyadicCubeRd_eq_const (child_cube_bounds hm ε) fun x' hx' ↦ by
        have hx'_parent : x' ∈ dyadicCubeRd k m :=
          (dyadicCubeRd_eq_iUnion_children k m).symm ▸ mem_iUnion.mpr ⟨ε, hx'⟩
        rw [dyadicStepProcess_eq_of_mem_dyadicCubeRd c hx',
          dyadicStepProcess_eq_of_mem_dyadicCubeRd c hx'_parent, Real.norm_eq_abs, sq_abs]
    simp_rw [hchild, ← Finset.mul_sum]
    rw [inv_pow_succ_pow, mul_assoc]
  filter_upwards [ae_all_iff.mpr hstep] with x hx
  rw [predictableQuadVariation_def, dyadicQuadVar_def]
  exact Finset.sum_congr rfl fun k _ ↦ hx k

/-- Finite-variation convergence for dyadic martingales (Section 3): for `unitCubeMeasure d`-a.e.
`x`, if `dyadicQuadVar c n x` is bounded above in `n`, then `dyadicStepProcess c n x` converges
to a finite limit and is bounded. -/
theorem ae_tendsto_of_bddAbove_dyadicQuadVar {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℝ}
    (hc : IsDyadicMartingaleCoeff c) :
    ∀ᵐ x ∂(unitCubeMeasure d), (∃ B : ℝ, ∀ n : ℕ, dyadicQuadVar c n x ≤ B) →
      (∃ L : ℝ, Tendsto (fun n ↦ dyadicStepProcess c n x) atTop (𝓝 L)) ∧
      (∃ M : ℝ, ∀ n : ℕ, |dyadicStepProcess c n x| ≤ M) := by
  have := isProbabilityMeasure_unitCubeMeasure d
  have hqv := ae_all_iff.mpr (predictableQuadVariation_dyadicStepProcess_ae_eq c)
  have hconv :=
    (martingale_dyadicStepProcess hc).ae_tendsto_and_bdd_of_bddAbove_predictableQuadVariation
      (memLp_dyadicStepProcess c)
  filter_upwards [hqv, hconv] with x hqx hx ⟨B, hB⟩
  exact hx ⟨B, fun n ↦ (hqx n).symm ▸ hB n⟩

/-- Equation `(3.2)` (`LILmar`) for dyadic martingales under `unitCubeMeasure d`: for
`unitCubeMeasure d`-a.e. `x` on the divergence set `{x | ∀ B, ∃ n, B < dyadicQuadVar c n x}`,
`limsup_{n → ∞} |T_n(x)| / √(⟨T⟩_n(x) log log ⟨T⟩_n(x)) ≤ lilUpperBoundConst √(2^d)` in `EReal`. -/
theorem ae_limsup_dyadicMartingale_le {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℝ}
    (hc : IsDyadicMartingaleCoeff c) :
    ∀ᵐ x ∂(unitCubeMeasure d), (∀ B : ℝ, ∃ n : ℕ, B < dyadicQuadVar c n x) →
      Filter.limsup (fun n ↦ ((|dyadicStepProcess c n x| /
        Real.sqrt (dyadicQuadVar c n x * Real.log (Real.log (dyadicQuadVar c n x))) : ℝ) :
        EReal)) atTop ≤ (lilUpperBoundConst (Real.sqrt (2 ^ d)) : EReal) := by
  have := isProbabilityMeasure_unitCubeMeasure d
  have hqv := ae_all_iff.mpr (predictableQuadVariation_dyadicStepProcess_ae_eq c)
  have hlil := (martingale_dyadicStepProcess hc).ae_limsup_div_sqrt_predictableQuadVariation_le
    (memLp_dyadicStepProcess c) (isPredictablyStepBounded_dyadicStepProcess c)
  filter_upwards [hqv, hlil] with x hqx hx hdiv
  have hres := hx fun B ↦ by obtain ⟨n, hn⟩ := hdiv B; exact ⟨n, (hqx n).symm ▸ hn⟩
  simpa only [hqx] using hres

/-- Combined convergence / upper-LIL dichotomy for dyadic martingales under `unitCubeMeasure d`.
-/
theorem ae_dichotomy_dyadicMartingale {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℝ}
    (hc : IsDyadicMartingaleCoeff c) :
    ∀ᵐ x ∂(unitCubeMeasure d),
      ((∃ L : ℝ, Tendsto (fun n ↦ dyadicStepProcess c n x) atTop (𝓝 L)) ∧
        (∃ M : ℝ, ∀ n : ℕ, |dyadicStepProcess c n x| ≤ M)) ∨
      ((∀ B : ℝ, ∃ n : ℕ, B < dyadicQuadVar c n x) ∧
        Filter.limsup (fun n ↦ ((|dyadicStepProcess c n x| /
          Real.sqrt (dyadicQuadVar c n x * Real.log (Real.log (dyadicQuadVar c n x))) : ℝ) :
          EReal)) atTop ≤ (lilUpperBoundConst (Real.sqrt (2 ^ d)) : EReal)) := by
  filter_upwards [ae_tendsto_of_bddAbove_dyadicQuadVar hc,
    ae_limsup_dyadicMartingale_le hc] with x hconv hlil
  by_cases hbdd : ∃ B : ℝ, ∀ n : ℕ, dyadicQuadVar c n x ≤ B
  · exact Or.inl (hconv hbdd)
  · push Not at hbdd
    exact Or.inr ⟨hbdd, hlil hbdd⟩

/-- Volume-a.e. form on `unitCubeRd d` of `ae_tendsto_of_bddAbove_dyadicQuadVar`. -/
theorem ae_tendsto_of_bddAbove_dyadicQuadVar_on_unitCubeRd {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℝ}
    (hc : IsDyadicMartingaleCoeff c) :
    ∀ᵐ x ∂volume, x ∈ unitCubeRd d →
      (∃ B : ℝ, ∀ n : ℕ, dyadicQuadVar c n x ≤ B) →
      (∃ L : ℝ, Tendsto (fun n ↦ dyadicStepProcess c n x) atTop (𝓝 L)) ∧
      (∃ M : ℝ, ∀ n : ℕ, |dyadicStepProcess c n x| ≤ M) := by
  rw [← ae_restrict_iff' (measurableSet_unitCubeRd d), ← unitCubeMeasure_def]
  exact ae_tendsto_of_bddAbove_dyadicQuadVar hc

/-- Volume-a.e. form on `unitCubeRd d` of `ae_limsup_dyadicMartingale_le`. -/
theorem ae_limsup_dyadicMartingale_le_on_unitCubeRd {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℝ}
    (hc : IsDyadicMartingaleCoeff c) :
    ∀ᵐ x ∂volume, x ∈ unitCubeRd d →
      (∀ B : ℝ, ∃ n : ℕ, B < dyadicQuadVar c n x) →
      Filter.limsup (fun n ↦ ((|dyadicStepProcess c n x| /
        Real.sqrt (dyadicQuadVar c n x * Real.log (Real.log (dyadicQuadVar c n x))) : ℝ) :
        EReal)) atTop ≤ (lilUpperBoundConst (Real.sqrt (2 ^ d)) : EReal) := by
  rw [← ae_restrict_iff' (measurableSet_unitCubeRd d), ← unitCubeMeasure_def]
  exact ae_limsup_dyadicMartingale_le hc

/-- Volume-a.e. form on `unitCubeRd d` of `ae_dichotomy_dyadicMartingale`. -/
theorem ae_dichotomy_dyadicMartingale_on_unitCubeRd {d : ℕ} {c : ℕ → (Fin d → ℤ) → ℝ}
    (hc : IsDyadicMartingaleCoeff c) :
    ∀ᵐ x ∂volume, x ∈ unitCubeRd d →
      ((∃ L : ℝ, Tendsto (fun n ↦ dyadicStepProcess c n x) atTop (𝓝 L)) ∧
        (∃ M : ℝ, ∀ n : ℕ, |dyadicStepProcess c n x| ≤ M)) ∨
      ((∀ B : ℝ, ∃ n : ℕ, B < dyadicQuadVar c n x) ∧
        Filter.limsup (fun n ↦ ((|dyadicStepProcess c n x| /
          Real.sqrt (dyadicQuadVar c n x * Real.log (Real.log (dyadicQuadVar c n x))) : ℝ) :
          EReal)) atTop ≤ (lilUpperBoundConst (Real.sqrt (2 ^ d)) : EReal)) := by
  rw [← ae_restrict_iff' (measurableSet_unitCubeRd d), ← unitCubeMeasure_def]
  exact ae_dichotomy_dyadicMartingale hc

end Papers.arxiv_2605_20018

end
