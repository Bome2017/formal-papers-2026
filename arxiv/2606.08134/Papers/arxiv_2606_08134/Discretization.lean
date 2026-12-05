/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.Basic

/-!
# Quantitative Discretization and Convergence in Measure for Critical-Scale Transitions

Quantitative phase-transition lower bounds, grid discretization (`P₁`, `P₂`, `P₃`, `P̄₃`),
uniform bad-index cardinality bounds, and convergence in measure toward the wells `{-1, 1}` for
the critical-scale $H^{1/2}$ phase-transition functionals of Braides–Komilov (`arXiv:2606.08134`,
Section 3).

## Main declarations

* `Papers.arxiv_2606_08134.wellMinusSet`, `Papers.arxiv_2606_08134.wellPlusSet`,
  `Papers.arxiv_2606_08134.lower_bound_lemma`,
  `Papers.arxiv_2606_08134.criticalEnergyOn_lowerBound_of_lower`,
  `Papers.arxiv_2606_08134.criticalEnergyOn_lowerBound`: well-neighborhood preimages and
  Alberti–Bouchitté–Seppecher transition lower bounds on subintervals.
* `Papers.arxiv_2606_08134.gridCell`, `Papers.arxiv_2606_08134.gridOpenCell`,
  `Papers.arxiv_2606_08134.cellMinusSet`, `Papers.arxiv_2606_08134.cellPlusSet`,
  `Papers.arxiv_2606_08134.cellMinusVol`, `Papers.arxiv_2606_08134.cellPlusVol`,
  `Papers.arxiv_2606_08134.indexSetP1`, `Papers.arxiv_2606_08134.indexSetP2`,
  `Papers.arxiv_2606_08134.indexSetP3`, `Papers.arxiv_2606_08134.indexSetP3Bar`:
  parameterized grid discretization and pure/transition cell index sets.
* `Papers.arxiv_2606_08134.unitGridCount`, `Papers.arxiv_2606_08134.unitGridIdx`,
  `Papers.arxiv_2606_08134.centeredGridCount`, `Papers.arxiv_2606_08134.centeredGridIdx`:
  unit-interval and jump-centered grid index families.
* `Papers.arxiv_2606_08134.discretization_partition_eq_of_lt`,
  `Papers.arxiv_2606_08134.discretization_bad_card_le_of_lower`,
  `Papers.arxiv_2606_08134.discretization_partition_eventually`,
  `Papers.arxiv_2606_08134.discretization_unit_partition_eventually`,
  `Papers.arxiv_2606_08134.discretization_bad_card_bdd`,
  `Papers.arxiv_2606_08134.discretization_unit_bad_card_bdd`: quantitative partition exhaustion
  and uniform cardinality bounds on transition indices.
* `Papers.arxiv_2606_08134.infDist_pm_one_eq`,
  `Papers.arxiv_2606_08134.measure_infDist_wells_le`,
  `Papers.arxiv_2606_08134.tendsto_measure_infDist_wells`,
  `Papers.arxiv_2606_08134.tendsto_measure_infDist_wells_fun`,
  `Papers.arxiv_2606_08134.tendsto_measure_abs_gt_one_add`: distance to `{-1, 1}` and convergence
  in measure along finite-energy sequences.

## Source correspondence

* `2026BK.tex`:
  * Section 3 (`\ref{lower bound lemma}`): `wellMinusSet`, `wellPlusSet`, `lower_bound_lemma`,
    `criticalEnergyOn_lowerBound_of_lower`, `criticalEnergyOn_lowerBound`.
  * Section 3.1 (`\ref{discr}`, Proposition `\ref{3.2}`): `gridCell`, `gridOpenCell`,
    `cellMinusSet`, `cellPlusSet`, `cellMinusVol`, `cellPlusVol`, `indexSetP1`, `indexSetP2`,
    `indexSetP3`, `indexSetP3Bar`, `unitGridCount`, `unitGridIdx`, `centeredGridCount`,
    `centeredGridIdx`, `discretization_partition_eq_of_lt`,
    `discretization_bad_card_le_of_lower`, `discretization_partition_eventually`,
    `discretization_unit_partition_eventually`, `discretization_bad_card_bdd`,
    `discretization_unit_bad_card_bdd`.
  * Section 3.2 (Proposition `\ref{convergence in measure}`): `infDist_pm_one_eq`,
    `measure_infDist_wells_le`, `tendsto_measure_infDist_wells`,
    `tendsto_measure_infDist_wells_fun`, `tendsto_measure_abs_gt_one_add`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Well preimages and Alberti–Bouchitté–Seppecher lower bounds -/

section LowerBoundLemma

/-- Sublevel set `{t ∈ (0, 1) | u(t) ≤ τ - 1}` near the `-1` well. -/
def wellMinusSet (τ : ℝ) (u : ℝ → ℝ) : Set ℝ :=
  {t ∈ Ioo (0 : ℝ) 1 | u t ≤ τ - 1}

theorem wellMinusSet_def (τ : ℝ) (u : ℝ → ℝ) :
    wellMinusSet τ u = {t ∈ Ioo (0 : ℝ) 1 | u t ≤ τ - 1} :=
  rfl

@[simp, grind =]
theorem mem_wellMinusSet {τ : ℝ} {u : ℝ → ℝ} {t : ℝ} :
    t ∈ wellMinusSet τ u ↔ t ∈ Ioo (0 : ℝ) 1 ∧ u t ≤ τ - 1 :=
  Iff.rfl

/-- Superlevel set `{t ∈ (0, 1) | 1 - τ ≤ u(t)}` near the `+1` well. -/
def wellPlusSet (τ : ℝ) (u : ℝ → ℝ) : Set ℝ :=
  {t ∈ Ioo (0 : ℝ) 1 | 1 - τ ≤ u t}

theorem wellPlusSet_def (τ : ℝ) (u : ℝ → ℝ) :
    wellPlusSet τ u = {t ∈ Ioo (0 : ℝ) 1 | 1 - τ ≤ u t} :=
  rfl

@[simp, grind =]
theorem mem_wellPlusSet {τ : ℝ} {u : ℝ → ℝ} {t : ℝ} :
    t ∈ wellPlusSet τ u ↔ t ∈ Ioo (0 : ℝ) 1 ∧ 1 - τ ≤ u t :=
  Iff.rfl

theorem measurableSet_wellMinusSet (τ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    MeasurableSet (wellMinusSet τ u) :=
  measurableSet_Ioo.inter (hu measurableSet_Iic)

theorem measurableSet_wellPlusSet (τ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    MeasurableSet (wellPlusSet τ u) :=
  measurableSet_Ioo.inter (hu measurableSet_Ici)

private lemma ae_eq_set_of_ae_restrict_eq {S : Set ℝ} (hS : MeasurableSet S)
    {u v : ℝ → ℝ} (h : u =ᵐ[volume.restrict S] v) (P : ℝ → Prop) :
    ({t ∈ S | P (u t)} : Set ℝ) =ᵐ[volume] ({t ∈ S | P (v t)} : Set ℝ) := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [(ae_restrict_iff' hS).mp h] with t ht
  exact and_congr_right fun htS ↦ by rw [ht htS]

theorem nullMeasurableSet_wellMinusSet (τ : ℝ) {u : ℝ → ℝ}
    (hu : AEMeasurable u (volume.restrict (Ioo (0 : ℝ) 1))) :
    NullMeasurableSet (wellMinusSet τ u) volume := by
  have hmeas : MeasurableSet (wellMinusSet τ (hu.mk u)) :=
    measurableSet_wellMinusSet τ hu.measurable_mk
  exact hmeas.nullMeasurableSet.congr
    (ae_eq_set_of_ae_restrict_eq measurableSet_Ioo hu.ae_eq_mk (· ≤ τ - 1)).symm

theorem nullMeasurableSet_wellPlusSet (τ : ℝ) {u : ℝ → ℝ}
    (hu : AEMeasurable u (volume.restrict (Ioo (0 : ℝ) 1))) :
    NullMeasurableSet (wellPlusSet τ u) volume := by
  have hmeas : MeasurableSet (wellPlusSet τ (hu.mk u)) :=
    measurableSet_wellPlusSet τ hu.measurable_mk
  exact hmeas.nullMeasurableSet.congr
    (ae_eq_set_of_ae_restrict_eq measurableSet_Ioo hu.ae_eq_mk (1 - τ ≤ ·)).symm

private lemma wellMinusSet_inter_Ioo {τ l r : ℝ} (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (u : ℝ → ℝ) :
    wellMinusSet τ u ∩ Ioo l r = {t ∈ Ioo l r | u t ≤ τ - 1} := by
  ext t
  simp only [mem_inter_iff, mem_wellMinusSet, mem_ofPred_eq, mem_Ioo]
  exact ⟨fun ⟨⟨_, hle⟩, hlr⟩ ↦ ⟨hlr, hle⟩,
    fun ⟨hlr, hle⟩ ↦ ⟨⟨⟨hl0.trans_lt hlr.1, hlr.2.trans_le hr1⟩, hle⟩, hlr⟩⟩

private lemma wellPlusSet_inter_Ioo {τ l r : ℝ} (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (u : ℝ → ℝ) :
    wellPlusSet τ u ∩ Ioo l r = {t ∈ Ioo l r | 1 - τ ≤ u t} := by
  ext t
  simp only [mem_inter_iff, mem_wellPlusSet, mem_ofPred_eq, mem_Ioo]
  exact ⟨fun ⟨⟨_, hge⟩, hlr⟩ ↦ ⟨hlr, hge⟩,
    fun ⟨hlr, hge⟩ ↦ ⟨⟨⟨hl0.trans_lt hlr.1, hlr.2.trans_le hr1⟩, hge⟩, hlr⟩⟩

/-- **Alberti–Bouchitté–Seppecher $H^{1/2}$ phase-transition lower bound** on `(l, r) ⊆ (0, 1)`
for a double-well potential `W`. -/
theorem lower_bound_lemma {W : ℝ → ℝ} {τ ε l r : ℝ}
    (hW : IsDoubleWellPotential W)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hl0 : 0 ≤ l) (hlr : l < r) (hr1 : r ≤ 1)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hA_pos : 0 < volume (wellMinusSet τ u ∩ Ioo l r))
    (hB_pos : 0 < volume (wellPlusSet τ u ∩ Ioo l r)) :
    let L := r - l
    let a := (volume (wellMinusSet τ u ∩ Ioo l r)).toReal / L
    let b := (volume (wellPlusSet τ u ∩ Ioo l r)).toReal / L
    ENNReal.ofReal (8 * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (a * b) + |Real.log ε| + Real.log L +
          Real.log (wellGapHeight W τ / (8 * (1 - τ) ^ 2)))) ≤
      slobodeckijTransitionEnergy W ε l r u := by
  have hu : AEMeasurable u (volume.restrict (Ioo l r)) :=
    (Lp.aestronglyMeasurable u).aemeasurable.mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo hl0 hr1) le_rfl)
  have hA_eq := wellMinusSet_inter_Ioo (τ := τ) hl0 hr1 u
  have hB_eq := wellPlusSet_inter_Ioo (τ := τ) hl0 hr1 u
  have hlb := slobodeckijTransitionEnergy_lowerBound (W := W) (u := u)
    hτ₀ hτ₁ hε₀ hε₁ hlr (hW.wellGapHeight_pos hτ₀) (fun _ hx ↦ hW.wellGapHeight_le hx) hu
    (hA_eq ▸ hA_pos) (hB_eq ▸ hB_pos)
  dsimp only at hlb ⊢
  rwa [← hA_eq, ← hB_eq] at hlb

/-- Kernel-weighted Alberti–Bouchitté–Seppecher lower bound on `(l, r)` for `criticalEnergyOn`
assuming a local kernel lower bound `α'` on `(l, r) × (l, r)` and an upper scale `β' ≥ α'`. -/
theorem criticalEnergyOn_lowerBound_of_lower {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    {τ δ ε l r α' β' : ℝ}
    (hW : IsDoubleWellPotential W)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlr : l < r)
    (hα' : 0 < α') (hαβ : α' ≤ β')
    (ha_low : ∀ s ∈ Ioo l r, ∀ t ∈ Ioo l r, α' ≤ a (s / δ) (t / δ))
    (hu : AEMeasurable u (volume.restrict (Ioo l r)))
    (hA_pos : 0 < volume {t ∈ Ioo l r | u t ≤ τ - 1})
    (hB_pos : 0 < volume {t ∈ Ioo l r | 1 - τ ≤ u t}) :
    let L := r - l
    let a_vol := (volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / L
    let b_vol := (volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / L
    ((8 * α' * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (a_vol * b_vol) + |Real.log ε| + Real.log L +
          Real.log (wellGapHeight W τ / (8 * β' * (1 - τ) ^ 2))) : ℝ) : EReal) ≤
      criticalEnergyOn W a δ ε l r u := by
  have hlb := slobodeckijTransitionEnergyWeighted_lowerBound_of_le
    (k := fun s t ↦ a (s / δ) (t / δ))
    hτ₀ hτ₁ hε₀ hε₁ hlr (hW.wellGapHeight_pos hτ₀) (fun _ hx ↦ hW.wellGapHeight_le hx)
    hα' hαβ ha_low hu hA_pos hB_pos
  dsimp only at hlb ⊢
  rw [criticalEnergyOn_def]
  have hcoe :
      ((8 * α' * (1 - τ) ^ 2 / |Real.log ε| *
          (Real.log (((volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / (r - l)) *
              ((volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / (r - l))) +
            |Real.log ε| + Real.log (r - l) +
            Real.log (wellGapHeight W τ / (8 * β' * (1 - τ) ^ 2))) : ℝ) : EReal) ≤
        ((ENNReal.ofReal (8 * α' * (1 - τ) ^ 2 / |Real.log ε| *
          (Real.log (((volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / (r - l)) *
              ((volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / (r - l))) +
            |Real.log ε| + Real.log (r - l) +
            Real.log (wellGapHeight W τ / (8 * β' * (1 - τ) ^ 2)))) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal]
    exact le_max_left (_ : EReal) 0
  exact hcoe.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hlb)

/-- Kernel-weighted Alberti–Bouchitté–Seppecher lower bound on `(l, r)` for `criticalEnergyOn`
with periodic kernel `a : ℝ² → [α, β]`. -/
theorem criticalEnergyOn_lowerBound {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    {τ δ ε l r α β : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlr : l < r)
    (hu : AEMeasurable u (volume.restrict (Ioo l r)))
    (hA_pos : 0 < volume {t ∈ Ioo l r | u t ≤ τ - 1})
    (hB_pos : 0 < volume {t ∈ Ioo l r | 1 - τ ≤ u t}) :
    let L := r - l
    let a_vol := (volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / L
    let b_vol := (volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / L
    ((8 * α * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (a_vol * b_vol) + |Real.log ε| + Real.log L +
          Real.log (wellGapHeight W τ / (8 * β * (1 - τ) ^ 2))) : ℝ) : EReal) ≤
      criticalEnergyOn W a δ ε l r u :=
  criticalEnergyOn_lowerBound_of_lower hW hτ₀ hτ₁ hε₀ hε₁ hlr
    ha.alpha_pos ha.alpha_le_beta (fun s _ t _ ↦ ha.alpha_le (s / δ) (t / δ)) hu hA_pos hB_pos

end LowerBoundLemma

/-! ### Grid discretization, index sets, and deterministic bounds -/

section Discretization

/-- Half-open discretization cell `[x₀ + k h, x₀ + (k + 1) h)`. -/
def gridCell (x₀ h : ℝ) (k : ℤ) : Set ℝ :=
  Ico (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 1) * h)

theorem gridCell_def (x₀ h : ℝ) (k : ℤ) :
    gridCell x₀ h k = Ico (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 1) * h) :=
  rfl

@[simp, grind =]
theorem mem_gridCell {x₀ h : ℝ} {k : ℤ} {t : ℝ} :
    t ∈ gridCell x₀ h k ↔ x₀ + (k : ℝ) * h ≤ t ∧ t < x₀ + ((k : ℝ) + 1) * h :=
  Iff.rfl

/-- Open discretization cell `(x₀ + k h, x₀ + (k + 1) h)`. -/
def gridOpenCell (x₀ h : ℝ) (k : ℤ) : Set ℝ :=
  Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 1) * h)

theorem gridOpenCell_def (x₀ h : ℝ) (k : ℤ) :
    gridOpenCell x₀ h k = Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 1) * h) :=
  rfl

@[simp, grind =]
theorem mem_gridOpenCell {x₀ h : ℝ} {k : ℤ} {t : ℝ} :
    t ∈ gridOpenCell x₀ h k ↔ x₀ + (k : ℝ) * h < t ∧ t < x₀ + ((k : ℝ) + 1) * h :=
  Iff.rfl

/-- Sublevel set `A_k = {t ∈ gridCell x₀ h k | u(t) ≤ τ - 1}` inside cell `k`. -/
def cellMinusSet (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) : Set ℝ :=
  {t ∈ gridCell x₀ h k | u t ≤ τ - 1}

theorem cellMinusSet_def (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) :
    cellMinusSet τ x₀ h u k = {t ∈ gridCell x₀ h k | u t ≤ τ - 1} :=
  rfl

@[simp, grind =]
theorem mem_cellMinusSet {τ x₀ h : ℝ} {u : ℝ → ℝ} {k : ℤ} {t : ℝ} :
    t ∈ cellMinusSet τ x₀ h u k ↔ t ∈ gridCell x₀ h k ∧ u t ≤ τ - 1 :=
  Iff.rfl

/-- Superlevel set `B_k = {t ∈ gridCell x₀ h k | 1 - τ ≤ u(t)}` inside cell `k`. -/
def cellPlusSet (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) : Set ℝ :=
  {t ∈ gridCell x₀ h k | 1 - τ ≤ u t}

theorem cellPlusSet_def (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) :
    cellPlusSet τ x₀ h u k = {t ∈ gridCell x₀ h k | 1 - τ ≤ u t} :=
  rfl

@[simp, grind =]
theorem mem_cellPlusSet {τ x₀ h : ℝ} {u : ℝ → ℝ} {k : ℤ} {t : ℝ} :
    t ∈ cellPlusSet τ x₀ h u k ↔ t ∈ gridCell x₀ h k ∧ 1 - τ ≤ u t :=
  Iff.rfl

/-- Lebesgue measure `a_k = |A_k|` of the `-1`-well subset in cell `k`. -/
def cellMinusVol (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) : ℝ :=
  (volume (cellMinusSet τ x₀ h u k)).toReal

theorem cellMinusVol_def (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) :
    cellMinusVol τ x₀ h u k = (volume (cellMinusSet τ x₀ h u k)).toReal :=
  rfl

/-- Lebesgue measure `b_k = |B_k|` of the `+1`-well subset in cell `k`. -/
def cellPlusVol (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) : ℝ :=
  (volume (cellPlusSet τ x₀ h u k)).toReal

theorem cellPlusVol_def (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) :
    cellPlusVol τ x₀ h u k = (volume (cellPlusSet τ x₀ h u k)).toReal :=
  rfl

/-- Pure `-1`-well index set `P₁ ⊆ K`. -/
def indexSetP1 (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) : Finset ℤ := by
  classical
  exact K.filter fun k ↦ (1 - 2 * τ) * h ≤ cellMinusVol τ x₀ h u k

@[simp, grind =]
theorem mem_indexSetP1 {τ x₀ h : ℝ} {u : ℝ → ℝ} {K : Finset ℤ} {k : ℤ} :
    k ∈ indexSetP1 τ x₀ h u K ↔ k ∈ K ∧ (1 - 2 * τ) * h ≤ cellMinusVol τ x₀ h u k := by
  classical
  rw [indexSetP1]
  simp

/-- Pure `+1`-well index set `P₂ ⊆ K`. -/
def indexSetP2 (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) : Finset ℤ := by
  classical
  exact K.filter fun k ↦ (1 - 2 * τ) * h ≤ cellPlusVol τ x₀ h u k

@[simp, grind =]
theorem mem_indexSetP2 {τ x₀ h : ℝ} {u : ℝ → ℝ} {K : Finset ℤ} {k : ℤ} :
    k ∈ indexSetP2 τ x₀ h u K ↔ k ∈ K ∧ (1 - 2 * τ) * h ≤ cellPlusVol τ x₀ h u k := by
  classical
  rw [indexSetP2]
  simp

/-- Single-cell transition index set `P₃ ⊆ K`. -/
def indexSetP3 (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) : Finset ℤ := by
  classical
  exact K.filter fun k ↦
    k ∉ indexSetP1 τ x₀ h u K ∧ k ∉ indexSetP2 τ x₀ h u K ∧
      τ * h ≤ min (cellMinusVol τ x₀ h u k) (cellPlusVol τ x₀ h u k)

@[simp, grind =]
theorem mem_indexSetP3 {τ x₀ h : ℝ} {u : ℝ → ℝ} {K : Finset ℤ} {k : ℤ} :
    k ∈ indexSetP3 τ x₀ h u K ↔
      k ∈ K ∧ k ∉ indexSetP1 τ x₀ h u K ∧ k ∉ indexSetP2 τ x₀ h u K ∧
        τ * h ≤ min (cellMinusVol τ x₀ h u k) (cellPlusVol τ x₀ h u k) := by
  classical
  rw [indexSetP3]
  simp

/-- Adjacent-pair transition index set `P̄₃ ⊆ K`. -/
def indexSetP3Bar (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) : Finset ℤ := by
  classical
  exact K.filter fun k ↦
    (k ∈ indexSetP1 τ x₀ h u K ∧ k + 1 ∈ indexSetP2 τ x₀ h u K) ∨
      (k ∈ indexSetP2 τ x₀ h u K ∧ k + 1 ∈ indexSetP1 τ x₀ h u K)

@[simp, grind =]
theorem mem_indexSetP3Bar {τ x₀ h : ℝ} {u : ℝ → ℝ} {K : Finset ℤ} {k : ℤ} :
    k ∈ indexSetP3Bar τ x₀ h u K ↔
      k ∈ K ∧
        ((k ∈ indexSetP1 τ x₀ h u K ∧ k + 1 ∈ indexSetP2 τ x₀ h u K) ∨
          (k ∈ indexSetP2 τ x₀ h u K ∧ k + 1 ∈ indexSetP1 τ x₀ h u K)) := by
  classical
  rw [indexSetP3Bar]
  simp

theorem indexSetP1_subset (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) :
    indexSetP1 τ x₀ h u K ⊆ K :=
  fun _ hk ↦ (mem_indexSetP1.mp hk).1

theorem indexSetP2_subset (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) :
    indexSetP2 τ x₀ h u K ⊆ K :=
  fun _ hk ↦ (mem_indexSetP2.mp hk).1

theorem indexSetP3_subset (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) :
    indexSetP3 τ x₀ h u K ⊆ K :=
  fun _ hk ↦ (mem_indexSetP3.mp hk).1

theorem indexSetP3Bar_subset (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) :
    indexSetP3Bar τ x₀ h u K ⊆ K :=
  fun _ hk ↦ (mem_indexSetP3Bar.mp hk).1

theorem disjoint_indexSetP1_indexSetP3 (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) :
    Disjoint (indexSetP1 τ x₀ h u K) (indexSetP3 τ x₀ h u K) :=
  Finset.disjoint_left.mpr fun _ hk1 hk3 ↦ (mem_indexSetP3.mp hk3).2.1 hk1

theorem disjoint_indexSetP2_indexSetP3 (τ x₀ h : ℝ) (u : ℝ → ℝ) (K : Finset ℤ) :
    Disjoint (indexSetP2 τ x₀ h u K) (indexSetP3 τ x₀ h u K) :=
  Finset.disjoint_left.mpr fun _ hk2 hk3 ↦ (mem_indexSetP3.mp hk3).2.2.1 hk2

theorem pairwise_disjoint_gridCell (x₀ h : ℝ) :
    Pairwise fun j k ↦ Disjoint (gridCell x₀ h j) (gridCell x₀ h k) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro t htj htk
  rw [mem_gridCell] at htj htk
  rcases le_or_gt h 0 with hh | hh
  · have hle : x₀ + ((j : ℝ) + 1) * h ≤ x₀ + (j : ℝ) * h := by nlinarith
    linarith
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hjk_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hsep : x₀ + ((j : ℝ) + 1) * h ≤ x₀ + (k : ℝ) * h := by nlinarith
      linarith
    · have hkj_le : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hsep : x₀ + ((k : ℝ) + 1) * h ≤ x₀ + (j : ℝ) * h := by nlinarith
      linarith

theorem pairwise_disjoint_gridOpenCell (x₀ h : ℝ) :
    Pairwise fun j k ↦ Disjoint (gridOpenCell x₀ h j) (gridOpenCell x₀ h k) :=
  fun _ _ hne ↦ (pairwise_disjoint_gridCell x₀ h hne).mono Ioo_subset_Ico_self Ioo_subset_Ico_self

theorem volume_gridCell (x₀ h : ℝ) (k : ℤ) : volume (gridCell x₀ h k) = ENNReal.ofReal h := by
  rw [gridCell_def, Real.volume_Ico]
  congr 1
  ring

theorem volume_gridOpenCell (x₀ h : ℝ) (k : ℤ) :
    volume (gridOpenCell x₀ h k) = ENNReal.ofReal h := by
  rw [gridOpenCell_def, Real.volume_Ioo]
  congr 1
  ring

theorem cellMinusVol_nonneg (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) :
    0 ≤ cellMinusVol τ x₀ h u k :=
  ENNReal.toReal_nonneg

theorem cellPlusVol_nonneg (τ x₀ h : ℝ) (u : ℝ → ℝ) (k : ℤ) :
    0 ≤ cellPlusVol τ x₀ h u k :=
  ENNReal.toReal_nonneg

theorem cellMinusVol_le {τ x₀ h : ℝ} (hh : 0 ≤ h) (u : ℝ → ℝ) (k : ℤ) :
    cellMinusVol τ x₀ h u k ≤ h := by
  rw [cellMinusVol_def]
  have hle : volume (cellMinusSet τ x₀ h u k) ≤ ENNReal.ofReal h :=
    (measure_mono fun _ ht ↦ (mem_cellMinusSet.mp ht).1).trans (volume_gridCell x₀ h k).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hh)

theorem cellPlusVol_le {τ x₀ h : ℝ} (hh : 0 ≤ h) (u : ℝ → ℝ) (k : ℤ) :
    cellPlusVol τ x₀ h u k ≤ h := by
  rw [cellPlusVol_def]
  have hle : volume (cellPlusSet τ x₀ h u k) ≤ ENNReal.ofReal h :=
    (measure_mono fun _ ht ↦ (mem_cellPlusSet.mp ht).1).trans (volume_gridCell x₀ h k).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hh)

private lemma cell_volumes_ae_eq {τ x₀ h : ℝ} {u v : ℝ → ℝ} {k : ℤ}
    (hae : u =ᵐ[volume.restrict (gridOpenCell x₀ h k)] v) :
    volume (cellMinusSet τ x₀ h u k) = volume {t ∈ gridOpenCell x₀ h k | v t ≤ τ - 1} ∧
      volume (cellPlusSet τ x₀ h u k) = volume {t ∈ gridOpenCell x₀ h k | 1 - τ ≤ v t} := by
  have hae_cell : u =ᵐ[volume.restrict (gridCell x₀ h k)] v := by
    rwa [gridCell_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  have h1 : cellMinusSet τ x₀ h u k =ᵐ[volume] {t ∈ gridCell x₀ h k | v t ≤ τ - 1} :=
    ae_eq_set_of_ae_restrict_eq measurableSet_Ico hae_cell (· ≤ τ - 1)
  have h2 : cellPlusSet τ x₀ h u k =ᵐ[volume] {t ∈ gridCell x₀ h k | 1 - τ ≤ v t} :=
    ae_eq_set_of_ae_restrict_eq measurableSet_Ico hae_cell (1 - τ ≤ ·)
  have hI1 : ({t ∈ gridCell x₀ h k | v t ≤ τ - 1} : Set ℝ) =ᵐ[volume]
      {t ∈ gridOpenCell x₀ h k | v t ≤ τ - 1} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [Filter.eventuallyEqSet_iff.mp (Ioo_ae_eq_Ico (μ := volume)
        (a := x₀ + (k : ℝ) * h) (b := x₀ + ((k : ℝ) + 1) * h)).symm] with t ht
      exact and_congr_left fun _ ↦ ht
  have hI2 : ({t ∈ gridCell x₀ h k | 1 - τ ≤ v t} : Set ℝ) =ᵐ[volume]
      {t ∈ gridOpenCell x₀ h k | 1 - τ ≤ v t} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [Filter.eventuallyEqSet_iff.mp (Ioo_ae_eq_Ico (μ := volume)
        (a := x₀ + (k : ℝ) * h) (b := x₀ + ((k : ℝ) + 1) * h)).symm] with t ht
      exact and_congr_left fun _ ↦ ht
  exact ⟨measure_congr (h1.trans hI1), measure_congr (h2.trans hI2)⟩

theorem cellMinusVol_add_cellPlusVol_le {τ x₀ h : ℝ} {u : ℝ → ℝ} {k : ℤ}
    (hτ : τ < 1) (hh : 0 ≤ h)
    (hu : AEMeasurable u (volume.restrict (gridOpenCell x₀ h k))) :
    cellMinusVol τ x₀ h u k + cellPlusVol τ x₀ h u k ≤ h := by
  let u₀ := hu.mk u
  obtain ⟨hA_eq, hB_eq⟩ := cell_volumes_ae_eq (τ := τ) hu.ae_eq_mk
  let A₀ := {t ∈ gridOpenCell x₀ h k | u₀ t ≤ τ - 1}
  let B₀ := {t ∈ gridOpenCell x₀ h k | 1 - τ ≤ u₀ t}
  have hB₀_meas : MeasurableSet B₀ := measurableSet_Ioo.inter (hu.measurable_mk measurableSet_Ici)
  have hdisj : Disjoint A₀ B₀ := Set.disjoint_left.mpr fun _ htA htB ↦ by linarith [htA.2, htB.2]
  have hle_vol : volume A₀ + volume B₀ ≤ ENNReal.ofReal h := by
    rw [← measure_union hdisj hB₀_meas, ← volume_gridOpenCell x₀ h k]
    exact measure_mono (union_subset (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.1))
  have hneA : volume A₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_trans (le_self_add) hle_vol)
  have hneB : volume B₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_trans (le_add_self) hle_vol)
  rw [cellMinusVol_def, cellPlusVol_def, hA_eq, hB_eq, ← ENNReal.toReal_add hneA hneB,
    ← ENNReal.toReal_ofReal hh]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_vol

theorem disjoint_indexSetP1_indexSetP2 {τ x₀ h l r : ℝ} {u : ℝ → ℝ} {K : Finset ℤ}
    (hτ : τ < 1 / 4) (hh : 0 < h)
    (hK_sub : ∀ k ∈ K, gridOpenCell x₀ h k ⊆ Ioo l r)
    (hu : AEMeasurable u (volume.restrict (Ioo l r))) :
    Disjoint (indexSetP1 τ x₀ h u K) (indexSetP2 τ x₀ h u K) := by
  refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
  have h1 := mem_indexSetP1.mp hk1
  have h2 := mem_indexSetP2.mp hk2
  have hsum := cellMinusVol_add_cellPlusVol_le (by linarith : τ < 1) hh.le
    (hu.mono_measure (Measure.restrict_mono (hK_sub k h1.1) le_rfl))
  nlinarith [h1.2, h2.2]

/-- Number of full cells of width `h` inside `[0, 1]`: `n = ⌊1 / h⌋₊`. -/
def unitGridCount (h : ℝ) : ℕ :=
  ⌊1 / h⌋₊

theorem unitGridCount_def (h : ℝ) : unitGridCount h = ⌊1 / h⌋₊ :=
  rfl

/-- Index set `{1, ..., ⌊1 / h⌋₊}` for the unit-interval discretization. -/
def unitGridIdx (h : ℝ) : Finset ℤ :=
  Finset.Icc 1 (unitGridCount h : ℤ)

theorem unitGridIdx_def (h : ℝ) : unitGridIdx h = Finset.Icc 1 (unitGridCount h : ℤ) :=
  rfl

@[simp, grind =]
theorem mem_unitGridIdx {h : ℝ} {k : ℤ} :
    k ∈ unitGridIdx h ↔ 1 ≤ k ∧ k ≤ (unitGridCount h : ℤ) :=
  Finset.mem_Icc

theorem card_unitGridIdx (h : ℝ) : (unitGridIdx h).card = unitGridCount h := by
  rw [unitGridIdx_def, Int.card_Icc]
  omega

theorem gridOpenCell_subset_Ioo_unitGridIdx {h : ℝ} (hh : 0 < h) {k : ℤ}
    (hk : k ∈ unitGridIdx h) :
    gridOpenCell (-h) h k ⊆ Ioo (0 : ℝ) 1 := by
  rw [mem_unitGridIdx] at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkn : (k : ℝ) ≤ (unitGridCount h : ℝ) := by exact_mod_cast hk.2
  have hn_le : (unitGridCount h : ℝ) ≤ 1 / h :=
    Nat.floor_le (div_nonneg zero_le_one hh.le)
  have hleft : (0 : ℝ) ≤ -h + (k : ℝ) * h := by nlinarith
  have hright : -h + ((k : ℝ) + 1) * h ≤ 1 := by
    have hk_le : (k : ℝ) * h ≤ (1 / h) * h :=
      mul_le_mul_of_nonneg_right (hkn.trans hn_le) hh.le
    rw [one_div_mul_cancel hh.ne'] at hk_le
    linarith
  exact Ioo_subset_Ioo hleft hright

theorem one_sub_unitGridCount_mul_lt {h : ℝ} (hh : 0 < h) :
    1 - (unitGridCount h : ℝ) * h < h := by
  have hlt : 1 / h < (unitGridCount h : ℝ) + 1 := Nat.lt_floor_add_one (1 / h)
  have hmul : (1 / h) * h < ((unitGridCount h : ℝ) + 1) * h :=
    mul_lt_mul_of_pos_right hlt hh
  rw [one_div_mul_cancel hh.ne'] at hmul
  linarith

theorem biUnion_unitGridIdx_gridCell {h : ℝ} (hh : 0 < h) :
    (⋃ k ∈ unitGridIdx h, gridCell (-h) h k) = Ico (0 : ℝ) ((unitGridCount h : ℝ) * h) := by
  ext t
  simp only [mem_iUnion, mem_unitGridIdx, mem_gridCell, mem_Ico, exists_prop]
  constructor
  · rintro ⟨k, ⟨hk1, hkn⟩, htl, htr⟩
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hknr : (k : ℝ) ≤ unitGridCount h := by exact_mod_cast hkn
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨ht0, htn⟩
    let m : ℕ := ⌊t / h⌋₊
    refine ⟨(m : ℤ) + 1, ⟨by omega, ?_⟩, ?_, ?_⟩
    · have hdiv : t / h < unitGridCount h := (div_lt_iff₀ hh).mpr htn
      have hm_lt : m < unitGridCount h := (Nat.floor_lt (div_nonneg ht0 hh.le)).mpr hdiv
      omega
    · have hm_le : (m : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0 hh.le)
      have hmh : (m : ℝ) * h ≤ t := (le_div_iff₀ hh).mp hm_le
      push_cast; linarith
    · have ht_lt : t / h < (m : ℝ) + 1 := Nat.lt_floor_add_one (t / h)
      have htm : t < ((m : ℝ) + 1) * h := (div_lt_iff₀ hh).mp ht_lt
      push_cast; linarith

/-- Half-width cell count `n = ⌊ρ / h⌋₊` for the jump-centered partition of `(t₁ - ρ, t₁ + ρ)`. -/
def centeredGridCount (ρ h : ℝ) : ℕ :=
  ⌊ρ / h⌋₊

theorem centeredGridCount_def (ρ h : ℝ) : centeredGridCount ρ h = ⌊ρ / h⌋₊ :=
  rfl

/-- Centered index set `{-n, ..., n - 1}` for `(t₁ - ρ, t₁ + ρ)`. -/
def centeredGridIdx (ρ h : ℝ) : Finset ℤ :=
  Finset.Ico (-(centeredGridCount ρ h : ℤ)) (centeredGridCount ρ h : ℤ)

theorem centeredGridIdx_def (ρ h : ℝ) :
    centeredGridIdx ρ h =
      Finset.Ico (-(centeredGridCount ρ h : ℤ)) (centeredGridCount ρ h : ℤ) :=
  rfl

@[simp, grind =]
theorem mem_centeredGridIdx {ρ h : ℝ} {k : ℤ} :
    k ∈ centeredGridIdx ρ h ↔
      -(centeredGridCount ρ h : ℤ) ≤ k ∧ k < (centeredGridCount ρ h : ℤ) :=
  Finset.mem_Ico

theorem card_centeredGridIdx (ρ h : ℝ) :
    (centeredGridIdx ρ h).card = 2 * centeredGridCount ρ h := by
  rw [centeredGridIdx_def, Int.card_Ico]
  omega

theorem gridOpenCell_subset_Ioo_centeredGridIdx {t₁ ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) {k : ℤ}
    (hk : k ∈ centeredGridIdx ρ h) :
    gridOpenCell t₁ h k ⊆ Ioo (t₁ - ρ) (t₁ + ρ) := by
  rw [mem_centeredGridIdx] at hk
  have hkl : -(centeredGridCount ρ h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hkr : (k : ℝ) + 1 ≤ (centeredGridCount ρ h : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr hk.2
  have hn_le : (centeredGridCount ρ h : ℝ) ≤ ρ / h :=
    Nat.floor_le (div_nonneg hρ hh.le)
  have hnh : (centeredGridCount ρ h : ℝ) * h ≤ ρ := by
    have hmul := mul_le_mul_of_nonneg_right hn_le hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at hmul
  have hleft : t₁ - ρ ≤ t₁ + (k : ℝ) * h := by nlinarith
  have hright : t₁ + ((k : ℝ) + 1) * h ≤ t₁ + ρ := by nlinarith
  exact Ioo_subset_Ioo hleft hright

/-- Deterministic partition exhaustion: if `C * ε * |log ε| < σ(τ) * τ * h`, then every index in
`K` falls into `P₁ ∪ P₂ ∪ P₃`. -/
theorem discretization_partition_eq_of_lt {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε τ x₀ h l r C : ℝ}
    {K : Finset ℤ} {u : ℝ → ℝ}
    (hW : IsDoubleWellPotential W)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8)
    (hε₀ : 0 < ε) (hε₁ : ε ≠ 1)
    (hK_sub : ∀ k ∈ K, gridOpenCell x₀ h k ⊆ Ioo l r)
    (hu : AEMeasurable u (volume.restrict (Ioo l r)))
    (hE : criticalEnergyOn W a δ ε l r u ≤ (C : EReal))
    (hlt : C * (ε * |Real.log ε|) < wellGapHeight W τ * (τ * h)) :
    indexSetP1 τ x₀ h u K ∪ indexSetP2 τ x₀ h u K ∪ indexSetP3 τ x₀ h u K = K := by
  apply Finset.Subset.antisymm
  · intro k hk
    simp only [Finset.mem_union, mem_indexSetP1, mem_indexSetP2, mem_indexSetP3] at hk
    rcases hk with (hk1 | hk2) | hk3
    · exact hk1.1
    · exact hk2.1
    · exact hk3.1
  · intro k hk
    by_contra hnot
    simp only [Finset.mem_union, mem_indexSetP1, mem_indexSetP2, mem_indexSetP3,
      not_or, not_and, not_le] at hnot
    have hk1 : cellMinusVol τ x₀ h u k < (1 - 2 * τ) * h := hnot.1.1 hk
    have hk2 : cellPlusVol τ x₀ h u k < (1 - 2 * τ) * h := hnot.1.2 hk
    have hk3 : min (cellMinusVol τ x₀ h u k) (cellPlusVol τ x₀ h u k) < τ * h :=
      hnot.2 hk (fun _ ↦ hk1) (fun _ ↦ hk2)
    have hsum_lt : cellMinusVol τ x₀ h u k + cellPlusVol τ x₀ h u k < (1 - τ) * h := by
      rcases lt_or_ge (cellMinusVol τ x₀ h u k) (cellPlusVol τ x₀ h u k) with hlt_ab | hle_ba
      · rw [min_eq_left hlt_ab.le] at hk3; linarith
      · rw [min_eq_right hle_ba] at hk3; linarith
    let u₀ := hu.mk u
    have hae : u =ᵐ[volume.restrict (Ioo l r)] u₀ := hu.ae_eq_mk
    have hkI : gridOpenCell x₀ h k ⊆ Ioo l r := hK_sub k hk
    have hae_cell : u =ᵐ[volume.restrict (gridOpenCell x₀ h k)] u₀ :=
      ae_restrict_of_ae_restrict_of_subset hkI hae
    obtain ⟨hA_eq, hB_eq⟩ := cell_volumes_ae_eq (τ := τ) hae_cell
    let I := gridOpenCell x₀ h k
    let A₀ := {t ∈ I | u₀ t ≤ τ - 1}
    let B₀ := {t ∈ I | 1 - τ ≤ u₀ t}
    let G₀ := I \ (A₀ ∪ B₀)
    have hA₀_meas : MeasurableSet A₀ := measurableSet_Ioo.inter (hu.measurable_mk measurableSet_Iic)
    have hB₀_meas : MeasurableSet B₀ := measurableSet_Ioo.inter (hu.measurable_mk measurableSet_Ici)
    have hAB_disj : Disjoint A₀ B₀ :=
      Set.disjoint_left.mpr fun _ htA htB ↦ by linarith [htA.2, htB.2]
    have hAB_sub : A₀ ∪ B₀ ⊆ I := union_subset (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.1)
    have hI_ne : volume I ≠ ⊤ := by rw [volume_gridOpenCell]; exact ENNReal.ofReal_ne_top
    have hAB_ne : volume (A₀ ∪ B₀) ≠ ⊤ := ne_top_of_le_ne_top hI_ne (measure_mono hAB_sub)
    have hG_vol :
        volume G₀ = ENNReal.ofReal (h - cellMinusVol τ x₀ h u k - cellPlusVol τ x₀ h u k) := by
      have hsdiff := measure_sdiff hAB_sub (hA₀_meas.union hB₀_meas).nullMeasurableSet hAB_ne
      have hneA : volume A₀ ≠ ⊤ := ne_top_of_le_ne_top hI_ne (measure_mono (fun _ ht ↦ ht.1))
      have hneB : volume B₀ ≠ ⊤ := ne_top_of_le_ne_top hI_ne (measure_mono (fun _ ht ↦ ht.1))
      rw [measure_union hAB_disj hB₀_meas, volume_gridOpenCell,
        ← ENNReal.ofReal_toReal hneA, ← ENNReal.ofReal_toReal hneB,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_sub _ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hsdiff
      rw [hsdiff, cellMinusVol_def, cellPlusVol_def, hA_eq, hB_eq]
      congr 1
      ring
    have hτh_le : ENNReal.ofReal (τ * h) ≤ volume G₀ := by
      rw [hG_vol]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hG_W : ∀ t ∈ G₀, wellGapHeight W τ ≤ W (u₀ t) := fun t ht ↦ by
      have hnotA : ¬ u₀ t ≤ τ - 1 := fun hle ↦ ht.2 (Or.inl ⟨ht.1, hle⟩)
      have hnotB : ¬ 1 - τ ≤ u₀ t := fun hge ↦ ht.2 (Or.inr ⟨ht.1, hge⟩)
      push Not at hnotA hnotB
      refine hW.wellGapHeight_le ?_
      rcases le_total 0 (u₀ t) with hu0 | hu0
      · rw [abs_of_nonneg hu0, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos hu0, show |(-u₀ t - 1)| = 1 + u₀ t by
          rw [abs_of_nonpos (by linarith)]; ring]
        linarith
    have hG_meas : MeasurableSet G₀ := measurableSet_Ioo.diff (hA₀_meas.union hB₀_meas)
    have hσ_pos : 0 < wellGapHeight W τ := hW.wellGapHeight_pos hτ₀
    have hpot_lb :
        ENNReal.ofReal (wellGapHeight W τ * (τ * h)) ≤
          ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t)) := by
      calc ENNReal.ofReal (wellGapHeight W τ * (τ * h))
          = ENNReal.ofReal (wellGapHeight W τ) * ENNReal.ofReal (τ * h) :=
            ENNReal.ofReal_mul hσ_pos.le
        _ ≤ ENNReal.ofReal (wellGapHeight W τ) * volume G₀ := mul_le_mul' le_rfl hτh_le
        _ = ∫⁻ _ in G₀, ENNReal.ofReal (wellGapHeight W τ) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ t in G₀, ENNReal.ofReal (W (u₀ t)) :=
            setLIntegral_mono' hG_meas fun t ht ↦ ENNReal.ofReal_le_ofReal (hG_W t ht)
        _ ≤ ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t)) :=
            lintegral_mono_set (sdiff_subset.trans hkI)
    have hlog_pos : 0 < |Real.log ε| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε₀ hε₁)
    have hεlog_pos : 0 < ε * |Real.log ε| := mul_pos hε₀ hlog_pos
    have hC₀ : 0 ≤ C := EReal.coe_nonneg.mp ((criticalEnergyOn_nonneg W a δ ε l r u).trans hE)
    rw [criticalEnergyOn_congr_ae W a δ ε l r hae, criticalEnergyOn_def,
      slobodeckijTransitionEnergyWeighted_def] at hE
    have hE_enn :
        (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t))) ≤
          ENNReal.ofReal C := by
      have h1 :
          (((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
              (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t))) : ℝ≥0∞) : EReal) ≤
            (C : EReal) :=
        (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans <| by
          simpa only [EReal.coe_ennreal_add] using hE
      have hC_eq : (C : EReal) = ((ENNReal.ofReal C : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hC₀]
      rw [hC_eq, EReal.coe_ennreal_le_coe_ennreal_iff] at h1
      exact h1
    have hmul :
        ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t)) ≤
          ENNReal.ofReal (C * (ε * |Real.log ε|)) := by
      have h2 := mul_le_mul' (le_rfl : ENNReal.ofReal (ε * |Real.log ε|) ≤ _) hE_enn
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hεlog_pos).ne'
          ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_mul hεlog_pos.le, mul_comm] at h2
      exact h2
    have hcontr : ENNReal.ofReal (wellGapHeight W τ * (τ * h)) ≤
        ENNReal.ofReal (C * (ε * |Real.log ε|)) :=
      hpot_lb.trans hmul
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ hεlog_pos.le)] at hcontr
    linarith

private lemma card_le_floor_of_sum_lower (S : Finset ℤ) (l_sub r_sub : ℤ → ℝ)
    (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r C c₀ : ℝ) (u : ℝ → ℝ)
    (hc₀ : 0 < c₀)
    (hsub : ∀ k ∈ S, Ioo (l_sub k) (r_sub k) ⊆ Ioo l r)
    (hdisj : (S : Set ℤ).PairwiseDisjoint fun k ↦ Ioo (l_sub k) (r_sub k))
    (hE : criticalEnergyOn W a δ ε l r u ≤ (C : EReal))
    (hlb : ∀ k ∈ S, (c₀ : EReal) ≤ criticalEnergyOn W a δ ε (l_sub k) (r_sub k) u) :
    S.card ≤ ⌊C / c₀⌋₊ := by
  have hsum_eq : (((S.card : ℝ) * c₀ : ℝ) : EReal) = ∑ _k ∈ S, (c₀ : EReal) := by
    clear hsub hdisj hlb hE
    induction S using Finset.induction_on with
    | empty => simp
    | insert x s hxs ih =>
      rw [Finset.card_insert_of_notMem hxs, Finset.sum_insert hxs, ← ih]
      have hr : (((s.card + 1 : ℕ) : ℝ) * c₀ : ℝ) = c₀ + (s.card : ℝ) * c₀ := by
        push_cast; ring
      rw [hr, EReal.coe_add]
  have hsum : (((S.card : ℝ) * c₀ : ℝ) : EReal) ≤ (C : EReal) := by
    calc (((S.card : ℝ) * c₀ : ℝ) : EReal)
        = ∑ _k ∈ S, (c₀ : EReal) := hsum_eq
      _ ≤ ∑ k ∈ S, criticalEnergyOn W a δ ε (l_sub k) (r_sub k) u :=
          Finset.sum_le_sum fun k hk ↦ hlb k hk
      _ ≤ criticalEnergyOn W a δ ε l r u :=
          sum_criticalEnergyOn_le_criticalEnergyOn S l_sub r_sub W a δ ε l r hsub hdisj u
      _ ≤ (C : EReal) := hE
  rw [EReal.coe_le_coe_iff] at hsum
  exact Nat.le_floor ((le_div_iff₀ hc₀).mpr hsum)

/-- Quantitative uniform bound `#(P̄₃ ∪ P₃) ≤ 3 ⌊C / c₀⌋₊` whenever single `P₃`-cells and
double `P̄₃`-cells carry energy at least `c₀ > 0`. -/
theorem discretization_bad_card_le_of_lower {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ}
    {δ ε τ x₀ h l r C c₀ : ℝ} {K : Finset ℤ} {u : ℝ → ℝ}
    (hc₀ : 0 < c₀)
    (hK_sub : ∀ k ∈ K, gridOpenCell x₀ h k ⊆ Ioo l r)
    (hE : criticalEnergyOn W a δ ε l r u ≤ (C : EReal))
    (hsingle : ∀ k ∈ indexSetP3 τ x₀ h u K,
      (c₀ : EReal) ≤ criticalEnergyOn W a δ ε (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 1) * h) u)
    (hdouble : ∀ k ∈ indexSetP3Bar τ x₀ h u K,
      (c₀ : EReal) ≤ criticalEnergyOn W a δ ε (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 2) * h) u) :
    (indexSetP3Bar τ x₀ h u K ∪ indexSetP3 τ x₀ h u K).card ≤ 3 * ⌊C / c₀⌋₊ := by
  let P3 := indexSetP3 τ x₀ h u K
  let P3Bar := indexSetP3Bar τ x₀ h u K
  let P3Even := P3Bar.filter fun k ↦ k % 2 = 0
  let P3Odd := P3Bar.filter fun k ↦ ¬ (k % 2 = 0)
  have hsub_single : ∀ k ∈ P3, Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 1) * h) ⊆ Ioo l r :=
    fun k hk ↦ hK_sub k ((mem_indexSetP3.mp hk).1)
  have hdisj_single : (P3 : Set ℤ).PairwiseDisjoint
      fun k ↦ Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 1) * h) :=
    fun j _ k _ hjk ↦ pairwise_disjoint_gridOpenCell x₀ h hjk
  have hcard_single : P3.card ≤ ⌊C / c₀⌋₊ :=
    card_le_floor_of_sum_lower P3 (fun k ↦ x₀ + (k : ℝ) * h) (fun k ↦ x₀ + ((k : ℝ) + 1) * h)
      W a δ ε l r C c₀ u hc₀ hsub_single hdisj_single hE hsingle
  have hsub_double : ∀ k ∈ P3Bar, Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 2) * h) ⊆ Ioo l r := by
    intro k hk
    rcases le_or_gt h 0 with hh | hh
    · rw [Ioo_eq_empty_of_le (by nlinarith)]
      exact empty_subset _
    · have hk_mem := mem_indexSetP3Bar.mp hk
      have hk_in : k ∈ K := hk_mem.1
      have hk1_in : k + 1 ∈ K := by
        rcases hk_mem.2 with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact (mem_indexSetP2.mp h1).1
        · exact (mem_indexSetP1.mp h1).1
      have hk_sub := hK_sub k hk_in
      have hk1_sub := hK_sub (k + 1) hk1_in
      rw [gridOpenCell_def] at hk_sub hk1_sub
      have hleft : l ≤ x₀ + (k : ℝ) * h :=
        ((Ioo_subset_Ioo_iff (by linarith)).mp hk_sub).1
      have hright : x₀ + ((k : ℝ) + 2) * h ≤ r := by
        have hr1 := ((Ioo_subset_Ioo_iff (by push_cast; linarith)).mp hk1_sub).2
        push_cast at hr1
        linarith
      exact Ioo_subset_Ioo hleft hright
  have hdisj_parity : ∀ (S : Finset ℤ), (∀ j ∈ S, ∀ k ∈ S, j % 2 = k % 2) →
      (S : Set ℤ).PairwiseDisjoint fun k ↦ Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 2) * h) := by
    intro S hpar j hj k hk hjk
    rw [Function.onFun, Set.disjoint_left]
    intro t htj htk
    rcases le_or_gt h 0 with hh | hh
    · linarith [htj.1, htj.2]
    · have hp : j % 2 = k % 2 := hpar j hj k hk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle2 : j + 2 ≤ k := by omega
        have hle2r : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hle2
        linarith [htj.2, htk.1, mul_le_mul_of_nonneg_right hle2r hh.le]
      · have hle2 : k + 2 ≤ j := by omega
        have hle2r : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hle2
        linarith [htk.2, htj.1, mul_le_mul_of_nonneg_right hle2r hh.le]
  have hcard_even : P3Even.card ≤ ⌊C / c₀⌋₊ :=
    card_le_floor_of_sum_lower P3Even (fun k ↦ x₀ + (k : ℝ) * h) (fun k ↦ x₀ + ((k : ℝ) + 2) * h)
      W a δ ε l r C c₀ u hc₀
      (fun k hk ↦ hsub_double k (Finset.mem_filter.mp hk).1)
      (hdisj_parity P3Even fun j hj k hk ↦
        (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
      hE (fun k hk ↦ hdouble k (Finset.mem_filter.mp hk).1)
  have hcard_odd : P3Odd.card ≤ ⌊C / c₀⌋₊ :=
    card_le_floor_of_sum_lower P3Odd (fun k ↦ x₀ + (k : ℝ) * h) (fun k ↦ x₀ + ((k : ℝ) + 2) * h)
      W a δ ε l r C c₀ u hc₀
      (fun k hk ↦ hsub_double k (Finset.mem_filter.mp hk).1)
      (hdisj_parity P3Odd fun j hj k hk ↦ by
        have hj1 : j % 2 = 1 := by
          have := (Finset.mem_filter.mp hj).2; omega
        have hk1 : k % 2 = 1 := by
          have := (Finset.mem_filter.mp hk).2; omega
        exact hj1.trans hk1.symm)
      hE (fun k hk ↦ hdouble k (Finset.mem_filter.mp hk).1)
  have hbar_sum : P3Bar.card = P3Even.card + P3Odd.card :=
    (Finset.card_filter_add_card_filter_not (s := P3Bar) (p := fun k ↦ k % 2 = 0)).symm
  calc (P3Bar ∪ P3).card ≤ P3Bar.card + P3.card := Finset.card_union_le _ _
    _ = P3Even.card + P3Odd.card + P3.card := by rw [hbar_sum]
    _ ≤ ⌊C / c₀⌋₊ + ⌊C / c₀⌋₊ + ⌊C / c₀⌋₊ := by omega
    _ = 3 * ⌊C / c₀⌋₊ := by ring

/-- For any `ε → 0⁺`, `ε |log ε| → 0`. -/
theorem tendsto_mul_abs_log_nhdsGT_zero {ι : Type*} {l' : Filter ι} {ε : ι → ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i ↦ ε i * |Real.log (ε i)|) l' (𝓝 (0 : ℝ)) := by
  have ht := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hε |>.neg
  rw [neg_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hi
  have hlog : Real.log (ε i) < 0 := Real.log_neg hi.1 hi.2
  simp only [Function.comp_apply, Real.rpow_one, abs_of_neg hlog]
  ring

/-- If `ε → 0⁺`, `h > 0` eventually, and `log h / log ε → θ < 1`, then `ε |log ε| / h → 0`. -/
theorem tendsto_mul_abs_log_div_of_log_ratio {ι : Type*} {l' : Filter ι}
    {ε h : ι → ℝ} {θ : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ))) (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : θ < 1) :
    Tendsto (fun i ↦ ε i * |Real.log (ε i)| / h i) l' (𝓝 (0 : ℝ)) := by
  let r : ℝ := (1 - θ) / 2
  let m : ℝ := (1 + θ) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hθm : θ < m := by dsimp [m]; linarith
  have ht : Tendsto (fun i ↦ -(Real.log (ε i) * (ε i) ^ r)) l' (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero, Function.comp_apply] using
      ((tendsto_log_mul_rpow_nhdsGT_zero hr).comp hε).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh] with i hi hhi
    exact div_nonneg (mul_nonneg hi.1.le (abs_nonneg _)) hhi.le
  · filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh, hlog (Iio_mem_nhds hθm)] with i hi hhi hm
    have hlogε : Real.log (ε i) < 0 := Real.log_neg hi.1 hi.2
    have hlogh : m * Real.log (ε i) < Real.log (h i) := (div_lt_iff_of_neg hlogε).mp hm
    have hexp : (ε i) ^ m < h i := by
      rw [Real.rpow_def_of_pos hi.1, ← Real.exp_log hhi]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hrpow_pos : 0 < (ε i) ^ m := Real.rpow_pos_of_pos hi.1 m
    calc ε i * |Real.log (ε i)| / h i
        ≤ ε i * |Real.log (ε i)| / (ε i) ^ m :=
          div_le_div_of_nonneg_left (mul_nonneg hi.1.le (abs_nonneg _)) hrpow_pos hexp.le
      _ = (ε i) ^ (1 : ℝ) / (ε i) ^ m * (-Real.log (ε i)) := by
          rw [Real.rpow_one, abs_of_neg hlogε]; ring
      _ = -(Real.log (ε i) * (ε i) ^ r) := by
          rw [← Real.rpow_sub hi.1, show (1 : ℝ) - m = r by dsimp [m, r]; ring]; ring

/-- For any `ε → 0⁺`, `|log ε| → +∞`. -/
theorem tendsto_abs_log_atTop {ι : Type*} {l' : Filter ι} {ε : ι → ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i ↦ |Real.log (ε i)|) l' atTop := by
  have ht : Tendsto (fun i ↦ -Real.log (ε i)) l' atTop :=
    Filter.tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hε)
  refine ht.congr' ?_
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hi
  simp [abs_of_neg (Real.log_neg hi.1 hi.2)]

/-- If `ε → 0⁺` and `log h / log ε → θ`, then `log h / |log ε| → -θ`. -/
theorem tendsto_log_div_abs_log {ι : Type*} {l' : Filter ι}
    {ε h : ι → ℝ} {θ : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ)) :
    Tendsto (fun i ↦ Real.log (h i) / |Real.log (ε i)|) l' (𝓝 (-θ)) := by
  refine hlog.neg.congr' ?_
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with i hi
  rw [abs_of_neg (Real.log_neg hi.1 hi.2), div_neg]

private lemma tendsto_abs_log_lb_template {ι : Type*} {l' : Filter ι}
    {ε h : ι → ℝ} {θ α τ : ℝ} (p q c : ℝ) (hq : 0 < q)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ))) (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ)) :
    Tendsto
      (fun i ↦ 8 * α * (1 - τ) ^ 2 / |Real.log (ε i)| *
        (Real.log p + |Real.log (ε i)| + Real.log (q * h i) + Real.log c))
      l' (𝓝 (8 * α * (1 - τ) ^ 2 * (1 - θ))) := by
  have hat := tendsto_abs_log_atTop hε
  have h1 : Tendsto (fun i ↦ (Real.log p + Real.log q + Real.log c) / |Real.log (ε i)|)
      l' (𝓝 0) :=
    tendsto_const_nhds.div_atTop hat
  have h2 := tendsto_log_div_abs_log hε hlog
  have h3 : Tendsto (fun i ↦ 8 * α * (1 - τ) ^ 2 *
      (1 + (Real.log p + Real.log q + Real.log c) / |Real.log (ε i)| +
        Real.log (h i) / |Real.log (ε i)|))
      l' (𝓝 (8 * α * (1 - τ) ^ 2 * (1 + 0 + -θ))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add h1).add h2)
  rw [show (1 : ℝ) + 0 + -θ = 1 - θ by ring] at h3
  refine h3.congr' ?_
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh] with i hi hhi
  have hlog_ne : |Real.log (ε i)| ≠ 0 :=
    abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hi.1 hi.2.ne)
  rw [Real.log_mul hq.ne' hhi.ne']
  field_simp [hlog_ne]
  ring

/-- Asymptotic partition exhaustion. -/
theorem discretization_partition_eventually {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h x₀ : ι → ℝ} {K : ι → Finset ℤ} {u : ι → ℝ → ℝ}
    {l r C θ : ℝ}
    (hW : IsDoubleWellPotential W)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : θ < 1)
    (hK_sub : ∀ᶠ i in l', ∀ k ∈ K i, gridOpenCell (x₀ i) (h i) k ⊆ Ioo l r)
    (hu : ∀ᶠ i in l', AEMeasurable (u i) (volume.restrict (Ioo l r)))
    (hE : ∀ᶠ i in l', criticalEnergyOn W a (δ i) (ε i) l r (u i) ≤ (C : EReal)) :
    ∀ τ ∈ Ioo (0 : ℝ) (1 / 8), ∀ᶠ i in l',
      indexSetP1 τ (x₀ i) (h i) (u i) (K i) ∪ indexSetP2 τ (x₀ i) (h i) (u i) (K i) ∪
        indexSetP3 τ (x₀ i) (h i) (u i) (K i) = K i := by
  intro τ ⟨hτ₀, hτ₁⟩
  have hσ_pos : 0 < wellGapHeight W τ := hW.wellGapHeight_pos hτ₀
  have hratio := tendsto_mul_abs_log_div_of_log_ratio hε hh hlog hθ
  have hCratio : Tendsto (fun i ↦ C * (ε i * |Real.log (ε i)| / h i)) l' (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hratio
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh, hK_sub, hu, hE,
    hCratio (Iio_mem_nhds (mul_pos hσ_pos hτ₀))] with i hi hhi hKi hui hEi hlt
  refine discretization_partition_eq_of_lt hW hτ₀ hτ₁ hi.1 hi.2.ne hKi hui hEi ?_
  have hlt' : C * (ε i * |Real.log (ε i)|) / h i < wellGapHeight W τ * τ := by
    simpa only [Set.mem_preimage, Set.mem_Iio, mul_div_assoc] using hlt
  have hmul := (div_lt_iff₀ hhi).mp hlt'
  linarith

/-- Unit-interval asymptotic partition exhaustion. -/
theorem discretization_unit_partition_eventually {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h : ι → ℝ}
    {u : ι → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {C θ : ℝ}
    (hW : IsDoubleWellPotential W)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : θ < 1)
    (hE : ∀ᶠ i in l', criticalEnergy W a (δ i) (ε i) (u i) ≤ (C : EReal)) :
    ∀ τ ∈ Ioo (0 : ℝ) (1 / 8), ∀ᶠ i in l',
      indexSetP1 τ (-h i) (h i) (u i) (unitGridIdx (h i)) ∪
          indexSetP2 τ (-h i) (h i) (u i) (unitGridIdx (h i)) ∪
          indexSetP3 τ (-h i) (h i) (u i) (unitGridIdx (h i)) =
        unitGridIdx (h i) := by
  refine discretization_partition_eventually (a := a) (δ := δ) (x₀ := fun i ↦ -h i)
    (K := fun i ↦ unitGridIdx (h i)) (u := fun i ↦ (u i : ℝ → ℝ))
    (l := 0) (r := 1) (C := C) hW hε hh hlog hθ ?_ ?_ ?_
  · filter_upwards [hh] with i hhi k hk
    exact gridOpenCell_subset_Ioo_unitGridIdx hhi hk
  · exact Eventually.of_forall fun i ↦ (Lp.aestronglyMeasurable (u i)).aemeasurable
  · filter_upwards [hE] with i hEi
    simpa only [criticalEnergy_def, criticalEnergyFun_def] using hEi

private lemma pos_volume_of_le_div {S : Set ℝ} {d c : ℝ} (hc : 0 < c)
    (h : c ≤ (volume S).toReal / d) : 0 < volume S := by
  by_contra h0
  have hvol0 : volume S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  rw [hvol0, ENNReal.toReal_zero, zero_div] at h
  linarith

private lemma volume_cell_inter_le_double {x₀ h : ℝ} {k j : ℤ} (P : ℝ → Prop)
    (hj : j = k ∨ j = k + 1) :
    volume {t ∈ gridCell x₀ h j | P t} ≤
      volume {t ∈ Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 2) * h) | P t} := by
  have hsub_Ico : {t ∈ gridCell x₀ h j | P t} ⊆
      {t ∈ Ico (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 2) * h) | P t} := by
    intro t ht
    rw [mem_ofPred_eq, mem_gridCell] at ht
    rcases hj with rfl | rfl
    · exact ⟨⟨ht.1.1, by linarith [ht.1.2]⟩, ht.2⟩
    · push_cast at ht
      exact ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩
  have hIco_ae : ({t ∈ Ico (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 2) * h) | P t} : Set ℝ) =ᵐ[volume]
      {t ∈ Ioo (x₀ + (k : ℝ) * h) (x₀ + ((k : ℝ) + 2) * h) | P t} :=
    Filter.eventuallyEqSet_iff.mpr <| by
      filter_upwards [Filter.eventuallyEqSet_iff.mp (Ioo_ae_eq_Ico (μ := volume)
        (a := x₀ + (k : ℝ) * h) (b := x₀ + ((k : ℝ) + 2) * h)).symm] with t ht
      exact and_congr_left fun _ ↦ ht
  exact (measure_mono hsub_Ico).trans_eq (measure_congr hIco_ae)

/-- Explicit uniform asymptotic bound on bad transition indices. -/
theorem discretization_bad_card_le_eventually {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h x₀ : ι → ℝ} {K : ι → Finset ℤ} {u : ι → ℝ → ℝ}
    {α β l r C θ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : θ < 1)
    (hK_sub : ∀ᶠ i in l', ∀ k ∈ K i, gridOpenCell (x₀ i) (h i) k ⊆ Ioo l r)
    (hu : ∀ᶠ i in l', AEMeasurable (u i) (volume.restrict (Ioo l r)))
    (hE : ∀ᶠ i in l', criticalEnergyOn W a (δ i) (ε i) l r (u i) ≤ (C : EReal)) :
    ∀ τ ∈ Ioo (0 : ℝ) (1 / 8), ∀ᶠ i in l',
      (indexSetP3Bar τ (x₀ i) (h i) (u i) (K i) ∪
        indexSetP3 τ (x₀ i) (h i) (u i) (K i)).card ≤ 3 * ⌊C / ((1 - θ) * α)⌋₊ := by
  intro τ ⟨hτ₀, hτ₁⟩
  let c₀ : ℝ := (1 - θ) * α
  have hc₀ : 0 < c₀ := mul_pos (sub_pos.mpr hθ) ha.alpha_pos
  have h1τ : (1 : ℝ) < 8 * (1 - τ) ^ 2 := by nlinarith
  have hlim_gt : c₀ < 8 * α * (1 - τ) ^ 2 * (1 - θ) := by
    have : c₀ = 1 * c₀ := (one_mul c₀).symm
    have hmul : 1 * ((1 - θ) * α) < (8 * (1 - τ) ^ 2) * ((1 - θ) * α) :=
      mul_lt_mul_of_pos_right h1τ hc₀
    linarith
  let σ : ℝ := wellGapHeight W τ
  let c_rat : ℝ := σ / (8 * β * (1 - τ) ^ 2)
  have ht_single := tendsto_abs_log_lb_template (h := h) (θ := θ) (α := α) (τ := τ)
    (τ * τ) 1 c_rat one_pos hε hh hlog
  have ht_double := tendsto_abs_log_lb_template (h := h) (θ := θ) (α := α) (τ := τ)
    ((1 / 2 - τ) * (1 / 2 - τ)) 2 c_rat two_pos hε hh hlog
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh, hK_sub, hu, hE,
    ht_single (Ioi_mem_nhds hlim_gt), ht_double (Ioi_mem_nhds hlim_gt)] with
      i hi hhi hKi hui hEi hls hld
  refine discretization_bad_card_le_of_lower (W := W) (a := a) (δ := δ i) (ε := ε i) (τ := τ)
    (x₀ := x₀ i) (h := h i) (l := l) (r := r) (C := C) (c₀ := c₀) hc₀ hKi hEi ?_ ?_
  · intro k hk
    have hk_mem := mem_indexSetP3.mp hk
    have hkI : Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i) ⊆ Ioo l r :=
      hKi k hk_mem.1
    have hcell_lt : x₀ i + (k : ℝ) * h i < x₀ i + ((k : ℝ) + 1) * h i := by linarith
    have hui_cell :
        AEMeasurable (u i)
          (volume.restrict (Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i))) :=
      hui.mono_measure (Measure.restrict_mono hkI le_rfl)
    obtain ⟨hA_eq, hB_eq⟩ := cell_volumes_ae_eq (τ := τ) (x₀ := x₀ i) (h := h i) (k := k)
      (EventuallyEq.rfl : u i =ᵐ[volume.restrict (gridOpenCell (x₀ i) (h i) k)] u i)
    rw [gridOpenCell_def] at hA_eq hB_eq
    have ha_ge : τ ≤ (volume {t ∈ Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i) |
        u i t ≤ τ - 1}).toReal / h i := by
      rw [← hA_eq, ← cellMinusVol_def]
      exact (le_div_iff₀ hhi).mpr ((le_min_iff.mp hk_mem.2.2.2).1)
    have hb_ge : τ ≤ (volume {t ∈ Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i) |
        1 - τ ≤ u i t}).toReal / h i := by
      rw [← hB_eq, ← cellPlusVol_def]
      exact (le_div_iff₀ hhi).mpr ((le_min_iff.mp hk_mem.2.2.2).2)
    have hA_pos :
        0 < volume {t ∈ Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i) |
          u i t ≤ τ - 1} :=
      pos_volume_of_le_div hτ₀ ha_ge
    have hB_pos :
        0 < volume {t ∈ Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i) |
          1 - τ ≤ u i t} :=
      pos_volume_of_le_div hτ₀ hb_ge
    have hlb := criticalEnergyOn_lowerBound (δ := δ i) hW ha hτ₀ hτ₁ hi.1 hi.2 hcell_lt hui_cell
      hA_pos hB_pos
    dsimp only at hlb
    have hL_eq : x₀ i + ((k : ℝ) + 1) * h i - (x₀ i + (k : ℝ) * h i) = h i := by ring
    rw [hL_eq] at hlb
    have hlog_mono :
        Real.log (τ * τ) ≤
          Real.log (((volume {t ∈ Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i) |
              u i t ≤ τ - 1}).toReal / h i) *
            ((volume {t ∈ Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 1) * h i) |
              1 - τ ≤ u i t}).toReal / h i)) :=
      Real.log_le_log (mul_pos hτ₀ hτ₀) (mul_le_mul ha_ge hb_ge hτ₀.le (by positivity))
    have hcoeff_nn : 0 ≤ 8 * α * (1 - τ) ^ 2 / |Real.log (ε i)| := by
      have := ha.alpha_pos
      positivity
    have hls_le : c₀ ≤ 8 * α * (1 - τ) ^ 2 / |Real.log (ε i)| *
        (Real.log (τ * τ) + |Real.log (ε i)| + Real.log (1 * h i) + Real.log c_rat) := hls.le
    rw [one_mul] at hls_le
    refine (EReal.coe_le_coe_iff.mpr (hls_le.trans ?_)).trans hlb
    exact mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
  · intro k hk
    have hk_mem := mem_indexSetP3Bar.mp hk
    have hk1_in : k + 1 ∈ K i := by
      rcases hk_mem.2 with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact (mem_indexSetP2.mp h1).1
      · exact (mem_indexSetP1.mp h1).1
    have hk_sub := hKi k hk_mem.1
    have hk1_sub := hKi (k + 1) hk1_in
    rw [gridOpenCell_def] at hk_sub hk1_sub
    have hleft : l ≤ x₀ i + (k : ℝ) * h i := ((Ioo_subset_Ioo_iff (by linarith)).mp hk_sub).1
    have hright : x₀ i + ((k : ℝ) + 2) * h i ≤ r := by
      have hr1 := ((Ioo_subset_Ioo_iff (by push_cast; linarith)).mp hk1_sub).2
      push_cast at hr1; linarith
    have hkI : Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 2) * h i) ⊆ Ioo l r :=
      Ioo_subset_Ioo hleft hright
    have hcell_lt : x₀ i + (k : ℝ) * h i < x₀ i + ((k : ℝ) + 2) * h i := by linarith
    have hui_cell :
        AEMeasurable (u i)
          (volume.restrict (Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 2) * h i))) :=
      hui.mono_measure (Measure.restrict_mono hkI le_rfl)
    let I2 := Ioo (x₀ i + (k : ℝ) * h i) (x₀ i + ((k : ℝ) + 2) * h i)
    have hL_eq : x₀ i + ((k : ℝ) + 2) * h i - (x₀ i + (k : ℝ) * h i) = 2 * h i := by ring
    have hI2_ne : volume I2 ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hhalf_pos : 0 < 1 / 2 - τ := by linarith
    have ha_ge : 1 / 2 - τ ≤ (volume {t ∈ I2 | u i t ≤ τ - 1}).toReal / (2 * h i) := by
      have hle_vol : (1 - 2 * τ) * h i ≤ (volume {t ∈ I2 | u i t ≤ τ - 1}).toReal := by
        rcases hk_mem.2 with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact (mem_indexSetP1.mp h1).2.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_cell_inter_le_double (fun t ↦ u i t ≤ τ - 1) (Or.inl rfl)))
        · exact (mem_indexSetP1.mp h1).2.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_cell_inter_le_double (fun t ↦ u i t ≤ τ - 1) (Or.inr rfl)))
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hb_ge : 1 / 2 - τ ≤ (volume {t ∈ I2 | 1 - τ ≤ u i t}).toReal / (2 * h i) := by
      have hle_vol : (1 - 2 * τ) * h i ≤ (volume {t ∈ I2 | 1 - τ ≤ u i t}).toReal := by
        rcases hk_mem.2 with ⟨_, h2⟩ | ⟨h2, _⟩
        · exact (mem_indexSetP2.mp h2).2.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_cell_inter_le_double (fun t ↦ 1 - τ ≤ u i t) (Or.inr rfl)))
        · exact (mem_indexSetP2.mp h2).2.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hI2_ne (measure_mono fun _ ht ↦ ht.1))
            (volume_cell_inter_le_double (fun t ↦ 1 - τ ≤ u i t) (Or.inl rfl)))
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hA_pos : 0 < volume {t ∈ I2 | u i t ≤ τ - 1} :=
      pos_volume_of_le_div hhalf_pos ha_ge
    have hB_pos : 0 < volume {t ∈ I2 | 1 - τ ≤ u i t} :=
      pos_volume_of_le_div hhalf_pos hb_ge
    have hlb := criticalEnergyOn_lowerBound (δ := δ i) hW ha hτ₀ hτ₁ hi.1 hi.2 hcell_lt hui_cell
      hA_pos hB_pos
    dsimp only at hlb
    rw [hL_eq] at hlb
    have hlog_mono :
        Real.log ((1 / 2 - τ) * (1 / 2 - τ)) ≤
          Real.log (((volume {t ∈ I2 | u i t ≤ τ - 1}).toReal / (2 * h i)) *
            ((volume {t ∈ I2 | 1 - τ ≤ u i t}).toReal / (2 * h i))) :=
      Real.log_le_log (mul_pos hhalf_pos hhalf_pos)
        (mul_le_mul ha_ge hb_ge hhalf_pos.le (by positivity))
    have hcoeff_nn : 0 ≤ 8 * α * (1 - τ) ^ 2 / |Real.log (ε i)| := by
      have := ha.alpha_pos
      positivity
    refine (EReal.coe_le_coe_iff.mpr (hld.le.trans ?_)).trans hlb
    exact mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn

/-- Asymptotic uniform bound on bad transition indices. -/
theorem discretization_bad_card_bdd {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h x₀ : ι → ℝ} {K : ι → Finset ℤ} {u : ι → ℝ → ℝ}
    {α β l r C θ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : θ < 1)
    (hK_sub : ∀ᶠ i in l', ∀ k ∈ K i, gridOpenCell (x₀ i) (h i) k ⊆ Ioo l r)
    (hu : ∀ᶠ i in l', AEMeasurable (u i) (volume.restrict (Ioo l r)))
    (hE : ∀ᶠ i in l', criticalEnergyOn W a (δ i) (ε i) l r (u i) ≤ (C : EReal)) :
    ∃ M : ℕ, ∀ τ ∈ Ioo (0 : ℝ) (1 / 8), ∀ᶠ i in l',
      (indexSetP3Bar τ (x₀ i) (h i) (u i) (K i) ∪
        indexSetP3 τ (x₀ i) (h i) (u i) (K i)).card ≤ M :=
  ⟨3 * ⌊C / ((1 - θ) * α)⌋₊,
    discretization_bad_card_le_eventually hW ha hε hh hlog hθ hK_sub hu hE⟩

/-- Unit-interval explicit uniform asymptotic bound on bad transition indices. -/
theorem discretization_unit_bad_card_le_eventually {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h : ι → ℝ}
    {u : ι → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {α β C θ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : θ < 1)
    (hE : ∀ᶠ i in l', criticalEnergy W a (δ i) (ε i) (u i) ≤ (C : EReal)) :
    ∀ τ ∈ Ioo (0 : ℝ) (1 / 8), ∀ᶠ i in l',
      (indexSetP3Bar τ (-h i) (h i) (u i) (unitGridIdx (h i)) ∪
        indexSetP3 τ (-h i) (h i) (u i) (unitGridIdx (h i))).card ≤
          3 * ⌊C / ((1 - θ) * α)⌋₊ := by
  refine discretization_bad_card_le_eventually (δ := δ) (x₀ := fun i ↦ -h i)
    (K := fun i ↦ unitGridIdx (h i)) (u := fun i ↦ (u i : ℝ → ℝ))
    (l := 0) (r := 1) (C := C) hW ha hε hh hlog hθ ?_ ?_ ?_
  · filter_upwards [hh] with i hhi k hk
    exact gridOpenCell_subset_Ioo_unitGridIdx hhi hk
  · exact Eventually.of_forall fun i ↦ (Lp.aestronglyMeasurable (u i)).aemeasurable
  · filter_upwards [hE] with i hEi
    simpa only [criticalEnergy_def, criticalEnergyFun_def] using hEi

/-- Unit-interval asymptotic uniform bound on bad transition indices. -/
theorem discretization_unit_bad_card_bdd {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h : ι → ℝ}
    {u : ι → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {α β C θ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hh : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : θ < 1)
    (hE : ∀ᶠ i in l', criticalEnergy W a (δ i) (ε i) (u i) ≤ (C : EReal)) :
    ∃ M : ℕ, ∀ τ ∈ Ioo (0 : ℝ) (1 / 8), ∀ᶠ i in l',
      (indexSetP3Bar τ (-h i) (h i) (u i) (unitGridIdx (h i)) ∪
        indexSetP3 τ (-h i) (h i) (u i) (unitGridIdx (h i))).card ≤ M :=
  ⟨3 * ⌊C / ((1 - θ) * α)⌋₊,
    discretization_unit_bad_card_le_eventually hW ha hε hh hlog hθ hE⟩

end Discretization

/-! ### Convergence in measure toward the wells `{-1, 1}` -/

section ConvergenceInMeasure

/-- Distance from `x : ℝ` to `{-1, 1}` equals `|(|x| - 1)|`. -/
theorem infDist_pm_one_eq (x : ℝ) : Metric.infDist x ({-1, 1} : Set ℝ) = |(|x| - 1)| := by
  refine le_antisymm ?_ ?_
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      simpa only [Real.dist_eq] using
        Metric.infDist_le_dist_of_mem (x := x) (s := ({-1, 1} : Set ℝ)) (by simp)
    · rw [abs_of_nonpos hx, show |(-x - 1)| = |x - (-1)| by rw [← abs_neg]; ring_nf]
      simpa only [Real.dist_eq] using
        Metric.infDist_le_dist_of_mem (x := x) (s := ({-1, 1} : Set ℝ)) (by simp)
  · refine (Metric.le_infDist ⟨1, by simp⟩).mpr fun y hy ↦ ?_
    rcases hy with rfl | rfl
    · simpa only [Real.dist_eq] using abs_abs_sub_one_le_min_abs.trans (min_le_left _ _)
    · simpa only [Real.dist_eq] using abs_abs_sub_one_le_min_abs.trans (min_le_right _ _)

/-- Quantitative Chebyshev bound on `{t ∈ (0, 1) | dist(u(t), {-1, 1}) ≥ τ}` for measurable `u`. -/
theorem measure_infDist_wells_le_fun {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε τ C : ℝ} {u : ℝ → ℝ}
    (hW : IsDoubleWellPotential W)
    (hτ : 0 < τ) (hε₀ : 0 < ε) (hε₁ : ε ≠ 1)
    (hu : AEMeasurable u (volume.restrict (Ioo (0 : ℝ) 1)))
    (hE : criticalEnergyFun W a δ ε u ≤ (C : EReal)) :
    volume {t ∈ Ioo (0 : ℝ) 1 | τ ≤ Metric.infDist (u t) ({-1, 1} : Set ℝ)} ≤
      ENNReal.ofReal (C * (ε * |Real.log ε|) / wellGapHeight W τ) := by
  let u₀ := hu.mk u
  have hae : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u₀ := hu.ae_eq_mk
  have hS_ae :
      ({t ∈ Ioo (0 : ℝ) 1 | τ ≤ Metric.infDist (u t) ({-1, 1} : Set ℝ)} : Set ℝ) =ᵐ[volume]
        {t ∈ Ioo (0 : ℝ) 1 | τ ≤ Metric.infDist (u₀ t) ({-1, 1} : Set ℝ)} :=
    ae_eq_set_of_ae_restrict_eq measurableSet_Ioo hae
      (fun x ↦ τ ≤ Metric.infDist x ({-1, 1} : Set ℝ))
  let S₀ := {t ∈ Ioo (0 : ℝ) 1 | τ ≤ Metric.infDist (u₀ t) ({-1, 1} : Set ℝ)}
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_Ioo.inter
      (((Metric.continuous_infDist_pt ({-1, 1} : Set ℝ)).measurable.comp hu.measurable_mk)
        measurableSet_Ici)
  have hσ_pos : 0 < wellGapHeight W τ := hW.wellGapHeight_pos hτ
  have hlog_pos : 0 < |Real.log ε| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε₀ hε₁)
  have hεlog_pos : 0 < ε * |Real.log ε| := mul_pos hε₀ hlog_pos
  have hE' : criticalEnergyOn W a δ ε 0 1 u₀ ≤ (C : EReal) := by
    rw [← criticalEnergyOn_congr_ae W a δ ε 0 1 hae, ← criticalEnergyFun_def]
    exact hE
  have hC₀ : 0 ≤ C := EReal.coe_nonneg.mp ((criticalEnergyOn_nonneg W a δ ε 0 1 u₀).trans hE')
  rw [criticalEnergyOn_def, slobodeckijTransitionEnergyWeighted_def] at hE'
  have hE_enn :
      (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (W (u₀ t))) ≤
        ENNReal.ofReal C := by
    have h1 :
        (((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
            (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (W (u₀ t))) : ℝ≥0∞) : EReal) ≤
          (C : EReal) :=
      (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans <| by
        simpa only [EReal.coe_ennreal_add] using hE'
    have hC_eq : (C : EReal) = ((ENNReal.ofReal C : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC₀]
    rwa [hC_eq, EReal.coe_ennreal_le_coe_ennreal_iff] at h1
  have hpot_le :
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (W (u₀ t)) ≤
        ENNReal.ofReal (C * (ε * |Real.log ε|)) := by
    have h2 := mul_le_mul' (le_rfl : ENNReal.ofReal (ε * |Real.log ε|) ≤ _) hE_enn
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hεlog_pos).ne'
        ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_mul hεlog_pos.le, mul_comm] at h2
    exact h2
  have hS₀_le : ENNReal.ofReal (wellGapHeight W τ) * volume S₀ ≤
      ENNReal.ofReal (C * (ε * |Real.log ε|)) := by
    calc ENNReal.ofReal (wellGapHeight W τ) * volume S₀
        = ∫⁻ _ in S₀, ENNReal.ofReal (wellGapHeight W τ) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ t in S₀, ENNReal.ofReal (W (u₀ t)) :=
          setLIntegral_mono' hS₀_meas fun t ht ↦ ENNReal.ofReal_le_ofReal
            (hW.wellGapHeight_le ((infDist_pm_one_eq (u₀ t)).symm ▸ ht.2))
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (W (u₀ t)) :=
          lintegral_mono_set fun _ ht ↦ ht.1
      _ ≤ ENNReal.ofReal (C * (ε * |Real.log ε|)) := hpot_le
  rw [measure_congr hS_ae]
  have hmul := mul_le_mul' (le_rfl : (ENNReal.ofReal (wellGapHeight W τ))⁻¹ ≤ _) hS₀_le
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hσ_pos).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ENNReal.ofReal_inv_of_pos hσ_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ_pos.le), inv_mul_eq_div] at hmul
  exact hmul

/-- Quantitative Chebyshev bound on `{t ∈ (0, 1) | dist(u(t), {-1, 1}) ≥ τ}` for `u ∈ L²(0, 1)`. -/
theorem measure_infDist_wells_le {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε τ C : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hW : IsDoubleWellPotential W)
    (hτ : 0 < τ) (hε₀ : 0 < ε) (hε₁ : ε ≠ 1)
    (hE : criticalEnergy W a δ ε u ≤ (C : EReal)) :
    volume {t ∈ Ioo (0 : ℝ) 1 | τ ≤ Metric.infDist (u t) ({-1, 1} : Set ℝ)} ≤
      ENNReal.ofReal (C * (ε * |Real.log ε|) / wellGapHeight W τ) :=
  measure_infDist_wells_le_fun hW hτ hε₀ hε₁ (Lp.aestronglyMeasurable u).aemeasurable
    (by simpa only [criticalEnergy_def] using hE)

/-- Convergence in measure toward `{-1, 1}` for raw functions with bounded energy. -/
theorem tendsto_measure_infDist_wells_fun {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε : ι → ℝ} {u : ι → ℝ → ℝ} {C : ℝ}
    (hW : IsDoubleWellPotential W)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hu : ∀ᶠ i in l', AEMeasurable (u i) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hE : ∀ᶠ i in l', criticalEnergyFun W a (δ i) (ε i) (u i) ≤ (C : EReal)) :
    ∀ τ > 0, Tendsto
      (fun i ↦ volume {t ∈ Ioo (0 : ℝ) 1 | τ ≤ Metric.infDist (u i t) ({-1, 1} : Set ℝ)})
      l' (𝓝 0) := by
  intro τ hτ
  have hσ_pos : 0 < wellGapHeight W τ := hW.wellGapHeight_pos hτ
  have hlim_real :
      Tendsto (fun i ↦ C * (ε i * |Real.log (ε i)|) / wellGapHeight W τ) l' (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_const_nhds.mul (tendsto_mul_abs_log_nhdsGT_zero hε)).div_const
        (wellGapHeight W τ))
  have hlim_enn :
      Tendsto (fun i ↦ ENNReal.ofReal (C * (ε i * |Real.log (ε i)|) / wellGapHeight W τ))
        l' (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hu, hE] with i hi hui hEi
  exact measure_infDist_wells_le_fun hW hτ hi.1 hi.2.ne hui hEi

/-- Convergence in measure toward `{-1, 1}` for `L²(0, 1)` sequences with bounded energy. -/
theorem tendsto_measure_infDist_wells {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε : ι → ℝ}
    {u : ι → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {C : ℝ}
    (hW : IsDoubleWellPotential W)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hE : ∀ᶠ i in l', criticalEnergy W a (δ i) (ε i) (u i) ≤ (C : EReal)) :
    ∀ τ > 0, Tendsto
      (fun i ↦ volume {t ∈ Ioo (0 : ℝ) 1 | τ ≤ Metric.infDist (u i t) ({-1, 1} : Set ℝ)})
      l' (𝓝 0) :=
  tendsto_measure_infDist_wells_fun hW hε
    (Eventually.of_forall fun i ↦ (Lp.aestronglyMeasurable (u i)).aemeasurable)
    (by filter_upwards [hE] with i hEi; simpa only [criticalEnergy_def] using hEi)

/-- Vanishing measure of the large-amplitude set `{t ∈ (0, 1) | 1 + τ < |u(t)|}` along
finite-energy sequences. -/
theorem tendsto_measure_abs_gt_one_add {ι : Type*} {l' : Filter ι}
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε : ι → ℝ}
    {u : ι → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {C : ℝ}
    (hW : IsDoubleWellPotential W)
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hE : ∀ᶠ i in l', criticalEnergy W a (δ i) (ε i) (u i) ≤ (C : EReal)) :
    ∀ τ > 0, Tendsto
      (fun i ↦ volume {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u i t|}) l' (𝓝 0) := by
  intro τ hτ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_infDist_wells hW hε hE τ hτ) (Eventually.of_forall fun _ ↦ zero_le) ?_
  refine Eventually.of_forall fun i ↦ measure_mono fun t ht ↦ ?_
  refine ⟨ht.1, ?_⟩
  rw [infDist_pm_one_eq]
  have hgt : τ < |u i t| - 1 := by linarith [ht.2]
  exact hgt.le.trans (le_abs_self _)

end ConvergenceInMeasure

end Papers.arxiv_2606_08134

end
