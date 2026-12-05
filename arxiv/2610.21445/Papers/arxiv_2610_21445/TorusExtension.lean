module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.MetricCotype
public import Papers.arxiv_2610_21445.Smoothing

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Floor Extension and Discrete-Torus Cube Identities

Periodic floor extension `periodicFloorExt`, fundamental cube `torusCube`, cell integration,
coordinatewise translation invariance for periodic functions, and
the short-shift and long-shift discrete-torus identities from Section 6 of
Yong Jiao, Sijie Luo, and Lian Wu, *The Sharp Scale Inequality for the Schatten Trace Class*
(`arXiv:2610.21445`).

## Main declarations

- `periodicFloorExt`, `periodicFloorExt_def`, `measurable_periodicFloorExt`,
  `finite_range_periodicFloorExt`, `isHermitian_periodicFloorExt`,
  `periodicFloorExt_periodic_single`, `periodicFloorExt_natCast_add_unitCube`,
  `periodicFloorExt_natCast_add_unitCube_add_of_floor`, `periodicFloorExt_add_intCast`.
- `torusCube`, `torusCube_def`, `measurableSet_torusCube`, `volume_torusCube`,
  `integral_torusCube_eq_sum_unitCube`, `normalized_integral_torusCube_eq_expect`,
  `integral_torusCube_add_single_eq_of_periodic`.
- `torus_short_shift_identity`, `torus_long_shift_identity`.

## Source correspondence

Corresponds to `Schatten-class-geometry-JLW.tex`, Section 6
(`\label{full proof}`, equations `\label{eq:cells}`, and `\label{eq:longidentity}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Filter Matrix MeasureTheory PaperLib ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Periodic Floor Extension and Fundamental Cube Integration -/

section TorusCells

/-- Periodic floor extension `F(z) = f(⌊z₁⌋, ..., ⌊zₙ⌋)` of a discrete-torus mapping
`f : (Fin n → ZMod m) → α` to `Fin n → ℝ`. -/
def periodicFloorExt {n m : ℕ} {α : Type*} (f : (Fin n → ZMod m) → α)
    (z : Fin n → ℝ) : α :=
  f (fun j ↦ (⌊z j⌋ : ZMod m))

/-- Definitional expansion of `periodicFloorExt`. -/
theorem periodicFloorExt_def {n m : ℕ} {α : Type*} (f : (Fin n → ZMod m) → α)
    (z : Fin n → ℝ) :
    periodicFloorExt f z = f (fun j ↦ (⌊z j⌋ : ZMod m)) := rfl

private lemma measurable_floor_zmod (n m : ℕ) :
    Measurable (fun z : Fin n → ℝ ↦ fun j : Fin n ↦ (⌊z j⌋ : ZMod m)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  exact (measurable_of_countable (fun k : ℤ ↦ (k : ZMod m))).comp
    (Int.measurable_floor.comp (measurable_pi_apply j))

/-- Measurability of `periodicFloorExt f` when `[NeZero m]`. -/
theorem measurable_periodicFloorExt {n m : ℕ} [NeZero m] {α : Type*} [MeasurableSpace α]
    (f : (Fin n → ZMod m) → α) :
    Measurable (periodicFloorExt f) :=
  (measurable_of_countable f).comp (measurable_floor_zmod n m)

/-- `periodicFloorExt f` has finite range whenever `[NeZero m]`. -/
theorem finite_range_periodicFloorExt {n m : ℕ} [NeZero m] {α : Type*}
    (f : (Fin n → ZMod m) → α) :
    (Set.range (periodicFloorExt f)).Finite := by
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨fun j ↦ (⌊z j⌋ : ZMod m), rfl⟩

/-- `periodicFloorExt f` takes Hermitian values whenever `f` does. -/
theorem isHermitian_periodicFloorExt {n m : ℕ} {d : Type*}
    {f : (Fin n → ZMod m) → Matrix d d ℂ} (hf : ∀ x, (f x).IsHermitian)
    (z : Fin n → ℝ) :
    (periodicFloorExt f z).IsHermitian :=
  hf _

/-- Coordinatewise `m`-periodicity of `periodicFloorExt f`:
`F(z + m e_j) = F(z)`. -/
theorem periodicFloorExt_periodic_single {n m : ℕ} {α : Type*}
    (f : (Fin n → ZMod m) → α) (j : Fin n) (z : Fin n → ℝ) :
    periodicFloorExt f (z + (m : ℝ) • Pi.single j 1) = periodicFloorExt f z := by
  rw [periodicFloorExt_def, periodicFloorExt_def]
  congr 1
  ext i
  by_cases hij : i = j
  · subst hij
    have hfl : ⌊(z + (m : ℝ) • (Pi.single i 1 : Fin n → ℝ)) i⌋ = ⌊z i⌋ + (m : ℤ) := by
      have harg : (z + (m : ℝ) • (Pi.single i 1 : Fin n → ℝ)) i = z i + ((m : ℤ) : ℝ) := by
        simp
      rw [harg]
      exact Int.floor_add_intCast (z i) (m : ℤ)
    rw [hfl, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  · simp [hij]

/-- Cell evaluation `F(x + u) = f(x)` for `x : Fin n → Fin m` and `u ∈ [0, 1)^n`. -/
theorem periodicFloorExt_natCast_add_unitCube {n m : ℕ} {α : Type*}
    (f : (Fin n → ZMod m) → α) (x : Fin n → Fin m) {u : Fin n → ℝ}
    (hu : ∀ j, u j ∈ Set.Ico (0 : ℝ) 1) :
    periodicFloorExt f (fun j ↦ ((x j : ℕ) : ℝ) + u j) =
      f (fun j ↦ ((x j : ℕ) : ZMod m)) := by
  rw [periodicFloorExt_def]
  congr 1
  ext j
  have hfl : ⌊((x j : ℕ) : ℝ) + u j⌋ = ((x j : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨by linarith [(hu j).1], by linarith [(hu j).2]⟩
  rw [hfl, Int.cast_natCast]

/-- Shifted cell evaluation `F(x + u + w) = f(x + ε)` when `⌊u + w⌋ = ε`. -/
theorem periodicFloorExt_natCast_add_unitCube_add_of_floor {n m : ℕ} {α : Type*}
    (f : (Fin n → ZMod m) → α) (x : Fin n → Fin m) {u w : Fin n → ℝ}
    (ε : Fin n → ({-1, 0, 1} : Finset ℤ))
    (hε : ∀ j, ⌊u j + w j⌋ = (ε j : ℤ)) :
    periodicFloorExt f (fun j ↦ ((x j : ℕ) : ℝ) + u j + w j) =
      f (Metric.metricCotypeTernaryShift (fun j ↦ ((x j : ℕ) : ZMod m)) ε) := by
  rw [periodicFloorExt_def]
  congr 1
  ext j
  have hfl : ⌊((x j : ℕ) : ℝ) + u j + w j⌋ = ((x j : ℕ) : ℤ) + (ε j : ℤ) := by
    have hrew : ((x j : ℕ) : ℝ) + u j + w j = (u j + w j) + (((x j : ℕ) : ℤ) : ℝ) := by
      simp only [Int.cast_natCast]; ring
    rw [hrew, Int.floor_add_intCast, hε j, add_comm]
  rw [hfl, Int.cast_add, Int.cast_natCast, Metric.metricCotypeTernaryShift_apply]

/-- Integer-vector translation of `periodicFloorExt`:
`F(z + h) = f(⌊z⌋ + h)` for `h : Fin n → ℤ`. -/
theorem periodicFloorExt_add_intCast {n m : ℕ} {α : Type*}
    (f : (Fin n → ZMod m) → α) (z : Fin n → ℝ) (h : Fin n → ℤ) :
    periodicFloorExt f (fun j ↦ z j + (h j : ℝ)) =
      f (fun j ↦ (⌊z j⌋ : ZMod m) + (h j : ZMod m)) := by
  rw [periodicFloorExt_def]
  congr 1
  ext j
  rw [Int.floor_add_intCast, Int.cast_add]

/-- The fundamental cube `[0, m)^n` in `Fin n → ℝ`. -/
def torusCube (n m : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n ↦ Set.Ico (0 : ℝ) (m : ℝ)

/-- Definitional expansion of `torusCube`. -/
theorem torusCube_def (n m : ℕ) :
    torusCube n m = Set.pi Set.univ fun _ : Fin n ↦ Set.Ico (0 : ℝ) (m : ℝ) := rfl

/-- Measurability of `torusCube n m`. -/
theorem measurableSet_torusCube (n m : ℕ) : MeasurableSet (torusCube n m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The Lebesgue volume of `torusCube n m` is `m ^ n`. -/
theorem volume_torusCube (n m : ℕ) :
    volume (torusCube n m) = ENNReal.ofReal ((m : ℝ) ^ n) := by
  rw [torusCube_def, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (Nat.cast_nonneg m)]

private lemma integrableOn_torusCube_of_bounded {n m : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ z, ‖φ z‖ ≤ C) :
    IntegrableOn φ (torusCube n m) := by
  have hfin : volume (torusCube n m) < ⊤ := by
    rw [volume_torusCube]; exact ENNReal.ofReal_lt_top
  have : Fact (volume (torusCube n m) < ⊤) := ⟨hfin⟩
  exact Integrable.of_bound hφ_meas.aestronglyMeasurable C (Eventually.of_forall hφ_bdd)

private lemma integrable_unitCube_of_bounded {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ u, ‖φ u‖ ≤ C) :
    Integrable φ (unitCubeMeasure n) :=
  Integrable.of_bound hφ_meas.aestronglyMeasurable C (Eventually.of_forall hφ_bdd)

private lemma integral_Ico_nat_eq_sum_unitCubeCoord (m : ℕ) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) (m : ℝ))) :
    ∫ s in Set.Ico (0 : ℝ) (m : ℝ), g s =
      ∑ k : Fin m, ∫ u : ℝ, g ((k : ℕ) + u) ∂unitCubeCoordMeasure := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm_le : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hunion : Set.Ico (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
        Set.Ico (0 : ℝ) (m : ℝ) ∪ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      (Set.Ico_union_Ico_eq_Ico hm_le hm1_le).symm
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (m : ℝ)) (Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      Set.Ico_disjoint_Ico_same
    have hg1 : IntegrableOn g (Set.Ico (0 : ℝ) (m : ℝ)) :=
      hg.mono_set (hunion ▸ Set.subset_union_left)
    have hg2 : IntegrableOn g (Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      hg.mono_set (hunion ▸ Set.subset_union_right)
    rw [hunion, setIntegral_union hdisj measurableSet_Ico hg1 hg2, ih hg1, Fin.sum_univ_castSucc]
    congr 1
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft (m : ℝ)
    have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume (m : ℝ)
    have hpre : e ⁻¹' Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ) = Set.Ico (0 : ℝ) 1 := by
      ext u
      simp only [e, MeasurableEquiv.coe_addLeft, Set.mem_preimage, Set.mem_Ico, Nat.cast_add,
        Nat.cast_one]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hset : ∫ x in Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ), g x =
        ∫ u in Set.Ico (0 : ℝ) 1, g ((m : ℝ) + u) := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding g _]
      rfl
    rw [hset, unitCubeCoordMeasure_def, Fin.val_last]

/-- Cell decomposition of integrals over `torusCube n m`. -/
theorem integral_torusCube_eq_sum_unitCube {n m : ℕ} (φ : (Fin n → ℝ) → ℝ)
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ z, ‖φ z‖ ≤ C) :
    ∫ z in torusCube n m, φ z =
      ∑ x : Fin n → Fin m,
        ∫ u : Fin n → ℝ, φ (fun j ↦ ((x j : ℕ) : ℝ) + u j) ∂unitCubeMeasure n := by
  induction n with
  | zero =>
    let z₀ : Fin 0 → ℝ := fun j ↦ j.elim0
    let x₀ : Fin 0 → Fin m := fun j ↦ j.elim0
    have huniv : torusCube 0 m = Set.univ := by
      ext z; simp [torusCube_def]
    have hvol_prob : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
      ⟨by rw [Measure.volume_pi_eq_dirac 0, measure_univ]⟩
    have h1 : ∫ z : Fin 0 → ℝ, φ z = φ z₀ := by
      have hcongr : φ = fun _ : Fin 0 → ℝ ↦ φ z₀ := funext fun z ↦ by
        rw [Subsingleton.elim z z₀]
      rw [hcongr, integral_const, probReal_univ, one_smul]
    have h2 : ∫ u : Fin 0 → ℝ, φ (fun j ↦ ((x₀ j : ℕ) : ℝ) + u j) ∂unitCubeMeasure 0 = φ z₀ := by
      have hcongr : (fun u : Fin 0 → ℝ ↦ φ (fun j ↦ ((x₀ j : ℕ) : ℝ) + u j)) =
          fun _ ↦ φ z₀ := funext fun u ↦ by
        congr 1; exact Subsingleton.elim _ z₀
      rw [hcongr, integral_const, probReal_univ, one_smul]
    rw [huniv, Measure.restrict_univ, h1, Finset.univ_unique, Finset.sum_singleton]
    exact h2.symm
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp_vol : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp_uc : MeasurePreserving e (unitCubeMeasure (n + 1))
        (unitCubeCoordMeasure.prod (unitCubeMeasure n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ unitCubeCoordMeasure) 0
    have hpre : e ⁻¹' (Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n m) = torusCube (n + 1) m := by
      ext z
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Set.mem_preimage, Set.mem_prod,
        torusCube_def, Set.mem_univ_pi]
      refine ⟨fun ⟨h0, htail⟩ i ↦ ?_, fun hall ↦ ⟨hall 0, fun j ↦ hall (Fin.succ j)⟩⟩
      exact Fin.cases h0 (fun j ↦ htail j) i
    let ψ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ φ (e.symm p)
    have hψ_meas : Measurable ψ := hφ_meas.comp e.symm.measurable
    have hψ_bdd : ∀ p, ‖ψ p‖ ≤ C := fun p ↦ hφ_bdd (e.symm p)
    have hψ_int :
        IntegrableOn ψ (Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n m) (volume.prod volume) := by
      rw [← hmp_vol.integrableOn_comp_preimage e.measurableEmbedding, hpre]
      exact integrableOn_torusCube_of_bounded (hψ_meas.comp e.measurable) fun z ↦ hψ_bdd (e z)
    have hLHS : ∫ z in torusCube (n + 1) m, φ z =
        ∫ s in Set.Ico (0 : ℝ) (m : ℝ), ∫ y in torusCube n m, ψ (s, y) := by
      have h1 : ∫ z in torusCube (n + 1) m, φ z =
          ∫ p in Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n m, ψ p ∂(volume.prod volume) := by
        rw [← hpre, ← hmp_vol.setIntegral_preimage_emb e.measurableEmbedding ψ _]
        simp [ψ]
      rw [h1]
      exact MeasureTheory.setIntegral_prod ψ hψ_int
    have hg_int : IntegrableOn (fun s : ℝ ↦ ∫ y in torusCube n m, ψ (s, y))
        (Set.Ico (0 : ℝ) (m : ℝ)) := by
      have hfin : volume (Set.Ico (0 : ℝ) (m : ℝ)) < ⊤ := by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      have : Fact (volume (Set.Ico (0 : ℝ) (m : ℝ)) < ⊤) := ⟨hfin⟩
      have hmeas_s : Measurable (fun s : ℝ ↦ ∫ y in torusCube n m, ψ (s, y)) :=
        hψ_meas.stronglyMeasurable.integral_prod_right'.measurable
      refine Integrable.of_bound hmeas_s.aestronglyMeasurable
        (max C 0 * (m : ℝ) ^ n) (Eventually.of_forall fun s ↦ ?_)
      calc ‖∫ y in torusCube n m, ψ (s, y)‖
          ≤ ∫ y in torusCube n m, ‖ψ (s, y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in torusCube n m, max C 0 :=
            integral_mono
              (integrableOn_torusCube_of_bounded
                (hψ_meas.comp (measurable_const.prodMk measurable_id)).norm
                fun y ↦ by rw [norm_norm]; exact (hψ_bdd _).trans (le_max_left C 0))
              (integrableOn_torusCube_of_bounded measurable_const fun _ ↦ by
                rw [Real.norm_of_nonneg (le_max_right C 0)])
              fun _ ↦ (hψ_bdd _).trans (le_max_left C 0)
        _ = max C 0 * (m : ℝ) ^ n := by
            rw [setIntegral_const, Measure.real, volume_torusCube,
              ENNReal.toReal_ofReal (pow_nonneg (Nat.cast_nonneg m) n), smul_eq_mul, mul_comm]
    rw [hLHS, integral_Ico_nat_eq_sum_unitCubeCoord m _ hg_int]
    let ex := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin m) 0).toEquiv
    conv_rhs => rw [← ex.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_inner (u₀ : ℝ) :
        ∫ y in torusCube n m, ψ ((k : ℕ) + u₀, y) =
          ∑ x' : Fin n → Fin m,
            ∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
              ∂unitCubeMeasure n :=
      ih (fun y ↦ ψ ((k : ℕ) + u₀, y))
        (hψ_meas.comp (measurable_const.prodMk measurable_id))
        (fun y ↦ hψ_bdd _)
    simp_rw [hk_inner]
    have hint_term (x' : Fin n → Fin m) :
        Integrable (fun u₀ : ℝ ↦
          ∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
            ∂unitCubeMeasure n) unitCubeCoordMeasure := by
      have hm_shift : Measurable (fun q : ℝ × (Fin n → ℝ) ↦
          ψ ((k : ℕ) + q.1, fun j ↦ ((x' j : ℕ) : ℝ) + q.2 j)) := by
        refine hψ_meas.comp ((measurable_const.add measurable_fst).prodMk ?_)
        refine measurable_pi_iff.mpr fun j ↦ ?_
        exact measurable_const.add ((measurable_pi_apply j).comp measurable_snd)
      refine Integrable.of_bound
        (hm_shift.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (max C 0) (Eventually.of_forall fun u₀ ↦ ?_)
      have hb_u' (u' : Fin n → ℝ) :
          ‖ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)‖ ≤ max C 0 :=
        (hψ_bdd _).trans (le_max_left C 0)
      calc ‖∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
              ∂unitCubeMeasure n‖
          ≤ ∫ u' : Fin n → ℝ, ‖ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)‖
              ∂unitCubeMeasure n := norm_integral_le_integral_norm _
        _ ≤ max C 0 := by
            have h1 :
                ∫ u' : Fin n → ℝ, ‖ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)‖
                  ∂unitCubeMeasure n ≤ ∫ _ : Fin n → ℝ, max C 0 ∂unitCubeMeasure n :=
              integral_mono
                (integrable_unitCube_of_bounded
                  (hm_shift.comp (measurable_const.prodMk measurable_id)) hb_u').norm
                (integrable_const (max C 0))
                hb_u'
            simpa using h1
    have hsum_int :
        ∫ u₀ : ℝ, ∑ x' : Fin n → Fin m,
          ∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
            ∂unitCubeMeasure n ∂unitCubeCoordMeasure =
        ∑ x' : Fin n → Fin m,
          ∫ u₀ : ℝ, ∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
            ∂unitCubeMeasure n ∂unitCubeCoordMeasure := by
      suffices h : ∀ s : Finset (Fin n → Fin m),
          Integrable (fun u₀ : ℝ ↦ ∑ x' ∈ s,
            ∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
              ∂unitCubeMeasure n) unitCubeCoordMeasure ∧
          ∫ u₀ : ℝ, ∑ x' ∈ s,
            ∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
              ∂unitCubeMeasure n ∂unitCubeCoordMeasure =
          ∑ x' ∈ s,
            ∫ u₀ : ℝ, ∫ u' : Fin n → ℝ, ψ ((k : ℕ) + u₀, fun j ↦ ((x' j : ℕ) : ℝ) + u' j)
              ∂unitCubeMeasure n ∂unitCubeCoordMeasure from (h Finset.univ).2
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hint_term a).add ihs.1, by rw [integral_add (hint_term a) ihs.1, ihs.2]⟩
    rw [hsum_int]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    let g : ℝ × (Fin n → ℝ) → ℝ := fun q ↦
      ψ ((k : ℕ) + q.1, fun j ↦ ((x' j : ℕ) : ℝ) + q.2 j)
    have hg_meas : Measurable g := by
      refine hψ_meas.comp ((measurable_const.add measurable_fst).prodMk ?_)
      refine measurable_pi_iff.mpr fun j ↦ ?_
      exact measurable_const.add ((measurable_pi_apply j).comp measurable_snd)
    have hg_int : Integrable g (unitCubeCoordMeasure.prod (unitCubeMeasure n)) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable C (Eventually.of_forall fun _ ↦ hψ_bdd _)
    rw [← integral_prod g hg_int, ← hmp_uc.integral_comp' g]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g, ψ, e, ex]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;>
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.tail]

/-- Normalized torus expectation over `torusCube n m` equals discrete expectation over
`Fin n → ZMod m` integrated against `unitCubeMeasure n`. -/
theorem normalized_integral_torusCube_eq_expect {n m : ℕ} [NeZero m]
    (φ : (Fin n → ℝ) → ℝ) (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ z, ‖φ z‖ ≤ C) :
    (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m, φ z =
      𝔼 x : Fin n → ZMod m,
        ∫ u : Fin n → ℝ, φ (fun j ↦ ((x j).val : ℝ) + u j) ∂unitCubeMeasure n := by
  rw [integral_torusCube_eq_sum_unitCube φ hφ_meas hφ_bdd, Fintype.expect_eq_sum_div_card,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, div_eq_inv_mul, inv_pow]
  congr 1
  let eqv : (Fin n → ZMod m) ≃ (Fin n → Fin m) :=
    (Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv m).toEquiv).symm
  conv_rhs => rw [← eqv.symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  ext u
  congr 1
  ext j
  have hval : ((eqv.symm x j : ZMod m).val : ℝ) = ((x j : ℕ) : ℝ) := by
    rcases m with _ | m
    · exact absurd rfl (NeZero.ne 0)
    · rfl
  rw [hval]

private lemma intervalIntegral_Ico_periodic_add_eq {m : ℕ} {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (m : ℝ)) (t : ℝ) :
    ∫ s in Set.Ico (0 : ℝ) (m : ℝ), g (s + t) =
      ∫ s in Set.Ico (0 : ℝ) (m : ℝ), g s := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm,
    intervalIntegral.integral_comp_add_right, add_comm (m : ℝ) t]
  simpa [zero_add] using hg_per.intervalIntegral_add_eq t 0

/-- Translation invariance of integrals over `torusCube n m` along coordinate `j` for functions
with period `m` in coordinate `j`. -/
theorem integral_torusCube_add_single_eq_of_periodic {n m : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ z, ‖φ z‖ ≤ C) (j : Fin n)
    (hφ_per : ∀ z : Fin n → ℝ, φ (z + (m : ℝ) • Pi.single j 1) = φ z) (t : ℝ) :
    ∫ z in torusCube n m, φ (z + t • Pi.single j 1) =
      ∫ z in torusCube n m, φ z := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) j
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) j
  have hpre : e ⁻¹' (Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n' m) = torusCube (n' + 1) m := by
    ext z
    simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Set.mem_preimage,
      Set.mem_prod, torusCube_def, Set.mem_univ_pi]
    refine ⟨fun ⟨hj, htail⟩ i ↦ ?_, fun hall ↦ ⟨hall j, fun k ↦ hall (j.succAbove k)⟩⟩
    by_cases hi : i = j
    · subst hi; exact hj
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      exact htail k
  let ψ : ℝ × (Fin n' → ℝ) → ℝ := fun p ↦ φ (e.symm p)
  have hψ_meas : Measurable ψ := hφ_meas.comp e.symm.measurable
  have hψ_bdd : ∀ p, ‖ψ p‖ ≤ C := fun p ↦ hφ_bdd (e.symm p)
  have hψ_int : IntegrableOn ψ (Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n' m)
      (volume.prod volume) := by
    rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding, hpre]
    exact integrableOn_torusCube_of_bounded (hψ_meas.comp e.measurable) fun z ↦ hψ_bdd (e z)
  have hshift_eq : ∀ z : Fin (n' + 1) → ℝ,
      φ (z + t • Pi.single j 1) = ψ ((e z).1 + t, (e z).2) := by
    intro z
    dsimp only [ψ]
    congr 1
    ext i
    by_cases hi : i = j
    · subst hi
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, hi, Fin.removeNth]
  let ψt : ℝ × (Fin n' → ℝ) → ℝ := fun p ↦ ψ (p.1 + t, p.2)
  have hψt_meas : Measurable ψt :=
    hψ_meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  have hψt_bdd : ∀ p, ‖ψt p‖ ≤ C := fun p ↦ hψ_bdd _
  have hψt_int : IntegrableOn ψt (Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n' m)
      (volume.prod volume) := by
    rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding, hpre]
    exact integrableOn_torusCube_of_bounded (hψt_meas.comp e.measurable) fun z ↦ hψt_bdd (e z)
  let swap := MeasurableEquiv.prodComm (α := ℝ) (β := Fin n' → ℝ)
  have hmp_swap : MeasurePreserving swap (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hpre_swap : swap.symm ⁻¹' (Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n' m) =
      torusCube n' m ×ˢ Set.Ico (0 : ℝ) (m : ℝ) := by
    ext ⟨y, s⟩
    change s ∈ Set.Ico (0 : ℝ) (m : ℝ) ∧ y ∈ torusCube n' m ↔
      y ∈ torusCube n' m ∧ s ∈ Set.Ico (0 : ℝ) (m : ℝ)
    exact and_comm
  have hψ_swap_int : IntegrableOn (ψ ∘ swap.symm) (torusCube n' m ×ˢ Set.Ico (0 : ℝ) (m : ℝ))
      (volume.prod volume) := by
    rw [← hpre_swap]
    exact (hmp_swap.symm.integrableOn_comp_preimage swap.symm.measurableEmbedding).mpr hψ_int
  have hψt_swap_int : IntegrableOn (ψt ∘ swap.symm) (torusCube n' m ×ˢ Set.Ico (0 : ℝ) (m : ℝ))
      (volume.prod volume) := by
    rw [← hpre_swap]
    exact (hmp_swap.symm.integrableOn_comp_preimage swap.symm.measurableEmbedding).mpr hψt_int
  have h1 : ∫ z in torusCube (n' + 1) m, φ (z + t • Pi.single j 1) =
      ∫ y in torusCube n' m, ∫ s in Set.Ico (0 : ℝ) (m : ℝ), ψt (s, y) := by
    have h1a : ∫ z in torusCube (n' + 1) m, φ (z + t • Pi.single j 1) =
        ∫ p in Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n' m, ψt p ∂(volume.prod volume) := by
      have h1b : ∫ z in torusCube (n' + 1) m, φ (z + t • Pi.single j 1) =
          ∫ z in torusCube (n' + 1) m, ψt (e z) :=
        setIntegral_congr_fun (measurableSet_torusCube (n' + 1) m) fun z _ ↦ hshift_eq z
      rw [h1b, ← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding ψt _]
    rw [h1a, ← hmp_swap.symm.setIntegral_preimage_emb swap.symm.measurableEmbedding ψt _,
      hpre_swap]
    exact MeasureTheory.setIntegral_prod (ψt ∘ swap.symm) hψt_swap_int
  have h2 : ∫ z in torusCube (n' + 1) m, φ z =
      ∫ y in torusCube n' m, ∫ s in Set.Ico (0 : ℝ) (m : ℝ), ψ (s, y) := by
    have h2a : ∫ z in torusCube (n' + 1) m, φ z =
        ∫ p in Set.Ico (0 : ℝ) (m : ℝ) ×ˢ torusCube n' m, ψ p ∂(volume.prod volume) := by
      have h2b : ∫ z in torusCube (n' + 1) m, φ z = ∫ z in torusCube (n' + 1) m, ψ (e z) := by
        simp [ψ]
      rw [h2b, ← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding ψ _]
    rw [h2a, ← hmp_swap.symm.setIntegral_preimage_emb swap.symm.measurableEmbedding ψ _,
      hpre_swap]
    exact MeasureTheory.setIntegral_prod (ψ ∘ swap.symm) hψ_swap_int
  rw [h1, h2]
  refine setIntegral_congr_fun (measurableSet_torusCube n' m) fun y _ ↦ ?_
  exact intervalIntegral_Ico_periodic_add_eq (g := fun s ↦ ψ (s, y)) (fun s ↦ by
    dsimp only [ψ]
    have harg : e.symm (s + (m : ℝ), y) = e.symm (s, y) + (m : ℝ) • Pi.single j 1 := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, hi]
    rw [harg, hφ_per]) t

end TorusCells

/-! ### 2. Short-Shift and Long-Shift Identities on `[0, m)^n` -/

section TorusSmoothing

private lemma measurable_floor_zmod_comp {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin n → ℝ} (hg : Measurable g) :
    Measurable (fun ω ↦ fun j : Fin n ↦ (⌊g ω j⌋ : ZMod m)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  exact (measurable_of_countable (fun k : ℤ ↦ (k : ZMod m))).comp
    (Int.measurable_floor.comp ((measurable_pi_apply j).comp hg))

private lemma measurable_comp_zmod_pair {n m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (idx : Ω → (Fin n → ZMod m) × (Fin n → ZMod m)) (hidx : Measurable idx)
    (disc : (Fin n → ZMod m) × (Fin n → ZMod m) → ℝ) :
    Measurable (fun ω ↦ disc (idx ω)) := by
  classical
  intro s _
  let S : Finset ((Fin n → ZMod m) × (Fin n → ZMod m)) :=
    Finset.univ.filter fun ab ↦ disc ab ∈ s
  have hpre : (fun ω ↦ disc (idx ω)) ⁻¹' s = ⋃ ab ∈ S, idx ⁻¹' {ab} := by
    ext ω; simp [S]
  rw [hpre]
  exact S.measurableSet_biUnion fun ab _ ↦ hidx (measurableSet_singleton ab)

private lemma schattenNorm_one_sub_sq_le_sum_sq {n m : ℕ} [NeZero m] {d : Type*}
    [Fintype d] [DecidableEq d] (f : (Fin n → ZMod m) → Matrix d d ℂ)
    (x₁ x₂ : Fin n → ZMod m) :
    schattenNorm 1 (f x₁ - f x₂) ^ 2 ≤
      ∑ x : Fin n → ZMod m, ∑ y : Fin n → ZMod m, schattenNorm 1 (f x - f y) ^ 2 := by
  have h1 : schattenNorm 1 (f x₁ - f x₂) ^ 2 ≤
      ∑ y : Fin n → ZMod m, schattenNorm 1 (f x₁ - f y) ^ 2 :=
    Finset.single_le_sum (fun y _ ↦ sq_nonneg (schattenNorm 1 (f x₁ - f y))) (Finset.mem_univ x₂)
  exact h1.trans (Finset.single_le_sum
    (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg (schattenNorm 1 (f x - f y)))
    (Finset.mem_univ x₁))

/-- **Short-shift torus identity**:
for any `f : (Fin n → ZMod m) → Matrix d d ℂ` (`[NeZero m]`), with `F = periodicFloorExt f`,
the torus average of `𝔼_W ‖F(z + W) - F(z)‖₁²` equals the discrete ternary expectation
`𝔼_{(x, ε)} ‖f(x + ε) - f(x)‖₁²`. -/
theorem torus_short_shift_identity {n m : ℕ} [NeZero m] {d : Type*} [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ) :
    (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m,
        (∫ w : Fin n → ℝ,
          schattenNorm 1 (periodicFloorExt f (z + w) - periodicFloorExt f z) ^ 2
            ∂smoothMixMeasure n) =
      𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
        schattenNorm 1 (f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1) ^ 2 := by
  classical
  let F := periodicFloorExt f
  let M : ℝ := ∑ x : Fin n → ZMod m, ∑ y : Fin n → ZMod m, schattenNorm 1 (f x - f y) ^ 2
  have hdiff_bdd : ∀ y₁ y₂ : Fin n → ℝ, schattenNorm 1 (F y₁ - F y₂) ^ 2 ≤ M := by
    intro y₁ y₂
    obtain ⟨x₁, hx₁⟩ : ∃ x₁, F y₁ = f x₁ := ⟨_, rfl⟩
    obtain ⟨x₂, hx₂⟩ : ∃ x₂, F y₂ = f x₂ := ⟨_, rfl⟩
    rw [hx₁, hx₂]
    exact schattenNorm_one_sub_sq_le_sum_sq f x₁ x₂
  have hpair_meas : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      schattenNorm 1 (F (q.1 + q.2) - F q.1) ^ 2) := by
    let idx : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ZMod m) × (Fin n → ZMod m) := fun q ↦
      ((fun j ↦ (⌊(q.1 + q.2) j⌋ : ZMod m)), (fun j ↦ (⌊q.1 j⌋ : ZMod m)))
    let disc : (Fin n → ZMod m) × (Fin n → ZMod m) → ℝ := fun ab ↦
      schattenNorm 1 (f ab.1 - f ab.2) ^ 2
    have hidx : Measurable idx :=
      (measurable_floor_zmod_comp (measurable_fst.add measurable_snd)).prodMk
        (measurable_floor_zmod_comp measurable_fst)
    have hfun_eq : (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
        schattenNorm 1 (F (q.1 + q.2) - F q.1) ^ 2) = fun q ↦ disc (idx q) :=
      funext fun q ↦ by dsimp only [F, disc, idx]; rw [periodicFloorExt_def, periodicFloorExt_def]
    rw [hfun_eq]
    exact measurable_comp_zmod_pair idx hidx disc
  let φ : (Fin n → ℝ) → ℝ := fun z ↦
    ∫ w : Fin n → ℝ, schattenNorm 1 (F (z + w) - F z) ^ 2 ∂smoothMixMeasure n
  have hφ_meas : Measurable φ :=
    hpair_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hφ_bdd : ∀ z, ‖φ z‖ ≤ M := fun z ↦ by
    have h := norm_integral_le_of_norm_le_const (μ := smoothMixMeasure n)
      (Eventually.of_forall fun w ↦ by
        have hle : ‖schattenNorm 1 (F (z + w) - F z) ^ 2‖ ≤ M := by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hdiff_bdd _ _
        exact hle)
    simpa [φ] using h
  rw [normalized_integral_torusCube_eq_expect φ hφ_meas hφ_bdd]
  simp_rw [Finset.expect_univ, Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, NNRat.smul_def, NNRat.cast_mul,
    NNRat.cast_inv, NNRat.cast_natCast, mul_assoc]
  refine congrArg ((↑(Fintype.card (Fin n → ZMod m)) : ℝ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_
  let xr : Fin n → ℝ := fun j ↦ ((x j).val : ℝ)
  let gx : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
    schattenNorm 1 (F (xr + p.1 + p.2) - F (xr + p.1)) ^ 2
  have hgx_meas : Measurable gx := by
    have hshift : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (xr + p.1, p.2)) :=
      (measurable_const.add measurable_fst).prodMk measurable_snd
    convert hpair_meas.comp hshift using 1
    ext p
    simp [gx, add_assoc]
  let μp : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := (unitCubeMeasure n).prod (smoothMixMeasure n)
  have hgx_int : Integrable gx μp :=
    Integrable.of_bound hgx_meas.aestronglyMeasurable M (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_bdd _ _)
  have h_prod : ∫ u : Fin n → ℝ, φ (xr + u) ∂unitCubeMeasure n = ∫ p, gx p ∂μp :=
    (integral_prod gx hgx_int).symm
  have h_xr : (fun u : Fin n → ℝ ↦ φ (fun j ↦ ((x j).val : ℝ) + u j)) =
      fun u ↦ φ (xr + u) := rfl
  rw [h_xr, h_prod]
  let E : (Fin n → ({-1, 0, 1} : Finset ℤ)) → Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun ε ↦ {p | ∀ j : Fin n, ⌊p.1 j + p.2 j⌋ = (ε j : ℤ)}
  have hE_meas : ∀ ε, MeasurableSet (E ε) := fun ε ↦ by
    have hE_eq : E ε =
        ⋂ j : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | ⌊p.1 j + p.2 j⌋ = (ε j : ℤ)} := by
      ext p; simp [E]
    rw [hE_eq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
      (Int.measurable_floor.comp (((measurable_pi_apply j).comp measurable_fst).add
        ((measurable_pi_apply j).comp measurable_snd)))
      measurable_const
  have hE_disj :
      Set.PairwiseDisjoint (Finset.univ : Finset (Fin n → ({-1, 0, 1} : Finset ℤ))) E := by
    intro ε₁ _ ε₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    apply hne
    ext j
    have h1 : ⌊p.1 j + p.2 j⌋ = (ε₁ j : ℤ) := hp1 j
    have h2 : ⌊p.1 j + p.2 j⌋ = (ε₂ j : ℤ) := hp2 j
    exact h1.symm.trans h2
  have hbox : ∀ᵐ p ∂μp,
      (∀ j, p.1 j ∈ Set.Ico (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Set.Icc (-1 : ℝ) 1) := by
    have h1 : ∀ᵐ u ∂unitCubeMeasure n, ∀ j, u j ∈ Set.Ico (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro j
      have hcoord : ∀ᵐ t ∂unitCubeCoordMeasure, t ∈ Set.Ico (0 : ℝ) 1 := by
        rw [unitCubeCoordMeasure_def]; exact ae_restrict_mem measurableSet_Ico
      exact (measurePreserving_eval (fun _ : Fin n ↦ unitCubeCoordMeasure) j)
        |>.quasiMeasurePreserving.ae hcoord
    have h2 : ∀ᵐ w ∂smoothMixMeasure n, ∀ j, w j ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_all_iff]
      intro j
      have hcoord : ∀ᵐ t ∂smoothMixCoordMeasure, t ∈ Set.Icc (-1 : ℝ) 1 := by
        change smoothMixCoordMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0
        rw [smoothMixCoordMeasure_def, withDensity_apply _ (MeasurableSet.compl measurableSet_Icc)]
        have hcongr : ∫⁻ t in (Set.Icc (-1 : ℝ) 1)ᶜ, ENNReal.ofReal (smoothMixKernel t) =
            ∫⁻ _ in (Set.Icc (-1 : ℝ) 1)ᶜ, (0 : ℝ≥0∞) := by
          refine setLIntegral_congr_fun measurableSet_Icc.compl fun t ht ↦ ?_
          have h1le : 1 ≤ |t| := by
            simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
            rcases ht with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          simp [smoothMixKernel_eq_zero_of_one_le h1le]
        rw [hcongr, lintegral_zero]
      exact (measurePreserving_eval (fun _ : Fin n ↦ smoothMixCoordMeasure) j)
        |>.quasiMeasurePreserving.ae hcoord
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hcover : (⋃ ε : Fin n → ({-1, 0, 1} : Finset ℤ), E ε) =ᵐ[μp] Set.univ := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp, ?_⟩
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hbox)
    intro ⟨hp1, hp2⟩
    apply hp.2
    rw [Set.mem_iUnion]
    have hcoord (j : Fin n) : ⌊p.1 j + p.2 j⌋ ∈ ({-1, 0, 1} : Finset ℤ) := by
      have hlo : (-1 : ℝ) ≤ p.1 j + p.2 j := by linarith [(hp1 j).1, (hp2 j).1]
      have hhi : p.1 j + p.2 j < 2 := by linarith [(hp1 j).2, (hp2 j).2]
      have hfl1 : (-1 : ℤ) ≤ ⌊p.1 j + p.2 j⌋ := Int.le_floor.mpr (by norm_num; exact hlo)
      have hfl2 : ⌊p.1 j + p.2 j⌋ < (2 : ℤ) := Int.floor_lt.mpr (by norm_num; exact hhi)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact ⟨fun j ↦ ⟨⌊p.1 j + p.2 j⌋, hcoord j⟩, fun j ↦ rfl⟩
  have huniv_eq : (⋃ ε : Fin n → ({-1, 0, 1} : Finset ℤ), E ε) = ⋃ ε ∈ Finset.univ, E ε := by
    ext p; simp
  rw [← setIntegral_univ, ← setIntegral_congr_set hcover, huniv_eq,
    integral_biUnion_finset Finset.univ (fun ε _ ↦ hE_meas ε) hE_disj
      (fun _ _ ↦ hgx_int.integrableOn),
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard3 : Fintype.card ({-1, 0, 1} : Finset ℤ) = 3 := by decide
  rw [hcard3, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  let xFin : Fin n → Fin m := fun j ↦ ⟨(x j).val, ZMod.val_lt (x j)⟩
  have hxFin_cast : (fun j : Fin n ↦ (((xFin j : ℕ) : ZMod m))) = x := by
    ext j; exact ZMod.natCast_zmod_val (x j)
  have hae_const : ∀ᵐ p ∂(μp.restrict (E ε)),
      gx p = schattenNorm 1 (f (Metric.metricCotypeTernaryShift x ε) - f x) ^ 2 := by
    have hp1_ae : ∀ᵐ p ∂(μp.restrict (E ε)), ∀ j, p.1 j ∈ Set.Ico (0 : ℝ) 1 :=
      ae_restrict_of_ae (hbox.mono fun p hp ↦ hp.1)
    have hE_ae : ∀ᵐ p ∂(μp.restrict (E ε)), p ∈ E ε := ae_restrict_mem (hE_meas ε)
    filter_upwards [hp1_ae, hE_ae] with p hp1 hpE
    dsimp only [gx]
    have h1 : F (xr + p.1) = f x := by
      have h := periodicFloorExt_natCast_add_unitCube f xFin hp1
      rwa [hxFin_cast] at h
    have h2 : F (xr + p.1 + p.2) = f (Metric.metricCotypeTernaryShift x ε) := by
      have h := periodicFloorExt_natCast_add_unitCube_add_of_floor f xFin ε hpE
      rwa [hxFin_cast] at h
    rw [h1, h2]
  rw [integral_congr_ae hae_const, setIntegral_const,
    prod_unitCubeMeasure_smoothMixMeasure_floor_real_eq ε, smul_eq_mul, inv_pow]

/-- **Long-shift torus identity (`\label{representation 1}` / `\label{eq:longidentity}`)**:
for any `f : (Fin n → ZMod m) → Matrix d d ℂ` (`[NeZero m]`), with `F = periodicFloorExt f`,
and any `j : Fin n`, the torus `L²`-norm of `F(· + (m/2) e_j) - F` equals the discrete expectation
`𝔼_x ‖f(x + (m/2) e_j) - f(x)‖₁²`. -/
theorem torus_long_shift_identity {n m : ℕ} [NeZero m] {d : Type*} [Fintype d] [DecidableEq d]
    (f : (Fin n → ZMod m) → Matrix d d ℂ) (j : Fin n) :
    (m : ℝ)⁻¹ ^ n * ∫ z in torusCube n m,
        schattenNorm 1
          (periodicFloorExt f (z + ((m / 2 : ℕ) : ℝ) • Pi.single j 1) -
            periodicFloorExt f z) ^ 2 =
      𝔼 x : Fin n → ZMod m,
        schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2 := by
  let F := periodicFloorExt f
  let M : ℝ := ∑ x : Fin n → ZMod m, ∑ y : Fin n → ZMod m, schattenNorm 1 (f x - f y) ^ 2
  have hdiff_bdd : ∀ y₁ y₂ : Fin n → ℝ, schattenNorm 1 (F y₁ - F y₂) ^ 2 ≤ M := by
    intro y₁ y₂
    obtain ⟨x₁, hx₁⟩ : ∃ x₁, F y₁ = f x₁ := ⟨_, rfl⟩
    obtain ⟨x₂, hx₂⟩ : ∃ x₂, F y₂ = f x₂ := ⟨_, rfl⟩
    rw [hx₁, hx₂]
    exact schattenNorm_one_sub_sq_le_sum_sq f x₁ x₂
  let hvec : Fin n → ℝ := ((m / 2 : ℕ) : ℝ) • Pi.single j 1
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ schattenNorm 1 (F (z + hvec) - F z) ^ 2
  have hφ_meas : Measurable φ := by
    let idx : (Fin n → ℝ) → (Fin n → ZMod m) × (Fin n → ZMod m) := fun z ↦
      ((fun i ↦ (⌊(z + hvec) i⌋ : ZMod m)), (fun i ↦ (⌊z i⌋ : ZMod m)))
    let disc : (Fin n → ZMod m) × (Fin n → ZMod m) → ℝ := fun ab ↦
      schattenNorm 1 (f ab.1 - f ab.2) ^ 2
    have hidx : Measurable idx :=
      (measurable_floor_zmod_comp (measurable_id.add_const hvec)).prodMk
        (measurable_floor_zmod_comp measurable_id)
    have hfun_eq : φ = fun z ↦ disc (idx z) :=
      funext fun z ↦ by
        dsimp only [φ, F, disc, idx]; rw [periodicFloorExt_def, periodicFloorExt_def]
    rw [hfun_eq]
    exact measurable_comp_zmod_pair idx hidx disc
  have hφ_bdd : ∀ z, ‖φ z‖ ≤ M := fun z ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_bdd _ _
  rw [normalized_integral_torusCube_eq_expect φ hφ_meas hφ_bdd]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  let xFin : Fin n → Fin m := fun i ↦ ⟨(x i).val, ZMod.val_lt (x i)⟩
  have hxFin_cast : (fun i : Fin n ↦ (((xFin i : ℕ) : ZMod m))) = x := by
    ext i; exact ZMod.natCast_zmod_val (x i)
  have hae : ∀ᵐ u ∂unitCubeMeasure n,
      φ (fun i ↦ ((x i).val : ℝ) + u i) =
        schattenNorm 1 (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) ^ 2 := by
    have hu_ae : ∀ᵐ u ∂unitCubeMeasure n, ∀ i, u i ∈ Set.Ico (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro i
      have hcoord : ∀ᵐ t ∂unitCubeCoordMeasure, t ∈ Set.Ico (0 : ℝ) 1 := by
        rw [unitCubeCoordMeasure_def]; exact ae_restrict_mem measurableSet_Ico
      exact (measurePreserving_eval (fun _ : Fin n ↦ unitCubeCoordMeasure) i)
        |>.quasiMeasurePreserving.ae hcoord
    filter_upwards [hu_ae] with u hu
    dsimp only [φ]
    have h1 : F (fun i ↦ ((x i).val : ℝ) + u i) = f x := by
      simpa [F, xFin, hxFin_cast] using periodicFloorExt_natCast_add_unitCube f xFin hu
    have h2 : F ((fun i ↦ ((x i).val : ℝ) + u i) + hvec) =
        f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) := by
      have harg : ((fun i : Fin n ↦ ((x i).val : ℝ) + u i) + hvec) =
          fun i ↦ (((xFin i : ℕ) : ℝ) + u i) +
            (((Pi.single j ((m / 2 : ℕ) : ℤ) : Fin n → ℤ) i : ℤ) : ℝ) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [hvec, xFin]; norm_cast
        · simp [hvec, xFin, hij]
      rw [harg]
      change periodicFloorExt f _ = _
      rw [periodicFloorExt_add_intCast]
      congr 1
      ext i
      have hfl : ⌊((xFin i : ℕ) : ℝ) + u i⌋ = ((xFin i : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
      rw [hfl, Int.cast_natCast, congr_fun hxFin_cast i]
      by_cases hij : i = j
      · subst hij; simp; norm_cast
      · simp [hij]
    rw [h1, h2]
  rw [integral_congr_ae hae, integral_const]
  simp

end TorusSmoothing

end Papers.arxiv_2610_21445
