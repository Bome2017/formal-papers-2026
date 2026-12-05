module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pokou Nagacy, Berenger Akon Kpata, Nouffou
   Diarra, "Boundedness of the Hardy-Littlewood maximal operator on generalized fofana spaces",
   arXiv:2605.21670, https://arxiv.org/abs/2605.21670v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Function.EssSup
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Amalgam Cubes, Continuous and Discrete Amalgam Norms, and Amalgam Spaces

This module formalizes the Wiener amalgam building blocks from Sections 1–2 of
Nagacy–Kpata–Diarra, *Boundedness of the Hardy-Littlewood maximal operator on generalized
Fofana spaces* (arXiv:2605.21670): amalgam cubes `amalgamCube` and index map `amalgamCubeIndex`;
continuous and discrete `ℝ≥0∞`-seminorms `eContAmalgamNorm` and `eDiscAmalgamNorm` (at `ENorm`
generality, covering both `ℂ`- and `ℝ≥0∞`-valued functions); norm equivalence, Banach space
structure (`DiscAmalgamSpace`, `ContAmalgamSpace`, `discContEquiv`, `CompleteSpace`), and inner
and outer exponent embeddings (`eDiscAmalgamNorm_mono_exponent_left`, `eLpNorm_count_antitone`,
`eDiscAmalgamNorm_antitone_exponent_right`, `eDiscAmalgamNorm_le_two_pow_mul_of_le`).

## Main declarations

* `amalgamCube`, `amalgamCubeIndex`: cubes and index map.
* `eContAmalgamNorm`, `eDiscAmalgamNorm`: amalgam seminorms.
* `eContAmalgamNorm_equiv_eDiscAmalgamNorm`: norm equivalence.
* `DiscAmalgamSpace`, `ContAmalgamSpace`, `discAmalgamSpace_eq_contAmalgamSpace`,
  `discContEquiv`: amalgam Banach spaces and continuous linear equivalence.
* `eDiscAmalgamNorm_mono_exponent_left`: inner-exponent monotonicity.
* `eLpNorm_count_antitone`, `eDiscAmalgamNorm_antitone_exponent_right`,
  `eDiscAmalgamNorm_le_two_pow_mul_of_le`: outer-exponent monotonicity.

## Source correspondence

* Section 1 (`\label{M}`, cubes `Q_k^r`): `amalgamCube`, `eContAmalgamNorm`, `eDiscAmalgamNorm`.
* Section 2, Proposition 2.1(1)–(4):
  `eContAmalgamNorm_equiv_eDiscAmalgamNorm`, `DiscAmalgamSpace`, `ContAmalgamSpace`,
  `discAmalgamSpace_eq_contAmalgamSpace`, `discContEquiv`,
  `eDiscAmalgamNorm_mono_exponent_left`, `eDiscAmalgamNorm_antitone_exponent_right`,
  `eDiscAmalgamNorm_le_two_pow_mul_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_21670

section Cubes

variable {d : ℕ}

/-- The half-open amalgam cube `I_r(k) = ∏ i, [r k_i, r (k_i + 1))` in
`EuclideanSpace ℝ (Fin d)`. -/
def amalgamCube (r : ℝ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, r * (k i : ℝ) ≤ x i ∧ x i < r * ((k i : ℝ) + 1)}

theorem amalgamCube_def (r : ℝ) (k : Fin d → ℤ) :
    amalgamCube r k = {x | ∀ i : Fin d, r * (k i : ℝ) ≤ x i ∧ x i < r * ((k i : ℝ) + 1)} := rfl

@[simp, grind =] theorem mem_amalgamCube_iff {r : ℝ} {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ amalgamCube r k ↔ ∀ i : Fin d, r * (k i : ℝ) ≤ x i ∧ x i < r * ((k i : ℝ) + 1) := Iff.rfl

theorem amalgamCube_eq_preimage (r : ℝ) (k : Fin d → ℤ) :
    amalgamCube r k = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun i : Fin d ↦ Set.Ico (r * (k i : ℝ)) (r * ((k i : ℝ) + 1))) := by
  ext x; simp [amalgamCube]

theorem measurableSet_amalgamCube (r : ℝ) (k : Fin d → ℤ) : MeasurableSet (amalgamCube r k) := by
  rw [amalgamCube_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

private lemma volume_pi_ico_box (a b : Fin d → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ i, b i - a i = w) :
    volume ((@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun i ↦ Set.Ico (a i) (b i))) =
      ENNReal.ofReal (w ^ d) := by
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp_rw [h, Finset.prod_const, Finset.card_fin]; exact (ENNReal.ofReal_pow hw d).symm

theorem volume_amalgamCube {r : ℝ} (hr : 0 ≤ r) (k : Fin d → ℤ) :
    volume (amalgamCube r k) = ENNReal.ofReal (r ^ d) :=
  (amalgamCube_eq_preimage r k) ▸ volume_pi_ico_box _ _ hr fun _ ↦ by ring

theorem volume_amalgamCube_pos {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    0 < volume (amalgamCube r k) :=
  (volume_amalgamCube hr.le k).symm ▸ ENNReal.ofReal_pos.mpr (pow_pos hr d)

theorem volume_amalgamCube_ne_zero {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    volume (amalgamCube r k) ≠ 0 := (volume_amalgamCube_pos hr k).ne'

theorem volume_amalgamCube_lt_top {r : ℝ} (hr : 0 ≤ r) (k : Fin d → ℤ) :
    volume (amalgamCube r k) < ∞ := (volume_amalgamCube hr k).symm ▸ ENNReal.ofReal_lt_top

theorem nonempty_amalgamCube {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    (amalgamCube r k).Nonempty :=
  ⟨WithLp.toLp 2 (fun i ↦ r * (k i : ℝ)), fun _ ↦ ⟨le_rfl, by nlinarith⟩⟩
/-- The coordinatewise integer index `k = (⌊x_i / r⌋)_i` of the amalgam cube containing `x`. -/
noncomputable def amalgamCubeIndex (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊x i / r⌋
theorem amalgamCubeIndex_def (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    amalgamCubeIndex r x = fun i ↦ ⌊x i / r⌋ := rfl
@[simp, grind =] theorem amalgamCubeIndex_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    amalgamCubeIndex r x i = ⌊x i / r⌋ := rfl
theorem mem_amalgamCube_amalgamCubeIndex {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ amalgamCube r (amalgamCubeIndex r x) := fun i ↦ by
  rw [amalgamCubeIndex_apply]
  exact ⟨by have h := (le_div_iff₀ hr).1 (Int.floor_le (x i / r)); linarith,
    by have h := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one (x i / r)); linarith⟩
theorem mem_amalgamCube_iff_eq_amalgamCubeIndex {r : ℝ} (hr : 0 < r)
    {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ amalgamCube r k ↔ k = amalgamCubeIndex r x := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ mem_amalgamCube_amalgamCubeIndex hr x⟩
  ext i; rw [amalgamCubeIndex_apply, eq_comm]
  exact Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hr).2 (by linarith [(hx i).1]), (div_lt_iff₀ hr).2 (by linarith [(hx i).2])⟩
theorem pairwiseDisjoint_amalgamCube {r : ℝ} (hr : 0 < r) :
    Pairwise fun k₁ k₂ : Fin d → ℤ ↦ Disjoint (amalgamCube r k₁) (amalgamCube r k₂) :=
  fun _ _ hne ↦ Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne <| by
    rw [mem_amalgamCube_iff_eq_amalgamCubeIndex hr] at hx₁ hx₂; exact hx₁.trans hx₂.symm

theorem iUnion_amalgamCube_eq_univ {r : ℝ} (hr : 0 < r) :
    (⋃ k : Fin d → ℤ, amalgamCube r k) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨amalgamCubeIndex r x,
    mem_amalgamCube_amalgamCubeIndex hr x⟩

@[fun_prop] theorem measurable_amalgamCubeIndex (r : ℝ) :
    Measurable (amalgamCubeIndex r : EuclideanSpace ℝ (Fin d) → Fin d → ℤ) :=
  Measurable.of_eval fun i ↦ Int.measurable_floor.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).div_const r)

private def amalgamSubcube (r : ℝ) (k : Fin d → ℤ) (j : Fin d → Fin (d + 1)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, r * (k i : ℝ) + (r / ((d : ℝ) + 1)) * (j i : ℝ) ≤ x i ∧
    x i < r * (k i : ℝ) + (r / ((d : ℝ) + 1)) * ((j i : ℝ) + 1)}

private lemma amalgamSubcube_eq_preimage (r : ℝ) (k : Fin d → ℤ) (j : Fin d → Fin (d + 1)) :
    amalgamSubcube r k j = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun i : Fin d ↦
      Set.Ico (r * (k i : ℝ) + (r / ((d : ℝ) + 1)) * (j i : ℝ))
        (r * (k i : ℝ) + (r / ((d : ℝ) + 1)) * ((j i : ℝ) + 1))) := by ext x; simp [amalgamSubcube]

private lemma measurableSet_amalgamSubcube (r : ℝ) (k : Fin d → ℤ) (j : Fin d → Fin (d + 1)) :
    MeasurableSet (amalgamSubcube r k j) :=
  (amalgamSubcube_eq_preimage r k j).symm ▸ (MeasurableSet.univ_pi fun _ ↦
    measurableSet_Ico).preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

private lemma amalgamSubcube_subset_amalgamCube {r : ℝ} (hr : 0 < r)
    (k : Fin d → ℤ) (j : Fin d → Fin (d + 1)) : amalgamSubcube r k j ⊆ amalgamCube r k := by
  intro x hx i
  have hδ : 0 < r / ((d : ℝ) + 1) := div_pos hr (by positivity)
  have hj_le : ((j i : ℝ) + 1) ≤ (d : ℝ) + 1 := by exact_mod_cast (j i).isLt
  refine ⟨le_trans (le_add_of_nonneg_right (mul_nonneg hδ.le (Nat.cast_nonneg _))) (hx i).1, ?_⟩
  calc x i < r * (k i : ℝ) + (r / ((d : ℝ) + 1)) * ((j i : ℝ) + 1) := (hx i).2
    _ ≤ r * (k i : ℝ) + (r / ((d : ℝ) + 1)) * ((d : ℝ) + 1) := by gcongr
    _ = r * ((k i : ℝ) + 1) := by rw [div_mul_cancel₀ _ (by positivity)]; ring

private lemma amalgamCube_subset_iUnion_amalgamSubcube {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    amalgamCube r k ⊆ ⋃ j : Fin d → Fin (d + 1), amalgamSubcube r k j := by
  intro x hx; have hδ : 0 < r / ((d : ℝ) + 1) := div_pos hr (by positivity)
  have hj_lt : ∀ i : Fin d, ⌊(x i - r * (k i : ℝ)) / (r / ((d : ℝ) + 1))⌋₊ < d + 1 := fun i ↦ by
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 (hx i).1) hδ.le)]
    have hdiv : (x i - r * (k i : ℝ)) / (r / ((d : ℝ) + 1)) < (d : ℝ) + 1 :=
      (div_lt_iff₀ hδ).2 (by
        calc x i - r * (k i : ℝ) < r * ((k i : ℝ) + 1) - r * (k i : ℝ) := by linarith [(hx i).2]
          _ = ((d : ℝ) + 1) * (r / ((d : ℝ) + 1)) := by
              rw [mul_div_cancel₀ _ (by positivity)]; ring)
    exact_mod_cast hdiv
  refine Set.mem_iUnion.2 ⟨fun i ↦ ⟨⌊(x i - r * (k i : ℝ)) / (r / ((d : ℝ) + 1))⌋₊, hj_lt i⟩,
    fun i ↦ ?_⟩
  have hn : 0 ≤ (x i - r * (k i : ℝ)) / (r / ((d : ℝ) + 1)) :=
    div_nonneg (sub_nonneg.2 (hx i).1) hδ.le
  exact ⟨by have h := (le_div_iff₀ hδ).1 (Nat.floor_le hn); rw [mul_comm]; linarith,
    by have h := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one
        ((x i - r * (k i : ℝ)) / (r / ((d : ℝ) + 1)))); rw [mul_comm]; linarith⟩

private lemma amalgamSubcube_subset_ball {r : ℝ} (hr : 0 < r)
    {k : Fin d → ℤ} {j : Fin d → Fin (d + 1)} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ amalgamSubcube r k j) : amalgamSubcube r k j ⊆ Metric.ball y r := by
  intro x hx; rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg hr.le, EuclideanSpace.dist_sq_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [hr]
  have hδ : 0 < r / ((d : ℝ) + 1) := div_pos hr (by positivity)
  have hcoord : ∀ i : Fin d, dist (x i) (y i) ^ 2 < (r / ((d : ℝ) + 1)) ^ 2 := fun i ↦ by
    rw [Real.dist_eq, sq_lt_sq₀ (abs_nonneg _) hδ.le]
    exact abs_lt.2 ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
  refine (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    fun i _ ↦ hcoord i).trans_le ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcoeff : (d : ℝ) / ((d : ℝ) + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  calc (d : ℝ) * (r / ((d : ℝ) + 1)) ^ 2 = ((d : ℝ) / ((d : ℝ) + 1) ^ 2) * r ^ 2 := by
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    _ ≤ 1 * r ^ 2 := by gcongr
    _ = r ^ 2 := one_mul _

private lemma nonempty_amalgamSubcube {r : ℝ} (hr : 0 < r)
    (k : Fin d → ℤ) (j : Fin d → Fin (d + 1)) : (amalgamSubcube r k j).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i ↦ r * (k i : ℝ) + (r / ((d : ℝ) + 1)) * (j i : ℝ)), fun i ↦ ?_⟩
  have hδ : 0 < r / ((d : ℝ) + 1) := div_pos hr (by positivity)
  change _ ≤ _ ∧ _ < _; exact ⟨le_rfl, by linarith⟩

private lemma volume_amalgamSubcube {r : ℝ} (hr : 0 ≤ r)
    (k : Fin d → ℤ) (j : Fin d → Fin (d + 1)) :
    volume (amalgamSubcube r k j) = ENNReal.ofReal ((r / ((d : ℝ) + 1)) ^ d) :=
  (amalgamSubcube_eq_preimage r k j) ▸
    volume_pi_ico_box _ _ (div_nonneg hr (by positivity)) fun _ ↦ by ring

private lemma pairwiseDisjoint_amalgamSubcube {r : ℝ} (hr : 0 < r) (j : Fin d → Fin (d + 1)) :
    Pairwise fun k₁ k₂ : Fin d → ℤ ↦ Disjoint (amalgamSubcube r k₁ j) (amalgamSubcube r k₂ j) :=
  fun _ _ hne ↦ (pairwiseDisjoint_amalgamCube hr hne).mono
    (amalgamSubcube_subset_amalgamCube hr _ j) (amalgamSubcube_subset_amalgamCube hr _ j)

private lemma iUnion_amalgamSubcube_eq_univ {r : ℝ} (hr : 0 < r) :
    (⋃ p : (Fin d → ℤ) × (Fin d → Fin (d + 1)), amalgamSubcube r p.1 p.2) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    let ⟨j, hj⟩ := Set.mem_iUnion.1
      (amalgamCube_subset_iUnion_amalgamSubcube hr _ (mem_amalgamCube_amalgamCubeIndex hr x))
    Set.mem_iUnion.2 ⟨(amalgamCubeIndex r x, j), hj⟩

end Cubes

section AmalgamNorms

section ENormBasic

variable {d : ℕ} {ε : Type*} [TopologicalSpace ε] [ENorm ε]

/-- The continuous Wiener amalgam `ℝ≥0∞`-seminorm:
`eContAmalgamNorm q p r f = ‖y ↦ ‖f χ_{B(y, r)}‖_q‖_{L^p(ℝ^d)}`. -/
noncomputable def eContAmalgamNorm (q p : ℝ≥0∞) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ε) : ℝ≥0∞ :=
  eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ eLpNorm f q (volume.restrict (Metric.ball y r)))
    p volume

/-- The discrete Wiener amalgam `ℝ≥0∞`-seminorm:
`eDiscAmalgamNorm q p r f = ‖k ↦ ‖f χ_{I_r(k)}‖_q‖_{ℓ^p(ℤ^d)}`. -/
noncomputable def eDiscAmalgamNorm (q p : ℝ≥0∞) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ε) : ℝ≥0∞ :=
  eLpNorm (fun k : Fin d → ℤ ↦ eLpNorm f q (volume.restrict (amalgamCube r k))) p Measure.count

theorem eContAmalgamNorm_def (q p : ℝ≥0∞) (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ε) :
    eContAmalgamNorm q p r f = eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦
      eLpNorm f q (volume.restrict (Metric.ball y r))) p volume := rfl

theorem eDiscAmalgamNorm_def (q p : ℝ≥0∞) (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscAmalgamNorm q p r f = eLpNorm (fun k : Fin d → ℤ ↦
      eLpNorm f q (volume.restrict (amalgamCube r k))) p Measure.count := rfl

theorem eContAmalgamNorm_congr_ae {q p : ℝ≥0∞} {r : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ε}
    (hfg : f =ᵐ[volume] g) : eContAmalgamNorm q p r f = eContAmalgamNorm q p r g := by
  simp only [eContAmalgamNorm]; congr 1; ext y; exact eLpNorm_congr_ae (ae_restrict_of_ae hfg)

theorem eDiscAmalgamNorm_congr_ae {q p : ℝ≥0∞} {r : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ε}
    (hfg : f =ᵐ[volume] g) : eDiscAmalgamNorm q p r f = eDiscAmalgamNorm q p r g := by
  simp only [eDiscAmalgamNorm]; congr 1; ext k; exact eLpNorm_congr_ae (ae_restrict_of_ae hfg)

@[simp] theorem eContAmalgamNorm_aeeqFun {q p : ℝ≥0∞} {r : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ε) (hf : AEStronglyMeasurable f volume) :
    eContAmalgamNorm q p r (AEEqFun.mk f hf) = eContAmalgamNorm q p r f :=
  eContAmalgamNorm_congr_ae (AEEqFun.coeFn_mk f hf)

@[simp] theorem eDiscAmalgamNorm_aeeqFun {q p : ℝ≥0∞} {r : ℝ}
    (f : EuclideanSpace ℝ (Fin d) → ε) (hf : AEStronglyMeasurable f volume) :
    eDiscAmalgamNorm q p r (AEEqFun.mk f hf) = eDiscAmalgamNorm q p r f :=
  eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_mk f hf)

end ENormBasic

section ContinuousENorm

variable {d : ℕ} {ε ε' : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [TopologicalSpace ε'] [ENorm ε']

/-- For every a.e. strongly measurable `f` and `q ∈ [0, ∞]`, `y ↦ ‖f χ_{B(y, r)}‖_q` is
lower semicontinuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem lowerSemicontinuous_eLpNorm_restrict_ball {q : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} (hf : AEStronglyMeasurable f volume) :
    LowerSemicontinuous
      (fun y : EuclideanSpace ℝ (Fin d) ↦ eLpNorm f q (volume.restrict (Metric.ball y r))) := by
  rcases le_or_gt r 0 with hr | hr
  · simp_rw [Metric.ball_eq_empty.mpr hr, Measure.restrict_empty, eLpNorm_measure_zero]
    exact lowerSemicontinuous_const
  rcases eq_or_ne q 0 with rfl | hq0
  · simp_rw [eLpNorm_exponent_zero hf.restrict]; exact lowerSemicontinuous_const
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [lowerSemicontinuous_iff]; intro y₀; rw [lowerSemicontinuousAt_iff]; intro c hc
    obtain ⟨c', hc', hcc'⟩ := exists_between hc
    rw [eLpNorm_exponent_top hf.restrict, eLpNormEssSup_eq_essSup_eNorm, essSup_eq_sInf] at hcc'
    have hpos : volume.restrict (Metric.ball y₀ r) {x | c' < ‖f x‖ₑ} ≠ 0 :=
      fun hzero ↦ hcc'.not_ge (sInf_le hzero)
    rw [Measure.restrict_apply' measurableSet_ball] at hpos
    have hunion : Metric.ball y₀ r = ⋃ n : ℕ, Metric.ball y₀ (r - ((n : ℝ) + 1)⁻¹) := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_)
        (Set.iUnion_subset fun _ ↦ Metric.ball_subset_ball (sub_le_self r (by positivity)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (Metric.mem_ball.mp hx))
      exact Set.mem_iUnion.2 ⟨n, Metric.mem_ball.mpr (by rw [one_div] at hn; linarith)⟩
    have hmono : Monotone (fun n : ℕ ↦
        {x | c' < ‖f x‖ₑ} ∩ Metric.ball y₀ (r - ((n : ℝ) + 1)⁻¹)) := fun _ _ hmn ↦
      Set.inter_subset_inter_right _ (Metric.ball_subset_ball (sub_le_sub_left (by gcongr) r))
    rw [hunion, Set.inter_iUnion, hmono.measure_iUnion] at hpos
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        volume ({x | c' < ‖f x‖ₑ} ∩ Metric.ball y₀ (r - ((n : ℝ) + 1)⁻¹)) ≠ 0 := by
      by_contra hall; push Not at hall; exact hpos (by simp [hall])
    refine Filter.eventually_iff_exists_mem.2 ⟨Metric.ball y₀ ((n : ℝ) + 1)⁻¹,
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)), fun y hy ↦ ?_⟩
    have hsub : Metric.ball y₀ (r - ((n : ℝ) + 1)⁻¹) ⊆ Metric.ball y r := fun x hx ↦ by
      rw [Metric.mem_ball] at hx hy ⊢
      linarith [dist_triangle x y₀ y, dist_comm y y₀]
    have hpos_y : volume.restrict (Metric.ball y r) {x | c' < ‖f x‖ₑ} ≠ 0 := by
      rw [Measure.restrict_apply' measurableSet_ball]
      exact fun hz ↦ hn (measure_mono_null (Set.inter_subset_inter_right _ hsub) hz)
    refine hc'.trans ?_; rw [eLpNorm_exponent_top hf.restrict, eLpNormEssSup_eq_essSup_eNorm]
    by_contra hle; push Not at hle
    exact hpos_y (measure_mono_null (fun _ hx ↦ hle.trans_lt hx)
      (meas_essSup_lt (hf := ⟨∞, .of_forall fun _ ↦ le_top⟩)))
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ eLpNorm f q (volume.restrict (Metric.ball y r))) =
        (fun t : ℝ≥0∞ ↦ t ^ (1 / q.toReal)) ∘ (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∫⁻ x, (Metric.ball y r).indicator (fun x ↦ ‖f x‖ₑ ^ q.toReal) x ∂volume) from
      funext fun y ↦ by rw [Function.comp_apply,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf.restrict,
        lintegral_indicator measurableSet_ball]]
    refine (ENNReal.continuous_rpow_const).comp_lowerSemicontinuous ?_
      (fun _ _ hab ↦ ENNReal.rpow_le_rpow hab (by positivity))
    rw [lowerSemicontinuous_iff_le_liminf]; intro y₀
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ q.toReal
    refine le_trans (lintegral_mono fun x ↦ ?_)
      (lintegral_liminf_le' fun y ↦ (hf.eNorm.pow_const q.toReal).indicator measurableSet_ball)
    by_cases hx : x ∈ Metric.ball y₀ r
    · have hev : ∀ᶠ y in 𝓝 y₀, y ∈ Metric.ball x r :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_comm] using hx)
      rw [Set.indicator_of_mem hx]
      exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun y hy ↦ by
        rw [Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_comm] using hy)])
    · rw [Set.indicator_of_notMem hx]; exact bot_le

@[fun_prop] theorem measurable_eLpNorm_restrict_ball {q : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} (hf : AEStronglyMeasurable f volume) :
    Measurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ eLpNorm f q (volume.restrict (Metric.ball y r))) :=
  (lowerSemicontinuous_eLpNorm_restrict_ball hf).measurable

theorem eContAmalgamNorm_exponent_top_eq_iSup {q : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} (hf : AEStronglyMeasurable f volume) :
    eContAmalgamNorm q ∞ r f =
      ⨆ y : EuclideanSpace ℝ (Fin d), eLpNorm f q (volume.restrict (Metric.ball y r)) := by
  have hm := measurable_eLpNorm_restrict_ball (q := q) (r := r) hf
  rw [eContAmalgamNorm_def, eLpNorm_exponent_top hm.aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm]; simp only [eNorm_eq_self]
  have hsupp : (volume : Measure (EuclideanSpace ℝ (Fin d))).support ∈ ae volume := by
    rw [Measure.support_eq_univ]; exact Filter.univ_mem
  rw [TauCeti.essSup_eq_iSup_support _ (lowerSemicontinuous_eLpNorm_restrict_ball hf) hsupp,
    Measure.support_eq_univ]; simp

theorem eContAmalgamNorm_mono_enorm_ae {q p : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eContAmalgamNorm q p r f ≤ eContAmalgamNorm q p r g :=
  eLpNorm_mono_eNorm (measurable_eLpNorm_restrict_ball hf).aestronglyMeasurable fun y ↦ by
    simpa only [eNorm_eq_self] using eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)

theorem eContAmalgamNorm_mono_enorm {q p : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eContAmalgamNorm q p r f ≤ eContAmalgamNorm q p r g :=
  eContAmalgamNorm_mono_enorm_ae hf (ae_of_all volume h)

theorem eDiscAmalgamNorm_mono_enorm_ae {q p : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eDiscAmalgamNorm q p r f ≤ eDiscAmalgamNorm q p r g :=
  eLpNorm_mono_eNorm (.of_discrete) fun k ↦ by
    simpa only [eNorm_eq_self] using eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)

theorem eDiscAmalgamNorm_mono_enorm {q p : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ε} {g : EuclideanSpace ℝ (Fin d) → ε'}
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eDiscAmalgamNorm q p r f ≤ eDiscAmalgamNorm q p r g :=
  eDiscAmalgamNorm_mono_enorm_ae hf (ae_of_all volume h)

@[simp] theorem eContAmalgamNorm_enorm {q p : ℝ≥0∞} {r : ℝ} (f : EuclideanSpace ℝ (Fin d) → ε)
    (hf : AEStronglyMeasurable f volume) :
    eContAmalgamNorm q p r (fun x ↦ ‖f x‖ₑ) = eContAmalgamNorm q p r f := by
  simp only [eContAmalgamNorm]; congr 1; ext y; exact eLpNorm_eNorm f hf.restrict

@[simp] theorem eDiscAmalgamNorm_enorm {q p : ℝ≥0∞} {r : ℝ} (f : EuclideanSpace ℝ (Fin d) → ε)
    (hf : AEStronglyMeasurable f volume) :
    eDiscAmalgamNorm q p r (fun x ↦ ‖f x‖ₑ) = eDiscAmalgamNorm q p r f := by
  simp only [eDiscAmalgamNorm]; congr 1; ext k; exact eLpNorm_eNorm f hf.restrict

end ContinuousENorm

section ENNRealScaleAndMeas

variable {d : ℕ}

theorem eContAmalgamNorm_const_mul_ennreal {q p : ℝ≥0∞} {r : ℝ} (c : ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEStronglyMeasurable f volume) :
    eContAmalgamNorm q p r (fun x ↦ c * f x) = c * eContAmalgamNorm q p r f := by
  simp only [eContAmalgamNorm, fun y ↦ eLpNorm_const_mul_ennreal (c := c) (p := q) hf.restrict]
  exact eLpNorm_const_mul_ennreal (measurable_eLpNorm_restrict_ball hf).aestronglyMeasurable

theorem eContAmalgamNorm_const_mul_ennreal_of_pos {q p : ℝ≥0∞} {r : ℝ}
    (hq : 0 < q) (hp : 0 < p) (c : ℝ≥0∞) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    eContAmalgamNorm q p r (fun x ↦ c * f x) = c * eContAmalgamNorm q p r f := by
  simp only [eContAmalgamNorm, fun y ↦ eLpNorm_const_mul_ennreal_of_pos (c := c) (f := f) hq]
  exact eLpNorm_const_mul_ennreal_of_pos hp

theorem eDiscAmalgamNorm_const_mul_ennreal {q p : ℝ≥0∞} {r : ℝ} (c : ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : AEStronglyMeasurable f volume) :
    eDiscAmalgamNorm q p r (fun x ↦ c * f x) = c * eDiscAmalgamNorm q p r f := by
  simp only [eDiscAmalgamNorm, fun k ↦ eLpNorm_const_mul_ennreal (c := c) (p := q) hf.restrict]
  exact eLpNorm_const_mul_ennreal .of_discrete

theorem eDiscAmalgamNorm_const_mul_ennreal_of_pos {q p : ℝ≥0∞} {r : ℝ}
    (hq : 0 < q) (hp : 0 < p) (c : ℝ≥0∞) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    eDiscAmalgamNorm q p r (fun x ↦ c * f x) = c * eDiscAmalgamNorm q p r f := by
  simp only [eDiscAmalgamNorm, fun k ↦ eLpNorm_const_mul_ennreal_of_pos (c := c) (f := f) hq]
  exact eLpNorm_const_mul_ennreal_of_pos hp

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]

theorem eDiscAmalgamNorm_eq_top_of_not_aestronglyMeasurable {q p : ℝ≥0∞} {r : ℝ}
    (hp : p ≠ 0) (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : ¬ AEStronglyMeasurable f volume) : eDiscAmalgamNorm q p r f = ∞ := by
  have hex : ∃ k : Fin d → ℤ, ¬ AEStronglyMeasurable f (volume.restrict (amalgamCube r k)) := by
    by_contra hall; push Not at hall; apply hf
    rw [← Measure.restrict_univ (μ := volume), ← iUnion_amalgamCube_eq_univ hr]
    exact AEStronglyMeasurable.iUnion hall
  obtain ⟨k₀, hk₀⟩ := hex
  have hle := eNorm_le_eLpNorm_count
    (fun m : Fin d → ℤ ↦ eLpNorm f q (volume.restrict (amalgamCube r m))) k₀ hp
  rw [eNorm_eq_self, eLpNorm_of_not_aestronglyMeasurable hk₀] at hle; exact top_le_iff.mp hle

theorem eContAmalgamNorm_eq_top_of_not_aestronglyMeasurable {q p : ℝ≥0∞} {r : ℝ}
    (hp : p ≠ 0) (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : ¬ AEStronglyMeasurable f volume) : eContAmalgamNorm q p r f = ∞ := by
  have hex : ∃ p₀ : (Fin d → ℤ) × (Fin d → Fin (d + 1)),
      ¬ AEStronglyMeasurable f (volume.restrict (amalgamSubcube r p₀.1 p₀.2)) := by
    by_contra hall; push Not at hall; apply hf
    rw [← Measure.restrict_univ (μ := volume), ← iUnion_amalgamSubcube_eq_univ hr]
    exact AEStronglyMeasurable.iUnion hall
  obtain ⟨⟨k₀, j₀⟩, hkj⟩ := hex
  let S := amalgamSubcube r k₀ j₀
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y ↦ eLpNorm f q (volume.restrict (Metric.ball y r))
  by_cases hG : AEStronglyMeasurable G volume
  · have hG_inf : ∀ y ∈ S, G y = ∞ := fun y hy ↦ eLpNorm_of_not_aestronglyMeasurable fun hm ↦
      hkj (hm.mono_measure (Measure.restrict_mono (amalgamSubcube_subset_ball hr hy) le_rfl))
    have hS_pos : 0 < volume S := (volume_amalgamSubcube hr.le k₀ j₀).symm ▸
      ENNReal.ofReal_pos.mpr (pow_pos (div_pos hr (by positivity)) d)
    have hS_ne0 : volume.restrict S ≠ 0 :=
      fun h0 ↦ hS_pos.ne' (by rw [← Measure.restrict_apply_univ, h0]; rfl)
    have hle := (eLpNorm_congr_ae ((ae_restrict_mem (μ := volume)
        (measurableSet_amalgamSubcube r k₀ j₀)).mono fun y hy ↦ (hG_inf y hy).symm)).trans_le
      (eLpNorm_mono_measure G (p := p) Measure.restrict_le_self)
    rw [eLpNorm_const (∞ : ℝ≥0∞) hp hS_ne0] at hle
    have hpow_ne0 : (volume.restrict S Set.univ) ^ (1 / p.toReal) ≠ 0 := by
      rw [Measure.restrict_apply_univ]
      rcases eq_or_ne p ∞ with rfl | _
      · simp
      · exact (ENNReal.rpow_pos hS_pos ((volume_amalgamSubcube hr.le k₀ j₀).symm ▸
          ENNReal.ofReal_ne_top)).ne'
    rw [eNorm_eq_self, ENNReal.top_mul hpow_ne0] at hle; exact top_le_iff.mp hle
  · exact eLpNorm_of_not_aestronglyMeasurable hG

theorem aestronglyMeasurable_of_eDiscAmalgamNorm_lt_top {q p : ℝ≥0∞} {r : ℝ}
    (hp : p ≠ 0) (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : eDiscAmalgamNorm q p r f < ∞) : AEStronglyMeasurable f volume := by
  by_contra hnot; exact hf.ne (eDiscAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp hr hnot)

theorem aestronglyMeasurable_of_eContAmalgamNorm_lt_top {q p : ℝ≥0∞} {r : ℝ}
    (hp : p ≠ 0) (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : eContAmalgamNorm q p r f < ∞) : AEStronglyMeasurable f volume := by
  by_contra hnot; exact hf.ne (eContAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp hr hnot)

end ENNRealScaleAndMeas

section ESeminormedAddMonoid

variable {d : ℕ} {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

@[to_fun (attr := simp) eContAmalgamNorm_fun_zero]
theorem eContAmalgamNorm_zero {q p : ℝ≥0∞} {r : ℝ} :
    eContAmalgamNorm q p r (0 : EuclideanSpace ℝ (Fin d) → ε) = 0 := by simp [eContAmalgamNorm]

@[to_fun (attr := simp) eDiscAmalgamNorm_fun_zero]
theorem eDiscAmalgamNorm_zero {q p : ℝ≥0∞} {r : ℝ} :
    eDiscAmalgamNorm q p r (0 : EuclideanSpace ℝ (Fin d) → ε) = 0 := by simp [eDiscAmalgamNorm]

variable [ContinuousAdd ε]

theorem eContAmalgamNorm_add_le [TopologicalSpace.PseudoMetrizableSpace ε]
    {q p : ℝ≥0∞} {r : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) (f g : EuclideanSpace ℝ (Fin d) → ε) :
    eContAmalgamNorm q p r (f + g) ≤ eContAmalgamNorm q p r f + eContAmalgamNorm q p r g := by
  rcases le_or_gt r 0 with hr | hr
  · have hzero : ∀ h : EuclideanSpace ℝ (Fin d) → ε, eContAmalgamNorm q p r h = 0 := fun h ↦ by
      simp [eContAmalgamNorm, Metric.ball_eq_empty.mpr hr]
    simp [hzero]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    by_cases hf : AEStronglyMeasurable f volume
    · by_cases hg : AEStronglyMeasurable g volume
      · have hfg : AEStronglyMeasurable
            (fun y ↦ eLpNorm (f + g) q (volume.restrict (Metric.ball y r))) volume :=
          (measurable_eLpNorm_restrict_ball (hf.add hg)).aestronglyMeasurable
        refine (eLpNorm_mono_eNorm hfg fun y ↦ ?_).trans (eLpNorm_add_le hp)
        simpa only [eNorm_eq_self, Pi.add_apply] using
          eLpNorm_add_le (f := f) (g := g) (μ := volume.restrict (Metric.ball y r)) hq
      · rw [eContAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp0 hr hg, _root_.add_top]
        exact le_top
    · rw [eContAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp0 hr hf, _root_.top_add]
      exact le_top

theorem eContAmalgamNorm_add_le'_of_aestronglyMeasurable (q p : ℝ≥0∞) {r : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → ε}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eContAmalgamNorm q p r (f + g) ≤ ENNReal.LpAddConst q * ENNReal.LpAddConst p *
      (eContAmalgamNorm q p r f + eContAmalgamNorm q p r g) := by
  have hmf := measurable_eLpNorm_restrict_ball (q := q) (r := r) hf
  have hmg := measurable_eLpNorm_restrict_ball (q := q) (r := r) hg
  calc eContAmalgamNorm q p r (f + g)
      ≤ eLpNorm (fun y ↦ ENNReal.LpAddConst q *
          (eLpNorm f q (volume.restrict (Metric.ball y r)) +
            eLpNorm g q (volume.restrict (Metric.ball y r)))) p volume :=
        eLpNorm_mono_eNorm
          (measurable_eLpNorm_restrict_ball (q := q) (r := r) (hf.add hg)).aestronglyMeasurable
          fun y ↦ by simpa only [eNorm_eq_self] using eLpNorm_add_le' (f := f) (g := g) q
    _ = q.LpAddConst * eLpNorm (fun y ↦ eLpNorm f q (volume.restrict (Metric.ball y r)) +
          eLpNorm g q (volume.restrict (Metric.ball y r))) p volume :=
        eLpNorm_const_mul_ennreal (hmf.add hmg).aestronglyMeasurable
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact eLpNorm_add_le' p

theorem eDiscAmalgamNorm_add_le {q p : ℝ≥0∞} {r : ℝ}
    (hq : 1 ≤ q) (hp : 1 ≤ p) (f g : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscAmalgamNorm q p r (f + g) ≤ eDiscAmalgamNorm q p r f + eDiscAmalgamNorm q p r g := by
  refine (eLpNorm_mono_eNorm (.of_discrete) fun k ↦ ?_).trans (eLpNorm_add_le hp)
  simpa only [eNorm_eq_self, Pi.add_apply] using
    eLpNorm_add_le (f := f) (g := g) (μ := volume.restrict (amalgamCube r k)) hq

theorem eDiscAmalgamNorm_add_le' (q p : ℝ≥0∞) {r : ℝ} (f g : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscAmalgamNorm q p r (f + g) ≤ ENNReal.LpAddConst q * ENNReal.LpAddConst p *
      (eDiscAmalgamNorm q p r f + eDiscAmalgamNorm q p r g) := by
  calc eDiscAmalgamNorm q p r (f + g)
      ≤ eLpNorm (fun k ↦ ENNReal.LpAddConst q *
          (eLpNorm f q (volume.restrict (amalgamCube r k)) +
            eLpNorm g q (volume.restrict (amalgamCube r k)))) p Measure.count :=
        eLpNorm_mono_eNorm (.of_discrete) fun k ↦ by
          simpa only [eNorm_eq_self] using eLpNorm_add_le' (f := f) (g := g) q
    _ = q.LpAddConst * eLpNorm (fun k ↦ eLpNorm f q (volume.restrict (amalgamCube r k)) +
          eLpNorm g q (volume.restrict (amalgamCube r k))) p Measure.count :=
        eLpNorm_const_mul_ennreal .of_discrete
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact eLpNorm_add_le' p

end ESeminormedAddMonoid

section ENormedAddMonoid

variable {d : ℕ} {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]

theorem eDiscAmalgamNorm_eq_zero_iff {q p : ℝ≥0∞} {r : ℝ} (hq : q ≠ 0) (hp : p ≠ 0) (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ε} : eDiscAmalgamNorm q p r f = 0 ↔ f =ᵐ[volume] 0 := by
  constructor
  · intro h0; rw [eDiscAmalgamNorm_def] at h0; change ∀ᵐ x ∂volume, f x = 0
    rw [← Measure.restrict_univ (μ := volume), ← iUnion_amalgamCube_eq_univ hr,
      ae_restrict_iUnion_iff]
    intro k
    have hle := eNorm_le_eLpNorm_count
      (fun m ↦ eLpNorm f q (volume.restrict (amalgamCube r m))) k hp
    rw [eNorm_eq_self, h0] at hle
    exact (eLpNorm_eq_zero_iff hq).1 (le_antisymm hle zero_le)
  · intro h0; rw [eDiscAmalgamNorm_congr_ae h0, eDiscAmalgamNorm_zero]

theorem eContAmalgamNorm_eq_zero_iff [TopologicalSpace.PseudoMetrizableSpace ε]
    {q p : ℝ≥0∞} {r : ℝ} (hq : q ≠ 0) (hp : p ≠ 0) (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin d) → ε} : eContAmalgamNorm q p r f = 0 ↔ f =ᵐ[volume] 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [eContAmalgamNorm_congr_ae h0, eContAmalgamNorm_zero]⟩
  have hf := aestronglyMeasurable_of_eContAmalgamNorm_lt_top hp hr (h0 ▸ ENNReal.zero_lt_top)
  have hiSup0 : (⨆ y, eLpNorm f q (volume.restrict (Metric.ball y r))) = 0 := by
    have h_inf := eLpNorm_congr_ae (p := ∞) ((eLpNorm_eq_zero_iff hp).1 h0)
    rw [eLpNorm_zero] at h_inf
    have htop : eContAmalgamNorm q ∞ r f = 0 := by simpa [eContAmalgamNorm] using h_inf
    rwa [eContAmalgamNorm_exponent_top_eq_iSup hf] at htop
  change ∀ᵐ x ∂volume, f x = 0
  rw [← Measure.restrict_univ (μ := volume), ← iUnion_amalgamSubcube_eq_univ hr,
    ae_restrict_iUnion_iff]
  intro ⟨k, j⟩; obtain ⟨y, hy⟩ := nonempty_amalgamSubcube hr k j
  exact ae_restrict_of_ae_restrict_of_subset (amalgamSubcube_subset_ball hr hy)
    ((eLpNorm_eq_zero_iff hq).1 (le_antisymm (le_trans
      (le_iSup (fun y ↦ eLpNorm f q (volume.restrict (Metric.ball y r))) y) hiSup0.le) zero_le))

end ENormedAddMonoid

section NormedGroup
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F]

@[simp] theorem eContAmalgamNorm_neg {q p : ℝ≥0∞} {r : ℝ} (f : EuclideanSpace ℝ (Fin d) → F) :
    eContAmalgamNorm q p r (-f) = eContAmalgamNorm q p r f := by simp [eContAmalgamNorm]

@[simp] theorem eDiscAmalgamNorm_neg {q p : ℝ≥0∞} {r : ℝ} (f : EuclideanSpace ℝ (Fin d) → F) :
    eDiscAmalgamNorm q p r (-f) = eDiscAmalgamNorm q p r f := by simp [eDiscAmalgamNorm]

private lemma eLpNorm_const_mul_ennreal_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (p : ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) (G : α → ℝ≥0∞) :
    eLpNorm (fun y ↦ c * G y) p μ = c * eLpNorm G p μ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have heq : AEStronglyMeasurable (fun y ↦ c * G y) μ ↔ AEStronglyMeasurable G μ :=
      ⟨fun h ↦ (((ENNReal.isUnit_iff.mpr ⟨hc0, hc_top⟩).aemeasurable_const_smul_iff
          (α := α) (f := G)).1 h.aemeasurable).aestronglyMeasurable,
        fun h ↦ (h.aemeasurable.const_mul c).aestronglyMeasurable⟩
    by_cases hG : AEStronglyMeasurable G μ
    · simp [heq.2 hG, hG]
    · simp [eLpNorm_of_not_aestronglyMeasurable, hG, heq.not.2 hG, ENNReal.mul_top hc0]
  · exact eLpNorm_const_mul_ennreal_of_pos hp0.bot_lt

@[simp] theorem eContAmalgamNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] {q p : ℝ≥0∞} {r : ℝ} (c : 𝕜) (f : EuclideanSpace ℝ (Fin d) → F) :
    eContAmalgamNorm q p r (c • f) = ‖c‖ₑ * eContAmalgamNorm q p r f := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  simp only [eContAmalgamNorm, eLpNorm_const_smul]
  exact eLpNorm_const_mul_ennreal_eq p (by simpa using hc) eNorm_ne_top _

@[simp] theorem eDiscAmalgamNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] {q p : ℝ≥0∞} {r : ℝ} (c : 𝕜) (f : EuclideanSpace ℝ (Fin d) → F) :
    eDiscAmalgamNorm q p r (c • f) = ‖c‖ₑ * eDiscAmalgamNorm q p r f := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  simp only [eDiscAmalgamNorm, eLpNorm_const_smul]
  exact eLpNorm_const_mul_ennreal_eq p (by simpa using hc) eNorm_ne_top _

end NormedGroup

end AmalgamNorms

section EquivalenceAndEmbeddings

private lemma ofReal_rpow_nat_mul {r : ℝ} (hr : 0 < r) (d : ℕ) {e : ℝ} (he : 0 ≤ e) :
    ENNReal.ofReal (r ^ d) ^ e = ENNReal.ofReal (r ^ ((d : ℝ) * e)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr.le d) he, ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le]

private lemma ofReal_rpow_neg_mul_rpow {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (r ^ a) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr,
    neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]

private lemma nat_add_one_pow_eq_ofReal (d n : ℕ) :
    ((d : ℝ≥0∞) + 1) ^ n = ENNReal.ofReal (((d : ℝ) + 1) ^ n) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

private lemma eLpNorm_comp_amalgamCubeIndex {d : ℕ} {p : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (c : (Fin d → ℤ) → ℝ≥0∞) :
    eLpNorm (fun y : EuclideanSpace ℝ (Fin d) ↦ c (amalgamCubeIndex r y)) p volume =
      ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eLpNorm c p Measure.count := by
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ c (amalgamCubeIndex r y)) :=
    (Measurable.of_discrete).comp (measurable_amalgamCubeIndex r)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [hm.aestronglyMeasurable, eLpNorm_exponent_zero .of_discrete]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable, eLpNorm_count_top,
      eLpNormEssSup_eq_essSup_eNorm]; simp only [eNorm_eq_self]
    refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun y ↦ le_iSup c _)) (iSup_le fun k ↦ ?_)
    have hk_ne : volume.restrict (amalgamCube r k) ≠ 0 := fun h0 ↦
      volume_amalgamCube_ne_zero hr k (by rw [← Measure.restrict_apply_univ, h0]; rfl)
    have hae : (fun y ↦ c (amalgamCubeIndex r y)) =ᵐ[volume.restrict (amalgamCube r k)]
        fun _ ↦ c k := (ae_restrict_mem (measurableSet_amalgamCube r k)).mono fun y hy ↦ by
      rw [(mem_amalgamCube_iff_eq_amalgamCubeIndex hr).1 hy]
    calc c k = essSup (fun _ ↦ c k) (volume.restrict (amalgamCube r k)) :=
          (essSup_const (c k) hk_ne).symm
      _ = essSup (fun y ↦ c (amalgamCubeIndex r y)) (volume.restrict (amalgamCube r k)) :=
          essSup_congr_ae hae.symm
      _ ≤ essSup (fun y ↦ c (amalgamCubeIndex r y)) volume :=
          essSup_mono_measure Measure.restrict_le_self.absolutelyContinuous
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm.aestronglyMeasurable,
      eLpNorm_count_eq_tsum hp0 hp_top]; simp only [eNorm_eq_self]
    have hlint : ∫⁻ y, c (amalgamCubeIndex r y) ^ p.toReal ∂volume =
        ENNReal.ofReal (r ^ d) * ∑' k, c k ^ p.toReal := calc
      ∫⁻ y, c (amalgamCubeIndex r y) ^ p.toReal ∂volume
          = ∫⁻ y in ⋃ k, amalgamCube r k, c (amalgamCubeIndex r y) ^ p.toReal ∂volume := by
            rw [iUnion_amalgamCube_eq_univ hr, Measure.restrict_univ]
      _ = ∑' k, ∫⁻ y in amalgamCube r k, c (amalgamCubeIndex r y) ^ p.toReal ∂volume :=
          lintegral_iUnion (measurableSet_amalgamCube r) (pairwiseDisjoint_amalgamCube hr) _
      _ = ∑' k, c k ^ p.toReal * ENNReal.ofReal (r ^ d) := tsum_congr fun k ↦ by
          rw [lintegral_congr_ae (f := fun y ↦ c (amalgamCubeIndex r y) ^ p.toReal)
              (g := fun _ ↦ c k ^ p.toReal) ((ae_restrict_mem (measurableSet_amalgamCube r k)).mono
                fun y hy ↦ by rw [(mem_amalgamCube_iff_eq_amalgamCubeIndex hr).1 hy]),
            lintegral_const, Measure.restrict_apply_univ, volume_amalgamCube hr.le]
      _ = ENNReal.ofReal (r ^ d) * ∑' k, c k ^ p.toReal := by rw [ENNReal.tsum_mul_right, mul_comm]
    rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ofReal_rpow_nat_mul hr d (by positivity), ENNReal.toReal_inv, one_div]

private lemma eLpNorm_count_addRight {d : ℕ} (p : ℝ≥0∞) (δ : Fin d → ℤ) (c : (Fin d → ℤ) → ℝ≥0∞) :
    eLpNorm (fun k : Fin d → ℤ ↦ c (k + δ)) p Measure.count = eLpNorm c p Measure.count := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp [eLpNorm_exponent_zero .of_discrete]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [eLpNorm_count_top, eNorm_eq_self]; exact (Equiv.addRight δ).iSup_comp (g := c)
  · simp only [eLpNorm_count_eq_tsum hp0 hp_top, eNorm_eq_self]
    congr 1; exact (Equiv.addRight δ).tsum_eq (fun k ↦ c k ^ p.toReal)

/-- Upper comparison between continuous and discrete amalgam seminorms: for `1 ≤ q, p ≤ ∞` and
`r > 0`, `_r‖f‖_{q,p} ≤ 3 ^ d * r ^ (d / p) * _r\widetilde{‖f‖}_{q,p}`. -/
theorem eContAmalgamNorm_le_mul_eDiscAmalgamNorm {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hr : 0 < r)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eContAmalgamNorm q p r f ≤
      (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hf : AEStronglyMeasurable f volume
  · let shift : (Fin d → Fin 3) → (Fin d → ℤ) := fun j i ↦ (j i : ℤ) - 1
    have hcover : ∀ y : EuclideanSpace ℝ (Fin d),
        Metric.ball y r ⊆ ⋃ j : Fin d → Fin 3, amalgamCube r (amalgamCubeIndex r y + shift j) := by
      intro y x hx; let k := amalgamCubeIndex r x; let m := amalgamCubeIndex r y
      have hbounds : ∀ i : Fin d, m i - 1 ≤ k i ∧ k i ≤ m i + 1 := fun i ↦ by
        have hdist : |x i - y i| < r := by
          have hpi := PiLp.norm_apply_le (x - y) i
          rw [PiLp.sub_apply, Real.norm_eq_abs] at hpi
          exact hpi.trans_lt (Metric.mem_ball.1 hx)
        have hxc := mem_amalgamCube_amalgamCubeIndex hr x i
        have hyc := mem_amalgamCube_amalgamCubeIndex hr y i
        have hk1 : k i < m i + 2 := by exact_mod_cast (lt_of_mul_lt_mul_left (by
          linarith [(abs_lt.1 hdist).2, hxc.1, hyc.2, show r * ((m i : ℝ) + 1) + r =
            r * ((m i : ℝ) + 2) by ring]) hr.le : (k i : ℝ) < (m i : ℝ) + 2)
        have hm1 : m i < k i + 2 := by exact_mod_cast (lt_of_mul_lt_mul_left (by
          linarith [(abs_lt.1 hdist).1, hyc.1, hxc.2, show r * ((k i : ℝ) + 1) + r =
            r * ((k i : ℝ) + 2) by ring]) hr.le : (m i : ℝ) < (k i : ℝ) + 2)
        omega
      let j : Fin d → Fin 3 := fun i ↦ ⟨(k i - m i + 1).toNat, by have hb := hbounds i; omega⟩
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      rw [show m + shift j = k from by
        ext i; have hb := hbounds i; simp only [Pi.add_apply, shift, j]; omega]
      exact mem_amalgamCube_amalgamCubeIndex hr x
    let c : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ eLpNorm f q (volume.restrict (amalgamCube r k))
    calc eContAmalgamNorm q p r f
        ≤ eLpNorm (∑ j : Fin d → Fin 3, fun y ↦ c (amalgamCubeIndex r y + shift j)) p volume := by
          refine eLpNorm_mono_eNorm (measurable_eLpNorm_restrict_ball hf).aestronglyMeasurable
            fun y ↦ ?_
          simpa only [eNorm_eq_self, Finset.sum_apply] using
            eLpNorm_restrict_le_sum_of_subset_iUnion f hq (hcover y)
      _ ≤ ∑ j : Fin d → Fin 3, eLpNorm (fun y ↦ c (amalgamCubeIndex r y + shift j)) p volume :=
          eLpNorm_sum_le hp
      _ = ∑ _j : Fin d → Fin 3,
            ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [eLpNorm_comp_amalgamCubeIndex hr (fun k ↦ c (k + shift j)),
              eLpNorm_count_addRight p (shift j) c]; rfl
      _ = (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  · rw [eDiscAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp0 hr hf, ENNReal.mul_top
      (mul_ne_zero (pow_ne_zero d (by norm_num))
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne')]; exact le_top

private lemma eLpNorm_subcube_le {d : ℕ} {q p : ℝ≥0∞} {r : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : EuclideanSpace ℝ (Fin d) → ε}
    (hf : AEStronglyMeasurable f volume) (j : Fin d → Fin (d + 1)) :
    ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) *
        eLpNorm (fun k : Fin d → ℤ ↦ eLpNorm f q (volume.restrict (amalgamSubcube r k j)))
          p Measure.count ≤ ((d : ℝ≥0∞) + 1) ^ d * eContAmalgamNorm q p r f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ eLpNorm f q (volume.restrict (Metric.ball y r))
  set c : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ eLpNorm f q (volume.restrict (amalgamSubcube r k j))
  have hG_meas : Measurable G := measurable_eLpNorm_restrict_ball hf
  have hkc : ∀ k y, y ∈ amalgamSubcube r k j → c k ≤ G y := fun k y hy ↦
    eLpNorm_mono_measure f (Measure.restrict_mono (amalgamSubcube_subset_ball hr hy) le_rfl)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, eLpNorm_count_top, eNorm_eq_self]
    have hsup : ⨆ k : Fin d → ℤ, c k ≤ eContAmalgamNorm q ∞ r f := iSup_le fun k ↦ by
      have hSk_ne : volume.restrict (amalgamSubcube r k j) ≠ 0 := fun h0 ↦ by
        have hv : volume (amalgamSubcube r k j) = 0 := by
          rw [← Measure.restrict_apply_univ, h0]; rfl
        rw [volume_amalgamSubcube hr.le] at hv
        exact (ENNReal.ofReal_pos.mpr (pow_pos (div_pos hr (by positivity)) d)).ne' hv
      calc c k = essSup (fun _ ↦ c k) (volume.restrict (amalgamSubcube r k j)) :=
            (essSup_const (c k) hSk_ne).symm
        _ ≤ essSup G (volume.restrict (amalgamSubcube r k j)) :=
            essSup_mono_ae ((ae_restrict_mem (measurableSet_amalgamSubcube r k j)).mono (hkc k))
        _ ≤ essSup G volume := essSup_mono_measure Measure.restrict_le_self.absolutelyContinuous
        _ = eContAmalgamNorm q ∞ r f := by
            rw [eContAmalgamNorm_def, eLpNorm_exponent_top hG_meas.aestronglyMeasurable,
              eLpNormEssSup_eq_essSup_eNorm]; simp [eNorm_eq_self]
    have h1pow : (1 : ℝ≥0∞) ≤ ((d : ℝ≥0∞) + 1) ^ d := one_le_pow_of_one_le' le_add_self d
    calc ⨆ k, c k ≤ 1 * eContAmalgamNorm q ∞ r f := by simpa using hsup
      _ ≤ ((d : ℝ≥0∞) + 1) ^ d * eContAmalgamNorm q ∞ r f := by gcongr
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hp_one : 1 ≤ p.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hp_top, ENNReal.ofReal_one]; exact hp
    have hint : ENNReal.ofReal ((r / ((d : ℝ) + 1)) ^ d) * ∑' k : Fin d → ℤ, c k ^ p.toReal ≤
        ∫⁻ y, G y ^ p.toReal ∂volume := calc
      ENNReal.ofReal ((r / ((d : ℝ) + 1)) ^ d) * ∑' k, c k ^ p.toReal
          = ∑' k, c k ^ p.toReal * volume (amalgamSubcube r k j) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun k ↦ by rw [volume_amalgamSubcube hr.le, mul_comm]
      _ = ∑' k, ∫⁻ _y in amalgamSubcube r k j, c k ^ p.toReal ∂volume :=
          tsum_congr fun k ↦ by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∑' k, ∫⁻ y in amalgamSubcube r k j, G y ^ p.toReal ∂volume :=
          tsum_le_tsum fun k ↦ setLIntegral_mono_ae' (measurableSet_amalgamSubcube r k j)
            (.of_forall fun y hy ↦ ENNReal.rpow_le_rpow (hkc k y hy) hp_pos.le)
      _ = ∫⁻ y in ⋃ k, amalgamSubcube r k j, G y ^ p.toReal ∂volume :=
          (lintegral_iUnion (fun k ↦ measurableSet_amalgamSubcube r k j)
            (pairwiseDisjoint_amalgamSubcube hr j) _).symm
      _ ≤ ∫⁻ y, G y ^ p.toReal ∂volume := setLIntegral_le_lintegral _ _
    have hrpow := ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hp_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      show (∫⁻ y, G y ^ p.toReal ∂volume) ^ (1 / p.toReal) = eContAmalgamNorm q p r f from by
        rw [eContAmalgamNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          hG_meas.aestronglyMeasurable]; simp [eNorm_eq_self],
      show (∑' k, c k ^ p.toReal) ^ (1 / p.toReal) = eLpNorm c p Measure.count from by
        rw [eLpNorm_count_eq_tsum hp0 hp_top]; simp [eNorm_eq_self]] at hrpow
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd1_top : ((d : ℝ≥0∞) + 1) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top d, ENNReal.one_ne_top⟩
    have hvol : ENNReal.ofReal ((r / ((d : ℝ) + 1)) ^ d) ^ (1 / p.toReal) =
        ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) / ((d : ℝ≥0∞) + 1) ^ ((d : ℝ) * (p⁻¹).toReal) := by
      rw [ofReal_rpow_nat_mul (div_pos hr hd1_pos) d (by positivity),
        Real.div_rpow hr.le hd1_pos.le,
        ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd1_pos _), ENNReal.toReal_inv, one_div]
      congr 1; rw [show ((d : ℝ≥0∞) + 1) = ENNReal.ofReal ((d : ℝ) + 1) by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one], ENNReal.ofReal_rpow_of_nonneg hd1_pos.le (by positivity)]
    rw [hvol, div_eq_mul_inv, mul_assoc, mul_comm (_ ^ _)⁻¹, ← mul_assoc, ← div_eq_mul_inv] at hrpow
    have hmul := (ENNReal.div_le_iff (ENNReal.rpow_pos (by positivity) hd1_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hd1_top)).1 hrpow
    have hexp : (d : ℝ) * (p⁻¹).toReal ≤ (d : ℝ) := by
      have hinv : (p⁻¹).toReal ≤ 1 := by rw [ENNReal.toReal_inv]; exact inv_le_one_of_one_le₀ hp_one
      nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
    have hpow_le : ((d : ℝ≥0∞) + 1) ^ ((d : ℝ) * (p⁻¹).toReal) ≤ ((d : ℝ≥0∞) + 1) ^ d :=
      (ENNReal.rpow_le_rpow_of_exponent_le le_add_self hexp).trans_eq (ENNReal.rpow_natCast _ d)
    calc ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eLpNorm c p Measure.count
        ≤ eContAmalgamNorm q p r f * ((d : ℝ≥0∞) + 1) ^ ((d : ℝ) * (p⁻¹).toReal) := hmul
      _ ≤ eContAmalgamNorm q p r f * ((d : ℝ≥0∞) + 1) ^ d := by gcongr
      _ = ((d : ℝ≥0∞) + 1) ^ d * eContAmalgamNorm q p r f := mul_comm _ _

/-- Lower comparison between continuous and discrete amalgam seminorms: for `1 ≤ q, p ≤ ∞` and
`r > 0`, `r ^ (d / p) * _r\widetilde{‖f‖}_{q,p} ≤ (d + 1) ^ (2d) * _r‖f‖_{q,p}`. -/
theorem mul_eDiscAmalgamNorm_le_eContAmalgamNorm {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hr : 0 < r)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f ≤
      ((d : ℝ≥0∞) + 1) ^ (2 * d) * eContAmalgamNorm q p r f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hf : AEStronglyMeasurable f volume
  · have hdisc_sum : eDiscAmalgamNorm q p r f ≤ ∑ j : Fin d → Fin (d + 1),
        eLpNorm (fun k : Fin d → ℤ ↦ eLpNorm f q (volume.restrict (amalgamSubcube r k j)))
          p Measure.count := (eLpNorm_mono_eNorm .of_discrete fun k ↦ by
      simpa only [eNorm_eq_self, Finset.sum_apply] using eLpNorm_restrict_le_sum_of_subset_iUnion f
        hq (amalgamCube_subset_iUnion_amalgamSubcube hr k)).trans (eLpNorm_sum_le hp)
    calc ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f
        ≤ ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * ∑ j : Fin d → Fin (d + 1),
            eLpNorm (fun k ↦ eLpNorm f q (volume.restrict (amalgamSubcube r k j)))
              p Measure.count := by gcongr
      _ = ∑ j : Fin d → Fin (d + 1), ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) *
            eLpNorm (fun k ↦ eLpNorm f q (volume.restrict (amalgamSubcube r k j)))
              p Measure.count := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin d → Fin (d + 1), ((d : ℝ≥0∞) + 1) ^ d * eContAmalgamNorm q p r f :=
          Finset.sum_le_sum fun j _ ↦ eLpNorm_subcube_le hp hr hf j
      _ = ((d : ℝ≥0∞) + 1) ^ (2 * d) * eContAmalgamNorm q p r f := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, two_mul, pow_add, mul_assoc]
  · rw [eContAmalgamNorm_eq_top_of_not_aestronglyMeasurable hp0 hr hf,
      ENNReal.mul_top (pow_ne_zero _ (by simp))]; exact le_top

/-- Equivalence of continuous and discrete Wiener amalgam seminorms: for `1 ≤ q, p ≤ ∞`, there
exists `C > 0` (independent of `r > 0` and `f`) such that
`C⁻¹ r ^ (d / p) _r\widetilde{‖f‖}_{q,p} ≤ _r‖f‖_{q,p} ≤ C r ^ (d / p) _r\widetilde{‖f‖}_{q,p}`. -/
theorem eContAmalgamNorm_equiv_eDiscAmalgamNorm {d : ℕ} {q p : ℝ≥0∞}
    (hq : 1 ≤ q) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ {ε : Type*} [TopologicalSpace ε]
      [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
      (f : EuclideanSpace ℝ (Fin d) → ε),
      ENNReal.ofReal C⁻¹ * ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f ≤
          eContAmalgamNorm q p r f ∧
        eContAmalgamNorm q p r f ≤
          ENNReal.ofReal C * ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) *
            eDiscAmalgamNorm q p r f := by
  let C : ℝ := ((d : ℝ) + 1) ^ (2 * d)
  have hC_pos : 0 < C := pow_pos (by positivity) _
  refine ⟨C, hC_pos, fun {r} hr ε _ _ _ f ↦ ⟨?_, ?_⟩⟩
  · have hlower := mul_eDiscAmalgamNorm_le_eContAmalgamNorm hq hp hr f
    rw [nat_add_one_pow_eq_ofReal d (2 * d)] at hlower
    calc ENNReal.ofReal C⁻¹ * ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f
        ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * eContAmalgamNorm q p r f) := by
          rw [mul_assoc]; gcongr
      _ = eContAmalgamNorm q p r f := by
          rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hC_pos,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
  · have h3_le : (3 : ℝ≥0∞) ^ d ≤ ENNReal.ofReal C := by
      have hreal : (3 : ℝ) ^ d ≤ C := by
        rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [C]
        have h34 : (3 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith
        exact (pow_le_pow_left₀ (by norm_num) h34 d).trans_eq (by simp [C, pow_mul])
      calc (3 : ℝ≥0∞) ^ d = ENNReal.ofReal ((3 : ℝ) ^ d) := by
            rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hreal
    exact (eContAmalgamNorm_le_mul_eDiscAmalgamNorm hq hp hr f).trans (by gcongr)

/-- Inner-exponent monotonicity of the discrete amalgam seminorm: for `0 < q₁ ≤ q₂ ≤ ∞` and
`r > 0`, `_r\widetilde{‖f‖}_{q₁, p} ≤ _r\widetilde{‖f‖}_{q₂, p} * r ^ (d * (1 / q₁ - 1 / q₂))`. -/
theorem eDiscAmalgamNorm_mono_exponent_left {d : ℕ} {q₁ q₂ p : ℝ≥0∞} {r : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hr : 0 < r)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscAmalgamNorm q₁ p r f ≤
      eDiscAmalgamNorm q₂ p r f * ENNReal.ofReal (r ^ (d * ((q₁⁻¹).toReal - (q₂⁻¹).toReal))) := by
  have hcube : ∀ k : Fin d → ℤ,
      eLpNorm f q₁ (volume.restrict (amalgamCube r k)) ≤
        eLpNorm f q₂ (volume.restrict (amalgamCube r k)) *
          ENNReal.ofReal (r ^ (d * ((q₁⁻¹).toReal - (q₂⁻¹).toReal))) := fun k ↦ by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f)
      (μ := volume.restrict (amalgamCube r k)) hq hq₁
    rw [Measure.restrict_apply_univ, volume_amalgamCube hr.le] at hle
    refine hle.trans_eq ?_
    congr 1; rw [one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
    exact ofReal_rpow_nat_mul hr d
      (sub_nonneg.2 (ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hq₁.ne') (ENNReal.inv_le_inv.2 hq)))
  calc eDiscAmalgamNorm q₁ p r f
      ≤ eLpNorm (fun k : Fin d → ℤ ↦
          ENNReal.ofReal (r ^ (d * ((q₁⁻¹).toReal - (q₂⁻¹).toReal))) *
            eLpNorm f q₂ (volume.restrict (amalgamCube r k))) p Measure.count := by
        refine eLpNorm_mono_eNorm .of_discrete fun k ↦ ?_
        simpa only [eNorm_eq_self, mul_comm] using hcube k
    _ = ENNReal.ofReal (r ^ (d * ((q₁⁻¹).toReal - (q₂⁻¹).toReal))) *
          eDiscAmalgamNorm q₂ p r f := eLpNorm_const_mul_ennreal .of_discrete
    _ = _ := mul_comm _ _

/-- Inner-exponent monotonicity for the continuous amalgam seminorm: for `1 ≤ q₁ ≤ q₂ ≤ ∞`,
`1 ≤ p ≤ ∞`, and `r > 0`,
`r ^ (-d/q₁ - d/p) * _r‖f‖_{q₁, p} ≲ r ^ (-d/q₂ - d/p) * _r‖f‖_{q₂, p}`. -/
theorem eContAmalgamNorm_mono_exponent_left {d : ℕ} {q₁ q₂ p : ℝ≥0∞} {r : ℝ}
    (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (hp : 1 ≤ p) (hr : 0 < r)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    ENNReal.ofReal (r ^ (d * (-(q₁⁻¹).toReal - (p⁻¹).toReal))) * eContAmalgamNorm q₁ p r f ≤
      (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) *
        (ENNReal.ofReal (r ^ (d * (-(q₂⁻¹).toReal - (p⁻¹).toReal))) *
          eContAmalgamNorm q₂ p r f) := by
  have h1 := eContAmalgamNorm_le_mul_eDiscAmalgamNorm hq₁ hp hr f
  have h2 := eDiscAmalgamNorm_mono_exponent_left (p := p) (zero_lt_one.trans_le hq₁) hq hr f
  have h3 := mul_eDiscAmalgamNorm_le_eContAmalgamNorm (hq₁.trans hq) hp hr f
  have hp : ENNReal.ofReal (r ^ (d * (-(q₁⁻¹).toReal - (p⁻¹).toReal))) *
      ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) *
      ENNReal.ofReal (r ^ (d * ((q₁⁻¹).toReal - (q₂⁻¹).toReal))) =
      ENNReal.ofReal (r ^ (d * (-(q₂⁻¹).toReal - (p⁻¹).toReal))) *
        ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← ENNReal.ofReal_mul (mul_nonneg
      (Real.rpow_pos_of_pos hr _).le (Real.rpow_pos_of_pos hr _).le),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]
    congr 1; rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  calc ENNReal.ofReal (r ^ (d * (-(q₁⁻¹).toReal - (p⁻¹).toReal))) * eContAmalgamNorm q₁ p r f
      ≤ ENNReal.ofReal (r ^ (d * (-(q₁⁻¹).toReal - (p⁻¹).toReal))) * ((3 : ℝ≥0∞) ^ d *
          ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q₁ p r f) := by gcongr
    _ ≤ ENNReal.ofReal (r ^ (d * (-(q₁⁻¹).toReal - (p⁻¹).toReal))) * ((3 : ℝ≥0∞) ^ d *
          ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * (eDiscAmalgamNorm q₂ p r f *
            ENNReal.ofReal (r ^ (d * ((q₁⁻¹).toReal - (q₂⁻¹).toReal))))) := by gcongr
    _ = (3 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r ^ (d * (-(q₂⁻¹).toReal - (p⁻¹).toReal))) *
          ENNReal.ofReal (r ^ (d * (p⁻¹).toReal))) * eDiscAmalgamNorm q₂ p r f := by
        rw [← hp]; ring
    _ = (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (r ^ (d * (-(q₂⁻¹).toReal - (p⁻¹).toReal))) *
          (ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q₂ p r f) := by ring
    _ ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (r ^ (d * (-(q₂⁻¹).toReal - (p⁻¹).toReal))) *
          (((d : ℝ≥0∞) + 1) ^ (2 * d) * eContAmalgamNorm q₂ p r f) := by gcongr
    _ = _ := by ring

/-- Monotonicity of `ℓ^p` seminorms with respect to the counting measure: for `0 < p₁ ≤ p₂ ≤ ∞`,
`‖g‖_{ℓ^{p₂}} ≤ ‖g‖_{ℓ^{p₁}}`. -/
theorem eLpNorm_count_antitone {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {p₁ p₂ : ℝ≥0∞} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] (g : α → ε) :
    eLpNorm g p₂ Measure.count ≤ eLpNorm g p₁ Measure.count := by
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · rw [eLpNorm_count_top]; exact iSup_le fun i ↦ eNorm_le_eLpNorm_count g i hp₁.ne'
  have hp₁_top : p₁ ≠ ∞ := (hp.trans_lt hp₂_top.lt_top).ne
  have hp₂0 : p₂ ≠ 0 := (hp₁.trans_le hp).ne'
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁.ne' hp₁_top
  have hp₂_pos : 0 < p₂.toReal := ENNReal.toReal_pos hp₂0 hp₂_top
  set S : ℝ≥0∞ := eLpNorm g p₁ Measure.count
  rcases eq_or_ne S ∞ with hS_top | hS_top; · simp [S, hS_top]
  rcases eq_or_ne S 0 with hS0 | hS0
  · have h0 : ∀ i : α, ‖g i‖ₑ = 0 := fun i ↦ by
      have := eNorm_le_eLpNorm_count g i hp₁.ne'
      rw [show eLpNorm g p₁ Measure.count = S from rfl, hS0] at this; exact le_antisymm this zero_le
    rw [eLpNorm_count_eq_tsum hp₂0 hp₂_top]; simp [h0, hp₂_pos]
  have hS1_sum : ∑' i : α, (‖g i‖ₑ / S) ^ p₁.toReal = 1 := by
    have hpow1 : ∑' i : α, ‖g i‖ₑ ^ p₁.toReal = S ^ p₁.toReal := by
      have := congrArg (· ^ p₁.toReal) (eLpNorm_count_eq_tsum hp₁.ne' hp₁_top g)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₁_pos.ne', ENNReal.rpow_one, eq_comm] at this
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp₁_pos.le, div_eq_mul_inv, ENNReal.tsum_mul_right,
      hpow1, ← div_eq_mul_inv]
    exact ENNReal.div_self (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hS_top).ne'
      (ENNReal.rpow_lt_top_of_nonneg hp₁_pos.le hS_top).ne
  have hsum2 : ∑' i : α, (‖g i‖ₑ / S) ^ p₂.toReal ≤ 1 := (tsum_le_tsum fun i ↦
    ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.div_le_of_le_mul (by
      simpa using eNorm_le_eLpNorm_count g i hp₁.ne')) (ENNReal.toReal_mono hp₂_top hp)).trans_eq
    hS1_sum
  have hpow2 : ∑' i : α, ‖g i‖ₑ ^ p₂.toReal ≤ S ^ p₂.toReal := by
    have hS2_top : S ^ p₂.toReal ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hp₂_pos.le hS_top).ne
    calc ∑' i : α, ‖g i‖ₑ ^ p₂.toReal
        = (∑' i : α, (‖g i‖ₑ / S) ^ p₂.toReal) * S ^ p₂.toReal := by
          simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp₂_pos.le, div_eq_mul_inv,
            ENNReal.tsum_mul_right, mul_assoc, ENNReal.inv_mul_cancel
              (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hS_top).ne' hS2_top, mul_one]
      _ ≤ 1 * S ^ p₂.toReal := by gcongr
      _ = S ^ p₂.toReal := one_mul _
  rw [eLpNorm_count_eq_tsum hp₂0 hp₂_top]
  calc (∑' i : α, ‖g i‖ₑ ^ p₂.toReal) ^ (1 / p₂.toReal) ≤ (S ^ p₂.toReal) ^ (1 / p₂.toReal) :=
        ENNReal.rpow_le_rpow hpow2 (one_div_nonneg.mpr hp₂_pos.le)
    _ = S := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₂_pos.ne', ENNReal.rpow_one]

/-- Sharp outer-exponent monotonicity of the discrete amalgam seminorm: for `0 < p₁ ≤ p₂ ≤ ∞`,
`_r\widetilde{‖f‖}_{q, p₂} ≤ _r\widetilde{‖f‖}_{q, p₁}`. -/
theorem eDiscAmalgamNorm_antitone_exponent_right {d : ℕ} {q p₁ p₂ : ℝ≥0∞} {r : ℝ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscAmalgamNorm q p₂ r f ≤ eDiscAmalgamNorm q p₁ r f := eLpNorm_count_antitone hp₁ hp _

/-- Outer-exponent monotonicity of the discrete amalgam seminorm with factor `2 ^ d`: for
`0 < p₁ ≤ p₂ ≤ ∞`, `_r\widetilde{‖f‖}_{q, p₂} ≤ 2 ^ d * _r\widetilde{‖f‖}_{q, p₁}`. -/
theorem eDiscAmalgamNorm_le_two_pow_mul_of_le {d : ℕ} {q p₁ p₂ : ℝ≥0∞} {r : ℝ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    eDiscAmalgamNorm q p₂ r f ≤ (2 : ℝ≥0∞) ^ d * eDiscAmalgamNorm q p₁ r f :=
  (eDiscAmalgamNorm_antitone_exponent_right hp₁ hp f).trans <|
    le_mul_of_one_le_left' (one_le_pow_of_one_le' (by norm_num) d)

/-- Outer-exponent monotonicity for the continuous amalgam seminorm: for `1 ≤ q ≤ ∞`,
`1 ≤ p₁ ≤ p₂ ≤ ∞`, and `r > 0`,
`r ^ (-d / p₂) * _r‖f‖_{q, p₂} ≲ r ^ (-d / p₁) * _r‖f‖_{q, p₁}`. -/
theorem eContAmalgamNorm_mono_exponent_right {d : ℕ} {q p₁ p₂ : ℝ≥0∞} {r : ℝ}
    (hq : 1 ≤ q) (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) (hr : 0 < r)
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    (f : EuclideanSpace ℝ (Fin d) → ε) :
    ENNReal.ofReal (r ^ (-(d * (p₂⁻¹).toReal))) * eContAmalgamNorm q p₂ r f ≤
      (3 : ℝ≥0∞) ^ d * ((d : ℝ≥0∞) + 1) ^ (2 * d) *
        (ENNReal.ofReal (r ^ (-(d * (p₁⁻¹).toReal))) * eContAmalgamNorm q p₁ r f) := by
  have h1 := eContAmalgamNorm_le_mul_eDiscAmalgamNorm hq (hp₁.trans hp) hr f
  have h2 := eDiscAmalgamNorm_antitone_exponent_right (q := q) (r := r)
    (zero_lt_one.trans_le hp₁) hp f
  have h3 := mul_eDiscAmalgamNorm_le_eContAmalgamNorm hq hp₁ hr f
  calc ENNReal.ofReal (r ^ (-(d * (p₂⁻¹).toReal))) * eContAmalgamNorm q p₂ r f
      ≤ ENNReal.ofReal (r ^ (-(d * (p₂⁻¹).toReal))) * ((3 : ℝ≥0∞) ^ d *
          ENNReal.ofReal (r ^ (d * (p₂⁻¹).toReal)) * eDiscAmalgamNorm q p₂ r f) := by gcongr
    _ = (3 : ℝ≥0∞) ^ d * (ENNReal.ofReal (r ^ (-(d * (p₂⁻¹).toReal))) *
          ENNReal.ofReal (r ^ (d * (p₂⁻¹).toReal))) * eDiscAmalgamNorm q p₂ r f := by ring
    _ ≤ (3 : ℝ≥0∞) ^ d * eDiscAmalgamNorm q p₁ r f := by
        rw [ofReal_rpow_neg_mul_rpow hr, mul_one]; gcongr
    _ = (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (r ^ (-(d * (p₁⁻¹).toReal))) *
          (ENNReal.ofReal (r ^ (d * (p₁⁻¹).toReal)) * eDiscAmalgamNorm q p₁ r f) := by
        rw [← mul_assoc, mul_assoc ((3 : ℝ≥0∞) ^ d), ofReal_rpow_neg_mul_rpow hr, mul_one]
    _ ≤ (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (r ^ (-(d * (p₁⁻¹).toReal))) *
          (((d : ℝ≥0∞) + 1) ^ (2 * d) * eContAmalgamNorm q p₁ r f) := by gcongr
    _ = _ := by ring

end EquivalenceAndEmbeddings

section AmalgamSpaces

/-- The discrete Wiener amalgam space `(L^q, ℓ^p)_r(ℝ^d)` as a complex vector subspace of
`EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
noncomputable def DiscAmalgamSpace (d : ℕ) (q p : ℝ≥0∞) (r : ℝ) :
    Submodule ℂ (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) where
  carrier := {f | eDiscAmalgamNorm q p r f < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eDiscAmalgamNorm_congr_ae AEEqFun.coeFn_zero, eDiscAmalgamNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢; rw [eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eDiscAmalgamNorm_add_le' q p f g).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.LpAddConst_lt_top q) (ENNReal.LpAddConst_lt_top p)) (ENNReal.add_lt_top.2 ⟨hf, hg⟩))
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    rw [eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_smul c f), eDiscAmalgamNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

/-- The continuous Wiener amalgam space `(L^q, L^p)_r(ℝ^d)` as a complex vector subspace of
`EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
noncomputable def ContAmalgamSpace (d : ℕ) (q p : ℝ≥0∞) (r : ℝ) :
    Submodule ℂ (EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) where
  carrier := {f | eContAmalgamNorm q p r f < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eContAmalgamNorm_congr_ae AEEqFun.coeFn_zero, eContAmalgamNorm_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢; rw [eContAmalgamNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eContAmalgamNorm_add_le'_of_aestronglyMeasurable q p f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.LpAddConst_lt_top q) (ENNReal.LpAddConst_lt_top p)) (ENNReal.add_lt_top.2 ⟨hf, hg⟩))
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    rw [eContAmalgamNorm_congr_ae (AEEqFun.coeFn_smul c f), eContAmalgamNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

@[simp] theorem mem_discAmalgamSpace_iff {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ} :
    f ∈ DiscAmalgamSpace d q p r ↔ eDiscAmalgamNorm q p r f < ∞ := Iff.rfl

@[simp] theorem mem_contAmalgamSpace_iff {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
    {f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ} :
    f ∈ ContAmalgamSpace d q p r ↔ eContAmalgamNorm q p r f < ∞ := Iff.rfl

/-- For `1 ≤ q, p ≤ ∞` and `r > 0`, the discrete and continuous amalgam spaces coincide as
submodules of `EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ`. -/
theorem discAmalgamSpace_eq_contAmalgamSpace {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hr : 0 < r) :
    DiscAmalgamSpace d q p r = ContAmalgamSpace d q p r := by
  ext f; simp only [mem_discAmalgamSpace_iff, mem_contAmalgamSpace_iff]
  have h1 := eContAmalgamNorm_le_mul_eDiscAmalgamNorm hq hp hr f
  have h2 := mul_eDiscAmalgamNorm_le_eContAmalgamNorm hq hp hr f
  have hr_pos : 0 < ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)
  refine ⟨fun hf ↦ h1.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top) hf), fun hf ↦ ?_⟩
  have hprod_lt : ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f < ∞ :=
    h2.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top d, ENNReal.one_lt_top⟩)) hf)
  rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨_, h⟩ | h0 | h0
  · exact h
  · exact False.elim (hr_pos.ne' h0)
  · simp [h0]

namespace DiscAmalgamSpace
variable {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
noncomputable instance instCoeFun :
    CoeFun (DiscAmalgamSpace d q p r) (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨fun f ↦ ((f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) : EuclideanSpace ℝ (Fin d) → ℂ)⟩
@[ext high] theorem ext {f g : DiscAmalgamSpace d q p r}
    (h : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] g) : f = g := Subtype.ext (AEEqFun.ext h)
theorem aestronglyMeasurable (f : DiscAmalgamSpace d q p r) :
    AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin d) → ℂ) volume := f.val.aestronglyMeasurable
theorem eDiscAmalgamNorm_lt_top (f : DiscAmalgamSpace d q p r) : eDiscAmalgamNorm q p r f < ∞ := f.2
theorem eDiscAmalgamNorm_ne_top (f : DiscAmalgamSpace d q p r) : eDiscAmalgamNorm q p r f ≠ ∞ :=
  f.2.ne
noncomputable instance instNorm : Norm (DiscAmalgamSpace d q p r) :=
  ⟨fun f ↦ (eDiscAmalgamNorm q p r f).toReal⟩
noncomputable instance instNNNorm : NNNorm (DiscAmalgamSpace d q p r) :=
  ⟨fun f ↦ .mk ‖f‖ ENNReal.toReal_nonneg⟩
noncomputable instance instDist : Dist (DiscAmalgamSpace d q p r) := ⟨fun f g ↦ ‖-f + g‖⟩
noncomputable instance instEDist : EDist (DiscAmalgamSpace d q p r) :=
  ⟨fun f g ↦ eDiscAmalgamNorm q p r (-⇑f + ⇑g)⟩
theorem norm_def (f : DiscAmalgamSpace d q p r) : ‖f‖ = (eDiscAmalgamNorm q p r f).toReal := rfl
theorem nnnorm_def (f : DiscAmalgamSpace d q p r) :
    ‖f‖₊ = (eDiscAmalgamNorm q p r f).toNNReal := rfl
theorem enorm_def (f : DiscAmalgamSpace d q p r) : ‖f‖ₑ = eDiscAmalgamNorm q p r f :=
  ENNReal.coe_toNNReal (eDiscAmalgamNorm_ne_top f)
theorem dist_def (f g : DiscAmalgamSpace d q p r) :
    dist f g = (eDiscAmalgamNorm q p r (⇑f - ⇑g)).toReal := by
  have h_ae : (⇑(↑(-f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) =ᵐ[volume] -(⇑f) + ⇑g := by
    rw [Submodule.coe_add, Submodule.coe_neg]
    exact (AEEqFun.coeFn_add _ _).trans ((AEEqFun.coeFn_neg _).add ae_eq_rfl)
  change (eDiscAmalgamNorm q p r (⇑(↑(-f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal = _
  rw [eDiscAmalgamNorm_congr_ae h_ae, ← eDiscAmalgamNorm_neg]
  congr 2; ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; abel
theorem edist_def (f g : DiscAmalgamSpace d q p r) :
    edist f g = eDiscAmalgamNorm q p r (⇑f - ⇑g) := by
  change eDiscAmalgamNorm q p r (-⇑f + ⇑g) = _; rw [← eDiscAmalgamNorm_neg]; congr 1; abel
protected theorem edist_dist (f g : DiscAmalgamSpace d q p r) :
    edist f g = ENNReal.ofReal (dist f g) := by
  rw [edist_def, dist_def]
  change eDiscAmalgamNorm q p r (⇑(f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) -
      ⇑(g : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) = _
  rw [eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_sub (f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)
      (g : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)).symm, ← Submodule.coe_sub,
    ENNReal.ofReal_toReal (eDiscAmalgamNorm_ne_top (f - g))]

noncomputable instance instNormedAddCommGroup [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)]
    [hr : Fact (0 < r)] : NormedAddCommGroup (DiscAmalgamSpace d q p r) :=
  fast_instance% { AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        change (eDiscAmalgamNorm q p r
          (⇑(↑(0 : DiscAmalgamSpace d q p r) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal = 0
        rw [Submodule.coe_zero, eDiscAmalgamNorm_congr_ae AEEqFun.coeFn_zero,
          eDiscAmalgamNorm_zero, ENNReal.toReal_zero]
      neg' := fun f ↦ by
        change (eDiscAmalgamNorm q p r
          (⇑(↑(-f) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal =
          (eDiscAmalgamNorm q p r f).toReal
        rw [Submodule.coe_neg, eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_neg _),
          eDiscAmalgamNorm_neg]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def,
          ← ENNReal.toReal_add (eDiscAmalgamNorm_ne_top f) (eDiscAmalgamNorm_ne_top g)]
        refine ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨eDiscAmalgamNorm_ne_top f, eDiscAmalgamNorm_ne_top g⟩) ?_
        change eDiscAmalgamNorm q p r
          (⇑(↑(f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≤ _
        rw [Submodule.coe_add, eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_add _ _)]
        exact eDiscAmalgamNorm_add_le hq.out hp.out f g
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
        exact ext (((eDiscAmalgamNorm_eq_zero_iff (zero_lt_one.trans_le hq.out).ne'
          (zero_lt_one.trans_le hp.out).ne' hr.out).1
          (hf.resolve_right (eDiscAmalgamNorm_ne_top f))).trans (by
            change 0 =ᵐ[volume]
              ⇑(↑(0 : DiscAmalgamSpace d q p r) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)
            rw [Submodule.coe_zero]; exact AEEqFun.coeFn_zero.symm)) }
    with dist_eq := fun _ _ ↦ rfl, edist := edist, edist_dist := DiscAmalgamSpace.edist_dist }

noncomputable instance instIsBoundedSMul [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (0 < r)] :
    IsBoundedSMul ℂ (DiscAmalgamSpace d q p r) :=
  IsBoundedSMul.of_eNorm_smul_le fun c f ↦ by
    rw [enorm_def, enorm_def]
    change eDiscAmalgamNorm q p r (⇑(↑(c • f) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≤
      ‖c‖ₑ * eDiscAmalgamNorm q p r f
    rw [Submodule.coe_smul, eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_smul c _),
      eDiscAmalgamNorm_const_smul]

noncomputable instance instNormedSpace [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (0 < r)] :
    NormedSpace ℂ (DiscAmalgamSpace d q p r) where norm_smul_le c f := _root_.norm_smul_le c f

private lemma eDiscAmalgamNorm_liminf_le {q p : ℝ≥0∞} {r : ℝ} (hp : 1 ≤ p)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEStronglyMeasurable g volume)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) {n : ℕ} {C : ℝ≥0∞}
    (hbound : ∀ᶠ m in atTop, eDiscAmalgamNorm q p r (f n - f m) ≤ C) :
    eDiscAmalgamNorm q p r (f n - g) ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let a : ℕ → (Fin d → ℤ) → ℝ≥0∞ :=
    fun m k ↦ eLpNorm (f n - f m) q (volume.restrict (amalgamCube r k))
  let c : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ eLpNorm (f n - g) q (volume.restrict (amalgamCube r k))
  have hfatou : ∀ k, c k ≤ atTop.liminf (fun m ↦ a m k) := fun k ↦
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m ↦ ((hf n).sub (hf m)).restrict)
      (f n - g) ((hf n).sub hg).restrict
      ((ae_restrict_of_ae hlim).mono fun _ hx ↦ tendsto_const_nhds.sub hx)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eDiscAmalgamNorm_def, eLpNorm_count_top]; refine iSup_le fun k ↦ ?_
    simp only [eNorm_eq_self]
    refine ((hfatou k).trans (liminf_le_liminf (.of_forall fun m ↦ ?_))).trans
      (liminf_le_of_frequently_le' hbound.frequently)
    rw [eDiscAmalgamNorm_def]; simpa only [eNorm_eq_self] using eNorm_le_eLpNorm_count (a m) k hp0
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eDiscAmalgamNorm_def, eLpNorm_count_eq_tsum hp0 hp_top]; simp only [eNorm_eq_self]
    have hpow_lim : ∀ k, c k ^ p.toReal ≤ atTop.liminf (fun m ↦ a m k ^ p.toReal) := fun k ↦ by
      rw [show atTop.liminf (fun m ↦ a m k ^ p.toReal) = atTop.liminf (fun m ↦ a m k) ^ p.toReal
        from (OrderIso.liminf_apply (ENNReal.orderIsoRpow p.toReal hp_pos) ?_ ?_ ?_ ?_).symm] <;>
        first | exact ENNReal.rpow_le_rpow (hfatou k) hp_pos.le | isBoundedDefault
    have hm_eq : ∀ m, ∫⁻ k, a m k ^ p.toReal ∂Measure.count =
        eDiscAmalgamNorm q p r (f n - f m) ^ p.toReal := fun m ↦ by
      rw [lintegral_count]
      have hm := congrArg (· ^ p.toReal) (eLpNorm_count_eq_tsum hp0 hp_top (a m))
      simp only [eNorm_eq_self] at hm
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, eq_comm] at hm
    have htsum_le : ∑' k, c k ^ p.toReal ≤ C ^ p.toReal := calc
      ∑' k, c k ^ p.toReal ≤ ∑' k, atTop.liminf (fun m ↦ a m k ^ p.toReal) :=
          tsum_le_tsum hpow_lim
      _ = ∫⁻ k, atTop.liminf (fun m ↦ a m k ^ p.toReal) ∂Measure.count := (lintegral_count _).symm
      _ ≤ atTop.liminf (fun m ↦ ∫⁻ k, a m k ^ p.toReal ∂Measure.count) :=
          lintegral_liminf_le' (fun _ ↦ (Measurable.of_discrete).aemeasurable)
      _ = atTop.liminf (fun m ↦ eDiscAmalgamNorm q p r (f n - f m) ^ p.toReal) := by simp_rw [hm_eq]
      _ ≤ C ^ p.toReal := liminf_le_of_frequently_le'
          (hbound.frequently.mono fun m hm ↦ ENNReal.rpow_le_rpow hm hp_pos.le)
    calc (∑' k, c k ^ p.toReal) ^ (1 / p.toReal) ≤ (C ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow htsum_le (one_div_nonneg.mpr hp_pos.le)
      _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Completeness of `(L^q, ℓ^p)_r(ℝ^d)` for `1 ≤ q, p ≤ ∞` and `r > 0`. -/
noncomputable instance instCompleteSpace [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)]
    [hr : Fact (0 < r)] : CompleteSpace (DiscAmalgamSpace d q p r) := by
  let B : ℕ → ℝ := fun n ↦ ((1 : ℝ) / 2) ^ n
  have hB_pos : ∀ n, 0 < B n := fun n ↦ pow_pos (by norm_num) n
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun f hf ↦ ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  let b : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n
  have hb_eq : ∀ n, ENNReal.ofReal (B n) = b n := fun n ↦ by
    rw [show B n = ((2 : ℝ)⁻¹) ^ n by simp [B, one_div],
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num [b]
  have hb_ne_top : ∑' n : ℕ, b n ≠ ∞ := by simp [b, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  have h_cau : ∀ N n m, N ≤ n → N ≤ m → eDiscAmalgamNorm q p r (⇑(f n) - ⇑(f m)) ≤ b N :=
    fun N n m hn hm ↦ by
      have hdist := hf N n m hn hm; rw [dist_def] at hdist
      have hne : eDiscAmalgamNorm q p r (⇑(f n) - ⇑(f m)) ≠ ∞ := by
        change eDiscAmalgamNorm q p r (⇑(↑(f n) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) -
            ⇑(↑(f m) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≠ ∞
        rw [eDiscAmalgamNorm_congr_ae (AEEqFun.coeFn_sub
            (↑(f n) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) ↑(f m)).symm, ← Submodule.coe_sub]
        exact eDiscAmalgamNorm_ne_top (f n - f m)
      have hlt := (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr hdist; rw [hb_eq N] at hlt; exact hlt.le
  have hjump : ∀ k n, eLpNorm (fun x ↦ edist (f n x) (f (n + 1) x)) q
      (volume.restrict (amalgamCube r k)) ≤ b n := fun k n ↦ by
    rw [show eLpNorm (fun x ↦ edist (f n x) (f (n + 1) x)) q (volume.restrict (amalgamCube r k)) =
        eLpNorm (⇑(f n) - ⇑(f (n + 1))) q (volume.restrict (amalgamCube r k)) from by
      simpa only [eDist_eq_eNorm_sub, Pi.sub_apply] using eLpNorm_eNorm (⇑(f n) - ⇑(f (n + 1)))
        ((f n).val.aestronglyMeasurable.sub (f (n + 1)).val.aestronglyMeasurable).restrict]
    simpa only [eNorm_eq_self] using (eNorm_le_eLpNorm_count (fun m ↦
      eLpNorm (⇑(f n) - ⇑(f (n + 1))) q (volume.restrict (amalgamCube r m))) k hp0).trans
      (h_cau n n (n + 1) le_rfl (Nat.le_succ n))
  have hae_tsum : ∀ᵐ x ∂volume, ∑' n : ℕ, edist (f n x) (f (n + 1) x) < ∞ := by
    have hres : ∀ᵐ x ∂(volume.restrict (⋃ k : Fin d → ℤ, amalgamCube r k)),
        ∑' n : ℕ, edist (f n x) (f (n + 1) x) < ∞ :=
      (ae_restrict_iUnion_iff _ _).2 fun k ↦ TauCeti.ae_tsum_edist_lt_top_of_eLpNorm_le hq.out
        (fun n ↦ (f n).val.aestronglyMeasurable.restrict) hb_ne_top (hjump k)
    rwa [iUnion_amalgamCube_eq_univ hr.out, Measure.restrict_univ] at hres
  obtain ⟨g, hg_meas, hg_lim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n ↦ (f n).val.aestronglyMeasurable) (hae_tsum.mono fun _ hx ↦ cauchySeq_tendsto_of_complete
      (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ ↦ le_rfl) hx.ne))
  have htail : ∀ N n, N ≤ n → eDiscAmalgamNorm q p r (⇑(f n) - g) ≤ b N := fun N n hn ↦
    eDiscAmalgamNorm_liminf_le hp.out (fun m ↦ (f m).val.aestronglyMeasurable)
      hg_meas.aestronglyMeasurable hg_lim (eventually_atTop.2 ⟨N, fun m hm ↦ h_cau N n m hn hm⟩)
  have hg_mem : AEEqFun.mk g hg_meas.aestronglyMeasurable ∈ DiscAmalgamSpace d q p r := by
    rw [mem_discAmalgamSpace_iff, eDiscAmalgamNorm_aeeqFun, show g = ⇑(f 0) + (g - ⇑(f 0)) by abel]
    refine (eDiscAmalgamNorm_add_le hq.out hp.out _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨eDiscAmalgamNorm_lt_top (f 0), ?_⟩)
    rw [show g - ⇑(f 0) = -(⇑(f 0) - g) by abel, eDiscAmalgamNorm_neg]
    exact (htail 0 0 le_rfl).trans_lt (by dsimp [b]; simp)
  refine ⟨⟨AEEqFun.mk g hg_meas.aestronglyMeasurable, hg_mem⟩, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_def, eDiscAmalgamNorm_congr_ae
    (EventuallyEq.rfl.sub (AEEqFun.coeFn_mk g hg_meas.aestronglyMeasurable))]
  have h1 := htail N n hn; rw [← hb_eq N] at h1
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    ENNReal.ofReal_ne_top).2 h1).trans_eq (ENNReal.toReal_ofReal (hB_pos N).le) |>.trans_lt hN

end DiscAmalgamSpace

namespace ContAmalgamSpace
variable {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
noncomputable instance instCoeFun :
    CoeFun (ContAmalgamSpace d q p r) (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨fun f ↦ ((f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) : EuclideanSpace ℝ (Fin d) → ℂ)⟩
@[ext high] theorem ext {f g : ContAmalgamSpace d q p r}
    (h : (f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] g) : f = g := Subtype.ext (AEEqFun.ext h)
theorem aestronglyMeasurable (f : ContAmalgamSpace d q p r) :
    AEStronglyMeasurable (f : EuclideanSpace ℝ (Fin d) → ℂ) volume := f.val.aestronglyMeasurable
theorem eContAmalgamNorm_lt_top (f : ContAmalgamSpace d q p r) : eContAmalgamNorm q p r f < ∞ := f.2
theorem eContAmalgamNorm_ne_top (f : ContAmalgamSpace d q p r) : eContAmalgamNorm q p r f ≠ ∞ :=
  f.2.ne
noncomputable instance instNorm : Norm (ContAmalgamSpace d q p r) :=
  ⟨fun f ↦ (eContAmalgamNorm q p r f).toReal⟩
noncomputable instance instNNNorm : NNNorm (ContAmalgamSpace d q p r) :=
  ⟨fun f ↦ .mk ‖f‖ ENNReal.toReal_nonneg⟩
noncomputable instance instDist : Dist (ContAmalgamSpace d q p r) := ⟨fun f g ↦ ‖-f + g‖⟩
noncomputable instance instEDist : EDist (ContAmalgamSpace d q p r) :=
  ⟨fun f g ↦ eContAmalgamNorm q p r (-⇑f + ⇑g)⟩
theorem norm_def (f : ContAmalgamSpace d q p r) : ‖f‖ = (eContAmalgamNorm q p r f).toReal := rfl
theorem nnnorm_def (f : ContAmalgamSpace d q p r) :
    ‖f‖₊ = (eContAmalgamNorm q p r f).toNNReal := rfl
theorem enorm_def (f : ContAmalgamSpace d q p r) : ‖f‖ₑ = eContAmalgamNorm q p r f :=
  ENNReal.coe_toNNReal (eContAmalgamNorm_ne_top f)
theorem dist_def (f g : ContAmalgamSpace d q p r) :
    dist f g = (eContAmalgamNorm q p r (⇑f - ⇑g)).toReal := by
  have h_ae : (⇑(↑(-f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) =ᵐ[volume] -(⇑f) + ⇑g := by
    rw [Submodule.coe_add, Submodule.coe_neg]
    exact (AEEqFun.coeFn_add _ _).trans ((AEEqFun.coeFn_neg _).add ae_eq_rfl)
  change (eContAmalgamNorm q p r (⇑(↑(-f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal = _
  rw [eContAmalgamNorm_congr_ae h_ae, ← eContAmalgamNorm_neg]
  congr 2; ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; abel
theorem edist_def (f g : ContAmalgamSpace d q p r) :
    edist f g = eContAmalgamNorm q p r (⇑f - ⇑g) := by
  change eContAmalgamNorm q p r (-⇑f + ⇑g) = _; rw [← eContAmalgamNorm_neg]; congr 1; abel
protected theorem edist_dist (f g : ContAmalgamSpace d q p r) :
    edist f g = ENNReal.ofReal (dist f g) := by
  rw [edist_def, dist_def]
  change eContAmalgamNorm q p r (⇑(f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ) -
      ⇑(g : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) = _
  rw [eContAmalgamNorm_congr_ae (AEEqFun.coeFn_sub (f : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)
      (g : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)).symm, ← Submodule.coe_sub,
    ENNReal.ofReal_toReal (eContAmalgamNorm_ne_top (f - g))]

noncomputable instance instNormedAddCommGroup [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)]
    [hr : Fact (0 < r)] : NormedAddCommGroup (ContAmalgamSpace d q p r) :=
  fast_instance% { AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        change (eContAmalgamNorm q p r
          (⇑(↑(0 : ContAmalgamSpace d q p r) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal = 0
        rw [Submodule.coe_zero, eContAmalgamNorm_congr_ae AEEqFun.coeFn_zero,
          eContAmalgamNorm_zero, ENNReal.toReal_zero]
      neg' := fun f ↦ by
        change (eContAmalgamNorm q p r
          (⇑(↑(-f) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ))).toReal =
          (eContAmalgamNorm q p r f).toReal
        rw [Submodule.coe_neg, eContAmalgamNorm_congr_ae (AEEqFun.coeFn_neg _),
          eContAmalgamNorm_neg]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def,
          ← ENNReal.toReal_add (eContAmalgamNorm_ne_top f) (eContAmalgamNorm_ne_top g)]
        refine ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨eContAmalgamNorm_ne_top f, eContAmalgamNorm_ne_top g⟩) ?_
        change eContAmalgamNorm q p r
          (⇑(↑(f + g) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≤ _
        rw [Submodule.coe_add, eContAmalgamNorm_congr_ae (AEEqFun.coeFn_add _ _)]
        exact eContAmalgamNorm_add_le hq.out hp.out f g
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
        exact ext (((eContAmalgamNorm_eq_zero_iff (zero_lt_one.trans_le hq.out).ne'
          (zero_lt_one.trans_le hp.out).ne' hr.out).1
          (hf.resolve_right (eContAmalgamNorm_ne_top f))).trans (by
            change 0 =ᵐ[volume]
              ⇑(↑(0 : ContAmalgamSpace d q p r) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)
            rw [Submodule.coe_zero]; exact AEEqFun.coeFn_zero.symm)) }
    with dist_eq := fun _ _ ↦ rfl, edist := edist, edist_dist := ContAmalgamSpace.edist_dist }

noncomputable instance instIsBoundedSMul [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (0 < r)] :
    IsBoundedSMul ℂ (ContAmalgamSpace d q p r) :=
  IsBoundedSMul.of_eNorm_smul_le fun c f ↦ by
    rw [enorm_def, enorm_def]
    change eContAmalgamNorm q p r (⇑(↑(c • f) : EuclideanSpace ℝ (Fin d) →ₘ[volume] ℂ)) ≤
      ‖c‖ₑ * eContAmalgamNorm q p r f
    rw [Submodule.coe_smul, eContAmalgamNorm_congr_ae (AEEqFun.coeFn_smul c _),
      eContAmalgamNorm_const_smul]

noncomputable instance instNormedSpace [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (0 < r)] :
    NormedSpace ℂ (ContAmalgamSpace d q p r) where norm_smul_le c f := _root_.norm_smul_le c f

end ContAmalgamSpace

/-- Continuous linear equivalence between `DiscAmalgamSpace d q p r` and
`ContAmalgamSpace d q p r` for `1 ≤ q, p ≤ ∞` and `r > 0`. -/
noncomputable def discContEquiv {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
    [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)] [hr : Fact (0 < r)] :
    DiscAmalgamSpace d q p r ≃L[ℂ] ContAmalgamSpace d q p r :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    ({ toFun := fun f ↦ ⟨f.1, (discAmalgamSpace_eq_contAmalgamSpace hq.out hp.out hr.out) ▸ f.2⟩
       invFun := fun f ↦
         ⟨f.1, (discAmalgamSpace_eq_contAmalgamSpace hq.out hp.out hr.out).symm ▸ f.2⟩
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
       DiscAmalgamSpace d q p r ≃ₗ[ℂ] ContAmalgamSpace d q p r)
    ((3 : ℝ) ^ d * r ^ (d * (p⁻¹).toReal)) (((d : ℝ) + 1) ^ (2 * d) * r ^ (-(d * (p⁻¹).toReal)))
    (fun f ↦ by
      have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_lt_top (by norm_num)).ne ENNReal.ofReal_ne_top)
        (DiscAmalgamSpace.eDiscAmalgamNorm_ne_top f))
        (eContAmalgamNorm_le_mul_eDiscAmalgamNorm hq.out hp.out hr.out (f := ⇑f))
      rw [ContAmalgamSpace.norm_def, DiscAmalgamSpace.norm_def]
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hr.out.le _)] using ht)
    (fun f ↦ by
      have h2 := mul_eDiscAmalgamNorm_le_eContAmalgamNorm hq.out hp.out hr.out (f := ⇑f)
      have hmul : eDiscAmalgamNorm q p r f ≤
          ENNReal.ofReal (r ^ (-(d * (p⁻¹).toReal))) *
            (((d : ℝ≥0∞) + 1) ^ (2 * d) * eContAmalgamNorm q p r f) := by
        calc eDiscAmalgamNorm q p r f
            = ENNReal.ofReal (r ^ (-(d * (p⁻¹).toReal))) *
                (ENNReal.ofReal (r ^ (d * (p⁻¹).toReal)) * eDiscAmalgamNorm q p r f) := by
              rw [← mul_assoc, ofReal_rpow_neg_mul_rpow hr.out, one_mul]
          _ ≤ _ := by gcongr
      have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_lt_top (ENNReal.add_lt_top.2
          ⟨ENNReal.natCast_lt_top d, ENNReal.one_lt_top⟩)).ne
          (ContAmalgamSpace.eContAmalgamNorm_ne_top f))) hmul
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Real.rpow_nonneg hr.out.le _), ENNReal.toReal_pow,
        ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top] at ht
      rw [DiscAmalgamSpace.norm_def, ContAmalgamSpace.norm_def]
      simpa [mul_comm, mul_assoc, mul_left_comm] using ht)

/-- Completeness of `(L^q, L^p)_r(ℝ^d)` for `1 ≤ q, p ≤ ∞` and `r > 0`. -/
noncomputable instance ContAmalgamSpace.instCompleteSpace {d : ℕ} {q p : ℝ≥0∞} {r : ℝ}
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (0 < r)] : CompleteSpace (ContAmalgamSpace d q p r) :=
  ((discContEquiv (d := d) (q := q) (p := p) (r := r)).isUniformEmbedding.completeSpace_congr
    (discContEquiv (d := d) (q := q) (p := p) (r := r)).surjective).mp inferInstance

end AmalgamSpaces
end Papers.arxiv_2605_21670
