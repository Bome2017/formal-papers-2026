module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alonso Castillo-Ramirez, Luguis De Los
   Santos Baños, "Topological Dynamics of Pullback Maps on Full Shifts", arXiv:2607.06423,
   https://arxiv.org/abs/2607.06423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2607_06423.Pullback

/-!
# Bernoulli Measures and Strong Mixing for Pullback Maps

This module formalizes the measure-theoretic results for pullback maps `pullback φ x = x ∘ φ`
on full shifts `G → A` and punctured configuration spaces `{g : G // g ≠ 1} → A`:

1. **Bernoulli measures and Borel compatibility**: `bernoulliMeasure p G` as the homogeneous
   infinite product of `p.toMeasure`, the real-valued probability distribution constructor
   `pmfOfPosReal`, the cylinder product formula `bernoulliMeasure_cylinder`, and Borel/product
   $\sigma$-algebra agreement `borelSpace_pi_of_countable`.
2. **Invariance under pullback**: `measurePreserving_pullback_bernoulli_iff` and
   `measurePreserving_pullback_bernoulli_ofReal_iff` characterize preservation of a strictly
   positive Bernoulli measure by `pullback φ` as injectivity of the endomorphism `φ : G →* G`.
3. **Failure of ergodicity and mixing on the full shift**: `not_ergodic_pullback_bernoulli`,
   `not_isWeaklyMixing_pullback_bernoulli`, and `not_isStronglyMixing_pullback_bernoulli` show that
   every endomorphism pullback fails ergodicity (and hence weak and strong mixing) on `G → A`,
   because the identity coordinate is fixed.
4. **Punctured configuration space**: removing `1 : G` yields `PuncturedGroup G` and the
   restricted map `puncturedMap φ hφ`; `isStronglyMixing_pullback_punctured_iff` characterizes
   strong mixing of `pullback (puncturedMap φ hφ)` by the absence of eventually periodic elements
   in `PuncturedGroup G`, and `ergodic_pullback_punctured` deduces ergodicity when `1` is the
   sole eventually periodic element of `G`.
5. **Concrete witness**: on `Multiplicative ℤ` and `Bool` with the fair coin `fairBoolPMF`,
   squaring `multIntSquareHom` yields a strongly mixing and ergodic punctured Bernoulli pullback
   (while failing ergodicity on the full shift), whereas inversion `multIntInvHom` preserves the
   punctured Bernoulli measure yet fails punctured strong mixing.

## Main declarations

* `bernoulliMeasure`, `bernoulliMeasure_def`, `instIsProbabilityMeasure_bernoulliMeasure`,
  `bernoulliMeasure_cylinder`, `bernoulliMeasure_idFiber`.
* `pmfOfPosReal`, `pmfOfPosReal_def`, `pmfOfPosReal_apply`, `pmfOfPosReal_pos`.
* `borelSpace_pi_of_countable`, `measurableSet_cylinder`, `pullback_eq_coordShift`.
* `measurePreserving_pullback_bernoulli_iff`, `measurePreserving_pullback_bernoulli_ofReal_iff`.
* `not_ergodic_pullback_bernoulli`, `not_isWeaklyMixing_pullback_bernoulli`,
  `not_isStronglyMixing_pullback_bernoulli`.
* `PuncturedGroup`, `puncturedMap`, `puncturedMap_def`, `coe_puncturedMap`,
  `injective_puncturedMap`, `puncturedMap_iterate`, `isEventuallyPeriodicUnder_puncturedMap_iff`.
* `isStronglyMixing_pullback_punctured_iff`, `ergodic_pullback_punctured`.
* `multIntSquareHom`, `fairBoolPMF`, `measurePreserving_pullback_multIntSquare_fairBool`,
  `not_ergodic_pullback_multIntSquare_fairBool`,
  `isStronglyMixing_pullback_punctured_multIntSquare_fairBool`,
  `ergodic_pullback_punctured_multIntSquare_fairBool`,
  `multIntInvHom`, `not_isStronglyMixing_pullback_punctured_multIntInv_fairBool`.

## Source correspondence

Corresponds to Section 5 of
`paper_ver7.tex`:

* Section 5 setup: `bernoulliMeasure`, `bernoulliMeasure_cylinder`, `pmfOfPosReal`,
  `borelSpace_pi_of_countable`.
* `\label{thm:bernoulli-invariance}`: `measurePreserving_pullback_bernoulli_iff`,
  `measurePreserving_pullback_bernoulli_ofReal_iff`.
* Full-shift non-ergodicity and non-mixing: `not_ergodic_pullback_bernoulli`,
  `not_isWeaklyMixing_pullback_bernoulli`, `not_isStronglyMixing_pullback_bernoulli`.
* `\label{lem:punctured-strong-mixing}`: `PuncturedGroup`, `puncturedMap`,
  `isStronglyMixing_pullback_punctured_iff`.
* `\label{cor:punctured-ergodicity}`: `ergodic_pullback_punctured`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06423

open SymbolicDynamics.FullShift

open Filter
open MeasureTheory hiding cylinder mem_cylinder
open scoped ENNReal

/-! ### 1. Bernoulli Measures and Borel Compatibility -/

section BernoulliMeasure

/-- The Bernoulli product probability measure on `G → A` with single-coordinate law
`p : PMF A`. -/
noncomputable def bernoulliMeasure {A : Type*} (p : PMF A) (G : Type*) [MeasurableSpace A] :
    Measure (G → A) :=
  Measure.infinitePi fun _ : G ↦ p.toMeasure

lemma bernoulliMeasure_def {A : Type*} (p : PMF A) (G : Type*) [MeasurableSpace A] :
    bernoulliMeasure p G = Measure.infinitePi fun _ : G ↦ p.toMeasure := rfl

/-- The Bernoulli product measure `bernoulliMeasure p G` is a probability measure. -/
instance instIsProbabilityMeasure_bernoulliMeasure {A : Type*} (p : PMF A) (G : Type*)
    [MeasurableSpace A] : IsProbabilityMeasure (bernoulliMeasure p G) := by
  rw [bernoulliMeasure_def]
  infer_instance

/-- Every finite cylinder `cylinder F q` is measurable when singletons in `A` are measurable. -/
@[measurability]
lemma measurableSet_cylinder {G A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (F : Finset G) (q : G → A) : MeasurableSet (cylinder F q) := by
  rw [cylinder_eq_set_pi]
  exact MeasurableSet.pi F.countable_toSet fun _ _ ↦ measurableSet_singleton _

/-- Measure of an elementary cylinder under `bernoulliMeasure p G`. -/
@[simp]
theorem bernoulliMeasure_cylinder {G A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : PMF A) (F : Finset G) (q : G → A) :
    bernoulliMeasure p G (cylinder F q) = ∏ g ∈ F, p (q g) := by
  rw [bernoulliMeasure_def, cylinder_eq_set_pi,
    Measure.infinitePi_pi _ fun g _ ↦ measurableSet_singleton (q g)]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  exact p.toMeasure_apply_singleton (q g) (measurableSet_singleton (q g))

/-- Construct a `PMF A` on a finite alphabet `A` from a strictly positive real probability
distribution `p : A → ℝ` summing to `1`. -/
noncomputable def pmfOfPosReal {A : Type*} [Fintype A] (p : A → ℝ)
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) : PMF A :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (hp_pos a).le), hp_sum, ENNReal.ofReal_one])

lemma pmfOfPosReal_def {A : Type*} [Fintype A] (p : A → ℝ)
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) :
    pmfOfPosReal p hp_pos hp_sum =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (p a)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (hp_pos a).le), hp_sum,
          ENNReal.ofReal_one]) :=
  rfl

@[simp, grind =]
lemma pmfOfPosReal_apply {A : Type*} [Fintype A] (p : A → ℝ)
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) (a : A) :
    pmfOfPosReal p hp_pos hp_sum a = ENNReal.ofReal (p a) := rfl

/-- Every outcome has strictly positive mass under `pmfOfPosReal`. -/
lemma pmfOfPosReal_pos {A : Type*} [Fintype A] (p : A → ℝ)
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) (a : A) :
    0 < pmfOfPosReal p hp_pos hp_sum a := by
  rw [pmfOfPosReal_apply, ENNReal.ofReal_pos]
  exact hp_pos a

/-- On a countable index type `ι` and a finite discrete alphabet `A`, the product $\sigma$-algebra
on `ι → A` coincides with the Borel $\sigma$-algebra of the prodiscrete product topology. -/
theorem borelSpace_pi_of_countable {ι A : Type*} [Countable ι] [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    BorelSpace (ι → A) :=
  inferInstance

/-- Pullback along a self-map `φ : G → G` coincides with `MeasureTheory.coordShift φ`. -/
lemma pullback_eq_coordShift {G A : Type*} (φ : G → G) :
    pullback (A := A) φ = MeasureTheory.coordShift φ := by
  ext x g
  rw [pullback_apply, MeasureTheory.coordShift_apply]

end BernoulliMeasure

/-! ### 2. Measure Preservation and Full-Shift Non-Ergodicity -/

section InvarianceAndFullShift

/-- **Bernoulli measure invariance.** For a group `G`, a
finite alphabet `A` with `|A| ≥ 2`, and a strictly positive probability mass function `p : PMF A`,
`pullback φ` preserves `bernoulliMeasure p G` if and only if the endomorphism `φ : G →* G` is
injective. -/
theorem measurePreserving_pullback_bernoulli_iff {G A : Type*} [Group G] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 2 ≤ Fintype.card A) (p : PMF A)
    (hp : ∀ a, 0 < p a) (φ : G →* G) :
    MeasurePreserving (pullback (A := A) φ) (bernoulliMeasure p G) (bernoulliMeasure p G) ↔
      Function.Injective φ := by
  constructor
  · intro hmp
    by_contra hnot
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨g₁, g₂, hφeq, hne⟩ := hnot
    have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    classical
    let C : Set (G → A) := cylinder ({g₁, g₂} : Finset G) (fun g ↦ if g = g₁ then a else b)
    have hC_meas : MeasurableSet C := measurableSet_cylinder _ _
    have hC_pos : bernoulliMeasure p G C ≠ 0 := by
      have hval : bernoulliMeasure p G C = p a * p b := by
        dsimp only [C]
        rw [bernoulliMeasure_cylinder, Finset.prod_pair hne]
        simp [hne.symm]
      rw [hval]
      exact mul_ne_zero (hp a).ne' (hp b).ne'
    have hpre : pullback (A := A) φ ⁻¹' C = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 : pullback (A := A) φ x g₁ = a := by
        simpa [C] using mem_cylinder.mp hx g₁ (Finset.mem_insert_self g₁ {g₂})
      have h2 : pullback (A := A) φ x g₂ = b := by
        simpa [C, hne.symm] using mem_cylinder.mp hx g₂
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self g₂))
      rw [pullback_apply] at h1 h2
      rw [hφeq] at h1
      exact hab (h1.symm.trans h2)
    have hzero : bernoulliMeasure p G C = 0 := by
      rw [← hmp.measure_preimage hC_meas.nullMeasurableSet, hpre, measure_empty]
    exact hC_pos hzero
  · intro hφ
    rw [pullback_eq_coordShift, bernoulliMeasure_def]
    exact MeasureTheory.measurePreserving_coordShift_infinitePi p.toMeasure hφ

/-- Real-valued probability distribution version of `measurePreserving_pullback_bernoulli_iff`. -/
theorem measurePreserving_pullback_bernoulli_ofReal_iff {G A : Type*} [Group G] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 2 ≤ Fintype.card A)
    (p : A → ℝ) (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a, p a = 1) (φ : G →* G) :
    MeasurePreserving (pullback (A := A) φ)
        (bernoulliMeasure (pmfOfPosReal p hp_pos hp_sum) G)
        (bernoulliMeasure (pmfOfPosReal p hp_pos hp_sum) G) ↔
      Function.Injective φ :=
  measurePreserving_pullback_bernoulli_iff hA (pmfOfPosReal p hp_pos hp_sum)
    (pmfOfPosReal_pos p hp_pos hp_sum) φ

private lemma cylinder_singleton_one_eq_idFiber {A G : Type*} [One G] (a : A) :
    cylinder ({1} : Finset G) (fun _ ↦ a) = idFiber A G a := by
  ext x
  simp [mem_cylinder, mem_idFiber_iff]

/-- Measure of an identity-fiber component `idFiber A G a` under `bernoulliMeasure p G`. -/
@[simp]
lemma bernoulliMeasure_idFiber {G A : Type*} [One G] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (a : A) :
    bernoulliMeasure p G (idFiber A G a) = p a := by
  rw [← cylinder_singleton_one_eq_idFiber, bernoulliMeasure_cylinder, Finset.prod_singleton]

/-- On the full shift `G → A`, the pullback of any endomorphism `φ : G →* G` is never ergodic
with respect to a strictly positive Bernoulli measure when `|A| ≥ 2`, because the identity
coordinate is fixed. -/
theorem not_ergodic_pullback_bernoulli {G A : Type*} [Group G] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 2 ≤ Fintype.card A) (p : PMF A)
    (hp : ∀ a, 0 < p a) (φ : G →* G) :
    ¬ Ergodic (pullback (A := A) φ) (bernoulliMeasure p G) := by
  intro herg
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let B : Set (G → A) := idFiber A G a
  have hB_meas : MeasurableSet B := by
    change MeasurableSet (idFiber A G a)
    rw [← cylinder_singleton_one_eq_idFiber]
    exact measurableSet_cylinder _ _
  have hB_inv : pullback (A := A) φ ⁻¹' B = B := by
    ext x
    simp [B, mem_idFiber_iff, pullback_apply]
  rcases herg.measure_self_or_compl_eq_zero hB_meas.nullMeasurableSet
      (by rw [hB_inv]) with h0 | hc0
  · change bernoulliMeasure p G (idFiber A G a) = 0 at h0
    rw [bernoulliMeasure_idFiber] at h0
    exact (hp a).ne' h0
  · have hsub : idFiber A G b ⊆ Bᶜ := fun x hx hxB ↦ by
      rw [mem_idFiber_iff] at hx hxB
      exact hab (hxB.symm.trans hx)
    have hle : p b ≤ 0 := by
      calc p b = bernoulliMeasure p G (idFiber A G b) := (bernoulliMeasure_idFiber p b).symm
        _ ≤ bernoulliMeasure p G Bᶜ := measure_mono hsub
        _ = 0 := hc0
    exact (hp b).not_ge hle

/-- On the full shift `G → A`, the pullback of any endomorphism `φ : G →* G` is never weakly
mixing with respect to a strictly positive Bernoulli measure when `|A| ≥ 2`. -/
theorem not_isWeaklyMixing_pullback_bernoulli {G A : Type*} [Group G] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 2 ≤ Fintype.card A) (p : PMF A)
    (hp : ∀ a, 0 < p a) (φ : G →* G) :
    ¬ MeasureTheory.IsWeaklyMixing (pullback (A := A) φ) (bernoulliMeasure p G) :=
  fun hwm ↦ not_ergodic_pullback_bernoulli hA p hp φ hwm.ergodic

/-- On the full shift `G → A`, the pullback of any endomorphism `φ : G →* G` is never strongly
mixing with respect to a strictly positive Bernoulli measure when `|A| ≥ 2`. -/
theorem not_isStronglyMixing_pullback_bernoulli {G A : Type*} [Group G] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 2 ≤ Fintype.card A) (p : PMF A)
    (hp : ∀ a, 0 < p a) (φ : G →* G) :
    ¬ MeasureTheory.IsStronglyMixing (pullback (A := A) φ) (bernoulliMeasure p G) :=
  fun hsm ↦ not_ergodic_pullback_bernoulli hA p hp φ hsm.ergodic

end InvarianceAndFullShift

/-! ### 3. Punctured Configuration Space and Strong Mixing -/

section PuncturedSpace

/-- The punctured index type `{g : G // g ≠ 1}` obtained by removing the identity element `1`
from `G`. -/
abbrev PuncturedGroup (G : Type*) [One G] := {g : G // g ≠ 1}

/-- Restriction of an injective group endomorphism `φ : G →* G` to `PuncturedGroup G`. -/
def puncturedMap {G : Type*} [Group G] (φ : G →* G) (hφ : Function.Injective φ)
    (g : PuncturedGroup G) : PuncturedGroup G :=
  ⟨φ g.1, fun h ↦ g.2 (hφ (h.trans φ.map_one.symm))⟩

lemma puncturedMap_def {G : Type*} [Group G] (φ : G →* G) (hφ : Function.Injective φ)
    (g : PuncturedGroup G) :
    puncturedMap φ hφ g = ⟨φ g.1, fun h ↦ g.2 (hφ (h.trans φ.map_one.symm))⟩ := rfl

@[simp, grind =]
lemma coe_puncturedMap {G : Type*} [Group G] (φ : G →* G) (hφ : Function.Injective φ)
    (g : PuncturedGroup G) : (puncturedMap φ hφ g : G) = φ g.1 := rfl

/-- The punctured restriction `puncturedMap φ hφ` is injective. -/
lemma injective_puncturedMap {G : Type*} [Group G] (φ : G →* G) (hφ : Function.Injective φ) :
    Function.Injective (puncturedMap φ hφ) :=
  fun _ _ h ↦ Subtype.ext (hφ (congrArg Subtype.val h))

@[simp]
lemma puncturedMap_iterate {G : Type*} [Group G] (φ : G →* G) (hφ : Function.Injective φ)
    (n : ℕ) (g : PuncturedGroup G) : ((puncturedMap φ hφ)^[n] g : G) = φ^[n] g.1 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_puncturedMap, ih]

/-- Eventual periodicity under `puncturedMap φ hφ` agrees with eventual periodicity under `φ` on
the underlying group element. -/
lemma isEventuallyPeriodicUnder_puncturedMap_iff {G : Type*} [Group G] (φ : G →* G)
    (hφ : Function.Injective φ) (g : PuncturedGroup G) :
    IsEventuallyPeriodicUnder (puncturedMap φ hφ) g ↔ IsEventuallyPeriodicUnder φ g.1 := by
  simp [isEventuallyPeriodicUnder_iff, Subtype.ext_iff]

/-- **Strong mixing on the punctured configuration space.**
For an injective endomorphism `φ : G →* G` of a group `G`, a finite alphabet `A` with `|A| ≥ 2`,
and a strictly positive `p : PMF A`, the pullback of `puncturedMap φ hφ` on `PuncturedGroup G → A`
is strongly mixing for `bernoulliMeasure p (PuncturedGroup G)` if and only if no element of
`PuncturedGroup G` is eventually periodic under `puncturedMap φ hφ`. -/
theorem isStronglyMixing_pullback_punctured_iff {G A : Type*} [Group G] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 2 ≤ Fintype.card A) (p : PMF A)
    (hp : ∀ a, 0 < p a) (φ : G →* G) (hφ : Function.Injective φ) :
    MeasureTheory.IsStronglyMixing (pullback (A := A) (puncturedMap φ hφ))
        (bernoulliMeasure p (PuncturedGroup G)) ↔
      ∀ g : PuncturedGroup G, ¬ IsEventuallyPeriodicUnder (puncturedMap φ hφ) g := by
  constructor
  · intro hmix
    by_contra hnot
    push Not at hnot
    obtain ⟨g, hg⟩ := hnot
    obtain ⟨k, T, hT_pos, hkT⟩ := isEventuallyPeriodicUnder_iff.mp hg
    let ψ : PuncturedGroup G → PuncturedGroup G := puncturedMap φ hφ
    let h : PuncturedGroup G := ψ^[k] g
    have hfix : ψ^[T] h = h := by
      dsimp only [h]
      rw [← Function.iterate_add_apply, add_comm T k]
      exact hkT
    have hm_fix (m : ℕ) : ψ^[m * T] h = h := by
      rw [mul_comm, Function.iterate_mul]
      exact Function.IsFixedPt.iterate hfix m
    have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    let B₁ : Set (PuncturedGroup G → A) := cylinder ({h} : Finset (PuncturedGroup G)) (fun _ ↦ a)
    let B₂ : Set (PuncturedGroup G → A) := cylinder ({h} : Finset (PuncturedGroup G)) (fun _ ↦ b)
    have hB₁_meas : MeasurableSet B₁ := measurableSet_cylinder _ _
    have hB₂_meas : MeasurableSet B₂ := measurableSet_cylinder _ _
    have htend := (MeasureTheory.isStronglyMixing_prob_iff.mp hmix).2 hB₁_meas hB₂_meas
    have hsub_empty (m : ℕ) :
        (pullback (A := A) ψ)^[m * T] ⁻¹' B₁ ∩ B₂ = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx₁, hx₂⟩
      have hxb : x h = b := mem_cylinder.mp hx₂ h (Finset.mem_singleton_self h)
      have hxa : x h = a := by
        have hx1 := mem_cylinder.mp hx₁ h (Finset.mem_singleton_self h)
        rw [pullback_iterate, pullback_apply, hm_fix m] at hx1
        exact hx1
      exact hab (hxa.symm.trans hxb)
    have htend_mul : Tendsto (fun m : ℕ ↦ m * T) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦
        hm.trans (Nat.le_mul_of_pos_right m hT_pos)⟩
    have htend_sub := htend.comp htend_mul
    have hzero_seq :
        (fun m : ℕ ↦ (bernoulliMeasure p (PuncturedGroup G)).real
          ((pullback (A := A) ψ)^[m * T] ⁻¹' B₁ ∩ B₂)) = fun _ ↦ (0 : ℝ) := by
      ext m
      rw [hsub_empty m, measureReal_empty]
    rw [Function.comp_def, hzero_seq] at htend_sub
    have hprod_zero :
        (bernoulliMeasure p (PuncturedGroup G)).real B₁ *
          (bernoulliMeasure p (PuncturedGroup G)).real B₂ = 0 :=
      tendsto_nhds_unique htend_sub tendsto_const_nhds
    have hB₁_val : bernoulliMeasure p (PuncturedGroup G) B₁ = p a := by
      simp [B₁, bernoulliMeasure_cylinder]
    have hB₂_val : bernoulliMeasure p (PuncturedGroup G) B₂ = p b := by
      simp [B₂, bernoulliMeasure_cylinder]
    have hB₁_pos : 0 < (bernoulliMeasure p (PuncturedGroup G)).real B₁ := by
      rw [measureReal_def, hB₁_val]
      exact ENNReal.toReal_pos (hp a).ne' (p.apply_ne_top a)
    have hB₂_pos : 0 < (bernoulliMeasure p (PuncturedGroup G)).real B₂ := by
      rw [measureReal_def, hB₂_val]
      exact ENNReal.toReal_pos (hp b).ne' (p.apply_ne_top b)
    exact (mul_pos hB₁_pos hB₂_pos).ne' hprod_zero
  · intro hno
    classical
    rw [pullback_eq_coordShift, bernoulliMeasure_def]
    refine MeasureTheory.isStronglyMixing_coordShift_infinitePi p.toMeasure
      (injective_puncturedMap φ hφ) fun F₁ F₂ ↦ ?_
    have hpts : ∀ g ∈ F₁, ∀ᶠ n : ℕ in atTop,
        (puncturedMap φ hφ)^[n] g ∉ (F₂ : Set (PuncturedGroup G)) := fun g _ ↦
      eventually_notMem_iterate_of_not_isEventuallyPeriodicUnder (hno g) F₂.finite_toSet
    filter_upwards [(Filter.eventually_all_finset F₁).mpr hpts] with n hn
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy₁
    exact hn g hg hy₂

/-- **Punctured ergodicity.** If `φ : G →* G` is injective
and `1 : G` is the only eventually periodic element of `G` under `φ`, then the punctured pullback
system is ergodic with respect to `bernoulliMeasure p (PuncturedGroup G)`. -/
theorem ergodic_pullback_punctured {G A : Type*} [Group G] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (hA : 2 ≤ Fintype.card A) (p : PMF A)
    (hp : ∀ a, 0 < p a) (φ : G →* G) (hφ : Function.Injective φ)
    (hper : ∀ g : G, IsEventuallyPeriodicUnder φ g → g = 1) :
    Ergodic (pullback (A := A) (puncturedMap φ hφ)) (bernoulliMeasure p (PuncturedGroup G)) := by
  refine ((isStronglyMixing_pullback_punctured_iff hA p hp φ hφ).mpr fun g hg ↦ ?_).ergodic
  rw [isEventuallyPeriodicUnder_puncturedMap_iff] at hg
  exact g.2 (hper g.1 hg)

end PuncturedSpace

/-! ### 4. Concrete Sanity Checks on `Multiplicative ℤ` and `Bool` -/

section ConcreteSanity

/-- Squaring endomorphism `x ↦ x ^ 2` on `Multiplicative ℤ` (corresponding to `n ↦ 2 * n` on `ℤ`).
-/
def multIntSquareHom : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2

lemma multIntSquareHom_apply (x : Multiplicative ℤ) : multIntSquareHom x = x ^ 2 := rfl

lemma injective_multIntSquareHom : Function.Injective multIntSquareHom := by
  intro x y h
  have hadd : (2 : ℤ) * x.toAdd = (2 : ℤ) * y.toAdd := by
    have h' := congrArg Multiplicative.toAdd h
    simpa [multIntSquareHom_apply, toAdd_pow, nsmul_eq_mul] using h'
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hadd)

private lemma toAdd_multIntSquareHom_iterate (n : ℕ) (x : Multiplicative ℤ) :
    (multIntSquareHom^[n] x).toAdd = (2 : ℤ) ^ n * x.toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', multIntSquareHom_apply, toAdd_pow, nsmul_eq_mul, ih]
    ring

private lemma eq_one_of_isEventuallyPeriodicUnder_multIntSquareHom {x : Multiplicative ℤ}
    (hx : IsEventuallyPeriodicUnder multIntSquareHom x) : x = 1 := by
  obtain ⟨l, p, hp, hlp⟩ := isEventuallyPeriodicUnder_iff.mp hx
  have hadd := congrArg Multiplicative.toAdd hlp
  rw [toAdd_multIntSquareHom_iterate, toAdd_multIntSquareHom_iterate] at hadd
  have hmul : ((2 : ℤ) ^ (l + p) - (2 : ℤ) ^ l) * x.toAdd = 0 := by linarith
  have hpow_ne : (2 : ℤ) ^ (l + p) - (2 : ℤ) ^ l ≠ 0 := by
    have hlt : (2 : ℤ) ^ l < (2 : ℤ) ^ (l + p) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  rcases mul_eq_zero.mp hmul with h0 | hx0
  · exact (hpow_ne h0).elim
  · exact Multiplicative.toAdd.injective hx0

/-- Fair coin `PMF Bool` assigning probability `1 / 2` to each boolean. -/
noncomputable def fairBoolPMF : PMF Bool :=
  pmfOfPosReal (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by norm_num)

lemma fairBoolPMF_pos (b : Bool) : 0 < fairBoolPMF b :=
  pmfOfPosReal_pos (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by norm_num) b

/-- On `Multiplicative ℤ → Bool`, pullback along `x ↦ x ^ 2` preserves `fairBoolPMF` Bernoulli
measure. -/
theorem measurePreserving_pullback_multIntSquare_fairBool :
    MeasurePreserving (pullback (A := Bool) multIntSquareHom)
      (bernoulliMeasure fairBoolPMF (Multiplicative ℤ))
      (bernoulliMeasure fairBoolPMF (Multiplicative ℤ)) :=
  (measurePreserving_pullback_bernoulli_iff (by decide : 2 ≤ Fintype.card Bool)
    fairBoolPMF fairBoolPMF_pos multIntSquareHom).mpr injective_multIntSquareHom

/-- On `Multiplicative ℤ → Bool`, pullback along `x ↦ x ^ 2` is not ergodic for `fairBoolPMF`. -/
theorem not_ergodic_pullback_multIntSquare_fairBool :
    ¬ Ergodic (pullback (A := Bool) multIntSquareHom)
      (bernoulliMeasure fairBoolPMF (Multiplicative ℤ)) :=
  not_ergodic_pullback_bernoulli (by decide : 2 ≤ Fintype.card Bool)
    fairBoolPMF fairBoolPMF_pos multIntSquareHom

/-- On the punctured space `PuncturedGroup (Multiplicative ℤ) → Bool`, pullback along `x ↦ x ^ 2`
is strongly mixing for `fairBoolPMF`. -/
theorem isStronglyMixing_pullback_punctured_multIntSquare_fairBool :
    MeasureTheory.IsStronglyMixing
      (pullback (A := Bool) (puncturedMap multIntSquareHom injective_multIntSquareHom))
      (bernoulliMeasure fairBoolPMF (PuncturedGroup (Multiplicative ℤ))) := by
  refine (isStronglyMixing_pullback_punctured_iff (by decide : 2 ≤ Fintype.card Bool)
    fairBoolPMF fairBoolPMF_pos multIntSquareHom injective_multIntSquareHom).mpr fun g hg ↦ ?_
  rw [isEventuallyPeriodicUnder_puncturedMap_iff] at hg
  exact g.2 (eq_one_of_isEventuallyPeriodicUnder_multIntSquareHom hg)

/-- On the punctured space `PuncturedGroup (Multiplicative ℤ) → Bool`, pullback along `x ↦ x ^ 2`
is ergodic for `fairBoolPMF`. -/
theorem ergodic_pullback_punctured_multIntSquare_fairBool :
    Ergodic (pullback (A := Bool) (puncturedMap multIntSquareHom injective_multIntSquareHom))
      (bernoulliMeasure fairBoolPMF (PuncturedGroup (Multiplicative ℤ))) :=
  ergodic_pullback_punctured (by decide : 2 ≤ Fintype.card Bool) fairBoolPMF fairBoolPMF_pos
    multIntSquareHom injective_multIntSquareHom
    (fun _ hx ↦ eq_one_of_isEventuallyPeriodicUnder_multIntSquareHom hx)

/-- Inversion automorphism `x ↦ x⁻¹` on `Multiplicative ℤ`. -/
def multIntInvHom : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := x⁻¹
  map_one' := inv_one
  map_mul' x y := mul_inv x y

lemma injective_multIntInvHom : Function.Injective multIntInvHom := by
  intro x y h
  exact inv_injective h

/-- On the punctured space `PuncturedGroup (Multiplicative ℤ) → Bool`, pullback along inversion
`x ↦ x⁻¹` fails strong mixing because every punctured element has period `2`. -/
theorem not_isStronglyMixing_pullback_punctured_multIntInv_fairBool :
    ¬ MeasureTheory.IsStronglyMixing
      (pullback (A := Bool) (puncturedMap multIntInvHom injective_multIntInvHom))
      (bernoulliMeasure fairBoolPMF (PuncturedGroup (Multiplicative ℤ))) := by
  rw [isStronglyMixing_pullback_punctured_iff (by decide : 2 ≤ Fintype.card Bool)
    fairBoolPMF fairBoolPMF_pos multIntInvHom injective_multIntInvHom]
  push Not
  let g₀ : PuncturedGroup (Multiplicative ℤ) :=
    ⟨Multiplicative.ofAdd 1, fun h ↦ by
      have h0 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h
      omega⟩
  refine ⟨g₀, ?_⟩
  rw [isEventuallyPeriodicUnder_puncturedMap_iff]
  refine ⟨0, 2, by omega, ?_⟩
  change multIntInvHom (multIntInvHom g₀.1) = g₀.1
  exact inv_inv g₀.1

end ConcreteSanity

end Papers.arxiv_2607_06423
