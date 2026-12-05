module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Khoulane, Aziz El Ghazouani,
   M'hamed El Omari, "Time Reparametrization and Chaotic Dynamics in Conformable
   $C_0$-Semigroups", arXiv:2601.04105, https://arxiv.org/abs/2601.04105. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04105.ConformableTranslation
public import Papers.arxiv_2601_04105.ConformableChaos

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Weighted Conformable Translation Semigroups and Orbit Invariance

Formalizes Section 6.3 of Khoulane, El Ghazouani, and El Omari (`arXiv:2601.04105`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Weighted conformable translation operators
   $\mathcal{T}_{\alpha,\gamma}(t) = \gamma(t) \mathcal{T}_\alpha(t)$ and weighted classical
   left-translation semigroups $\gamma(t) \tau(t)$ (Definition 7).
2. Characterization of measurable multiplicative weights $\gamma : \mathbb{R}_+ \to (0, \infty)$
   as exponentials $\gamma(t) = e^{\kappa t}$ via Cauchy's functional equation.
3. Conjugacy $U_p \mathcal{T}_{\alpha,\gamma}(t) U_p^{-1} = \gamma(t) \tau(t)$ and equivalence
   of orbit density (Proposition 12), dense periodic points,
   hypercyclicity, and chaos between $\{\mathcal{T}_{\alpha,\gamma}(t)\}_{t \ge 0}$ and
   $\{\gamma(t) \tau(t)\}_{t \ge 0}$.

## Main declarations

* `weightedConformableTranslationOp`, `weightedConformableTranslationSemigroup`,
  `expWeightedConformableTranslationSemigroup`, `classicalWeightedLeftTranslationSemigroup`:
  weighted conformable and classical half-line translation semigroups.
* `exists_exp_eq_of_aemeasurable_mul_add`,
  `weightedConformableTranslationSemigroup_eq_exp_of_measurable`:
  measurable multiplicative cocycles satisfy $\gamma(t) = e^{\kappa t}$.
* `conformableLpIsometry_conj_weightedConformableTranslation`,
  `weightedConformableTranslationSemigroup_eq_similar`:
  intertwining identity $U_p \mathcal{T}_{\alpha,\gamma}(t) U_p^{-1} = \gamma(t) \tau(t)$.
* `orbit_dense_weightedConformableTranslation_iff`,
  `periodicPts_weightedConformableTranslation_iff`,
  `isClassicalHypercyclic_weightedConformableTranslation_iff`,
  `isClassicalChaotic_weightedConformableTranslation_iff`:
  transfer of dense orbits, dense periodic points, hypercyclicity, and Devaney chaos.

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 6.3 (Definition 7, L1159–1169):
    `weightedConformableTranslationOp`, `weightedConformableTranslationSemigroup`,
    `exists_exp_eq_of_aemeasurable_mul_add`, `expWeightedConformableTranslationSemigroup`,
    `weightedConformableTranslationSemigroup_eq_exp_of_measurable`.
  * Section 6.3 (Remark 7, L1171–1182):
    `conformableLpIsometry_conj_weightedConformableTranslation`,
    `weightedConformableTranslationSemigroup_eq_similar`,
    `periodicPts_weightedConformableTranslation_iff`,
    `isClassicalHypercyclic_weightedConformableTranslation_iff`,
    `isClassicalChaotic_weightedConformableTranslation_iff`.
  * Section 6.3 (Proposition 12, L1184–1195):
    `orbit_dense_weightedConformableTranslation_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### 1. Weighted Conformable and Classical Translation Semigroups -/

section WeightedTranslationSemigroups

/-- **Weighted conformable translation operator (Definition 7,
L1159–1169)**: $\mathcal{T}_{\alpha,\gamma}(t) = \gamma(t) \mathcal{T}_\alpha(t)$ on
$L^{p,\alpha}(\mathbb{R}_+)$. -/
@[expose] def weightedConformableTranslationOp {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (γ : ℝ≥0 → ℂ) (t : ℝ≥0) :
    ConformableLp ℂ p α (Set.Ioi 0) →L[ℂ] ConformableLp ℂ p α (Set.Ioi 0) :=
  γ t • conformableTranslationOp hα p hp t

/-- Pointwise evaluation of `weightedConformableTranslationOp`. -/
@[simp]
theorem weightedConformableTranslationOp_apply {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (γ : ℝ≥0 → ℂ) (t : ℝ≥0) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    weightedConformableTranslationOp hα p hp γ t f =
      γ t • conformableTranslationOp hα p hp t f := rfl

/-- Almost-everywhere evaluation
$(\mathcal{T}_{\alpha,\gamma}(t)f)(x) = \gamma(t)\, f((x^\alpha + t)^{1/\alpha})$ with respect to
$d^\alpha x$ on $(0, \infty)$. -/
theorem weightedConformableTranslationOp_ae_eq {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (γ : ℝ≥0 → ℂ) (t : ℝ≥0) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    weightedConformableTranslationOp hα p hp γ t f =ᵐ[conformableMeasure α (Set.Ioi 0)]
      fun x : ℝ ↦ γ t * f ((x ^ α + (t : ℝ)) ^ (1 / α)) := by
  have h1 := Lp.coeFn_smul (γ t) (conformableTranslationOp hα p hp t f)
  have h2 := conformableTranslationOp_ae_eq hα p hp t f
  filter_upwards [h1, h2] with x hx1 hx2
  rw [weightedConformableTranslationOp_apply, hx1, Pi.smul_apply, hx2, smul_eq_mul]

/-- Identity at $t = 0$ when $\gamma(0) = 1$: $\mathcal{T}_{\alpha,\gamma}(0) = \mathrm{Id}$. -/
theorem weightedConformableTranslationOp_zero {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1) :
    weightedConformableTranslationOp hα p hp γ 0 =
      ContinuousLinearMap.id ℂ (ConformableLp ℂ p α (Set.Ioi 0)) := by
  ext f : 1
  simp [hγ0]

/-- Semigroup law $\mathcal{T}_{\alpha,\gamma}(s + t) = \mathcal{T}_{\alpha,\gamma}(s) \circ
\mathcal{T}_{\alpha,\gamma}(t)$ under the multiplicative cocycle condition
$\gamma(s + t) = \gamma(s)\gamma(t)$ (Definition 7, L1167–1168). -/
theorem weightedConformableTranslationOp_add {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (s t : ℝ≥0) :
    weightedConformableTranslationOp hα p hp γ (s + t) =
      (weightedConformableTranslationOp hα p hp γ s).comp
        (weightedConformableTranslationOp hα p hp γ t) := by
  ext f : 1
  simp only [weightedConformableTranslationOp_apply, ContinuousLinearMap.comp_apply,
    conformableTranslationOp_add, map_smul, hγ_add, mul_smul]
  exact smul_comm (γ s) (γ t) _

/-- Weighted conformable translation bundled as a `StronglyContinuousSemigroup` for any
multiplicative weight $\gamma : \mathbb{R}_{\ge 0} \to \mathbb{C}$ continuous at $0$ with
$\gamma(0) = 1$. -/
@[expose] def weightedConformableTranslationSemigroup {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (hγ_cont : ContinuousAt γ 0) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (ConformableLp ℂ p α (Set.Ioi 0)) where
  toFun t := (weightedConformableTranslationOp hα p hp γ t).restrictScalars ℝ
  map_zero' := by
    ext f : 1
    exact congrArg (fun T ↦ T f) (weightedConformableTranslationOp_zero hα p hp hγ0)
  map_add' s t := by
    ext f : 1
    exact congrArg (fun T ↦ T f) (weightedConformableTranslationOp_add hα p hp hγ_add s t)
  continuousAt_zero' f :=
    hγ_cont.smul (conformableTranslationOp_continuousAt_zero hα p hp f)

/-- Pointwise evaluation of `weightedConformableTranslationSemigroup`. -/
@[simp]
theorem weightedConformableTranslationSemigroup_apply {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (hγ_cont : ContinuousAt γ 0)
    (t : ℝ≥0) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    weightedConformableTranslationSemigroup hα p hp hγ0 hγ_add hγ_cont t f =
      weightedConformableTranslationOp hα p hp γ t f := rfl

/-- `weightedConformableTranslationSemigroup` is $\mathbb{C}$-linear. -/
theorem weightedConformableTranslationSemigroup_isComplexLinear {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (hγ_cont : ContinuousAt γ 0) :
    (weightedConformableTranslationSemigroup hα p hp hγ0 hγ_add hγ_cont).IsComplexLinear :=
  (weightedConformableTranslationSemigroup hα p hp hγ0 hγ_add hγ_cont).isComplexLinear_iff.mpr
    fun t z f ↦ (weightedConformableTranslationOp hα p hp γ t).map_smul z f

/-- Classical weighted left-translation semigroup $\{\gamma(t)\tau(t)\}_{t \ge 0}$ on
$L^p(0, \infty)$ (`Confshyon.tex:1174-1178`). -/
@[expose] def classicalWeightedLeftTranslationSemigroup (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t)
    (hγ_cont : ContinuousAt γ 0) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (LpHalfLine p) where
  toFun t := (γ t • classicalLeftTranslationOp p hp t).restrictScalars ℝ
  map_zero' := by
    ext g : 1
    simp [hγ0]
  map_add' s t := by
    ext g : 1
    simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
      classicalLeftTranslationOp_add, ContinuousLinearMap.comp_apply, map_smul, hγ_add, mul_smul]
    exact smul_comm (γ s) (γ t) _
  continuousAt_zero' g :=
    hγ_cont.smul (classicalLeftTranslationOp_continuousAt_zero p hp g)

/-- Pointwise evaluation of `classicalWeightedLeftTranslationSemigroup`. -/
@[simp]
theorem classicalWeightedLeftTranslationSemigroup_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t)
    (hγ_cont : ContinuousAt γ 0) (t : ℝ≥0) (g : LpHalfLine p) :
    classicalWeightedLeftTranslationSemigroup p hp hγ0 hγ_add hγ_cont t g =
      γ t • classicalLeftTranslationOp p hp t g := rfl

/-- `classicalWeightedLeftTranslationSemigroup` is $\mathbb{C}$-linear. -/
theorem classicalWeightedLeftTranslationSemigroup_isComplexLinear (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (hγ_cont : ContinuousAt γ 0) :
    (classicalWeightedLeftTranslationSemigroup p hp hγ0 hγ_add hγ_cont).IsComplexLinear :=
  (classicalWeightedLeftTranslationSemigroup p hp hγ0 hγ_add hγ_cont).isComplexLinear_iff.mpr
    fun t z g ↦ (γ t • classicalLeftTranslationOp p hp t).map_smul z g

/-- Specialization to the exponential weight $\gamma(t) = e^{\kappa t}$ (`Confshyon.tex:1168`). -/
@[expose] def expWeightedConformableTranslationSemigroup {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (κ : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (ConformableLp ℂ p α (Set.Ioi 0)) :=
  weightedConformableTranslationSemigroup hα p hp
    (γ := fun t : ℝ≥0 ↦ Complex.exp ((κ * (t : ℝ) : ℝ) : ℂ))
    (by simp)
    (fun s t ↦ by
      simp only [NNReal.coe_add, mul_add, Complex.ofReal_add, Complex.exp_add])
    ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul NNReal.continuous_coe))).continuousAt)

/-- Pointwise evaluation of `expWeightedConformableTranslationSemigroup`. -/
@[simp]
theorem expWeightedConformableTranslationSemigroup_apply {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (κ : ℝ) (t : ℝ≥0)
    (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    expWeightedConformableTranslationSemigroup hα p hp κ t f =
      Complex.exp ((κ * (t : ℝ) : ℝ) : ℂ) • conformableTranslationOp hα p hp t f := rfl

end WeightedTranslationSemigroups

/-! ### 2. Measurable Multiplicative Weights and Exponential Characterization -/

section MeasurableWeights

/-- **Measurable multiplicative cocycle characterization (Definition 7,
L1160–1168)**: any measurable positive function $\gamma : [0, \infty) \to (0, \infty)$ satisfying
$\gamma(s + t) = \gamma(s)\gamma(t)$ for all $s, t \ge 0$ is an exponential
$\gamma(t) = e^{\kappa t}$ for some $\kappa \in \mathbb{R}$. -/
theorem exists_exp_eq_of_aemeasurable_mul_add {γ : ℝ → ℝ}
    (hγ_pos : ∀ t : ℝ, 0 ≤ t → 0 < γ t)
    (hγ_meas : AEMeasurable γ (volume.restrict (Set.Ioi (0 : ℝ))))
    (hγ_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → γ (s + t) = γ s * γ t) :
    ∃ κ : ℝ, ∀ t : ℝ, 0 ≤ t → γ t = Real.exp (κ * t) := by
  have hγ0_pos : 0 < γ 0 := hγ_pos 0 le_rfl
  have hγ0 : γ 0 = 1 := by
    have h := hγ_add 0 0 le_rfl le_rfl
    rw [add_zero] at h
    exact (mul_left_cancel₀ hγ0_pos.ne' (by simpa [mul_one] using h.symm))
  let γ_ext : ℝ → ℝ := fun x ↦ if 0 ≤ x then γ x else (γ (-x))⁻¹
  have hγ_ext_nonneg : ∀ {x : ℝ}, 0 ≤ x → γ_ext x = γ x := fun {x} hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hγ_ext_neg : ∀ {x : ℝ}, x < 0 → γ_ext x = (γ (-x))⁻¹ := fun {x} hx ↦
    ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_ge h)
  have hγ_ext_mul_nonneg : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      γ_ext (a - b) = γ a * (γ b)⁻¹ := fun {a b} ha hb ↦ by
    by_cases hba : b ≤ a
    · have hab0 : 0 ≤ a - b := sub_nonneg.mpr hba
      rw [hγ_ext_nonneg hab0]
      have h := hγ_add (a - b) b hab0 hb
      rw [sub_add_cancel] at h
      exact (eq_mul_inv_iff_mul_eq₀ (hγ_pos b hb).ne').mpr h.symm
    · have hlt : a - b < 0 := sub_neg.mpr (lt_of_not_ge hba)
      have hba0 : 0 ≤ b - a := sub_nonneg.mpr (le_of_not_ge hba)
      rw [hγ_ext_neg hlt, neg_sub]
      have h := hγ_add a (b - a) ha hba0
      rw [add_sub_cancel] at h
      rw [h, mul_inv, mul_inv_cancel_left₀ (hγ_pos a ha).ne']
  have hγ_ext_add : ∀ x y : ℝ, γ_ext (x + y) = γ_ext x * γ_ext y := fun x y ↦ by
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [hγ_ext_nonneg (add_nonneg hx hy), hγ_ext_nonneg hx, hγ_ext_nonneg hy, hγ_add x y hx hy]
    · have hny : 0 ≤ -y := neg_nonneg.mpr hy.le
      rw [hγ_ext_nonneg hx, hγ_ext_neg hy, ← sub_neg_eq_add]
      exact hγ_ext_mul_nonneg hx hny
    · have hnx : 0 ≤ -x := neg_nonneg.mpr hx.le
      rw [add_comm, hγ_ext_neg hx, hγ_ext_nonneg hy, mul_comm, ← sub_neg_eq_add]
      exact hγ_ext_mul_nonneg hy hnx
    · have hsum : x + y < 0 := add_neg hx hy
      have hnx : 0 ≤ -x := neg_nonneg.mpr hx.le
      have hny : 0 ≤ -y := neg_nonneg.mpr hy.le
      rw [hγ_ext_neg hsum, hγ_ext_neg hx, hγ_ext_neg hy, neg_add, hγ_add (-x) (-y) hnx hny,
        mul_inv]
  have hIci_ae : (Set.Ici (0 : ℝ)) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
    rw [ae_eq_set]
    refine ⟨?_, by simp⟩
    rw [Set.Ici_sdiff_Ioi]
    simp
  have hIci_eq : volume.restrict (Set.Ici (0 : ℝ)) = volume.restrict (Set.Ioi (0 : ℝ)) :=
    Measure.restrict_congr_set hIci_ae
  have hmeas_Ici : AEMeasurable γ_ext (volume.restrict (Set.Ici (0 : ℝ))) := by
    rw [hIci_eq]
    refine hγ_meas.congr ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
    exact Eventually.of_forall fun x (hx : 0 < x) ↦ (hγ_ext_nonneg hx.le).symm
  have hneg_map : Measure.map Neg.neg (volume.restrict (Set.Iio (0 : ℝ))) =
      volume.restrict (Set.Ioi (0 : ℝ)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs]
    have hset : Neg.neg ⁻¹' s ∩ Set.Iio (0 : ℝ) = Neg.neg ⁻¹' (s ∩ Set.Ioi (0 : ℝ)) := by
      ext x; simp
    rw [hset, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Ioi),
      Measure.map_neg_eq_self volume]
  have hqmp : QuasiMeasurePreserving Neg.neg (volume.restrict (Set.Iio (0 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ⟨measurable_neg.aemeasurable, by rw [hneg_map]⟩
  have hmeas_Iio : AEMeasurable γ_ext (volume.restrict (Set.Iio (0 : ℝ))) := by
    refine (hγ_meas.comp_quasiMeasurePreserving hqmp).inv.congr
      ((ae_restrict_iff' measurableSet_Iio).mpr ?_)
    exact Eventually.of_forall fun x (hx : x < 0) ↦ (hγ_ext_neg hx).symm
  have hvol_split : volume =
      volume.restrict (Set.Ici (0 : ℝ)) + volume.restrict (Set.Iio (0 : ℝ)) := by
    rw [← Measure.restrict_union (disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1)
      measurableSet_Iio, Set.Ici_union_Iio, Measure.restrict_univ]
  have hγ_ext_meas : AEMeasurable γ_ext volume := by
    rw [hvol_split]
    exact aemeasurable_add_measure_iff.mpr ⟨hmeas_Ici, hmeas_Iio⟩
  rcases (Real.exp_cauchy_aemeasurable_iff).mp ⟨hγ_ext_meas, hγ_ext_add⟩ with hzero | ⟨κ, hκ⟩
  · have h1 := hzero 0
    rw [hγ_ext_nonneg le_rfl, hγ0] at h1
    exact absurd h1 one_ne_zero
  · refine ⟨κ, fun t ht ↦ ?_⟩
    rw [← hγ_ext_nonneg ht, hκ t]

/-- **Semigroup representation for measurable multiplicative weights
(Definition 7, L1160–1169)**: every measurable positive cocycle
$\gamma : \mathbb{R}_{\ge 0} \to (0, \infty)$ satisfying $\gamma(s + t) = \gamma(s)\gamma(t)$ has
exponential form $\gamma(t) = e^{\kappa t}$ for some $\kappa \in \mathbb{R}$, hence defines a
strongly continuous semigroup coinciding with `expWeightedConformableTranslationSemigroup`. -/
theorem weightedConformableTranslationSemigroup_eq_exp_of_measurable {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {γ : ℝ≥0 → ℝ}
    (hγ_pos : ∀ t : ℝ≥0, 0 < γ t) (hγ_meas : Measurable γ)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) :
    ∃ (κ : ℝ) (hγ0 : ((γ 0 : ℝ) : ℂ) = 1)
      (hγ_cadd : ∀ s t : ℝ≥0, ((γ (s + t) : ℝ) : ℂ) = (γ s : ℂ) * (γ t : ℂ))
      (hγ_cont : ContinuousAt (fun t : ℝ≥0 ↦ (γ t : ℂ)) 0),
      (∀ t : ℝ≥0, γ t = Real.exp (κ * (t : ℝ))) ∧
        weightedConformableTranslationSemigroup hα p hp hγ0 hγ_cadd hγ_cont =
          expWeightedConformableTranslationSemigroup hα p hp κ := by
  let γR : ℝ → ℝ := fun t ↦ γ t.toNNReal
  have hγR_pos : ∀ t : ℝ, 0 ≤ t → 0 < γR t := fun t _ ↦ hγ_pos t.toNNReal
  have hγR_meas : AEMeasurable γR (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hγ_meas.comp continuous_real_toNNReal.measurable).aemeasurable
  have hγR_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → γR (s + t) = γR s * γR t := fun s t hs ht ↦ by
    dsimp only [γR]
    rw [Real.toNNReal_add hs ht, hγ_add]
  obtain ⟨κ, hκ⟩ := exists_exp_eq_of_aemeasurable_mul_add hγR_pos hγR_meas hγR_add
  have hγ_exp : ∀ t : ℝ≥0, γ t = Real.exp (κ * (t : ℝ)) := fun t ↦ by
    have ht := hκ (t : ℝ) t.2
    dsimp only [γR] at ht
    rwa [Real.toNNReal_coe] at ht
  have hγ_c_eq : (fun t : ℝ≥0 ↦ (γ t : ℂ)) =
      fun t : ℝ≥0 ↦ Complex.exp ((κ * (t : ℝ) : ℝ) : ℂ) := by
    ext t
    rw [hγ_exp t, Complex.ofReal_exp, Complex.ofReal_mul]
  have hγ0 : ((γ 0 : ℝ) : ℂ) = 1 := by
    rw [hγ_exp 0]
    simp
  have hγ_cadd : ∀ s t : ℝ≥0, ((γ (s + t) : ℝ) : ℂ) = (γ s : ℂ) * (γ t : ℂ) := fun s t ↦ by
    simp only [hγ_add, Complex.ofReal_mul]
  have hγ_cont : ContinuousAt (fun t : ℝ≥0 ↦ (γ t : ℂ)) 0 := by
    rw [hγ_c_eq]
    exact (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul NNReal.continuous_coe))).continuousAt
  refine ⟨κ, hγ0, hγ_cadd, hγ_cont, hγ_exp, ?_⟩
  ext t f : 2
  simp [hγ_c_eq]

end MeasurableWeights

/-! ### 3. Conjugacy and Orbit, Periodic-Point, Hypercyclicity, and Chaos Transfer -/

section WeightedConjugacyAndChaos

private lemma homeomorph_dense_image_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : Dense (e '' s) ↔ Dense s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have himg : e.symm '' (e '' s) = s := by
      ext x; simp
    rw [← himg, dense_iff_closure_eq, ← e.symm.image_closure, h.closure_eq,
      Set.image_univ_of_surjective e.symm.surjective]
  · rw [dense_iff_closure_eq, ← e.image_closure, h.closure_eq,
      Set.image_univ_of_surjective e.surjective]

/-- **Conjugacy of weighted translations (`Confshyon.tex:1174-1177`)**:
$U_p \mathcal{T}_{\alpha,\gamma}(t) U_p^{-1} = \gamma(t) \tau(t)$ on $L^p(0, \infty)$. -/
theorem conformableLpIsometry_conj_weightedConformableTranslation {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (γ : ℝ≥0 → ℂ) (t : ℝ≥0) (g : LpHalfLine p) :
    conformableLpIsometry hα p hp
        (weightedConformableTranslationOp hα p hp γ t
          ((conformableLpIsometry hα p hp).symm g)) =
      γ t • classicalLeftTranslationOp p hp t g := by
  simp

/-- Semigroup-level similarity identity: `weightedConformableTranslationSemigroup` is conjugate
to `classicalWeightedLeftTranslationSemigroup` along `conformableLpIsometrySymmRealEquiv`. -/
theorem weightedConformableTranslationSemigroup_eq_similar {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (hγ_cont : ContinuousAt γ 0) :
    weightedConformableTranslationSemigroup hα p hp hγ0 hγ_add hγ_cont =
      (classicalWeightedLeftTranslationSemigroup p hp hγ0 hγ_add hγ_cont).similar
        (conformableLpIsometrySymmRealEquiv hα p hp) := by
  ext t f : 2
  simp [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_apply_apply]

/-- **Orbit invariance under conformable transfer (Proposition 12,
L1184–1195)**: the orbit $\{\mathcal{T}_{\alpha,\gamma}(t) f : t \ge 0\}$ is dense in
$L^{p,\alpha}(\mathbb{R}_+)$ if and only if the orbit $\{\gamma(t)\tau(t)(U_p f) : t \ge 0\}$
is dense in $L^p(0, \infty)$. -/
theorem orbit_dense_weightedConformableTranslation_iff {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (γ : ℝ≥0 → ℂ)
    (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    Dense (Set.range fun t : ℝ≥0 ↦ weightedConformableTranslationOp hα p hp γ t f) ↔
      Dense (Set.range fun t : ℝ≥0 ↦
        γ t • classicalLeftTranslationOp p hp t (conformableLpIsometry hα p hp f)) := by
  let U := conformableLpIsometry hα p hp
  have himg : U '' (Set.range fun t : ℝ≥0 ↦ weightedConformableTranslationOp hα p hp γ t f) =
      Set.range fun t : ℝ≥0 ↦ γ t • classicalLeftTranslationOp p hp t (U f) := by
    ext g
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      simp [U]
    · rintro ⟨t, rfl⟩
      refine ⟨weightedConformableTranslationOp hα p hp γ t f, ⟨t, rfl⟩, ?_⟩
      simp [U]
  rw [← himg]
  exact (homeomorph_dense_image_iff U.toHomeomorph _).symm

/-- **Periodic-point invariance under weighted conformable transfer (`Confshyon.tex:1179-1181`)**:
the periodic points of $\mathcal{T}_{\alpha,\gamma}$ are dense in $L^{p,\alpha}(\mathbb{R}_+)$
iff the periodic points of $\gamma(t)\tau(t)$ are dense in $L^p(0, \infty)$. -/
theorem periodicPts_weightedConformableTranslation_iff {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (γ : ℝ≥0 → ℂ) :
    Dense {f : ConformableLp ℂ p α (Set.Ioi 0) |
        ∃ t : ℝ≥0, 0 < t ∧ weightedConformableTranslationOp hα p hp γ t f = f} ↔
      Dense {g : LpHalfLine p |
        ∃ t : ℝ≥0, 0 < t ∧ γ t • classicalLeftTranslationOp p hp t g = g} := by
  let U := conformableLpIsometry hα p hp
  have himg : U '' {f : ConformableLp ℂ p α (Set.Ioi 0) |
        ∃ t : ℝ≥0, 0 < t ∧ weightedConformableTranslationOp hα p hp γ t f = f} =
      {g : LpHalfLine p | ∃ t : ℝ≥0, 0 < t ∧ γ t • classicalLeftTranslationOp p hp t g = g} := by
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, ⟨t, ht, htf⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      have h1 := congrArg U htf
      simpa [U] using h1
    · rintro ⟨t, ht, htg⟩
      refine ⟨U.symm g, ⟨t, ht, ?_⟩, U.apply_symm_apply g⟩
      apply U.injective
      simpa [U] using htg
  rw [← himg]
  exact (homeomorph_dense_image_iff U.toHomeomorph _).symm

/-- **Hypercyclicity transfer for weighted conformable translation (`Confshyon.tex:1179-1181`)**:
`weightedConformableTranslationSemigroup` is hypercyclic if and only if
`classicalWeightedLeftTranslationSemigroup` is hypercyclic. -/
theorem isClassicalHypercyclic_weightedConformableTranslation_iff {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (hγ_cont : ContinuousAt γ 0) :
    IsClassicalHypercyclic
        (weightedConformableTranslationSemigroup hα p hp hγ0 hγ_add hγ_cont) ↔
      IsClassicalHypercyclic
        (classicalWeightedLeftTranslationSemigroup p hp hγ0 hγ_add hγ_cont) := by
  simp only [isClassicalHypercyclic_iff, isClassicalHypercyclicVector_iff,
    classicalOrbit_def]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨conformableLpIsometry hα p hp f,
      (orbit_dense_weightedConformableTranslation_iff hα p hp γ f).mp hf⟩
  · rintro ⟨g, hg⟩
    refine ⟨(conformableLpIsometry hα p hp).symm g,
      (orbit_dense_weightedConformableTranslation_iff hα p hp γ _).mpr ?_⟩
    simpa using hg

/-- **Chaos transfer for weighted conformable translation (`Confshyon.tex:1179-1181`)**:
`weightedConformableTranslationSemigroup` is chaotic (hypercyclic with dense periodic points)
if and only if `classicalWeightedLeftTranslationSemigroup` is chaotic. -/
theorem isClassicalChaotic_weightedConformableTranslation_iff {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {γ : ℝ≥0 → ℂ} (hγ0 : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t) (hγ_cont : ContinuousAt γ 0) :
    IsClassicalChaotic
        (weightedConformableTranslationSemigroup hα p hp hγ0 hγ_add hγ_cont) ↔
      IsClassicalChaotic
        (classicalWeightedLeftTranslationSemigroup p hp hγ0 hγ_add hγ_cont) := by
  rw [isClassicalChaotic_iff, isClassicalChaotic_iff,
    isClassicalHypercyclic_weightedConformableTranslation_iff hα p hp hγ0 hγ_add hγ_cont,
    classicalPeriodicPts_def, classicalPeriodicPts_def]
  simp only [weightedConformableTranslationSemigroup_apply,
    classicalWeightedLeftTranslationSemigroup_apply, weightedConformableTranslationOp_apply]
  exact and_congr_right fun _ ↦
    periodicPts_weightedConformableTranslation_iff hα p hp γ

/-- Non-vacuity and concrete witness for Section 6.3: for every $\alpha > 0$, $1 \le p < \infty$,
and $\kappa \in \mathbb{R}$, $L^{p,\alpha}(\mathbb{R}_+)$ is nontrivial,
`expWeightedConformableTranslationSemigroup` is a $\mathbb{C}$-linear strongly continuous
semigroup arising from the measurable positive multiplicative cocycle
$\gamma(t) = e^{\kappa t}$ via `weightedConformableTranslationSemigroup_eq_exp_of_measurable`, and
is conjugate to `classicalWeightedLeftTranslationSemigroup` via `conformableLpIsometry`. -/
theorem expWeightedConformableTranslationSemigroup_nonvacuity {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (κ : ℝ) :
    Nontrivial (ConformableLp ℂ p α (Set.Ioi 0)) ∧
      (expWeightedConformableTranslationSemigroup hα p hp κ).IsComplexLinear ∧
      (∃ (hγ0 : ((Real.exp (κ * ((0 : ℝ≥0) : ℝ)) : ℝ) : ℂ) = 1)
        (hγ_cadd : ∀ s t : ℝ≥0,
          ((Real.exp (κ * ((s + t : ℝ≥0) : ℝ)) : ℝ) : ℂ) =
            (Real.exp (κ * (s : ℝ)) : ℂ) * (Real.exp (κ * (t : ℝ)) : ℂ))
        (hγ_cont : ContinuousAt (fun t : ℝ≥0 ↦ (Real.exp (κ * (t : ℝ)) : ℂ)) 0),
        weightedConformableTranslationSemigroup hα p hp hγ0 hγ_cadd hγ_cont =
          expWeightedConformableTranslationSemigroup hα p hp κ ∧
        expWeightedConformableTranslationSemigroup hα p hp κ =
          (classicalWeightedLeftTranslationSemigroup p hp hγ0 hγ_cadd hγ_cont).similar
            (conformableLpIsometrySymmRealEquiv hα p hp)) := by
  have hp_ne_zero : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hs_vol : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    simp
  have hmem : MemLp ((Set.Ioo (0 : ℝ) 1).indicator fun _ : ℝ ↦ (1 : ℂ)) p
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (memLp_indicator_const p measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
      (Or.inr hs_vol)).mono_measure Measure.restrict_le_self
  let g : LpHalfLine p := hmem.toLp _
  have hg_ne : g ≠ 0 := by
    intro hg
    have hnorm0 : eLpNorm g p (volume.restrict (Set.Ioi (0 : ℝ))) = 0 := by
      rw [hg, eLpNorm_congr_ae (Lp.coeFn_zero ℂ p _), eLpNorm_zero]
    have hnorm1 : eLpNorm g p (volume.restrict (Set.Ioi (0 : ℝ))) = 1 := by
      rw [eLpNorm_congr_ae hmem.coeFn_toLp,
        eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet hp_ne_zero hp,
        Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo]
      simp
    rw [hnorm0] at hnorm1
    exact zero_ne_one hnorm1
  let f : ConformableLp ℂ p α (Set.Ioi 0) := (conformableLpIsometry hα p hp).symm g
  have hf_ne : f ≠ 0 := by
    intro hf
    apply hg_ne
    have h1 := congrArg (conformableLpIsometry hα p hp) hf
    simpa [f] using h1
  have hnontriv : Nontrivial (ConformableLp ℂ p α (Set.Ioi 0)) := ⟨⟨f, 0, hf_ne⟩⟩
  let γ : ℝ≥0 → ℝ := fun t : ℝ≥0 ↦ Real.exp (κ * (t : ℝ))
  have hγ_pos : ∀ t : ℝ≥0, 0 < γ t := fun t ↦ Real.exp_pos _
  have hγ_meas : Measurable γ :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable
  have hγ_add : ∀ s t : ℝ≥0, γ (s + t) = γ s * γ t := fun s t ↦ by
    dsimp only [γ]
    rw [NNReal.coe_add, mul_add, Real.exp_add]
  obtain ⟨κ', hγ0, hγ_cadd, hγ_cont, hγ_exp, hsg_eq⟩ :=
    weightedConformableTranslationSemigroup_eq_exp_of_measurable hα p hp hγ_pos hγ_meas hγ_add
  have hκ_eq : κ' = κ := by
    have h1 := hγ_exp 1
    dsimp only [γ] at h1
    simp only [NNReal.coe_one, mul_one] at h1
    exact Real.exp_injective h1.symm
  subst κ'
  refine ⟨hnontriv, weightedConformableTranslationSemigroup_isComplexLinear hα p hp _ _ _,
    hγ0, hγ_cadd, hγ_cont, hsg_eq, ?_⟩
  rw [← hsg_eq]
  exact weightedConformableTranslationSemigroup_eq_similar hα p hp hγ0 hγ_cadd hγ_cont

end WeightedConjugacyAndChaos

end Papers.arxiv_2601_04105
