module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769 (v2),
   https://arxiv.org/abs/2606.06769v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2606_06769.MainTheorem
import Papers.arxiv_2606_06769.MinimalCompleteClass
public import Papers.arxiv_2606_06769.MinimalCompleteDefs

/-!
# Examples of Complete and Minimal Complete Classes (`sec:examples`)

Section 6 examples from `arXiv:2606.06769v2`:
1. **Bounded multivariate mean** (`main.tex:337-342`): `X = B^d`, `Φ = Subtype.val`, `S = ε B^d`
   (`0 ≤ ε < 1`), giving `𝒳 = B^d`, `σ = ε ‖λ‖₂`, `Λ = (1 + ε)⁻¹ B^d`, and `Λ^⋆ = Λ`.
2. **Median** (`main.tex:344-352`): `X = ℝ`, `q ∈ ℝ`, `Φ(x) = ![1_{x < q}, 1_{q < x}]`,
   `S = (-∞, 1 / 2]^2`, giving `𝒳 = ℝ`, `σ = (a + b) / 2` (`a, b ≥ 0`), `Λ = {a, b ≥ 0, a + b ≤ 2}`,
   and `Λ^⋆ = {λ ∈ Λ | λ 0 = 0 ∨ λ 1 = 0} ⊂ Λ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_06769

/-! ### Shared Measure and Euclidean Norm Helpers -/

section Helpers

private lemma dirac_mem_singleHyp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (a : X) (ha : Phi a ∈ S) : Measure.dirac a ∈ singleHyp Phi S := by
  refine mem_singleHyp_iff.mpr
    ⟨inferInstance, integrable_dirac' hPhi.stronglyMeasurable (by simp), ?_⟩
  rwa [integral_dirac' _ _ hPhi.stronglyMeasurable]

private lemma half_dirac_mem_singleHyp {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (a b : X) (hmean : (1 / 2 : ℝ) • Phi a + (1 / 2 : ℝ) • Phi b ∈ S) :
    ∃ P ∈ singleHyp Phi S, 0 < P {a} := by
  let P : Measure X := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hsm := hPhi.stronglyMeasurable
  have hda : Integrable Phi ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac' hsm (by simp)).smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤)
  have hdb : Integrable Phi ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac' hsm (by simp)).smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤)
  have hm : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hP_mean : ∫ x, Phi x ∂P = (1 / 2 : ℝ) • Phi a + (1 / 2 : ℝ) • Phi b := by
    rw [integral_add_measure hda hdb, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hsm, integral_dirac' _ _ hsm, hm]
  have hP_pos : 0 < P {a} := lt_of_lt_of_le (ENNReal.div_pos one_ne_zero (by norm_num))
    (calc (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * Measure.dirac a {a} := by
            rw [Measure.dirac_apply_of_mem (Set.mem_singleton a), mul_one]
      _ ≤ P {a} := le_self_add)
  exact ⟨P, mem_singleHyp_iff.mpr ⟨hP_prob, hda.add_measure hdb, hP_mean.symm ▸ hmean⟩, hP_pos⟩

private lemma dotProduct_self_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma abs_dotProduct_le_sqrt {d : ℕ} (u v : Fin d → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt (by simpa only [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u v)

private lemma sqrt_smul_dotProduct {d : ℕ} (a : ℝ) (u : Fin d → ℝ) :
    Real.sqrt ((a • u) ⬝ᵥ (a • u)) = |a| * Real.sqrt (u ⬝ᵥ u) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private lemma sqrt_add_dotProduct_le {d : ℕ} (u v : Fin d → ℝ) :
    Real.sqrt ((u + v) ⬝ᵥ (u + v)) ≤ Real.sqrt (u ⬝ᵥ u) + Real.sqrt (v ⬝ᵥ v) := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_comm v u, add_sq,
    Real.sq_sqrt (dotProduct_self_nonneg u), Real.sq_sqrt (dotProduct_self_nonneg v)]
  linarith [(le_abs_self _).trans (abs_dotProduct_le_sqrt u v)]

private lemma dotProduct_self_eq_zero_iff {d : ℕ} (u : Fin d → ℝ) : u ⬝ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (u j)).mp (h : ∑ j, u j * u j = 0) i (Finset.mem_univ i))

private lemma exists_unitBall_dotProduct_eq_sqrt {d : ℕ} (v : Fin d → ℝ) :
    ∃ x : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1}, v ⬝ᵥ x.1 = Real.sqrt (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · exact ⟨⟨0, by simp⟩, by simp [hv]⟩
  · let r : ℝ := Real.sqrt (v ⬝ᵥ v)
    have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dotProduct_self_nonneg v)
      (Ne.symm fun h0 ↦ hv ((dotProduct_self_eq_zero_iff v).mp h0))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    refine ⟨⟨r⁻¹ • v, by rw [sqrt_smul_dotProduct, abs_of_pos (inv_pos.mpr hr_pos),
      inv_mul_cancel₀ hr_pos.ne']⟩, ?_⟩
    rw [dotProduct_smul, smul_eq_mul, show v ⬝ᵥ v = r ^ 2 from (Real.sq_sqrt hpos.le).symm,
      Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne']

private lemma ereal_eq_top_of_forall_coe_le {a : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ a) :
    a = ⊤ := by
  by_contra hne
  have hbot : a ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot 0 (le_bot_iff.mp (hb ▸ h 0))
  let m : ℝ := a.toReal
  have hlt := h (m + 1)
  rw [← EReal.coe_toReal hne hbot, EReal.coe_le_coe_iff] at hlt; linarith

end Helpers

/-! ### Example 1: Bounded Multivariate Mean (`main.tex:337-342`) -/

section BoundedMultivariateMean

private lemma standardBorelSpace_unitBall (d : ℕ) :
    StandardBorelSpace {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} := by
  have hcont : Continuous fun x : Fin d → ℝ ↦ Real.sqrt (x ⬝ᵥ x) :=
    Continuous.sqrt (by
      simp only [dotProduct]
      have hsum : ∀ s : Finset (Fin d), Continuous fun x : Fin d → ℝ ↦ ∑ i ∈ s, x i * x i := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          have hmul : Continuous fun x : Fin d → ℝ ↦ x a * x a :=
            (continuous_apply a).mul (continuous_apply a)
          have hadd : Continuous fun x : Fin d → ℝ ↦ x a * x a + ∑ i ∈ s, x i * x i :=
            hmul.add ih
          simpa only [Finset.sum_insert ha] using hadd
      exact hsum Finset.univ)
  exact (isClosed_le hcont continuous_const).measurableSet.standardBorel

/-- The Euclidean ball `{y : Fin d → ℝ | √(y · y) ≤ ε}` is convex for all `d` and `ε`. -/
theorem boundedBall_convex (d : ℕ) (ε : ℝ) :
    Convex ℝ {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} := by
  intro x hx y hy a b ha hb hab
  change Real.sqrt ((a • x + b • y) ⬝ᵥ (a • x + b • y)) ≤ ε
  calc Real.sqrt ((a • x + b • y) ⬝ᵥ (a • x + b • y))
      ≤ Real.sqrt ((a • x) ⬝ᵥ (a • x)) + Real.sqrt ((b • y) ⬝ᵥ (b • y)) :=
        sqrt_add_dotProduct_le _ _
    _ = a * Real.sqrt (x ⬝ᵥ x) + b * Real.sqrt (y ⬝ᵥ y) := by
        rw [sqrt_smul_dotProduct, sqrt_smul_dotProduct, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ (a + b) * ε := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = ε := by rw [hab, one_mul]

/-- Nonemptiness of the single-step bounded multivariate mean hypothesis `ℋ_{Φ, S}` for
`ε ≥ 0`. -/
theorem boundedBall_singleHyp_nonempty (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (singleHyp (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}).Nonempty := by
  let x₀ : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} := ⟨0, by simp⟩
  exact ⟨Measure.dirac x₀, dirac_mem_singleHyp measurable_subtype_coe x₀ (by simpa [x₀] using hε0)⟩

/-- Nonemptiness of the conditional sequential bounded multivariate mean hypothesis `ℋ_{Φ, S}^∞`
for `ε ≥ 0`. -/
theorem boundedBall_condHyp_nonempty (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (condHyp (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}).Nonempty :=
  condHyp_nonempty_of_singleHyp measurable_subtype_coe (boundedBall_singleHyp_nonempty d hε0)

/-- The effective domain `𝒳_{Φ, S}` of the bounded multivariate mean example equals `B^d`. -/
theorem boundedBall_effDomain_eq_univ (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    effDomain (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ mem_effDomain_iff.mpr ?_
  let nx : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} := ⟨-x.1, by simpa using x.2⟩
  refine half_dirac_mem_singleHyp measurable_subtype_coe x nx ?_
  rw [show (1 / 2 : ℝ) • x.1 + (1 / 2 : ℝ) • nx.1 = 0 by simp [nx]]
  change Real.sqrt ((0 : Fin d → ℝ) ⬝ᵥ 0) ≤ ε; simpa using hε0

private lemma affineSpan_unitBall_eq_top (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (affineSpan ℝ ((Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ) ''
      effDomain (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}) : Set (Fin d → ℝ)) = Set.univ := by
  rw [boundedBall_effDomain_eq_univ d hε0, Set.image_univ]
  refine Set.eq_univ_of_forall fun y ↦ ?_
  have h0_mem : (0 : Fin d → ℝ) ∈ affineSpan ℝ (Set.range
      (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)) :=
    subset_affineSpan ℝ _ ⟨⟨0, by simp⟩, rfl⟩
  by_cases hy0 : y = 0
  · simpa [hy0] using h0_mem
  · let r : ℝ := Real.sqrt (y ⬝ᵥ y)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (dotProduct_self_nonneg y)
      (Ne.symm fun h ↦ hy0 ((dotProduct_self_eq_zero_iff y).mp h)))
    let u : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} := ⟨r⁻¹ • y, by
      rw [sqrt_smul_dotProduct, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']⟩
    rw [show y = r • (u.1 -ᵥ (0 : Fin d → ℝ)) +ᵥ (0 : Fin d → ℝ) by
      simp [u, r, smul_smul, mul_inv_cancel₀ hr_pos.ne']]
    exact AffineSubspace.smul_vsub_vadd_mem _ r (subset_affineSpan ℝ _ ⟨u, rfl⟩) h0_mem h0_mem

/-- The support function of the bounded multivariate mean hypothesis is `σ_{Φ, S}(λ) = ε ‖λ‖₂`. -/
theorem boundedBall_supportFun (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (lam : Fin d → ℝ) :
    supportFun (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} lam =
      ((ε * Real.sqrt (lam ⬝ᵥ lam) : ℝ) : EReal) := by
  let Phi : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ := Subtype.val
  let S : Set (Fin d → ℝ) := {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}
  change supportFun Phi S lam = _
  rw [supportFun_apply, affineSpan_unitBall_eq_top d hε0, Set.inter_univ]
  refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · calc lam ⬝ᵥ y ≤ Real.sqrt (lam ⬝ᵥ lam) * Real.sqrt (y ⬝ᵥ y) :=
          (le_abs_self _).trans (abs_dotProduct_le_sqrt lam y)
      _ ≤ ε * Real.sqrt (lam ⬝ᵥ lam) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg _)
  · obtain ⟨u, hu⟩ := exists_unitBall_dotProduct_eq_sqrt lam
    have hy_mem : (ε • u.1) ∈ S := by
      change Real.sqrt ((ε • u.1) ⬝ᵥ (ε • u.1)) ≤ ε
      rw [sqrt_smul_dotProduct, abs_of_nonneg hε0]; simpa using mul_le_mul_of_nonneg_left u.2 hε0
    have hle := le_biSup (fun z : Fin d → ℝ ↦ ((lam ⬝ᵥ z : ℝ) : EReal)) hy_mem
    rwa [show lam ⬝ᵥ (ε • u.1) = ε * Real.sqrt (lam ⬝ᵥ lam) by
      rw [dotProduct_smul, smul_eq_mul, hu]] at hle

/-- Characterization of `Λ_{Φ, S} = (1 + ε)⁻¹ B^d` for the bounded multivariate mean example. -/
theorem boundedBall_mem_affineParamSet_iff (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (lam : Fin d → ℝ) :
    lam ∈ affineParamSet
      (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} ↔
      (1 + ε) * Real.sqrt (lam ⬝ᵥ lam) ≤ 1 := by
  let Phi : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ := Subtype.val
  let S : Set (Fin d → ℝ) := {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}
  change lam ∈ affineParamSet Phi S ↔ _
  rw [mem_affineParamSet_iff, boundedBall_effDomain_eq_univ d hε0]
  simp only [Set.mem_univ, forall_const]; dsimp only [Phi, S]
  simp_rw [boundedBall_supportFun d hε0 lam, EReal.coe_le_coe_iff]
  refine ⟨fun h ↦ ?_, fun hle x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_unitBall_dotProduct_eq_sqrt (-lam)
    simp only [neg_dotProduct, dotProduct_neg, neg_neg] at hx
    have := h x; linarith
  · have hcs := neg_le_of_abs_le (abs_dotProduct_le_sqrt lam x.1)
    have hb : Real.sqrt (lam ⬝ᵥ lam) * Real.sqrt (x.1 ⬝ᵥ x.1) ≤ Real.sqrt (lam ⬝ᵥ lam) := by
      simpa using mul_le_mul_of_nonneg_left x.2 (Real.sqrt_nonneg _)
    linarith

/-- Explicit formula for the affine e-variables `e_λ` of the bounded multivariate mean example. -/
theorem boundedBall_singleAffineEVar (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (lam : Fin d → ℝ)
    (x : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1}) :
    singleAffineEVar
      (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} lam x =
      ENNReal.ofReal (1 + lam ⬝ᵥ x.1 - ε * Real.sqrt (lam ⬝ᵥ lam)) := by
  have hx : x ∈ effDomain
      (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} := by
    rw [boundedBall_effDomain_eq_univ d hε0]; exact Set.mem_univ x
  have hsup := boundedBall_supportFun d hε0 lam
  rw [singleAffineEVar_of_mem_of_ne hx (by rw [hsup]; exact EReal.coe_ne_bot _)
    (by rw [hsup]; exact EReal.coe_ne_top _), hsup, EReal.toReal_coe]

/-- For `0 ≤ ε < 1`, every admissible affine e-variable is maximal: `Λ_{Φ, S}^⋆ = Λ_{Φ, S}`. -/
theorem boundedBall_maxAffineParamSet_eq (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    maxAffineParamSet
      (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} =
      affineParamSet
        (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} := by
  let X := {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1}
  let Phi : X → Fin d → ℝ := Subtype.val
  let S : Set (Fin d → ℝ) := {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}
  change maxAffineParamSet Phi S = affineParamSet Phi S
  have : StandardBorelSpace X := standardBorelSpace_unitBall d
  have hPhi : Measurable Phi := measurable_subtype_coe
  have hS_conv : Convex ℝ S := boundedBall_convex d ε
  refine Set.Subset.antisymm (maxAffineParamSet_subset_affineParamSet Phi S) fun lam hlam ↦ ?_
  refine mem_maxAffineParamSet_iff.mpr ⟨hlam, isMaximalSingleEVar_iff.mpr
    ⟨isSingleEVar_singleAffineEVar hPhi hS_conv hlam, fun E' hE' hle ↦ ?_⟩⟩
  obtain ⟨hatE, hhat, hdom⟩ :=
    (isSingleEVar_iff_exists_singleAffineEVar hPhi hS_conv (isSingleEVar_iff.mp hE').1).mp hE'
  obtain ⟨eta, heta, rfl⟩ := mem_singleAffineEVarClass_iff.mp hhat
  have h_eq : eta = lam := by
    by_contra hne
    let r : ℝ := Real.sqrt ((lam - eta) ⬝ᵥ (lam - eta))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (dotProduct_self_nonneg _)
      (Ne.symm fun h0 ↦ sub_ne_zero.mpr (Ne.symm hne) ((dotProduct_self_eq_zero_iff _).mp h0)))
    obtain ⟨x, hx⟩ := exists_unitBall_dotProduct_eq_sqrt (lam - eta)
    have hle_x := (hle x).trans (hdom x)
    rw [boundedBall_singleAffineEVar d hε0 lam x,
      boundedBall_singleAffineEVar d hε0 eta x] at hle_x
    have hnonneg_eta : 0 ≤ 1 + eta ⬝ᵥ x.1 - ε * Real.sqrt (eta ⬝ᵥ eta) := by
      have h' := (mem_affineParamSet_iff.mp heta) x (by
        rw [boundedBall_effDomain_eq_univ d hε0]; exact Set.mem_univ x)
      rw [boundedBall_supportFun d hε0 eta, EReal.coe_le_coe_iff] at h'
      exact sub_nonneg.mpr h'
    have hreal := (ENNReal.ofReal_le_ofReal_iff hnonneg_eta).mp hle_x
    have hsub := sub_dotProduct lam eta x.1
    have hadd := sqrt_add_dotProduct_le (lam - eta) eta; rw [sub_add_cancel] at hadd
    have h1 : lam ⬝ᵥ x.1 - eta ⬝ᵥ x.1 ≤
        ε * Real.sqrt (lam ⬝ᵥ lam) - ε * Real.sqrt (eta ⬝ᵥ eta) := by linarith
    have hcontra : r ≤ ε * r := calc
      r = lam ⬝ᵥ x.1 - eta ⬝ᵥ x.1 := hx.symm.trans hsub
      _ ≤ ε * (Real.sqrt (lam ⬝ᵥ lam) - Real.sqrt (eta ⬝ᵥ eta)) := by rw [mul_sub]; exact h1
      _ ≤ ε * r := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hadd) hε0
    exact lt_irrefl r (lt_of_le_of_lt hcontra
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hε1 hr_pos))
  subst h_eq; ext x; exact le_antisymm (hdom x) (hle x)

/-- Consequently, `ℰ_{Λ_{Φ, S}^⋆} = ℰ_{Λ_{Φ, S}}` for the bounded multivariate mean example. -/
theorem boundedBall_maxSingleAffineEVarClass_eq (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    maxSingleAffineEVarClass
      (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} =
      singleAffineEVarClass
        (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} := by
  ext E
  simp only [mem_maxSingleAffineEVarClass_iff, mem_singleAffineEVarClass_iff,
    boundedBall_maxAffineParamSet_eq d hε0 hε1]

/-- Consequently, `ℰ_{Λ_{Φ, S}^⋆}^∞ = ℰ_{Λ_{Φ, S}}^∞` for the bounded multivariate mean
example. -/
theorem boundedBall_maxSeqAffineEProcessClass_eq (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    maxSeqAffineEProcessClass
      (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
      {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} =
      seqAffineEProcessClass
        (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε} := by
  ext E
  simp only [mem_maxSeqAffineEProcessClass_iff, mem_seqAffineEProcessClass_iff,
    isMaxSeqAffineParam_iff, isSeqAffineParam_iff, boundedBall_maxAffineParamSet_eq d hε0 hε1]

/-- For `0 ≤ ε < 1`, the single-step affine class `ℰ_{Λ_{Φ, S}}` is already minimal complete
for the bounded multivariate mean hypothesis. -/
theorem boundedBall_isMinimalCompleteEVarClass (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsMinimalCompleteEVarClass
      (singleHyp (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε})
      (singleAffineEVarClass
        (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}) := by
  have : StandardBorelSpace {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} :=
    standardBorelSpace_unitBall d
  rw [← boundedBall_maxSingleAffineEVarClass_eq d hε0 hε1]
  exact isMinimalCompleteEVarClass_maxSingleAffineEVarClass measurable_subtype_coe
    (boundedBall_convex d ε) (boundedBall_singleHyp_nonempty d hε0)

/-- For `0 ≤ ε < 1`, the predictable affine product class `ℰ_{Λ_{Φ, S}}^∞` is already minimal
complete for the sequential bounded multivariate mean hypothesis. -/
theorem boundedBall_isMinimalCompleteEProcClass (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsMinimalCompleteEProcClass
      (condHyp (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε})
      (seqAffineEProcessClass
        (Subtype.val : {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} → Fin d → ℝ)
        {y : Fin d → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ ε}) := by
  have : StandardBorelSpace {x : Fin d → ℝ // Real.sqrt (x ⬝ᵥ x) ≤ 1} :=
    standardBorelSpace_unitBall d
  rw [← boundedBall_maxSeqAffineEProcessClass_eq d hε0 hε1]
  exact isMinimalCompleteEProcClass_maxSeqAffineEProcessClass measurable_subtype_coe
    (boundedBall_convex d ε) (boundedBall_singleHyp_nonempty d hε0)

end BoundedMultivariateMean

/-! ### Example 2: Median (`main.tex:344-352`) -/

section MedianExample

private lemma measurable_medianPhi (q : ℝ) :
    Measurable (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0]) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

private lemma medianPhi_self (q : ℝ) :
    ![if q < q then (1 : ℝ) else 0, if q < q then 1 else 0] = 0 := by ext i; fin_cases i <;> simp

private lemma medianPhi_lt {q x : ℝ} (hx : x < q) :
    ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0] = ![1, 0] := by
  ext i; fin_cases i <;> simp [hx, not_lt_of_gt hx]

private lemma medianPhi_gt {q x : ℝ} (hx : q < x) :
    ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0] = ![0, 1] := by
  ext i; fin_cases i <;> simp [hx, not_lt_of_gt hx]

/-- The constraint set `S = (-∞, 1 / 2]^2` for the conditional median example is convex. -/
theorem median_convex : Convex ℝ {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x 0 + b * y 0 ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = 1 / 2 := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x 1 + b * y 1 ≤ a * (1 / 2) + b * (1 / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 / 2 := by rw [← add_mul, hab, one_mul]

/-- Nonemptiness of the single-step median hypothesis `ℋ_{Φ, S}`. -/
theorem median_singleHyp_nonempty (q : ℝ) :
    (singleHyp (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}).Nonempty :=
  ⟨Measure.dirac q, dirac_mem_singleHyp (measurable_medianPhi q) q
    (by rw [medianPhi_self q]; constructor <;> norm_num)⟩

/-- Nonemptiness of the conditional sequential median hypothesis `ℋ_{Φ, S}^∞`. -/
theorem median_condHyp_nonempty (q : ℝ) :
    (condHyp (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}).Nonempty :=
  condHyp_nonempty_of_singleHyp (measurable_medianPhi q) (median_singleHyp_nonempty q)

/-- The effective domain `𝒳_{Φ, S}` of the median hypothesis is all of `ℝ`. -/
theorem median_effDomain_eq_univ (q : ℝ) :
    effDomain (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ mem_effDomain_iff.mpr ?_
  refine half_dirac_mem_singleHyp (measurable_medianPhi q) x q ?_
  rw [medianPhi_self q, smul_zero, add_zero]
  have hle (P : Prop) [Decidable P] : (1 / 2 : ℝ) * (if P then 1 else 0) ≤ 1 / 2 := by
    by_cases h : P <;> simp [h]
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨hle _, hle _⟩

private lemma affineSpan_median_eq_top (q : ℝ) :
    (affineSpan ℝ
      ((fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0]) ''
        effDomain (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
          {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}) : Set (Fin 2 → ℝ)) = Set.univ := by
  let Phi : ℝ → Fin 2 → ℝ := fun x ↦ ![if x < q then 1 else 0, if q < x then 1 else 0]
  rw [median_effDomain_eq_univ q, Set.image_univ]
  have h0 : (0 : Fin 2 → ℝ) ∈ affineSpan ℝ (Set.range Phi) :=
    subset_affineSpan ℝ _ ⟨q, medianPhi_self q⟩
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [show y = y 0 • ((![1, 0] : Fin 2 → ℝ) -ᵥ 0) +ᵥ
      (y 1 • ((![0, 1] : Fin 2 → ℝ) -ᵥ 0) +ᵥ (0 : Fin 2 → ℝ)) by ext i; fin_cases i <;> simp]
  exact AffineSubspace.smul_vsub_vadd_mem _ (y 0)
    (subset_affineSpan ℝ _ ⟨q - 1, medianPhi_lt (sub_one_lt q)⟩) h0
    (AffineSubspace.smul_vsub_vadd_mem _ (y 1)
      (subset_affineSpan ℝ _ ⟨q + 1, medianPhi_gt (lt_add_one q)⟩) h0 h0)

/-- The support function of the median hypothesis is `(lam 0 + lam 1) / 2` when `lam 0, lam 1 ≥ 0`,
and `+∞` otherwise. -/
theorem median_supportFun (q : ℝ) (lam : Fin 2 → ℝ) :
    supportFun (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} lam =
      if 0 ≤ lam 0 ∧ 0 ≤ lam 1 then (((lam 0 + lam 1) / 2 : ℝ) : EReal) else ⊤ := by
  let Phi : ℝ → Fin 2 → ℝ := fun x ↦ ![if x < q then 1 else 0, if q < x then 1 else 0]
  let S : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}
  change supportFun Phi S lam = _
  rw [supportFun_apply, affineSpan_median_eq_top q, Set.inter_univ]
  split_ifs with hnonneg
  · refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · rw [dotProduct, Fin.sum_univ_two]
      calc lam 0 * y 0 + lam 1 * y 1 ≤ lam 0 * (1 / 2) + lam 1 * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hy.1 hnonneg.1)
              (mul_le_mul_of_nonneg_left hy.2 hnonneg.2)
        _ = (lam 0 + lam 1) / 2 := by ring
    · have hy_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ S := by
        simp only [S, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, le_refl, and_self]
      have hdot : lam ⬝ᵥ (![1 / 2, 1 / 2] : Fin 2 → ℝ) = (lam 0 + lam 1) / 2 := by
        rw [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; ring
      have hle := le_biSup (fun y : Fin 2 → ℝ ↦ ((lam ⬝ᵥ y : ℝ) : EReal)) hy_mem
      rwa [hdot] at hle
  · refine ereal_eq_top_of_forall_coe_le fun M ↦ ?_
    have hex : ∃ y ∈ S, M ≤ lam ⬝ᵥ y := by
      rw [not_and_or, not_le, not_le] at hnonneg
      have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      rcases hnonneg with h0 | h1
      · have ht0 : (max M 0 + 1) / lam 0 ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (add_nonneg (le_max_right M 0) zero_le_one) h0.le
        refine ⟨![(max M 0 + 1) / lam 0, 0], ⟨⟨(by
          simp only [Matrix.cons_val_zero]
          exact ht0.trans hhalf), (by
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact hhalf)⟩, ?_⟩⟩
        rw [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, add_zero, mul_div_cancel₀ _ h0.ne]
        exact (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)
      · have ht0 : (max M 0 + 1) / lam 1 ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (add_nonneg (le_max_right M 0) zero_le_one) h1.le
        refine ⟨![0, (max M 0 + 1) / lam 1], ⟨⟨(by
          simp only [Matrix.cons_val_zero]
          exact hhalf), (by
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact ht0.trans hhalf)⟩, ?_⟩⟩
        rw [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, zero_add, mul_div_cancel₀ _ h1.ne]
        exact (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨y, hy, hdot⟩ := hex
    exact (EReal.coe_le_coe_iff.mpr hdot).trans
      (le_biSup (fun z : Fin 2 → ℝ ↦ ((lam ⬝ᵥ z : ℝ) : EReal)) hy)

/-- Characterization of the affine parameter set `Λ_{Φ, S}` for the median hypothesis. -/
theorem median_mem_affineParamSet_iff (q : ℝ) (lam : Fin 2 → ℝ) :
    lam ∈ affineParamSet
      (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} ↔
      0 ≤ lam 0 ∧ 0 ≤ lam 1 ∧ lam 0 + lam 1 ≤ 2 := by
  let Phi : ℝ → Fin 2 → ℝ := fun x ↦ ![if x < q then 1 else 0, if q < x then 1 else 0]
  let S : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}
  change lam ∈ affineParamSet Phi S ↔ _
  rw [mem_affineParamSet_iff, median_effDomain_eq_univ q]
  simp only [Set.mem_univ, forall_const]; dsimp only [Phi, S]
  simp_rw [median_supportFun q lam]
  constructor
  · intro h
    have hq := h q; rw [medianPhi_self q, dotProduct_zero, add_zero] at hq
    by_cases hnonneg : 0 ≤ lam 0 ∧ 0 ≤ lam 1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hnonneg hn), EReal.coe_le_coe_iff] at hq
      exact ⟨hnonneg.1, hnonneg.2, by linarith⟩
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnonneg), top_le_iff] at hq
      exact absurd hq (EReal.coe_ne_top 1)
  · rintro ⟨h0, h1, hsum⟩ x
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h0, h1⟩ hn), EReal.coe_le_coe_iff]
    have hdot_nonneg : 0 ≤ lam ⬝ᵥ Phi x := by
      rw [dotProduct, Fin.sum_univ_two]
      exact add_nonneg (mul_nonneg h0 (by dsimp [Phi]; split_ifs <;> norm_num))
        (mul_nonneg h1 (by dsimp [Phi]; split_ifs <;> norm_num))
    linarith

/-- Explicit formula for the affine e-variables `e_{a, b}` of the conditional median hypothesis. -/
theorem median_singleAffineEVar (q : ℝ) {lam : Fin 2 → ℝ} (h0 : 0 ≤ lam 0) (h1 : 0 ≤ lam 1)
    (x : ℝ) :
    singleAffineEVar
      (fun y : ℝ ↦ ![if y < q then (1 : ℝ) else 0, if q < y then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} lam x =
      ENNReal.ofReal
        (1 + lam ⬝ᵥ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0] -
          (lam 0 + lam 1) / 2) := by
  have hx : x ∈ effDomain
      (fun y : ℝ ↦ ![if y < q then (1 : ℝ) else 0, if q < y then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} := by
    rw [median_effDomain_eq_univ q]; exact Set.mem_univ x
  have hsup := median_supportFun q lam
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h0, h1⟩ hn)] at hsup
  rw [singleAffineEVar_of_mem_of_ne hx (by rw [hsup]; exact EReal.coe_ne_bot _)
    (by rw [hsup]; exact EReal.coe_ne_top _), hsup, EReal.toReal_coe]

/-- Characterization of the maximal affine parameter set `Λ_{Φ, S}^⋆`: one-sided bets with
`lam 0 = 0 ∨ lam 1 = 0`. -/
theorem median_mem_maxAffineParamSet_iff (q : ℝ) (lam : Fin 2 → ℝ) :
    lam ∈ maxAffineParamSet
      (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} ↔
      lam ∈ affineParamSet
        (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} ∧
      (lam 0 = 0 ∨ lam 1 = 0) := by
  let Phi : ℝ → Fin 2 → ℝ := fun x ↦ ![if x < q then 1 else 0, if q < x then 1 else 0]
  let S : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}
  change lam ∈ maxAffineParamSet Phi S ↔ lam ∈ affineParamSet Phi S ∧ (lam 0 = 0 ∨ lam 1 = 0)
  have hPhi : Measurable Phi := measurable_medianPhi q
  have hS_conv : Convex ℝ S := median_convex
  constructor
  · intro hmem
    obtain ⟨hlam, hmax⟩ := mem_maxAffineParamSet_iff.mp hmem
    refine ⟨hlam, ?_⟩
    obtain ⟨h0, h1, hsum⟩ := (median_mem_affineParamSet_iff q lam).mp hlam
    let c : ℝ := min (lam 0) (lam 1)
    let eta : Fin 2 → ℝ := ![lam 0 - c, lam 1 - c]
    have hc0 : 0 ≤ c := le_min h0 h1
    have heta_mem : eta ∈ affineParamSet Phi S := by
      rw [median_mem_affineParamSet_iff]
      exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_nonneg.mpr (min_le_right _ _),
        by simp [eta]; linarith⟩
    obtain ⟨heta0, heta1, hetasum⟩ := (median_mem_affineParamSet_iff q eta).mp heta_mem
    have hle : ∀ x : ℝ, singleAffineEVar Phi S lam x ≤ singleAffineEVar Phi S eta x := fun x ↦ by
      rw [median_singleAffineEVar q h0 h1 x, median_singleAffineEVar q heta0 heta1 x]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases lt_trichotomy x q with hlt | rfl | hgt
      · simp [eta, hlt, not_lt_of_gt hlt]; linarith
      · simp [eta]; linarith
      · simp [eta, hgt, not_lt_of_gt hgt]; linarith
    have heq := congrFun
      ((isMaximalSingleEVar_iff.mp hmax).2 (isSingleEVar_singleAffineEVar hPhi hS_conv heta_mem)
        hle) q
    rw [median_singleAffineEVar q heta0 heta1 q, median_singleAffineEVar q h0 h1 q] at heq
    simp_rw [medianPhi_self q, dotProduct_zero, add_zero] at heq
    have hq_real := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hq_real
    simp only [eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq_real
    exact min_eq_iff.mp (by linarith : c = 0) |>.imp (fun h ↦ h.1) (fun h ↦ h.1)
  · rintro ⟨hlam, hzero⟩
    refine mem_maxAffineParamSet_iff.mpr ⟨hlam, isMaximalSingleEVar_iff.mpr
      ⟨isSingleEVar_singleAffineEVar hPhi hS_conv hlam, fun E' hE' hle ↦ ?_⟩⟩
    obtain ⟨hatE, hhat, hdom⟩ :=
      (isSingleEVar_iff_exists_singleAffineEVar hPhi hS_conv (isSingleEVar_iff.mp hE').1).mp hE'
    obtain ⟨eta, heta, rfl⟩ := mem_singleAffineEVarClass_iff.mp hhat
    obtain ⟨h0, h1, hsum⟩ := (median_mem_affineParamSet_iff q lam).mp hlam
    obtain ⟨heta0, heta1, hetasum⟩ := (median_mem_affineParamSet_iff q eta).mp heta
    have hreal (x : ℝ) :
        1 + lam ⬝ᵥ Phi x - (lam 0 + lam 1) / 2 ≤ 1 + eta ⬝ᵥ Phi x - (eta 0 + eta 1) / 2 := by
      have hle_x := (hle x).trans (hdom x)
      rw [median_singleAffineEVar q h0 h1 x, median_singleAffineEVar q heta0 heta1 x] at hle_x
      have heta_nn : 0 ≤ 1 + eta ⬝ᵥ Phi x - (eta 0 + eta 1) / 2 := by
        rw [dotProduct, Fin.sum_univ_two]
        have hp0 : 0 ≤ Phi x 0 := by dsimp [Phi]; split_ifs <;> norm_num
        have hp1 : 0 ≤ Phi x 1 := by dsimp [Phi]; split_ifs <;> norm_num
        linarith [add_nonneg (mul_nonneg heta0 hp0) (mul_nonneg heta1 hp1)]
      exact (ENNReal.ofReal_le_ofReal_iff heta_nn).mp hle_x
    have hlt := hreal (q - 1); have hgt := hreal (q + 1); have hq := hreal q
    dsimp only [Phi] at hlt hgt hq
    simp_rw [medianPhi_lt (sub_one_lt q), dotProduct, Fin.sum_univ_two] at hlt
    simp_rw [medianPhi_gt (lt_add_one q), dotProduct, Fin.sum_univ_two] at hgt
    simp_rw [medianPhi_self q, dotProduct_zero, add_zero] at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      mul_zero, add_zero, zero_add] at hlt hgt
    have heta_eq : eta = lam := by
      have hpair : eta 0 = lam 0 ∧ eta 1 = lam 1 := by
        rcases hzero with h0z | h1z <;> exact ⟨by linarith, by linarith⟩
      ext i; fin_cases i <;> [exact hpair.1; exact hpair.2]
    subst heta_eq; ext x; exact le_antisymm (hdom x) (hle x)

/-- Strict inclusion `Λ_{Φ, S}^⋆ ⊂ Λ_{Φ, S}` for the median hypothesis, witnessed by
`lam = fun _ ↦ 1`. -/
theorem median_maxAffineParamSet_ssubset (q : ℝ) :
    maxAffineParamSet
      (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} ⊂
      affineParamSet
        (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} := by
  refine ⟨maxAffineParamSet_subset_affineParamSet _ _, fun hsub ↦ ?_⟩
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  have hmem : lam ∈ affineParamSet
      (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} := by
    rw [median_mem_affineParamSet_iff]; norm_num [lam]
  exact ((median_mem_maxAffineParamSet_iff q lam).mp (hsub hmem)).2.elim
    (by simp [lam]) (by simp [lam])

/-- Strict inclusion `ℰ_{Λ_{Φ, S}^⋆} ⊂ ℰ_{Λ_{Φ, S}}` for the median hypothesis, witnessed by
`e_{1, 1}`. -/
theorem median_maxSingleAffineEVarClass_ssubset (q : ℝ) :
    maxSingleAffineEVarClass
      (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} ⊂
      singleAffineEVarClass
        (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} := by
  let Phi : ℝ → Fin 2 → ℝ := fun x ↦ ![if x < q then 1 else 0, if q < x then 1 else 0]
  let S : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}
  change maxSingleAffineEVarClass Phi S ⊂ singleAffineEVarClass Phi S
  refine ⟨maxSingleAffineEVarClass_subset_singleAffineEVarClass Phi S, fun hsub ↦ ?_⟩
  let lam₁ : Fin 2 → ℝ := fun _ ↦ 1
  have hlam₁ : lam₁ ∈ affineParamSet Phi S := by rw [median_mem_affineParamSet_iff]; norm_num [lam₁]
  obtain ⟨eta, heta_max, heq⟩ := mem_maxSingleAffineEVarClass_iff.mp
    (hsub (mem_singleAffineEVarClass_iff.mpr ⟨lam₁, hlam₁, rfl⟩))
  obtain ⟨heta_mem, hzero⟩ := (median_mem_maxAffineParamSet_iff q eta).mp heta_max
  obtain ⟨heta0, heta1, hetasum⟩ := (median_mem_affineParamSet_iff q eta).mp heta_mem
  have h10 : (0 : ℝ) ≤ lam₁ 0 := by norm_num [lam₁]
  have h11 : (0 : ℝ) ≤ lam₁ 1 := by norm_num [lam₁]
  have hq := congrFun heq q
  rw [median_singleAffineEVar q h10 h11, median_singleAffineEVar q heta0 heta1] at hq
  simp_rw [medianPhi_self q, dotProduct_zero, add_zero] at hq
  have hlam1_zero : 1 - (lam₁ 0 + lam₁ 1) / 2 = 0 := by norm_num [lam₁]
  have heta_sum : eta 0 + eta 1 = 2 := by
    have h0eq : ENNReal.ofReal (1 - (eta 0 + eta 1) / 2) = 0 := by
      rw [← hq, hlam1_zero, ENNReal.ofReal_zero]
    linarith [ENNReal.ofReal_eq_zero.mp h0eq]
  have hkill (x : ℝ) (h0x : Phi x 0 = 0 ∨ eta 0 = 0) (h1x : Phi x 1 = 0 ∨ eta 1 = 0)
      (hsumx : Phi x 0 + Phi x 1 = 1) : False := by
    have hx := congrFun heq x
    rw [median_singleAffineEVar q h10 h11, median_singleAffineEVar q heta0 heta1] at hx
    have hL : 1 + lam₁ ⬝ᵥ Phi x - (lam₁ 0 + lam₁ 1) / 2 = 1 := by
      rw [dotProduct, Fin.sum_univ_two]; dsimp [lam₁]; linarith
    have hR : 1 + eta ⬝ᵥ Phi x - (eta 0 + eta 1) / 2 = 0 := by
      rw [dotProduct, Fin.sum_univ_two]
      have p0 : eta 0 * Phi x 0 = 0 := h0x.elim (fun h ↦ by rw [h, mul_zero])
        (fun h ↦ by rw [h, zero_mul])
      have p1 : eta 1 * Phi x 1 = 0 := h1x.elim (fun h ↦ by rw [h, mul_zero])
        (fun h ↦ by rw [h, zero_mul])
      linarith
    change ENNReal.ofReal (1 + lam₁ ⬝ᵥ Phi x - (lam₁ 0 + lam₁ 1) / 2) =
      ENNReal.ofReal (1 + eta ⬝ᵥ Phi x - (eta 0 + eta 1) / 2) at hx
    rw [hL, hR, ENNReal.ofReal_one, ENNReal.ofReal_zero] at hx; exact one_ne_zero hx
  rcases hzero with h0 | h1
  · have hlt : Phi (q - 1) = ![1, 0] := medianPhi_lt (sub_one_lt q)
    exact hkill (q - 1) (Or.inr h0)
      (Or.inl (by simp only [hlt, Matrix.cons_val_one, Matrix.cons_val_fin_one]))
      (by simp only [hlt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_zero])
  · have hgt : Phi (q + 1) = ![0, 1] := medianPhi_gt (lt_add_one q)
    exact hkill (q + 1) (Or.inl (by simp only [hgt, Matrix.cons_val_zero])) (Or.inr h1)
      (by simp only [hgt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_add])

/-- Strict inclusion `ℰ_{Λ_{Φ, S}^⋆}^∞ ⊂ ℰ_{Λ_{Φ, S}}^∞` for the median hypothesis: one-sided
sequential affine strategies form a strictly smaller class than all predictable affine
strategies. -/
theorem median_maxSeqAffineEProcessClass_ssubset (q : ℝ) :
    maxSeqAffineEProcessClass
      (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
      {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} ⊂
      seqAffineEProcessClass
        (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2} := by
  let Phi : ℝ → Fin 2 → ℝ := fun x ↦ ![if x < q then 1 else 0, if q < x then 1 else 0]
  let S : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}
  change maxSeqAffineEProcessClass Phi S ⊂ seqAffineEProcessClass Phi S
  refine ⟨maxSeqAffineEProcessClass_subset_seqAffineEProcessClass Phi S, fun hsub ↦ ?_⟩
  obtain ⟨E, hE_single, hE_notMax⟩ :=
    Set.exists_of_ssubset (median_maxSingleAffineEVarClass_ssubset q)
  obtain ⟨lam, hlam, rfl⟩ := mem_singleAffineEVarClass_iff.mp hE_single
  let lamSeq : (t : ℕ) → (Fin t → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ lam
  have hlamSeq : IsSeqAffineParam Phi S lamSeq :=
    isSeqAffineParam_iff.mpr fun _ ↦ ⟨measurable_const, fun _ _ ↦ hlam⟩
  obtain ⟨eta, heta_max, heq⟩ := mem_maxSeqAffineEProcessClass_iff.mp
    (hsub (mem_seqAffineEProcessClass_iff.mpr ⟨lamSeq, hlamSeq, rfl⟩))
  have hevar_eq : singleAffineEVar Phi S lam = singleAffineEVar Phi S (eta 0 Fin.elim0) := by
    ext x
    have h1 := congrFun (congrFun heq 1) (fun _ : Fin 1 ↦ x)
    have hprev_eq : (fun i : Fin 0 ↦ (fun _ : Fin 1 ↦ x) i.castSucc) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [seqAffineProcess_succ, seqAffineProcess_succ] at h1
    simp only [seqDom_zero, Set.mem_univ, ↓reduceIte, hprev_eq, seqAffineProcess_zero,
      mulTop_one_left, lamSeq] at h1
    exact h1
  have heta0 : eta 0 Fin.elim0 ∈ maxAffineParamSet Phi S :=
    (isMaxSeqAffineParam_iff.mp heta_max 0).2 Fin.elim0 (by simp)
  exact hE_notMax (mem_maxSingleAffineEVarClass_iff.mpr ⟨eta 0 Fin.elim0, heta0, hevar_eq⟩)

/-- Minimal complete class of single-step e-variables for the conditional median hypothesis
(`prop:mcc`). -/
theorem median_isMinimalCompleteEVarClass (q : ℝ) :
    IsMinimalCompleteEVarClass
      (singleHyp (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2})
      (maxSingleAffineEVarClass
        (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}) :=
  isMinimalCompleteEVarClass_maxSingleAffineEVarClass (measurable_medianPhi q) median_convex
    (median_singleHyp_nonempty q)

/-- Minimal complete class of sequential e-processes for the conditional median hypothesis
(`prop:mcc`): predictable products of one-sided betting factors. -/
theorem median_isMinimalCompleteEProcClass (q : ℝ) :
    IsMinimalCompleteEProcClass
      (condHyp (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2})
      (maxSeqAffineEProcessClass
        (fun x : ℝ ↦ ![if x < q then (1 : ℝ) else 0, if q < x then 1 else 0])
        {y : Fin 2 → ℝ | y 0 ≤ 1 / 2 ∧ y 1 ≤ 1 / 2}) :=
  isMinimalCompleteEProcClass_maxSeqAffineEProcessClass (measurable_medianPhi q) median_convex
    (median_singleHyp_nonempty q)

end MedianExample

end Papers.arxiv_2606_06769
