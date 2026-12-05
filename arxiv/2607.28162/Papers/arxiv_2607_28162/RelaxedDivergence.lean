module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28162.RelaxedSetup
public import PaperLib.InformationTheory.KullbackLeibler.EtaTauPair

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Tightness and Unboundedness for the Relaxed KL Divergence Problem

Formalization of the tightness ($g = f$, $\rho_0, \rho_1 \in [0, 1)$) and unboundedness (general
$(\rho_0, \rho_1)$ and $f \neq g$) results from Section 3.4
(`\subsection{Remarks on the Remaining Case}`) of Jun Chen, Shun Watanabe, and Lei Yu, *On The Most
Discriminative Boolean Functions for Correlated Sources* (`arXiv:2607.28162v1`).

## Main declarations

- **Tightness for $g = f$ ($\mathcal{N} = \emptyset$, $a = b$, $\rho_0, \rho_1 \in [0, 1)$)**:
  `half_one_add_pow_mem_unitInterval_relaxed`, `klDiv_relaxedJointMeasure_self_le`,
  `sSup_klDiv_relaxedJointMeasure_self_le`, `sSup_klDiv_relaxedJointMeasure_self_eq`.
- **Unboundedness for general $(\rho_0, \rho_1)$ and $f \neq g$**:
  `exists_relaxedCoeffSet_klDiv_eq_top`, `exists_sSup_relaxed_eq_top`.

## Source correspondence

`Most-Discriminative-Function.tex`, Section 3.4
(`\subsection{Remarks on the Remaining Case}`), `\eqref{eq:relaxed-optimization}` for $g = f$ and
distinct biased functions.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open MeasureTheory ProbabilityTheory Real Set BooleanFunction
open scoped BigOperators BooleanFunction ENNReal NNReal unitInterval
open InformationTheory (klDiv klDiv_self klDiv_of_not_ac klDiv_map_le klDiv_finset_sum_le
  binaryKL binaryKL_def binaryKL_self etaTauPairMeasure etaTauPairMeasure_def
  etaTauPairPMF_true_true etaTauPairPMF_true_false etaTauPairPMF_false_true
  etaTauPairPMF_false_false klDiv_etaTauPairMeasure_half etaTauPairKL_le)
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign

private lemma klDiv_map_leftInv_tight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {φ : α → β} {ψ : β → α}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hinv : ∀ x, ψ (φ x) = x) :
    klDiv (μ.map φ) (ν.map φ) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hφ) ?_
  have hm (m : Measure α) : (m.map φ).map ψ = m := by
    rw [Measure.map_map hψ hφ, show ψ ∘ φ = id from funext hinv, Measure.map_id]
  simpa only [hm μ, hm ν] using klDiv_map_le (μ.map φ) (ν.map φ) hψ

private def signToBoolTight (r : ℝ) : Bool := if r < 0 then true else false

private lemma measurable_signToBoolTight : Measurable signToBoolTight :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-! ### Tightness for $g = f$ ($\mathcal{N} = \emptyset$, $a = b$, $\rho_0, \rho_1 \in [0, 1)$) -/
section TightnessForSelf
/-- For $\rho \in [0, 1)$ and $k \in \mathbb{N}$, $(1 + \rho^k) / 2 \in [0, 1]$. -/
lemma half_one_add_pow_mem_unitInterval_relaxed {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    (1 + ρ ^ k) / 2 ∈ unitInterval :=
  ⟨by linarith [pow_nonneg hρ.1 k], by linarith [pow_le_one₀ hρ.1 hρ.2.le (n := k)]⟩

private lemma relaxedJointMeasure_self_eq_map_etaTau {a θ : ℝ} (_ha : 1 / 2 ≤ a) (ha1 : a < 1)
    (τ : unitInterval) (hτ : (τ : ℝ) = θ / (a * (1 - a))) :
    relaxedJointMeasure a a θ =
      (etaTauPairMeasure ⟨1 - a, ⟨by linarith, by linarith⟩⟩ τ).map
        (fun b : Bool × Bool ↦ (σ (!b.1), σ (!b.2))) := by
  let η : unitInterval := ⟨1 - a, ⟨by linarith, by linarith⟩⟩
  let φ : Bool × Bool → ℝ × ℝ := fun b ↦ (σ (!b.1), σ (!b.2))
  have hφ : Measurable φ := measurable_of_finite φ
  have hθ : θ = (1 - a) * a * (τ : ℝ) := by
    rw [hτ]; field_simp [(mul_pos (by linarith : 0 < a) (by linarith : 0 < 1 - a)).ne']
  have hdecomp : etaTauPairMeasure η τ =
      ENNReal.ofReal ((1 - (η : ℝ)) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)) •
        Measure.dirac (true, true) +
      ENNReal.ofReal ((η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))) • Measure.dirac (true, false) +
      ENNReal.ofReal ((η : ℝ) * (1 - (η : ℝ)) * (1 - (τ : ℝ))) • Measure.dirac (false, true) +
      ENNReal.ofReal ((η : ℝ) ^ 2 + (η : ℝ) * (1 - (η : ℝ)) * (τ : ℝ)) •
        Measure.dirac (false, false) := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [etaTauPairMeasure_def, PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
    rcases b with ⟨_ | _, _ | _⟩ <;> simp [etaTauPairPMF_true_true, etaTauPairPMF_true_false,
      etaTauPairPMF_false_true, etaTauPairPMF_false_false]
  rw [hdecomp, relaxedJointMeasure_def]
  simp only [Measure.map_add _ _ hφ, Measure.map_smul _ hφ.aemeasurable, Measure.map_dirac' hφ, φ,
    Bool.not_true, Bool.not_false, boolSign_false, boolSign_true]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    (congr 1; dsimp [η]; rw [hθ]; ring_nf)

private lemma convex_sum_mem_unitInterval_relaxed {ι : Type*} {s : Finset ι} {w : ι → ℝ≥0}
    (hw : ∑ i ∈ s, w i = 1) (p : ι → unitInterval) :
    ∑ i ∈ s, (w i : ℝ) * (p i : ℝ) ∈ unitInterval := by
  have hwr : ∑ i ∈ s, (w i : ℝ) = 1 := by rw [← NNReal.coe_sum, hw, NNReal.coe_one]
  exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (w i).2 (p i).2.1,
    (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (w i).2 (p i).2.2).trans_eq hwr⟩

private lemma binaryKL_finset_sum_le_relaxed {ι : Type*} {s : Finset ι} {w : ι → ℝ≥0}
    (hw : ∑ i ∈ s, w i = 1) (p q : ι → unitInterval) :
    binaryKL ⟨∑ i ∈ s, (w i : ℝ) * (p i : ℝ), convex_sum_mem_unitInterval_relaxed hw p⟩
        ⟨∑ i ∈ s, (w i : ℝ) * (q i : ℝ), convex_sum_mem_unitInterval_relaxed hw q⟩ ≤
      ∑ i ∈ s, (w i : ℝ≥0∞) * binaryKL (p i) (q i) := by
  have hwr : ∑ i ∈ s, (w i : ℝ) = 1 := by rw [← NNReal.coe_sum, hw, NNReal.coe_one]
  have hb (r : ι → unitInterval) : ∑ i ∈ s, w i • bernoulliMeasure true false (r i) =
      bernoulliMeasure true false
        ⟨∑ i ∈ s, (w i : ℝ) * (r i : ℝ), convex_sum_mem_unitInterval_relaxed hw r⟩ := by
    simp only [bernoulliMeasure_def, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 2 <;> apply NNReal.eq <;> rw [NNReal.coe_sum]
    · rfl
    · change ∑ i ∈ s, (w i : ℝ) * (1 - (r i : ℝ)) = 1 - ∑ i ∈ s, (w i : ℝ) * (r i : ℝ)
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwr]
  rw [binaryKL_def, ← hb p, ← hb q]
  exact (klDiv_finset_sum_le hw).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [binaryKL_def])

/-- Upper bound for the $g = f$ relaxation ($\mathcal{N} = \emptyset$, equal marginals
$a = b \in [1 / 2, 1]$, and $\rho_0, \rho_1 \in [0, 1)$): every feasible vector achieves KL
divergence at most $\sup_{1 \le k \le n} d_{\mathrm{bin}}((1 + \rho_0^k)/2 \,\|\,
(1 + \rho_1^k)/2)$. -/
theorem klDiv_relaxedJointMeasure_self_le {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : ∀ S ∈ P, S.Nonempty) {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1)
    {z : Finset (Fin n) → ℝ} (hz : z ∈ relaxedCoeffSet P ∅ a a)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ico (0 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ico (0 : ℝ) 1) :
    klDiv (relaxedJointMeasure a a (relaxedTheta P ∅ z ρ₀))
        (relaxedJointMeasure a a (relaxedTheta P ∅ z ρ₁)) ≤
      sSup ((fun k : ℕ ↦ binaryKL
        ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₁ k⟩) '' Set.Icc 1 n) := by
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · have hθ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) : relaxedTheta P ∅ z ρ = 0 := by
      have := hz.2.2.1 ρ hρ; linarith
    rw [hθ ρ₀ ⟨by linarith [hρ₀.1], hρ₀.2.le⟩, hθ ρ₁ ⟨by linarith [hρ₁.1], hρ₁.2.le⟩, klDiv_self]
    exact bot_le
  · have hvar : 0 < a * (1 - a) := mul_pos (by linarith) (sub_pos.mpr ha_lt)
    have hL1 : (1 / 4 : ℝ) * ∑ S ∈ P, z S ≤ a * (1 - a) := by
      have hsq : Real.sqrt (a * (1 - a) * a * (1 - a)) = a * (1 - a) := by
        rw [show a * (1 - a) * a * (1 - a) = (a * (1 - a)) ^ 2 by ring, Real.sqrt_sq hvar.le]
      simpa [hsq] using hz.2.2.2
    have hsum_le : ∑ S ∈ P, z S / (4 * a * (1 - a)) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one (by positivity)]; linarith
    have hτ_bds (ρ : ℝ) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
        0 ≤ relaxedTheta P ∅ z ρ / (a * (1 - a)) ∧
          relaxedTheta P ∅ z ρ / (a * (1 - a)) < 1 := by
      rw [div_nonneg_iff, div_lt_one hvar, relaxedTheta_def, Finset.sum_empty, mul_zero, add_zero]
      refine ⟨Or.inl ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun S hS ↦
        mul_nonneg (hz.1 S hS) (pow_nonneg hρ.1 _)), hvar.le⟩, ?_⟩
      by_cases hall : ∀ S ∈ P, z S = 0
      · rw [Finset.sum_eq_zero fun S hS ↦ by rw [hall S hS, zero_mul], mul_zero]; exact hvar
      · push Not at hall; obtain ⟨S₀, hS₀, hz₀⟩ := hall
        have hlt := Finset.sum_lt_sum
          (fun S hS ↦ mul_le_of_le_one_right (hz.1 S hS) (pow_le_one₀ hρ.1 hρ.2.le))
          ⟨S₀, hS₀, mul_lt_of_lt_one_right (lt_of_le_of_ne (hz.1 S₀ hS₀) (Ne.symm hz₀))
            (pow_lt_one₀ hρ.1 hρ.2 (hP S₀ hS₀).card_pos.ne')⟩
        linarith
    let τ₀ : unitInterval :=
      ⟨relaxedTheta P ∅ z ρ₀ / (a * (1 - a)), ⟨(hτ_bds ρ₀ hρ₀).1, (hτ_bds ρ₀ hρ₀).2.le⟩⟩
    let τ₁ : unitInterval :=
      ⟨relaxedTheta P ∅ z ρ₁ / (a * (1 - a)), ⟨(hτ_bds ρ₁ hρ₁).1, (hτ_bds ρ₁ hρ₁).2.le⟩⟩
    rw [relaxedJointMeasure_self_eq_map_etaTau ha ha_lt τ₀ rfl,
      relaxedJointMeasure_self_eq_map_etaTau ha ha_lt τ₁ rfl]
    refine (klDiv_map_le _ _ (measurable_of_finite _)).trans ((etaTauPairKL_le (hτ_bds ρ₀ hρ₀).2
      (hτ_bds ρ₁ hρ₁).2 (by change 1 - a ≤ 1 / 2; linarith)).trans ?_)
    rw [klDiv_etaTauPairMeasure_half τ₀ τ₁]
    let w : Option (Finset (Fin n)) → ℝ≥0 := fun o ↦ match o with
      | none => ⟨1 - ∑ S ∈ P, z S / (4 * a * (1 - a)), sub_nonneg.mpr hsum_le⟩
      | some S => Real.toNNReal (z S / (4 * a * (1 - a)))
    let sOpt : Finset (Option (Finset (Fin n))) := insert none (P.image some)
    have hnone : (none : Option (Finset (Fin n))) ∉ P.image some := by simp
    have hw_some (S : Finset (Fin n)) (hS : S ∈ P) : (w (some S) : ℝ) = z S / (4 * a * (1 - a)) :=
      Real.coe_toNNReal _ (div_nonneg (hz.1 S hS) (by positivity))
    have hw_sum : ∑ o ∈ sOpt, w o = 1 := NNReal.eq (by
      rw [NNReal.coe_sum, NNReal.coe_one, Finset.sum_insert hnone,
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
        Finset.sum_congr rfl fun S hS ↦ hw_some S hS]
      change (1 - ∑ S ∈ P, z S / (4 * a * (1 - a))) + ∑ S ∈ P, z S / (4 * a * (1 - a)) = 1; ring)
    let p (ρ : ℝ) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) : Option (Finset (Fin n)) → unitInterval := fun o ↦
      match o with
      | none => ⟨1 / 2, by norm_num⟩
      | some S => ⟨(1 + ρ ^ S.card) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ _⟩
    have hmix (ρ : ℝ) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
        ∑ o ∈ sOpt, (w o : ℝ) * (p ρ hρ o : ℝ) =
          (1 + relaxedTheta P ∅ z ρ / (a * (1 - a))) / 2 := by
      rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
        Finset.sum_congr rfl fun S hS ↦ show (w (some S) : ℝ) * (p ρ hρ (some S) : ℝ) =
          z S / (4 * a * (1 - a)) * ((1 + ρ ^ S.card) / 2) by rw [hw_some S hS]]
      have hsplit : ∑ S ∈ P, z S / (4 * a * (1 - a)) * ((1 + ρ ^ S.card) / 2) =
          (1 / 2 : ℝ) * ∑ S ∈ P, z S / (4 * a * (1 - a)) +
          (1 / 2 : ℝ) * ∑ S ∈ P, z S * ρ ^ S.card / (4 * a * (1 - a)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, show relaxedTheta P ∅ z ρ / (a * (1 - a)) =
        ∑ S ∈ P, z S * ρ ^ S.card / (4 * a * (1 - a)) by
        rw [relaxedTheta_def, Finset.sum_empty, mul_zero, add_zero, ← Finset.sum_div]
        field_simp [hvar.ne']]
      change (1 - ∑ S ∈ P, z S / (4 * a * (1 - a))) * (1 / 2) + _ = _; ring
    refine (le_of_eq ?_).trans
      ((binaryKL_finset_sum_le_relaxed hw_sum (p ρ₀ hρ₀) (p ρ₁ hρ₁)).trans ?_)
    · congr 1
      · exact Subtype.ext (hmix ρ₀ hρ₀).symm
      · exact Subtype.ext (hmix ρ₁ hρ₁).symm
    · set M := sSup ((fun k : ℕ ↦ binaryKL
        ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₁ k⟩) '' Set.Icc 1 n)
      refine (Finset.sum_le_sum (g := fun o ↦ (w o : ℝ≥0∞) * M) fun o ho ↦ ?_).trans ?_
      · refine mul_le_mul_right ?_ (w o : ℝ≥0∞)
        rcases o with _ | S
        · dsimp [p]; rw [binaryKL_self]; exact bot_le
        · have hS : S ∈ P := by
            rcases Finset.mem_insert.mp ho with h | h
            · exact absurd h (by simp)
            · obtain ⟨S', hS', heq⟩ := Finset.mem_image.mp h; exact Option.some.inj heq ▸ hS'
          exact le_sSup ⟨S.card, ⟨(hP S hS).card_pos,
            (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩, rfl⟩
      · have hwe : ∑ o ∈ sOpt, (w o : ℝ≥0∞) = 1 := by
          have hwr : ∑ o ∈ sOpt, (w o : ℝ) = 1 := by rw [← NNReal.coe_sum, hw_sum, NNReal.coe_one]
          rw [Finset.sum_congr rfl fun o _ ↦ (ENNReal.ofReal_coe_nnreal (p := w o)).symm,
            ← ENNReal.ofReal_sum_of_nonneg (f := fun o ↦ (w o : ℝ)) fun o _ ↦ (w o).2,
            hwr, ENNReal.ofReal_one]
        rw [← Finset.sum_mul, hwe, one_mul]

/-- Supremum upper bound for the $g = f$ relaxation over $\mathcal{Z}(\mathcal{P}, \emptyset, a, a)$
for any $a \in [1 / 2, 1]$ and $\rho_0, \rho_1 \in [0, 1)$. -/
theorem sSup_klDiv_relaxedJointMeasure_self_le {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : ∀ S ∈ P, S.Nonempty) {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ico (0 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ico (0 : ℝ) 1) :
    sSup ((fun z : Finset (Fin n) → ℝ ↦
      klDiv (relaxedJointMeasure a a (relaxedTheta P ∅ z ρ₀))
        (relaxedJointMeasure a a (relaxedTheta P ∅ z ρ₁))) '' relaxedCoeffSet P ∅ a a) ≤
      sSup ((fun k : ℕ ↦ binaryKL
        ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₁ k⟩) '' Set.Icc 1 n) :=
  sSup_le fun _ ⟨_, hz, h⟩ ↦ h ▸ klDiv_relaxedJointMeasure_self_le hP ha ha1 hz hρ₀ hρ₁

/-- Tightness of the $g = f$ relaxation: when $\mathcal{N} = \emptyset$, $a = b = 1 / 2$, and
$\mathcal{P}$ contains a subset of every cardinality $k \in \{1, \dots, n\}$, the relaxed supremum
equals $\sup_{1 \le k \le n} d_{\mathrm{bin}}((1 + \rho_0^k)/2 \,\|\, (1 + \rho_1^k)/2)$. -/
theorem sSup_klDiv_relaxedJointMeasure_self_eq {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : ∀ S ∈ P, S.Nonempty) (hcard : ∀ k ∈ Set.Icc 1 n, ∃ S ∈ P, S.card = k)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ico (0 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ico (0 : ℝ) 1) :
    sSup ((fun z : Finset (Fin n) → ℝ ↦
      klDiv (relaxedJointMeasure (1 / 2) (1 / 2) (relaxedTheta P ∅ z ρ₀))
        (relaxedJointMeasure (1 / 2) (1 / 2) (relaxedTheta P ∅ z ρ₁))) ''
        relaxedCoeffSet P ∅ (1 / 2) (1 / 2)) =
      sSup ((fun k : ℕ ↦ binaryKL
        ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₁ k⟩) '' Set.Icc 1 n) := by
  refine le_antisymm (sSup_klDiv_relaxedJointMeasure_self_le hP le_rfl (by norm_num) hρ₀ hρ₁)
    (sSup_le fun _ ⟨k, hk, h⟩ ↦ h ▸ ?_)
  obtain ⟨S₀, hS₀, hS₀_card⟩ := hcard k hk
  let z : Finset (Fin n) → ℝ := fun S ↦ if S = S₀ then 1 else 0
  have hth (ρ : ℝ) : relaxedTheta P ∅ z ρ = (1 / 4 : ℝ) * ρ ^ k := by
    rw [relaxedTheta_def, Finset.sum_empty, mul_zero, add_zero,
      Finset.sum_eq_single S₀ (fun S _ hne ↦ by simp [z, hne]) (fun h ↦ absurd hS₀ h)]
    simp [z, hS₀_card]
  have hz : z ∈ relaxedCoeffSet P ∅ (1 / 2) (1 / 2) := by
    refine ⟨fun _ _ ↦ by dsimp [z]; split_ifs <;> norm_num, fun _ h ↦ absurd h (by simp),
      fun ρ hρ ↦ ?_, ?_⟩
    · rw [hth]
      have hp : |ρ ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr hρ)
      obtain ⟨h1, h2⟩ := abs_le.mp hp; constructor <;> linarith
    · rw [Finset.sum_empty, mul_zero, sub_zero,
        Finset.sum_eq_single S₀ (fun S _ hne ↦ by simp [z, hne]) (fun h ↦ absurd hS₀ h)]
      simp only [z, ↓reduceIte, mul_one]
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2) * (1 - 1 / 2) = (1 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  let τ₀ : unitInterval := ⟨ρ₀ ^ k, ⟨pow_nonneg hρ₀.1 k, pow_le_one₀ hρ₀.1 hρ₀.2.le⟩⟩
  let τ₁ : unitInterval := ⟨ρ₁ ^ k, ⟨pow_nonneg hρ₁.1 k, pow_le_one₀ hρ₁.1 hρ₁.2.le⟩⟩
  have hkl : klDiv (relaxedJointMeasure (1 / 2) (1 / 2) (relaxedTheta P ∅ z ρ₀))
      (relaxedJointMeasure (1 / 2) (1 / 2) (relaxedTheta P ∅ z ρ₁)) =
      binaryKL ⟨(1 + ρ₀ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₀ k⟩
        ⟨(1 + ρ₁ ^ k) / 2, half_one_add_pow_mem_unitInterval_relaxed hρ₁ k⟩ := by
    have heq₀ := relaxedJointMeasure_self_eq_map_etaTau (a := 1 / 2) (θ := relaxedTheta P ∅ z ρ₀)
      le_rfl (by norm_num) τ₀ (by rw [hth]; dsimp [τ₀]; ring)
    have heq₁ := relaxedJointMeasure_self_eq_map_etaTau (a := 1 / 2) (θ := relaxedTheta P ∅ z ρ₁)
      le_rfl (by norm_num) τ₁ (by rw [hth]; dsimp [τ₁]; ring)
    rw [heq₀, heq₁, show (⟨1 - 1 / 2, by norm_num⟩ : unitInterval) = ⟨1 / 2, by norm_num⟩ from
      Subtype.ext (by norm_num)]
    let ψ : ℝ × ℝ → Bool × Bool := fun q ↦ (!signToBoolTight q.1, !signToBoolTight q.2)
    have hψ : Measurable ψ :=
      ((measurable_of_finite _).comp (measurable_signToBoolTight.comp measurable_fst)).prodMk
        ((measurable_of_finite _).comp (measurable_signToBoolTight.comp measurable_snd))
    rw [klDiv_map_leftInv_tight _ _ (measurable_of_finite _) hψ (by
      rintro ⟨_ | _, _ | _⟩ <;> simp [ψ, signToBoolTight, boolSign_false, boolSign_true]),
      klDiv_etaTauPairMeasure_half τ₀ τ₁]
  dsimp only; rw [← hkl]; exact le_sSup ⟨z, hz, rfl⟩
end TightnessForSelf

/-! ### Unboundedness for General $(\rho_0, \rho_1)$ and $f \neq g$ -/
section Unboundedness
/-- For general $(\rho_0, \rho_1) \in (-1, 1)^2$ and distinct biased marginals $a < b$, a vector
$\bm{z} \in \mathcal{Z}(\mathcal{P}, \mathcal{N}, \bm{a}, \bm{b})$ can satisfy
$P_{UV, \bm{a}, \bm{b}, \bm{z}, \rho_0}(1, -1) > 0$ while
$P_{UV, \bm{a}, \bm{b}, \bm{z}, \rho_1}(1, -1) = 0$, making the relaxed KL divergence equal to
$\top$ (unbounded). -/
theorem exists_relaxedCoeffSet_klDiv_eq_top :
    ∃ (P N : Finset (Finset (Fin 4))) (a b ρ₀ ρ₁ : ℝ) (z : Finset (Fin 4) → ℝ),
      Disjoint P N ∧ (∀ S ∈ P, S.Nonempty) ∧ (∀ S ∈ N, S.Nonempty) ∧
      1 / 2 ≤ a ∧ a < b ∧ b < 1 ∧ ρ₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧ ρ₁ ∈ Set.Ioo (-1 : ℝ) 1 ∧
      z ∈ relaxedCoeffSet P N a b ∧
      0 < (relaxedJointMeasure a b (relaxedTheta P N z ρ₀)).real {(1, -1)} ∧
      (relaxedJointMeasure a b (relaxedTheta P N z ρ₁)).real {(1, -1)} = 0 ∧
      klDiv (relaxedJointMeasure a b (relaxedTheta P N z ρ₀))
        (relaxedJointMeasure a b (relaxedTheta P N z ρ₁)) = ⊤ := by
  let S₂ : Finset (Fin 4) := {0, 1}; let S₄ : Finset (Fin 4) := Finset.univ
  let P : Finset (Finset (Fin 4)) := {S₂}; let N : Finset (Finset (Fin 4)) := {S₄}
  let a : ℝ := 1 / 2; let b : ℝ := 99 / 100; let U : ℝ := a * (1 - b)
  let c₁ : ℝ := (25 / 8 : ℝ) * U; let c₂ : ℝ := (625 / 256 : ℝ) * U
  let z : Finset (Fin 4) → ℝ := fun S ↦ if S = S₂ then 4 * c₁ else if S = S₄ then -4 * c₂ else 0
  have hne : S₂ ≠ S₄ := by decide
  have hth (ρ : ℝ) : relaxedTheta P N z ρ = c₁ * ρ ^ 2 - c₂ * ρ ^ 4 := by
    simp only [relaxedTheta_def, P, N, Finset.sum_singleton, z, ↓reduceIte, hne.symm,
      show S₂.card = 2 by decide, show S₄.card = 4 by decide]; ring
  have hz : z ∈ relaxedCoeffSet P N a b := by
    refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_, fun ρ hρ ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hS]; dsimp [z, c₁, U, a, b]; norm_num
    · rw [Finset.mem_singleton.mp hS]; simp only [z, hne.symm, ↓reduceIte]
      dsimp [c₂, U, a, b]; norm_num
    · rw [hth]; have hsq : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
      have hlo : -(1 - a) * (1 - b) ≤ c₁ * ρ ^ 2 - c₂ * ρ ^ 4 := by
        have hnn : 0 ≤ c₁ * ρ ^ 2 - c₂ * ρ ^ 4 := by
          rw [show c₁ * ρ ^ 2 - c₂ * ρ ^ 4 = U * ρ ^ 2 * (25 / 8 - (625 / 256) * ρ ^ 2) by
            dsimp [c₁, c₂]; ring]
          dsimp [U, a, b]; nlinarith [sq_nonneg ρ]
        have hneg : -(1 - a) * (1 - b) ≤ 0 := by dsimp [a, b]; norm_num
        linarith
      have hhi : c₁ * ρ ^ 2 - c₂ * ρ ^ 4 ≤ a * (1 - b) := by
        have hid : a * (1 - b) - (c₁ * ρ ^ 2 - c₂ * ρ ^ 4) =
            U * (1 - (25 / 16 : ℝ) * ρ ^ 2) ^ 2 := by dsimp [c₁, c₂, U]; ring
        exact sub_nonneg.mp (hid ▸ mul_nonneg (by dsimp [U, a, b]; norm_num) (sq_nonneg _))
      exact ⟨hlo, hhi⟩
    · simp only [P, N, Finset.sum_singleton, z, ↓reduceIte, hne.symm]
      rw [show (1 / 4 : ℝ) * (4 * c₁) - (1 / 4 : ℝ) * (-4 * c₂) = c₁ + c₂ by ring,
        ← Real.sqrt_sq (show 0 ≤ c₁ + c₂ by dsimp [c₁, c₂, U, a, b]; norm_num)]
      exact Real.sqrt_le_sqrt (by dsimp [c₁, c₂, U, a, b]; norm_num)
  have hpos₀ : 0 < (relaxedJointMeasure a b (relaxedTheta P N z 0)).real {(1, -1)} := by
    rw [Measure.real, relaxedJointMeasure_singleton_one_neg_one, hth]
    dsimp [c₁, c₂, U, a, b]; norm_num
  have hzero₁ : (relaxedJointMeasure a b (relaxedTheta P N z (4 / 5))).real {(1, -1)} = 0 := by
    rw [Measure.real, relaxedJointMeasure_singleton_one_neg_one, hth,
      show a * (1 - b) - (c₁ * (4 / 5 : ℝ) ^ 2 - c₂ * (4 / 5 : ℝ) ^ 4) = 0 by
        dsimp [c₁, c₂, U, a, b]; norm_num, ENNReal.ofReal_zero, ENNReal.toReal_zero]
  have hkl_top : klDiv (relaxedJointMeasure a b (relaxedTheta P N z 0))
      (relaxedJointMeasure a b (relaxedTheta P N z (4 / 5))) = ⊤ :=
    klDiv_of_not_ac fun hac ↦ by
      have h0 : relaxedJointMeasure a b (relaxedTheta P N z (4 / 5)) {(1, -1)} = 0 := by
        rw [relaxedJointMeasure_singleton_one_neg_one, hth,
          show a * (1 - b) - (c₁ * (4 / 5 : ℝ) ^ 2 - c₂ * (4 / 5 : ℝ) ^ 4) = 0 by
            dsimp [c₁, c₂, U, a, b]; norm_num, ENNReal.ofReal_zero]
      simp [Measure.real, hac h0] at hpos₀
  exact ⟨P, N, a, b, 0, 4 / 5, z, Finset.disjoint_singleton.mpr hne,
    fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; exact ⟨0, by simp [S₂]⟩,
    fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; exact ⟨0, Finset.mem_univ 0⟩,
    by dsimp [a]; norm_num, by dsimp [a, b]; norm_num, by dsimp [b]; norm_num,
    by norm_num, by norm_num, hz, hpos₀, hzero₁, hkl_top⟩

/-- Corollary: the supremum of the relaxed optimization problem can equal `⊤` (unbounded) for
interior parameters $\rho_0, \rho_1 \in (-1, 1)$ and $a < b$. -/
theorem exists_sSup_relaxed_eq_top :
    ∃ (P N : Finset (Finset (Fin 4))) (a b ρ₀ ρ₁ : ℝ),
      Disjoint P N ∧ (∀ S ∈ P, S.Nonempty) ∧ (∀ S ∈ N, S.Nonempty) ∧
      1 / 2 ≤ a ∧ a < b ∧ b < 1 ∧
      ρ₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧ ρ₁ ∈ Set.Ioo (-1 : ℝ) 1 ∧
      sSup ((fun z : Finset (Fin 4) → ℝ ↦
        klDiv (relaxedJointMeasure a b (relaxedTheta P N z ρ₀))
          (relaxedJointMeasure a b (relaxedTheta P N z ρ₁))) ''
        relaxedCoeffSet P N a b) = ⊤ := by
  obtain ⟨P, N, a, b, ρ₀, ρ₁, z, hdisj, hP, hN, ha, hab, hb, hρ₀, hρ₁, hz, _, _, htop⟩ :=
    exists_relaxedCoeffSet_klDiv_eq_top
  exact ⟨P, N, a, b, ρ₀, ρ₁, hdisj, hP, hN, ha, hab, hb, hρ₀, hρ₁,
    top_unique (htop ▸ le_sSup ⟨z, hz, rfl⟩)⟩
end Unboundedness

end Papers.arxiv_2607_28162
