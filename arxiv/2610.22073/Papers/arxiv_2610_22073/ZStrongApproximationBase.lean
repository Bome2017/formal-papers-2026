module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import PaperLib.Probability.Concentration.KomlosMajorTusnady
public import Papers.arxiv_2610_22073.NormalizedZ

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.Concentration.KmtCorollaries
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# KMT Sequence-Space Coupling and Marginal Laws for `(Z_j)` (Section 3, Proposition 3.3 Base)

Provides the standardized Rademacher-difference measure, product independence and sub-Gaussian
Gaussian tail helpers, and the KMT sequence-space coupling `(zApprox, yTilde, yCoupled)` used in
`ZStrongApproximation` to prove `prop_ASIP_for_Z` (`\label{prop: ASIP for Z}`).

## Main definitions

- `Papers.«arxiv-2610.22073».radDiffNormMeasure`
- `Papers.«arxiv-2610.22073».E₀`, `Papers.«arxiv-2610.22073».Ω_Z`
- `Papers.«arxiv-2610.22073».kmtPushMap`, `Papers.«arxiv-2610.22073».eMaxDev`
- `Papers.«arxiv-2610.22073».zApprox`, `Papers.«arxiv-2610.22073».yTilde`,
  `Papers.«arxiv-2610.22073».yCoupled`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 3, Proposition 3.3 (`\label{prop: ASIP for Z}`, lines 556–623).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

/-! ### 1. Standardized Rademacher-Difference Law and KMT Input Verification -/

section RadDiffNorm

private def radDiffMap (p : ℝ × ℝ) : ℝ := (p.1 - p.2) / Real.sqrt 2

private lemma measurable_radDiffMap : Measurable radDiffMap := by
  unfold radDiffMap; fun_prop

/-- Law of `(X₁ - X₂) / √2` for i.i.d. Rademacher random variables `X₁, X₂`. -/
def radDiffNormMeasure : Measure ℝ :=
  (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure).map
    radDiffMap

instance instIsProbabilityMeasureRadDiffNormMeasure :
    IsProbabilityMeasure radDiffNormMeasure := by
  unfold radDiffNormMeasure
  exact ⟨by
    rw [Measure.map_apply measurable_radDiffMap MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

lemma integral_id_radDiffNormMeasure : ∫ x, x ∂radDiffNormMeasure = 0 := by
  let ρ := TauCeti.Probability.rademacherMeasure
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (ρ.prod ρ) :=
    (TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ x)).comp_fst ρ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (ρ.prod ρ) :=
    (TauCeti.Probability.integrable_rademacherMeasure (fun x : ℝ ↦ x)).comp_snd ρ
  rw [radDiffNormMeasure, integral_map measurable_radDiffMap.aemeasurable (by fun_prop)]
  simp_rw [radDiffMap]
  rw [integral_div, integral_sub h1 h2, integral_fun_fst (fun x : ℝ ↦ x),
    integral_fun_snd (fun y : ℝ ↦ y), TauCeti.Probability.integral_id_rademacherMeasure]
  simp

lemma integral_sq_radDiffNormMeasure : ∫ x, x ^ 2 ∂radDiffNormMeasure = 1 := by
  let ρ := TauCeti.Probability.rademacherMeasure
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ρ.prod ρ) :=
    (TauCeti.Probability.integrable_pow_rademacherMeasure 2).comp_fst ρ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (ρ.prod ρ) :=
    (TauCeti.Probability.integrable_pow_rademacherMeasure 2).comp_snd ρ
  have h12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (ρ.prod ρ) :=
    (TauCeti.Probability.integrable_rademacherMeasure id).mul_prod
      (TauCeti.Probability.integrable_rademacherMeasure id)
  have h12' : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2)) (ρ.prod ρ) :=
    h1.sub (h12.const_mul 2)
  have hsq : (fun p : ℝ × ℝ ↦ radDiffMap p ^ 2) =
      fun p ↦ (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2) / 2 := by
    ext p; unfold radDiffMap; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [radDiffNormMeasure, integral_map measurable_radDiffMap.aemeasurable (by fun_prop), hsq,
    integral_div, integral_add h12' h2, integral_sub h1 (h12.const_mul 2),
    integral_const_mul, integral_fun_fst (fun x : ℝ ↦ x ^ 2),
    integral_fun_snd (fun y : ℝ ↦ y ^ 2),
    integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  have hp2 : ∫ x : ℝ, x ^ 2 ∂ρ = 1 := by
    rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]; norm_num
  have hp1 : ∫ x : ℝ, x ∂ρ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  rw [hp2, hp1]; norm_num

lemma ae_abs_le_sqrt_two_radDiffNormMeasure :
    ∀ᵐ x ∂radDiffNormMeasure, |x| ≤ Real.sqrt 2 := by
  let ρ := TauCeti.Probability.rademacherMeasure
  have hae : ∀ᵐ x ∂ρ, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(ρ.prod ρ), p.1 = 1 ∨ p.1 = -1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae hae
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(ρ.prod ρ), p.2 = 1 ∨ p.2 = -1 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hae
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ Real.sqrt 2} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [radDiffNormMeasure, ae_map_iff measurable_radDiffMap.aemeasurable hmeas]
  filter_upwards [h1, h2] with p hp1 hp2
  have hab1 : |p.1| = 1 := by rcases hp1 with h | h <;> rw [h] <;> norm_num
  have hab2 : |p.2| = 1 := by rcases hp2 with h | h <;> rw [h] <;> norm_num
  unfold radDiffMap
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  calc |p.1 - p.2| / Real.sqrt 2
      ≤ (|p.1| + |p.2|) / Real.sqrt 2 := by gcongr; exact abs_sub _ _
    _ = 2 / Real.sqrt 2 := by rw [hab1, hab2]; norm_num
    _ = Real.sqrt 2 := by
        rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne', Real.mul_self_sqrt (by norm_num)]

lemma integrable_exp_abs_radDiffNormMeasure :
    Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) radDiffNormMeasure :=
  integrable_exp_abs_of_ae_abs_le ae_abs_le_sqrt_two_radDiffNormMeasure one_pos

private lemma charFun_radDiffNormMeasure (u : ℝ) :
    charFun radDiffNormMeasure u = (Real.cos (u / Real.sqrt 2) : ℂ) ^ 2 := by
  let ρ := TauCeti.Probability.rademacherMeasure
  rw [radDiffNormMeasure, charFun_apply_real, integral_map measurable_radDiffMap.aemeasurable
    (by fun_prop)]
  have hexp : ∀ p : ℝ × ℝ,
      Complex.exp ((u : ℂ) * (radDiffMap p : ℂ) * Complex.I) =
        Complex.exp (((u / Real.sqrt 2 : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I) *
          Complex.exp (((-(u / Real.sqrt 2) : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
    intro p; rw [← Complex.exp_add]; congr 1; unfold radDiffMap; push_cast; ring
  simp_rw [hexp]
  rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp (((u / Real.sqrt 2 : ℝ) : ℂ) * x * Complex.I))
    (fun y : ℝ ↦ Complex.exp (((-(u / Real.sqrt 2) : ℝ) : ℂ) * y * Complex.I))]
  have hc1 : ∫ x, Complex.exp (((u / Real.sqrt 2 : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂ρ =
      (Real.cos (u / Real.sqrt 2) : ℂ) := by
    rw [← charFun_apply_real]; exact TauCeti.Probability.charFun_rademacherMeasure _
  have hc2 : ∫ y, Complex.exp (((-(u / Real.sqrt 2) : ℝ) : ℂ) * (y : ℂ) * Complex.I) ∂ρ =
      (Real.cos (-(u / Real.sqrt 2)) : ℂ) := by
    rw [← charFun_apply_real]; exact TauCeti.Probability.charFun_rademacherMeasure _
  rw [hc1, hc2, Real.cos_neg, sq]

end RadDiffNorm

/-! ### 2. Product Independence and Sub-Gaussian Gaussian Helpers -/

section ProdIndepHelpers

private lemma iIndepFun_prod_sumElim
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ι₁ ι₂ α : Type*} [mα : MeasurableSpace α]
    {X₁ : ι₁ → Ω₁ → α} {X₂ : ι₂ → Ω₂ → α}
    (hX₁ : iIndepFun X₁ P₁) (hX₂ : iIndepFun X₂ P₂) :
    iIndepFun (Sum.elim (fun i (q : Ω₁ × Ω₂) ↦ X₁ i q.1) (fun j (q : Ω₁ × Ω₂) ↦ X₂ j q.2))
      (P₁.prod P₂) := by
  classical
  let Y : ι₁ ⊕ ι₂ → Ω₁ × Ω₂ → α :=
    Sum.elim (fun i (q : Ω₁ × Ω₂) ↦ X₁ i q.1) (fun j (q : Ω₁ × Ω₂) ↦ X₂ j q.2)
  rw [iIndepFun_iff]
  intro s f' hf'
  let t : (u : ι₁ ⊕ ι₂) → Set α := fun u ↦ if hu : u ∈ s then (hf' u hu).choose else Set.univ
  have ht_meas : ∀ u ∈ s, MeasurableSet (t u) := fun u hu ↦ by
    simpa only [t, hu, ↓reduceDIte] using (hf' u hu).choose_spec.1
  have ht_eq : ∀ u ∈ s, Y u ⁻¹' t u = f' u := fun u hu ↦ by
    simpa only [t, hu, ↓reduceDIte] using (hf' u hu).choose_spec.2
  let s₁ : Finset ι₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ : Finset ι₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  have hs_split : s =
      (s₁.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion (s₂.map ⟨Sum.inr, Sum.inr_injective⟩)
        (by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rcases Finset.mem_map.mp hu₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hu₂ with ⟨j, _, h⟩
          exact Sum.inl_ne_inr h.symm) := by
    ext u; cases u <;> simp [s₁, s₂]
  have hinter_eq : (⋂ u ∈ s, f' u) =
      (⋂ i ∈ s₁, X₁ i ⁻¹' t (.inl i)) ×ˢ (⋂ j ∈ s₂, X₂ j ⁻¹' t (.inr j)) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · have hi' : Sum.inl i ∈ s := Finset.mem_preimage.mp hi
        have hmem := h (.inl i) hi'
        rw [← ht_eq (.inl i) hi'] at hmem
        simpa [Y] using hmem
      · have hj' : Sum.inr j ∈ s := Finset.mem_preimage.mp hj
        have hmem := h (.inr j) hj'
        rw [← ht_eq (.inr j) hj'] at hmem
        simpa [Y] using hmem
    · rintro ⟨h1, h2⟩ u hu
      rw [← ht_eq u hu]
      cases u with
      | inl i => simpa [Y] using h1 i (Finset.mem_preimage.mpr hu)
      | inr j => simpa [Y] using h2 j (Finset.mem_preimage.mpr hu)
  have hm1 : ∀ i ∈ s₁, MeasurableSet[mα.comap (X₁ i)] (X₁ i ⁻¹' t (.inl i)) :=
    fun i hi ↦ ⟨t (.inl i), ht_meas (.inl i) (Finset.mem_preimage.mp hi), rfl⟩
  have hm2 : ∀ j ∈ s₂, MeasurableSet[mα.comap (X₂ j)] (X₂ j ⁻¹' t (.inr j)) :=
    fun j hj ↦ ⟨t (.inr j), ht_meas (.inr j) (Finset.mem_preimage.mp hj), rfl⟩
  have hf1 : ∀ i ∈ s₁, (P₁.prod P₂) (f' (.inl i)) = P₁ (X₁ i ⁻¹' t (.inl i)) := by
    intro i hi
    have hi' : Sum.inl i ∈ s := Finset.mem_preimage.mp hi
    rw [← ht_eq (.inl i) hi']
    have hpre : Y (.inl i) ⁻¹' t (.inl i) = (X₁ i ⁻¹' t (.inl i)) ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp [Y]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hf2 : ∀ j ∈ s₂, (P₁.prod P₂) (f' (.inr j)) = P₂ (X₂ j ⁻¹' t (.inr j)) := by
    intro j hj
    have hj' : Sum.inr j ∈ s := Finset.mem_preimage.mp hj
    rw [← ht_eq (.inr j) hj']
    have hpre : Y (.inr j) ⁻¹' t (.inr j) = Set.univ ×ˢ (X₂ j ⁻¹' t (.inr j)) := by
      ext ⟨a, b⟩; simp [Y]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  rw [hinter_eq, Measure.prod_prod, hX₁.meas_biInter hm1, hX₂.meas_biInter hm2]
  conv_rhs => rw [hs_split]
  rw [Finset.prod_disjUnion, Finset.prod_map, Finset.prod_map]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ (hf1 i hi).symm
  · exact Finset.prod_congr rfl fun j hj ↦ (hf2 j hj).symm

lemma hasSubgaussianMGF_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    HasSubgaussianMGF X v P := by
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hX.map_eq]
  refine ⟨integrable_exp_mul_gaussianReal, fun t ↦ ?_⟩
  rw [mgf_id_gaussianReal]; simp

lemma hasSubgaussianMGF_abs_tail_of_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c P)
    {V' t : ℝ} (ht : 0 < t) (hc : (c : ℝ) ≤ V') :
    P {ω | t < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * V'))) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hmem : ∀ᵐ ω ∂P, ¬(t < |X ω|) := by
      filter_upwards [hX.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hω, ht.le]
    have hmeas0 : P {ω | t < |X ω|} = 0 := by simpa using ae_iff.mp hmem
    rw [hmeas0]; exact bot_le
  · have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    have h1 : P {ω | t ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (c : ℝ)))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hX.measure_ge_le ht.le)
    have h2 : P {ω | t ≤ -X ω} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (c : ℝ)))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hX.neg.measure_ge_le ht.le)
    have hsub : {ω | t < |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
      intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢
      rcases lt_abs.mp hω with hp | hn
      · exact Or.inl hp.le
      · exact Or.inr hn.le
    calc P {ω | t < |X ω|}
        ≤ P ({ω | t ≤ X ω} ∪ {ω | t ≤ -X ω}) := measure_mono hsub
      _ ≤ P {ω | t ≤ X ω} + P {ω | t ≤ -X ω} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (c : ℝ)))) +
            ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (c : ℝ)))) := add_le_add h1 h2
      _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (c : ℝ)))) := by
            rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf
      _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * V'))) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (by norm_num))
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)

end ProdIndepHelpers

/-! ### 3. KMT Sequence-Space Coupling and Marginal Laws -/

section KMTCoupling

/-- Sequence-pair state space `(ℕ → ℝ) × (ℕ → ℝ)` for one KMT block. -/
abbrev E₀ : Type := (ℕ → ℝ) × (ℕ → ℝ)

/-- Product coupling space `(ℕ → E₀) × (Fin 4 → ℝ)` for `(Z_j)` and `(Y_j)`. -/
abbrev Ω_Z : Type := (ℕ → E₀) × (Fin 4 → ℝ)

/-- Map sending a KMT coupling `(ξ, W)` to increment sequences `(ξ_m, W_{m+1} - W_m)`. -/
@[expose] def kmtPushMap {Ω₀ : Type*} (ξ : ℕ → Ω₀ → ℝ) (W : ℝ≥0 → Ω₀ → ℝ) (ω₀ : Ω₀) : E₀ :=
  (fun m ↦ ξ m ω₀, fun m ↦ W ((m + 1 : ℕ) : ℝ≥0) ω₀ - W (m : ℝ≥0) ω₀)

lemma aemeasurable_kmtPushMap {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {ξ : ℕ → Ω₀ → ℝ} {W : ℝ≥0 → Ω₀ → ℝ}
    (hξ : ∀ m, AEMeasurable (ξ m) P₀) (hW : ∀ t : ℝ≥0, AEMeasurable (W t) P₀) :
    AEMeasurable (kmtPushMap ξ W) P₀ :=
  (aemeasurable_pi_iff.mpr hξ).prodMk (aemeasurable_pi_iff.mpr fun m ↦
    (hW ((m + 1 : ℕ) : ℝ≥0)).sub (hW (m : ℝ≥0)))

/-- Maximum partial-sum discrepancy `max_{r ≤ n + 1} |∑_{m < r} (e₁(m) - e₂(m))|` on `E₀`. -/
@[expose] def eMaxDev (n : ℕ) (e : E₀) : ℝ :=
  (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one
    (fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)

lemma measurable_eMaxDev (n : ℕ) : Measurable (eMaxDev n) := by
  have hsup : ∀ M : ℕ, Measurable (fun e : E₀ ↦
      (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
        (fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)) := by
    intro M
    induction M with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sup'_singleton, Finset.range_zero,
        Finset.sum_empty, abs_zero]
      exact measurable_const
    | succ M ih =>
      have hstep : (fun e : E₀ ↦
          (Finset.range (M + 2)).sup' Finset.nonempty_range_add_one
            (fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)) =
          fun e : E₀ ↦ max
            ((Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
              (fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|))
            |∑ m ∈ Finset.range (M + 1), (e.1 m - e.2 m)| := by
        ext e
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hr) with hlt | rfl
          · exact (Finset.le_sup' (f := fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)
              (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
          · exact le_max_right _ _
        · refine max_le (Finset.sup'_le _ _ fun r hr ↦
            Finset.le_sup' (f := fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)
              (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))))
            (Finset.le_sup' (f := fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)
              (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      rw [hstep]
      refine ih.max (continuous_abs.measurable.comp ?_)
      exact Finset.measurable_sum _ fun m _ ↦
        ((measurable_pi_apply m).comp measurable_fst).sub
          ((measurable_pi_apply m).comp measurable_snd)
  exact hsup (n + 1)

lemma eMaxDev_nonneg (n : ℕ) (e : E₀) : 0 ≤ eMaxDev n e :=
  le_trans (abs_nonneg _) (Finset.le_sup'
    (f := fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)
    (Finset.mem_range.mpr (Nat.zero_lt_succ (n + 1))))

lemma abs_sum_Ico_le_two_mul_eMaxDev {L R n : ℕ} (hLR : L ≤ R) (hRn : R ≤ n + 1)
    (e : E₀) :
    |∑ m ∈ Finset.Ico L R, (e.1 m - e.2 m)| ≤ 2 * eMaxDev n e := by
  have hid : ∑ m ∈ Finset.Ico L R, (e.1 m - e.2 m) =
      (∑ m ∈ Finset.range R, (e.1 m - e.2 m)) - (∑ m ∈ Finset.range L, (e.1 m - e.2 m)) :=
    eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun m ↦ e.1 m - e.2 m) hLR)
  have hR_le : |∑ m ∈ Finset.range R, (e.1 m - e.2 m)| ≤ eMaxDev n e :=
    Finset.le_sup' (f := fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)
      (Finset.mem_range.mpr (by omega))
  have hL_le : |∑ m ∈ Finset.range L, (e.1 m - e.2 m)| ≤ eMaxDev n e :=
    Finset.le_sup' (f := fun r ↦ |∑ m ∈ Finset.range r, (e.1 m - e.2 m)|)
      (Finset.mem_range.mpr (by omega))
  rw [hid]
  exact (abs_sub _ _).trans (by linarith)

private lemma eMaxDev_comp_kmtPushMap_ae {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {ξ : ℕ → Ω₀ → ℝ} {W : ℝ≥0 → Ω₀ → ℝ} (hW : IsBrownianReal W P₀) (n : ℕ) :
    ∀ᵐ ω₀ ∂P₀, eMaxDev n (kmtPushMap ξ W ω₀) = kmtMaxDeviation ξ W (n + 1) ω₀ := by
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω₀ h0
  have hsum : ∀ r : ℕ,
      ∑ m ∈ Finset.range r, ((kmtPushMap ξ W ω₀).1 m - (kmtPushMap ξ W ω₀).2 m) =
        kmtPartialSum ξ r ω₀ - W (r : ℝ≥0) ω₀ := by
    intro r
    induction r with
    | zero => simp [h0]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, kmtPartialSum_succ]
      dsimp [kmtPushMap]; ring
  rw [eMaxDev, kmtMaxDeviation_def]
  congr 1
  ext r
  rw [hsum r]

lemma kmtPushMap_tail_bound {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ξ : ℕ → Ω₀ → ℝ} {W : ℝ≥0 → Ω₀ → ℝ}
    {C_KMT K_KMT lam_KMT : ℝ}
    (hξ : ∀ m, AEMeasurable (ξ m) P₀) (hW : IsBrownianReal W P₀)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P₀.real {ω | C_KMT * Real.log (n : ℝ) + x < kmtMaxDeviation ξ W n ω} ≤
        K_KMT * Real.exp (-lam_KMT * x))
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (P₀.map (kmtPushMap ξ W)) {e : E₀ | C_KMT * Real.log ((n + 1 : ℕ) : ℝ) + x < eMaxDev n e} ≤
      ENNReal.ofReal (K_KMT * Real.exp (-lam_KMT * x)) := by
  have hpush := aemeasurable_kmtPushMap hξ (fun t ↦ hW.toIsPreBrownianReal.aemeasurable t)
  have hset_meas : MeasurableSet
      {e : E₀ | C_KMT * Real.log ((n + 1 : ℕ) : ℝ) + x < eMaxDev n e} :=
    measurableSet_lt measurable_const (measurable_eMaxDev n)
  rw [Measure.map_apply_of_aemeasurable hpush hset_meas]
  have hpre_eq : P₀ (kmtPushMap ξ W ⁻¹'
      {e : E₀ | C_KMT * Real.log ((n + 1 : ℕ) : ℝ) + x < eMaxDev n e}) =
      P₀ {ω₀ | C_KMT * Real.log ((n + 1 : ℕ) : ℝ) + x < kmtMaxDeviation ξ W (n + 1) ω₀} := by
    refine measure_congr ?_
    filter_upwards [eMaxDev_comp_kmtPushMap_ae (ξ := ξ) hW n] with ω₀ hω₀
    simp only [mem_preimage, mem_ofPred_eq, hω₀]
  rw [hpre_eq, ← ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
  exact ENNReal.ofReal_le_ofReal (htail (n + 1) (by omega) x hx)

lemma kmtPushMap_fst_map {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {ξ : ℕ → Ω₀ → ℝ} {W : ℝ≥0 → Ω₀ → ℝ}
    (hξ_ind : iIndepFun ξ P₀) (hξ_law : ∀ m, HasLaw (ξ m) radDiffNormMeasure P₀)
    (hW : IsBrownianReal W P₀) :
    (P₀.map (kmtPushMap ξ W)).map Prod.fst =
      Measure.infinitePi (fun _ : ℕ ↦ radDiffNormMeasure) := by
  have hpush := aemeasurable_kmtPushMap (fun m ↦ (hξ_law m).aemeasurable)
    (fun t ↦ hW.toIsPreBrownianReal.aemeasurable t)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpush]
  have hcomp : Prod.fst ∘ kmtPushMap ξ W = fun ω₀ m ↦ ξ m ω₀ := rfl
  have hmap : (fun m ↦ P₀.map (ξ m)) = fun _ ↦ radDiffNormMeasure :=
    funext fun m ↦ (hξ_law m).map_eq
  rw [hcomp, hξ_ind.map_fun_eq_infinitePi_map₀' (fun m ↦ (hξ_law m).aemeasurable), hmap]

lemma kmtPushMap_snd_map {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {ξ : ℕ → Ω₀ → ℝ} {W : ℝ≥0 → Ω₀ → ℝ}
    (hξ_ae : ∀ m, AEMeasurable (ξ m) P₀) (hW : IsBrownianReal W P₀) :
    (P₀.map (kmtPushMap ξ W)).map Prod.snd =
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by
  have hpush := aemeasurable_kmtPushMap hξ_ae
    (fun t ↦ hW.toIsPreBrownianReal.aemeasurable t)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpush]
  have hcomp : Prod.snd ∘ kmtPushMap ξ W =
      fun ω₀ m ↦ W ((m + 1 : ℕ) : ℝ≥0) ω₀ - W (m : ℝ≥0) ω₀ := rfl
  have hind : iIndepFun (fun m ω₀ ↦ W ((m + 1 : ℕ) : ℝ≥0) ω₀ - W (m : ℝ≥0) ω₀) P₀ :=
    hW.toIsPreBrownianReal.hasIndepIncrements.nat Nat.mono_cast
  have hae : ∀ m : ℕ, AEMeasurable (fun ω₀ ↦ W ((m + 1 : ℕ) : ℝ≥0) ω₀ - W (m : ℝ≥0) ω₀) P₀ :=
    fun m ↦ (hW.toIsPreBrownianReal.aemeasurable _).sub (hW.toIsPreBrownianReal.aemeasurable _)
  have hmap : (fun m : ℕ ↦ P₀.map (fun ω₀ ↦ W ((m + 1 : ℕ) : ℝ≥0) ω₀ - W (m : ℝ≥0) ω₀)) =
      fun _ ↦ gaussianReal 0 1 := by
    ext1 m
    have hlaw := hW.toIsPreBrownianReal.hasLaw_sub ((m + 1 : ℕ) : ℝ≥0) (m : ℝ≥0)
    have hd : nndist (((m + 1 : ℕ) : ℝ≥0).1) ((m : ℝ≥0).1) = 1 := by
      apply NNReal.coe_injective
      rw [coe_nndist, Real.dist_eq]
      push_cast; norm_num
    rw [hd] at hlaw
    exact hlaw.map_eq
  rw [hcomp, hind.map_fun_eq_infinitePi_map₀' hae, hmap]

/-- Coupled Rademacher-difference sum `Z'_j` on `Ω_Z`. -/
@[expose] def zApprox (j : ℕ) (q : Ω_Z) : ℝ :=
  ∑ k ∈ kWindow j, Real.sqrt 2 * aSeq k * (q.1 k).1 (j - pSeq k)

lemma zApprox_apply (j : ℕ) (q : Ω_Z) :
    zApprox j q = ∑ k ∈ kWindow j, Real.sqrt 2 * aSeq k * (q.1 k).1 (j - pSeq k) := by
  unfold zApprox; rfl

/-- Unnormalized coupled Gaussian sum `Ỹ_j` on `Ω_Z`. -/
@[expose] def yTilde (j : ℕ) (q : Ω_Z) : ℝ :=
  ∑ k ∈ kWindow j, Real.sqrt 2 * aSeq k * (q.1 k).2 (j - pSeq k)

lemma yTilde_apply (j : ℕ) (q : Ω_Z) :
    yTilde j q = ∑ k ∈ kWindow j, Real.sqrt 2 * aSeq k * (q.1 k).2 (j - pSeq k) := by
  unfold yTilde; rfl

/-- Variance-normalized i.i.d. `N(0, σ²)` sequence `Y_j` on `Ω_Z`. -/
@[expose] def yCoupled {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (fam : KosloffVolnyRademacherFamily T μ) (j : ℕ) (q : Ω_Z) : ℝ :=
  if hj : 4 ≤ j then
    (sigma / Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ)) * yTilde j q
  else
    q.2 ⟨j, Nat.lt_of_not_ge hj⟩

lemma yCoupled_of_le {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (fam : KosloffVolnyRademacherFamily T μ) {j : ℕ} (hj : 4 ≤ j) (q : Ω_Z) :
    yCoupled fam j q =
      (sigma / Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ)) * yTilde j q := by
  simp [yCoupled, hj]

lemma measurable_zApprox (j : ℕ) : Measurable (zApprox j) := by
  unfold zApprox
  refine Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
  exact (measurable_pi_apply _).comp (measurable_fst.comp ((measurable_pi_apply k).comp
    measurable_fst))

lemma measurable_yTilde (j : ℕ) : Measurable (yTilde j) := by
  unfold yTilde
  refine Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
  exact (measurable_pi_apply _).comp (measurable_snd.comp ((measurable_pi_apply k).comp
    measurable_fst))

lemma measurable_yCoupled {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (fam : KosloffVolnyRademacherFamily T μ) (j : ℕ) :
    Measurable (yCoupled fam j) := by
  unfold yCoupled
  split_ifs
  · exact measurable_const.mul (measurable_yTilde j)
  · exact (measurable_pi_apply _).comp measurable_snd

private lemma kWindow_disjoint_pairs {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint ((kWindow j₁).image (fun k ↦ (k, j₁ - pSeq k)))
      ((kWindow j₂).image (fun k ↦ (k, j₂ - pSeq k))) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨k₂, hk₂, heq⟩
  have hk_eq : k₂ = k₁ := congrArg Prod.fst heq
  subst hk_eq
  have hm_eq : j₂ - pSeq k₂ = j₁ - pSeq k₂ := congrArg Prod.snd heq
  have hp₁ : pSeq k₂ ≤ j₁ := (Finset.mem_filter.mp hk₁).2.1
  have hp₂ : pSeq k₂ ≤ j₂ := (Finset.mem_filter.mp hk₂).2.1
  exact hne (by omega)

private lemma iIndepFun_eval_coord_infinitePi {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (π₀ : E₀ → ℕ → ℝ) (hπ₀ : Measurable π₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hQ₀ : Q₀.map π₀ = Measure.infinitePi (fun _ : ℕ ↦ ν)) :
    iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ → E₀) ↦ π₀ (ω p.1) p.2)
      (Measure.infinitePi (fun _ : ℕ ↦ Q₀)) := by
  let P_E := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  refine iIndepFun_uncurry' (X := fun k m (ω : ℕ → E₀) ↦ π₀ (ω k) m)
    (fun k m ↦ (measurable_pi_apply m).comp (hπ₀.comp (measurable_pi_apply k))) ?_ ?_
  · exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q₀)).comp
      (fun _ e ↦ π₀ e) (fun _ ↦ hπ₀)
  · intro k
    have hm : ∀ m : ℕ, Measurable (fun ω : ℕ → E₀ ↦ π₀ (ω k) m) := fun m ↦
      (measurable_pi_apply m).comp (hπ₀.comp (measurable_pi_apply k))
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    have hmap_k : P_E.map (fun ω m ↦ π₀ (ω k) m) = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
      have hcomp : (fun (ω : ℕ → E₀) m ↦ π₀ (ω k) m) = π₀ ∘ (fun ω ↦ ω k) := rfl
      rw [hcomp, ← Measure.map_map hπ₀ (measurable_pi_apply k),
        Measure.infinitePi_map_eval, hQ₀]
    have hmap_m : (fun m : ℕ ↦ P_E.map (fun ω : ℕ → E₀ ↦ π₀ (ω k) m)) = fun _ ↦ ν := by
      ext1 m
      have heval : (fun ω : ℕ → E₀ ↦ π₀ (ω k) m) =
          (fun f : ℕ → ℝ ↦ f m) ∘ (fun ω m' ↦ π₀ (ω k) m') := rfl
      rw [heval, ← Measure.map_map (measurable_pi_apply m)
          (measurable_pi_iff.mpr fun m' ↦ hm m'), hmap_k, Measure.infinitePi_map_eval]
    rw [hmap_k, hmap_m]

private lemma iIndepFun_eval_coord_P_Z {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (π₀ : E₀ → ℕ → ℝ) (hπ₀ : Measurable π₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hQ₀ : Q₀.map π₀ = Measure.infinitePi (fun _ : ℕ ↦ ν))
    (P_U : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure P_U] :
    iIndepFun (fun (p : ℕ × ℕ) (q : Ω_Z) ↦ π₀ (q.1 p.1) p.2)
      ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U) := by
  let P_E := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  let P_Z := P_E.prod P_U
  have hcoord_E := iIndepFun_eval_coord_infinitePi π₀ hπ₀ hQ₀
  have hm_E : ∀ p : ℕ × ℕ, Measurable (fun ω : ℕ → E₀ ↦ π₀ (ω p.1) p.2) := fun p ↦
    (measurable_pi_apply p.2).comp (hπ₀.comp (measurable_pi_apply p.1))
  have hm_Z : ∀ p : ℕ × ℕ, Measurable (fun q : Ω_Z ↦ π₀ (q.1 p.1) p.2) := fun p ↦
    (hm_E p).comp measurable_fst
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_Z]
  have hcomp : (fun (q : Ω_Z) (p : ℕ × ℕ) ↦ π₀ (q.1 p.1) p.2) =
      (fun ω p ↦ π₀ (ω p.1) p.2) ∘ Prod.fst := rfl
  have hmap_p : (fun p : ℕ × ℕ ↦ P_Z.map (fun q : Ω_Z ↦ π₀ (q.1 p.1) p.2)) =
      fun p ↦ P_E.map (fun ω ↦ π₀ (ω p.1) p.2) := by
    ext1 p
    have hcomp_p : (fun (q : Ω_Z) ↦ π₀ (q.1 p.1) p.2) =
        (fun ω ↦ π₀ (ω p.1) p.2) ∘ Prod.fst := rfl
    rw [hcomp_p, ← Measure.map_map (hm_E p) measurable_fst, measurePreserving_fst.map_eq]
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hm_E) measurable_fst,
    measurePreserving_fst.map_eq, hcoord_E.map_fun_eq_infinitePi_map hm_E, hmap_p]

lemma map_eval_coord_P_Z {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (π₀ : E₀ → ℕ → ℝ) (hπ₀ : Measurable π₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hQ₀ : Q₀.map π₀ = Measure.infinitePi (fun _ : ℕ ↦ ν))
    (P_U : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure P_U] (k m : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U).map (fun q : Ω_Z ↦ π₀ (q.1 k) m) = ν := by
  have hc : (fun q : Ω_Z ↦ π₀ (q.1 k) m) =
      (fun f : ℕ → ℝ ↦ f m) ∘ π₀ ∘ (fun ω : ℕ → E₀ ↦ ω k) ∘ Prod.fst := rfl
  rw [hc, ← Measure.map_map (measurable_pi_apply m) (hπ₀.comp
    ((measurable_pi_apply k).comp measurable_fst)),
    ← Measure.map_map hπ₀ ((measurable_pi_apply k).comp measurable_fst),
    ← Measure.map_map (measurable_pi_apply k) measurable_fst,
    measurePreserving_fst.map_eq, Measure.infinitePi_map_eval, hQ₀,
    Measure.infinitePi_map_eval]

private lemma charFun_sum_kWindow {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (π₀ : E₀ → ℕ → ℝ) (hπ₀ : Measurable π₀)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hQ₀ : Q₀.map π₀ = Measure.infinitePi (fun _ : ℕ ↦ ν))
    (P_U : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure P_U] (j : ℕ) (t : ℝ) :
    charFun (((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U).map
        (fun q : Ω_Z ↦ ∑ k ∈ kWindow j, Real.sqrt 2 * aSeq k * π₀ (q.1 k) (j - pSeq k))) t =
      ∏ k ∈ kWindow j, charFun ν (Real.sqrt 2 * aSeq k * t) := by
  let P_E := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  let P_Z := P_E.prod P_U
  have : IsProbabilityMeasure P_Z := inferInstance
  have hcoord_Z := iIndepFun_eval_coord_P_Z π₀ hπ₀ hQ₀ P_U
  let g : ℕ → ℕ × ℕ := fun k ↦ (k, j - pSeq k)
  have hg : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
  have hind_k : iIndepFun (fun k (q : Ω_Z) ↦ Real.sqrt 2 * aSeq k * π₀ (q.1 k) (j - pSeq k)) P_Z :=
    (hcoord_Z.precomp hg).comp (fun k r ↦ Real.sqrt 2 * aSeq k * r)
      (fun _ ↦ measurable_const_mul _)
  have hmeas_k : ∀ k ∈ kWindow j,
      AEMeasurable (fun q : Ω_Z ↦ Real.sqrt 2 * aSeq k * π₀ (q.1 k) (j - pSeq k)) P_Z :=
    fun k _ ↦ (measurable_const.mul ((measurable_pi_apply _).comp (hπ₀.comp
      ((measurable_pi_apply k).comp measurable_fst)))).aemeasurable
  have hchar_prod := hind_k.restrict (kWindow j) |>.charFun_map_fun_finsetSum_eq_prod hmeas_k
  rw [hchar_prod, Finset.prod_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hm_c : Measurable (fun q : Ω_Z ↦ π₀ (q.1 k) (j - pSeq k)) :=
    (measurable_pi_apply _).comp (hπ₀.comp ((measurable_pi_apply k).comp measurable_fst))
  have hc2 : (fun q : Ω_Z ↦ Real.sqrt 2 * aSeq k * π₀ (q.1 k) (j - pSeq k)) =
      (fun x : ℝ ↦ Real.sqrt 2 * aSeq k * x) ∘ (fun q : Ω_Z ↦ π₀ (q.1 k) (j - pSeq k)) := rfl
  rw [hc2, ← Measure.map_map (measurable_const_mul _) hm_c,
    map_eval_coord_P_Z π₀ hπ₀ hQ₀ P_U k (j - pSeq k),
    charFun_apply_real, charFun_apply_real,
    integral_map (measurable_const_mul _).aemeasurable (by fun_prop)]
  congr 1; ext x; congr 1; push_cast; ring

lemma iIndepFun_zApprox {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (hQ₀_fst : Q₀.map Prod.fst = Measure.infinitePi (fun _ : ℕ ↦ radDiffNormMeasure))
    (P_U : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure P_U] :
    iIndepFun zApprox ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U) := by
  have hcoord_Z := iIndepFun_eval_coord_P_Z Prod.fst measurable_fst hQ₀_fst P_U
  have hm_Z : ∀ p : ℕ × ℕ, Measurable (fun q : Ω_Z ↦ (q.1 p.1).1 p.2) := fun p ↦
    (measurable_pi_apply p.2).comp (measurable_fst.comp ((measurable_pi_apply p.1).comp
      measurable_fst))
  let S : ℕ → Finset (ℕ × ℕ) := fun j ↦ (kWindow j).image (fun k ↦ (k, j - pSeq k))
  have hblk := hcoord_Z.finsets_comp (fun p ↦ (hm_Z p).aemeasurable) S
    (fun _ _ hne ↦ kWindow_disjoint_pairs hne)
  let φ : (j : ℕ) → (S j → ℝ) → ℝ := fun j vals ↦
    ∑ p ∈ (S j).attach, Real.sqrt 2 * aSeq p.1.1 * vals p
  have hφ : ∀ j : ℕ, Measurable (φ j) := fun j ↦
    Finset.measurable_sum _ fun p _ ↦ measurable_const.mul (measurable_pi_apply p)
  have hcomp_z : (fun j q ↦ φ j (fun p : S j ↦ (q.1 p.1.1).1 p.1.2)) = zApprox := by
    ext j q
    dsimp [φ, zApprox]
    rw [Finset.sum_attach (S j) (fun p ↦ Real.sqrt 2 * aSeq p.1 * (q.1 p.1).1 p.2)]
    exact Finset.sum_image (fun k₁ _ k₂ _ heq ↦ congrArg Prod.fst heq)
  rw [← hcomp_z]
  exact hblk.comp φ hφ

lemma iIndepFun_yCoupled {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    (fam : KosloffVolnyRademacherFamily T μ)
    {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (hQ₀_snd : Q₀.map Prod.snd = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))
    {P_U : Measure (Fin 4 → ℝ)} [IsProbabilityMeasure P_U]
    (hP_U : iIndepFun (fun (i : Fin 4) (u : Fin 4 → ℝ) ↦ u i) P_U) :
    iIndepFun (yCoupled fam) ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U) := by
  let P_E := Measure.infinitePi (fun _ : ℕ ↦ Q₀)
  have hcoord_E := iIndepFun_eval_coord_infinitePi Prod.snd measurable_snd hQ₀_snd
  have hm_E : ∀ p : ℕ × ℕ, Measurable (fun ω : ℕ → E₀ ↦ (ω p.1).2 p.2) := fun p ↦
    (measurable_pi_apply p.2).comp (measurable_snd.comp (measurable_pi_apply p.1))
  have hsum_elim := iIndepFun_prod_sumElim hcoord_E hP_U
  let G : (ℕ × ℕ) ⊕ Fin 4 → Ω_Z → ℝ :=
    Sum.elim (fun p q ↦ (q.1 p.1).2 p.2) (fun i q ↦ q.2 i)
  have hm_G : ∀ u, Measurable (G u) := by
    rintro (p | i)
    · exact (hm_E p).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  let S : ℕ → Finset ((ℕ × ℕ) ⊕ Fin 4) := fun j ↦
    if hj : 4 ≤ j then (kWindow j).image (fun k ↦ Sum.inl (k, j - pSeq k))
    else {Sum.inr ⟨j, Nat.lt_of_not_ge hj⟩}
  have hdisj : Pairwise (Disjoint on S) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    dsimp [S] at hu₁ hu₂
    split_ifs at hu₁ hu₂ with h₁ h₂
    · rcases Finset.mem_image.mp hu₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨k₂, hk₂, heq⟩
      exact Finset.disjoint_left.mp (kWindow_disjoint_pairs hne)
        (Finset.mem_image.mpr ⟨k₁, hk₁, rfl⟩)
        (Finset.mem_image.mpr ⟨k₂, hk₂, Sum.inl.inj heq⟩)
    · rcases Finset.mem_image.mp hu₁ with ⟨k₁, _, rfl⟩
      rw [Finset.mem_singleton] at hu₂; exact Sum.inl_ne_inr hu₂
    · rw [Finset.mem_singleton] at hu₁; subst hu₁
      rcases Finset.mem_image.mp hu₂ with ⟨k₂, _, h⟩; exact Sum.inl_ne_inr h
    · rw [Finset.mem_singleton] at hu₁ hu₂
      exact hne (Fin.mk.inj (Sum.inr.inj (hu₁.symm.trans hu₂)))
  have hblk := hsum_elim.finsets_comp (fun u ↦ (hm_G u).aemeasurable) S hdisj
  let φ : (j : ℕ) → (S j → ℝ) → ℝ := fun j vals ↦
    if hj : 4 ≤ j then
      (sigma / Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ)) *
        ∑ p ∈ (S j).attach,
          Real.sqrt 2 * (match p.1 with | Sum.inl q => aSeq q.1 | Sum.inr _ => 0) * vals p
    else
      vals ⟨Sum.inr ⟨j, Nat.lt_of_not_ge hj⟩, by simp [S, hj]⟩
  have hφ : ∀ j : ℕ, Measurable (φ j) := by
    intro j; dsimp [φ]; split_ifs
    · exact measurable_const.mul
        (Finset.measurable_sum _ fun p _ ↦ measurable_const.mul (measurable_pi_apply p))
    · exact measurable_pi_apply _
  have hcomp_y : (fun j q ↦ φ j (fun p : S j ↦ G p.1 q)) = yCoupled fam := by
    ext j q; dsimp [φ, yCoupled]; split_ifs with hj
    · congr 1
      rw [Finset.sum_attach (S j) (fun p ↦ Real.sqrt 2 *
          (match p with | Sum.inl u => aSeq u.1 | Sum.inr _ => 0) * G p q)]
      dsimp [S]; simp only [hj, ↓reduceDIte]
      exact Finset.sum_image (fun k₁ _ k₂ _ heq ↦ congrArg Prod.fst (Sum.inl.inj heq))
    · rfl
  rw [← hcomp_y]
  exact hblk.comp φ hφ

lemma map_zApprox_eq {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (fam : KosloffVolnyRademacherFamily T μ)
    (hT : MeasurePreserving T μ μ)
    {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (hQ₀_fst : Q₀.map Prod.fst = Measure.infinitePi (fun _ : ℕ ↦ radDiffNormMeasure))
    (P_U : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure P_U] (j : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U).map (zApprox j) =
      μ.map (indepZ fam T j) := by
  let P_Z := (Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U
  have : IsProbabilityMeasure P_Z := inferInstance
  have : IsProbabilityMeasure (P_Z.map (zApprox j)) :=
    ⟨by rw [Measure.map_apply (measurable_zApprox j) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map (indepZ fam T j)) :=
    ⟨by rw [Measure.map_apply (measurable_indepZ fam hT.measurable j) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hchar_Z : charFun (μ.map (indepZ fam T j)) t =
      ∏ k ∈ kWindow j, (Real.cos (aSeq k * t) : ℂ) ^ 2 := by
    obtain ⟨s, w, hs_bnd, _, hZ_eq, hcos_prod⟩ := indepZ_eq_rademacher_finset fam T j
    rw [charFun_apply_real, integral_map (measurable_indepZ fam hT.measurable j).aemeasurable
      (by fun_prop)]
    have hexp_eq : ∀ x, Complex.exp ((t : ℂ) * (indepZ fam T j x : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) * t : ℝ)) := by
      intro x; rw [← hZ_eq x]; congr 1; push_cast; ring
    simp_rw [hexp_eq]
    rw [rademacher_finset_integral_cexp_mul fam hT s hs_bnd w t, hcos_prod t]
  rw [hchar_Z]
  change charFun (P_Z.map (fun q : Ω_Z ↦ ∑ k ∈ kWindow j,
      Real.sqrt 2 * aSeq k * (q.1 k).1 (j - pSeq k))) t = _
  rw [charFun_sum_kWindow Prod.fst measurable_fst hQ₀_fst P_U j t]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [charFun_radDiffNormMeasure]
  congr 2
  rw [mul_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']

lemma map_yTilde_eq {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (hQ₀_snd : Q₀.map Prod.snd = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))
    (P_U : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure P_U]
    {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) (j : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U).map (yTilde j) =
      gaussianReal 0 (Real.toNNReal (∫ x, (indepZ fam T j x) ^ 2 ∂μ)) := by
  let P_Z := (Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod P_U
  have : IsProbabilityMeasure P_Z := inferInstance
  have : IsProbabilityMeasure (P_Z.map (yTilde j)) :=
    ⟨by rw [Measure.map_apply (measurable_yTilde j) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  change charFun (P_Z.map (fun q : Ω_Z ↦ ∑ k ∈ kWindow j,
      Real.sqrt 2 * aSeq k * (q.1 k).2 (j - pSeq k))) t = _
  rw [charFun_sum_kWindow Prod.snd measurable_snd hQ₀_snd P_U j t]
  have hcf : ∀ k : ℕ, charFun (gaussianReal 0 1) (Real.sqrt 2 * aSeq k * t) =
      Complex.exp (-(((2 * aSeq k ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    intro k
    have hre : (1 : ℝ) * (Real.sqrt 2 * aSeq k * t) ^ 2 = 2 * aSeq k ^ 2 * t ^ 2 := by
      rw [one_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [charFun_gaussianReal]; congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, zero_sub]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hre]; push_cast; rfl
  simp_rw [hcf, ← Complex.exp_sum]
  rw [charFun_gaussianReal]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [indepZ_integral_sq fam hT j]
  have hnn : 0 ≤ 2 * ∑ k ∈ kWindow j, aSeq k ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.coe_toNNReal _ hnn]
  have hpush : (↑(2 * ∑ k ∈ kWindow j, aSeq k ^ 2) : ℂ) * (t : ℂ) ^ 2 / 2 =
      ∑ k ∈ kWindow j, ((2 * aSeq k ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [hpush, ← Finset.sum_neg_distrib]

lemma map_yCoupled_eq {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (fam : KosloffVolnyRademacherFamily T μ)
    (hT : MeasurePreserving T μ μ)
    {Q₀ : Measure E₀} [IsProbabilityMeasure Q₀]
    (hQ₀_snd : Q₀.map Prod.snd = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))
    (j : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ Q₀)).prod
      (Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq)))).map
        (yCoupled fam j) = gaussianReal 0 (Real.toNNReal sigmaSq) := by
  let P_U := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))
  by_cases hj : 4 ≤ j
  · have hy_eq : yCoupled fam j =
        (fun x ↦ (sigma / Real.sqrt (∫ y, (indepZ fam T j y) ^ 2 ∂μ)) * x) ∘ yTilde j := by
      ext q; simp [yCoupled, hj]
    rw [hy_eq, ← Measure.map_map (measurable_const_mul _) (measurable_yTilde j),
      map_yTilde_eq hQ₀_snd P_U fam hT j, gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      have hpos := integral_sq_indepZ_pos fam hT hj
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hpos.le,
        Real.coe_toNNReal _ sigmaSq_pos.le, div_pow, Real.sq_sqrt hpos.le,
        div_mul_cancel₀ _ hpos.ne', sigma_sq]
  · have hy_eq : yCoupled fam j =
        (fun u : Fin 4 → ℝ ↦ u ⟨j, Nat.lt_of_not_ge hj⟩) ∘ Prod.snd := by
      ext q; simp [yCoupled, hj]
    rw [hy_eq, ← Measure.map_map (measurable_pi_apply _) measurable_snd,
      measurePreserving_snd.map_eq,
      (measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 (Real.toNNReal sigmaSq))
        ⟨j, Nat.lt_of_not_ge hj⟩).map_eq]

end KMTCoupling

end Papers.arxiv_2610_22073
