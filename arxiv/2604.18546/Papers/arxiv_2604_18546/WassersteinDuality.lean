module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "Wasserstein
   Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk",
   arXiv:2604.18546 (v2), https://arxiv.org/abs/2604.18546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18546.Formulation

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Type-2 Wasserstein Strong Duality for Upper Semicontinuous Losses

Formalization of Assumption 1 (`\label{ass:obj}`) and general type-2 Wasserstein expectation
strong duality supporting Section `\label{sec:strong_dual}` of Feras Al Taha and Eilyan Bitar,
*Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk*
(`arXiv:2604.18546v2`):

1. **Assumption 1 (`\label{ass:obj}`)**: `SatisfiesAssumption1 P₀ r ℓ`, ensuring Borel
   measurability, uniform integrability across `wasserstein2Ball P₀ r`, a uniform upper bound on
   positive-part expectations, and a uniform lower bound on expectations across the ambiguity ball
   via countable dyadic mixtures.
2. **General type-2 Wasserstein expectation strong duality**: for any nominal distribution
   `P₀ ∈ ℳ(ℝ^d)`, radius `r > 0`, and upper semicontinuous function `f : ℝ^d → ℝ` integrable
   across `wasserstein2Ball P₀ r` with bounded-above positive-part expectations, convex separation
   in `EuclideanSpace ℝ (Fin 2)` over finite mixtures of compactly supported measurable transport
   maps followed by finite-net approximation yields `γ ≥ 0` achieving the worst-case expectation
   bound against the quadratic Moreau envelope `sup_v { f(v) - γ ‖v - z‖^2 }`.

## Main declarations

- `Papers.«arxiv-2604.18546».SatisfiesAssumption1`,
  `Papers.«arxiv-2604.18546».SatisfiesAssumption1.measurable`,
  `Papers.«arxiv-2604.18546».SatisfiesAssumption1.integrable`,
  `Papers.«arxiv-2604.18546».SatisfiesAssumption1.bddAbove_integral_posPart`,
  `Papers.«arxiv-2604.18546».SatisfiesAssumption1.bddBelow_integral`.
- `Papers.«arxiv-2604.18546».exists_dual_le_sSup_integral_wasserstein2Ball`,
  `Papers.«arxiv-2604.18546».exists_dual_le_sSup_integral_wasserstein2Ball_of_nonneg`.

## Source correspondence

Source file: `Reformulation.tex` (`\label{sec:strong_dual}`):

- Assumption 1 (`\label{ass:obj}`, `Reformulation.tex:8-10`): `SatisfiesAssumption1`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_18546

/-! ### 1. Assumption 1 and uniform moment/expectation bounds -/

section Assumption1

/-- Assumption 1 (`\label{ass:obj}`): `ℓ : ℝ^d → ℝ` is upper semicontinuous, satisfies
`sup_{P ∈ 𝒫} E_P[(ℓ(z))_+] < ∞`, and satisfies `E_P[ℓ(z)] > -∞` for every `P ∈ 𝒫`. -/
def SatisfiesAssumption1 {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  UpperSemicontinuous ℓ ∧
    (⨆ P ∈ wasserstein2Ball P₀ r, ∫⁻ z, ENNReal.ofReal (max (ℓ z) 0) ∂P) < ⊤ ∧
    ∀ P ∈ wasserstein2Ball P₀ r, (∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂P) < ⊤

/-- Definitional unfolding of `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) :
    SatisfiesAssumption1 P₀ r ℓ =
      (UpperSemicontinuous ℓ ∧
        (⨆ P ∈ wasserstein2Ball P₀ r, ∫⁻ z, ENNReal.ofReal (max (ℓ z) 0) ∂P) < ⊤ ∧
        ∀ P ∈ wasserstein2Ball P₀ r, (∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂P) < ⊤) :=
  rfl

/-- Characterization of `SatisfiesAssumption1`. -/
@[simp, grind =]
theorem satisfiesAssumption1_iff {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesAssumption1 P₀ r ℓ ↔
      UpperSemicontinuous ℓ ∧
        (⨆ P ∈ wasserstein2Ball P₀ r, ∫⁻ z, ENNReal.ofReal (max (ℓ z) 0) ∂P) < ⊤ ∧
        ∀ P ∈ wasserstein2Ball P₀ r, (∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂P) < ⊤ :=
  Iff.rfl

/-- Under Assumption 1, `ℓ` is upper semicontinuous. -/
theorem SatisfiesAssumption1.upperSemicontinuous {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : SatisfiesAssumption1 P₀ r ℓ) : UpperSemicontinuous ℓ :=
  hℓ.1

/-- Under Assumption 1, `ℓ` is Borel measurable. -/
theorem SatisfiesAssumption1.measurable {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : SatisfiesAssumption1 P₀ r ℓ) :
    Measurable ℓ :=
  hℓ.1.measurable

/-- Under Assumption 1, `ℓ` is Bochner-integrable against every `P ∈ wasserstein2Ball P₀ r`. -/
theorem SatisfiesAssumption1.integrable {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : SatisfiesAssumption1 P₀ r ℓ)
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ wasserstein2Ball P₀ r) :
    Integrable ℓ P := by
  have : IsProbabilityMeasure P := hP.1.1
  refine ⟨hℓ.measurable.aestronglyMeasurable, ?_⟩
  have hpos : (∫⁻ z, ENNReal.ofReal (max (ℓ z) 0) ∂P) < ⊤ :=
    (le_iSup₂ (f := fun P _ ↦ ∫⁻ z, ENNReal.ofReal (max (ℓ z) 0) ∂P) P hP).trans_lt hℓ.2.1
  have hneg : (∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂P) < ⊤ := hℓ.2.2 P hP
  have hpt : ∀ z, ‖ℓ z‖ₑ ≤ ENNReal.ofReal (max (ℓ z) 0) + ENNReal.ofReal (max (-ℓ z) 0) := by
    intro z
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt 0 (ℓ z) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith), zero_add]
  exact (lintegral_mono hpt).trans_lt
    ((lintegral_add_left (ENNReal.measurable_ofReal.comp (hℓ.measurable.max measurable_const))
      _).trans_lt (ENNReal.add_lt_top.mpr ⟨hpos, hneg⟩))

/-- Under Assumption 1, positive-part expectations `∫ z, max (ℓ z) 0 ∂P` are uniformly bounded
above across `wasserstein2Ball P₀ r`. -/
theorem SatisfiesAssumption1.bddAbove_integral_posPart {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : SatisfiesAssumption1 P₀ r ℓ) :
    BddAbove ((fun P ↦ ∫ z, max (ℓ z) 0 ∂P) '' wasserstein2Ball P₀ r) := by
  let S : ℝ≥0∞ := ⨆ P ∈ wasserstein2Ball P₀ r, ∫⁻ z, ENNReal.ofReal (max (ℓ z) 0) ∂P
  refine ⟨S.toReal, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := hP.1.1
  have hint : Integrable (fun z ↦ max (ℓ z) 0) P := (hℓ.integrable hP).sup (integrable_const 0)
  dsimp only
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z ↦ max (ℓ z) 0)
    (ae_of_all P fun _ ↦ le_max_right _ _) hint.aestronglyMeasurable]
  exact ENNReal.toReal_mono hℓ.2.1.ne
    (le_iSup₂ (f := fun P _ ↦ ∫⁻ z, ENNReal.ofReal (max (ℓ z) 0) ∂P) P hP)

/-- Under Assumption 1, expectations `∫ z, ℓ z ∂P` are uniformly bounded below across
`wasserstein2Ball P₀ r`. -/
theorem SatisfiesAssumption1.bddBelow_integral {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : SatisfiesAssumption1 P₀ r ℓ) :
    BddBelow ((fun P ↦ ∫ z, ℓ z ∂P) '' wasserstein2Ball P₀ r) := by
  by_contra hnot
  rw [bddBelow_def] at hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ P ∈ wasserstein2Ball P₀ r,
      ∫ z, ℓ z ∂P < -(((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n + 1)) := by
    intro n
    obtain ⟨y, ⟨P, hP, rfl⟩, hy⟩ := hnot (-(((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n + 1)))
    exact ⟨P, hP, hy⟩
  choose Pseq hPseq_mem hPseq_lt using hex
  let a : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have ha_sum : ∑' n : ℕ, a n = 1 := by
    dsimp only [a]
    have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two]
      exact ENNReal.add_sub_cancel_left (ENNReal.inv_ne_top.mpr (by norm_num))
    rw [ENNReal.tsum_geometric_add_one (2⁻¹ : ℝ≥0∞), h12, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top
  have ha_ne_top : ∀ n : ℕ, a n ≠ ⊤ := fun n ↦
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  let Pmix : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sum fun n : ℕ ↦ a n • Pseq n
  have hPmix_prob : IsProbabilityMeasure Pmix := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ n : ℕ, (a n • Pseq n) Set.univ = a n := fun n ↦ by
      have : IsProbabilityMeasure (Pseq n) := (hPseq_mem n).1.1
      simp
    simp_rw [hterm, ha_sum]
  have hPmix_mem : Pmix ∈ wasserstein2Ball P₀ r := by
    rw [mem_wasserstein2Ball_iff_of_isFiniteSecondMomentProb hP₀]
    refine ⟨hPmix_prob, ?_⟩
    have hP₀_sum : P₀ = Measure.sum fun n : ℕ ↦ a n • P₀ := by
      ext s hs
      rw [Measure.sum_apply _ hs]
      simp_rw [smul_apply, smul_eq_mul, ENNReal.tsum_mul_right, ha_sum, one_mul]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hmix := TauCeti.wassersteinEDist_sum_smul_rpow_le (p := 2) measurable_edist
      (by norm_num) ENNReal.coe_ne_top ha_ne_top Pseq (fun _ ↦ P₀)
    rw [h2, ← hP₀_sum] at hmix
    have hsq : TauCeti.wassersteinEDist 2 Pmix P₀ ^ 2 ≤ ENNReal.ofReal r ^ 2 := by
      calc TauCeti.wassersteinEDist 2 Pmix P₀ ^ 2
          ≤ ∑' n : ℕ, a n * TauCeti.wassersteinEDist 2 (Pseq n) P₀ ^ 2 := by
            simpa only [ENNReal.rpow_two] using hmix
        _ ≤ ∑' n : ℕ, a n * ENNReal.ofReal r ^ 2 := by
            refine tsum_le_tsum fun n ↦ ?_
            gcongr
            exact (hPseq_mem n).2
        _ = (∑' n : ℕ, a n) * ENNReal.ofReal r ^ 2 := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal r ^ 2 := by rw [ha_sum, one_mul]
    have hrpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hrpow
  have hfin : (∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂Pmix) < ⊤ := hℓ.2.2 Pmix hPmix_mem
  rw [lintegral_sum_measure] at hfin
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂(a n • Pseq n)).toReal
  have hle_N : ((N + 1 : ℕ) : ℝ≥0∞) ≤
      ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂(a n • Pseq n) := by
    have hterm_ge : ((N + 1 : ℕ) : ℝ≥0∞) ≤
        ∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂(a N • Pseq N) := by
      rw [lintegral_smul_measure]
      have : IsProbabilityMeasure (Pseq N) := (hPseq_mem N).1.1
      have hint_N : Integrable ℓ (Pseq N) := hℓ.integrable (hPseq_mem N)
      have hint_neg : Integrable (fun z ↦ max (-ℓ z) 0) (Pseq N) :=
        hint_N.neg.sup (integrable_const 0)
      have hint_pos : Integrable (fun z ↦ max (ℓ z) 0) (Pseq N) :=
        hint_N.sup (integrable_const 0)
      have hsub : (fun z ↦ max (-ℓ z) 0) = fun z ↦ max (ℓ z) 0 - ℓ z := by
        ext z
        rcases le_or_gt 0 (ℓ z) with h | h
        · rw [max_eq_right (by linarith), max_eq_left h, sub_self]
        · rw [max_eq_left (by linarith), max_eq_right h.le, zero_sub]
      have hint_ge : ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N + 1) ≤ ∫ z, max (-ℓ z) 0 ∂(Pseq N) := by
        rw [hsub, integral_sub hint_pos hint_N]
        have hpos_nn : 0 ≤ ∫ z, max (ℓ z) 0 ∂(Pseq N) := integral_nonneg fun _ ↦ le_max_right _ _
        linarith [hPseq_lt N]
      have hlin_ge : ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N + 1)) ≤
          ∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂(Pseq N) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_neg (ae_of_all _ fun _ ↦ le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal hint_ge
      calc ((N + 1 : ℕ) : ℝ≥0∞)
          = a N * ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (N + 1)) := by
            dsimp only [a]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_comm ((N + 1 : ℕ) : ℝ≥0∞),
              ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (pow_ne_zero _ (by norm_num))
                (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
        _ ≤ a N * ∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂(Pseq N) :=
            mul_le_mul_of_nonneg_left hlin_ge zero_le
    exact hterm_ge.trans (le_tsum (fun n ↦ ∫⁻ z, ENNReal.ofReal (max (-ℓ z) 0) ∂(a n • Pseq n)) N)
  have hreal := ENNReal.toReal_mono hfin.ne hle_N
  rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at hreal
  linarith

end Assumption1

/-! ### 2. Admissible transport maps and 2D convex separation -/

section Separation

private def IsAdmMap {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable T ∧
    (∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ (∀ z, R < ‖z‖ → T z = z) ∧ (∀ z, ‖z‖ ≤ R → ‖T z‖ ≤ M)) ∧
    Integrable (fun z ↦ f (T z)) P₀

private lemma isAdmMap_id {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f P₀) :
    IsAdmMap P₀ f id :=
  ⟨measurable_id, ⟨0, 0, le_rfl, le_rfl, fun _ _ ↦ rfl, fun z hz ↦ by
    have : ‖z‖ = 0 := le_antisymm hz (norm_nonneg z)
    simp [this]⟩, hf⟩

private lemma integrable_norm_sub_sq_of_isAdmMap {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : IsAdmMap P₀ f T) :
    Integrable (fun z ↦ ‖T z - z‖ ^ 2) P₀ := by
  obtain ⟨hT_meas, ⟨R, M, hR, hM, hout, hin⟩, _⟩ := hT
  refine (integrable_const ((M + R) ^ 2)).mono'
    ((hT_meas.sub measurable_id).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all P₀ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_or_gt ‖z‖ R with hz | hz
  · have htri : ‖T z - z‖ ≤ M + R := (norm_sub_le (T z) z).trans (add_le_add (hin z hz) hz)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  · rw [hout z hz, sub_self, norm_zero]
    simp only [zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg (M + R)

private lemma map_mem_wasserstein2Ball_of_fin {d N : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 ≤ r) {f : EuclideanSpace ℝ (Fin d) → ℝ} (w : Fin N → ℝ) (hw : IsWeightVec w)
    (T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : ∀ i, IsAdmMap P₀ f (T i))
    (hcost : ∑ i : Fin N, w i * ∫ z, ‖T i z - z‖ ^ 2 ∂P₀ ≤ r ^ 2) :
    (∑ i : Fin N, ENNReal.ofReal (w i) • P₀.map (T i)) ∈ wasserstein2Ball P₀ r := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  let Q : Measure (EuclideanSpace ℝ (Fin d)) := ∑ i : Fin N, ENNReal.ofReal (w i) • P₀.map (T i)
  have hmap_prob : ∀ i : Fin N, IsProbabilityMeasure (P₀.map (T i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hT i).1.aemeasurable).mpr inferInstance
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [show Q = Measure.sum fun i : Fin N ↦ ENNReal.ofReal (w i) • P₀.map (T i)
      by simp [Q, Measure.sum_fintype], Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hunit : ∀ i : Fin N, (P₀.map (T i)) Set.univ = 1 := fun i ↦
      (hmap_prob i).measure_univ
    simp_rw [smul_apply, smul_eq_mul, hunit, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one, ENNReal.ofReal_one]
  rw [mem_wasserstein2Ball_iff_of_isFiniteSecondMomentProb hP₀]
  refine ⟨hQ_prob, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  have hP₀_sum : P₀ = ∑ i : Fin N, ENNReal.ofReal (w i) • P₀ := by
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one,
      ENNReal.ofReal_one, one_smul]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := 2) measurable_edist
    (by norm_num) ENNReal.coe_ne_top (Finset.univ : Finset (Fin N))
    (a := fun i ↦ ENNReal.ofReal (w i)) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (fun _ ↦ P₀) (fun i ↦ P₀.map (T i))
  rw [h2, ← hP₀_sum] at hmix
  have hcomp : ∀ i : Fin N, TauCeti.wassersteinEDist 2 P₀ (P₀.map (T i)) ^ 2 ≤
      ENNReal.ofReal (∫ z, ‖T i z - z‖ ^ 2 ∂P₀) := fun i ↦ by
    have hdisp := TauCeti.wassersteinEDist_map_le (μ := P₀) (T := T i) measurable_edist
      (hT i).1.aemeasurable 2
    have hpow := ENNReal.rpow_le_rpow hdisp (by norm_num : (0 : ℝ) ≤ 2)
    have hle_e := TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      (f := fun z : EuclideanSpace ℝ (Fin d) ↦ edist z (T i z))
      (μ := P₀) (measurable_id.edist (hT i).1).aemeasurable
    rw [h2] at hle_e
    rw [ENNReal.rpow_two, hle_e] at hpow
    have hlint : ∫⁻ z, edist z (T i z) ^ (2 : ℝ) ∂P₀ =
        ENNReal.ofReal (∫ z, ‖T i z - z‖ ^ 2 ∂P₀) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sub_sq_of_isAdmMap (hT i))
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      rw [edist_comm, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.rpow_two]
    exact hpow.trans_eq hlint
  have hsq : TauCeti.wassersteinEDist 2 P₀ Q ^ 2 ≤ ENNReal.ofReal r ^ 2 := by
    calc TauCeti.wassersteinEDist 2 P₀ Q ^ 2
        ≤ ∑ i : Fin N, ENNReal.ofReal (w i) * TauCeti.wassersteinEDist 2 P₀ (P₀.map (T i)) ^ 2 := by
          simpa only [Q, ENNReal.rpow_two] using hmix
      _ ≤ ∑ i : Fin N, ENNReal.ofReal (w i) * ENNReal.ofReal (∫ z, ‖T i z - z‖ ^ 2 ∂P₀) := by
          gcongr with i
          exact hcomp i
      _ = ENNReal.ofReal (∑ i : Fin N, w i * ∫ z, ‖T i z - z‖ ^ 2 ∂P₀) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (hw.nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_mul (hw.nonneg i)]
      _ ≤ ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_le_ofReal hcost
      _ = ENNReal.ofReal r ^ 2 := ENNReal.ofReal_pow hr 2
  have hrpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hrpow

private def w2SepSet {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r pStar : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ (N : ℕ) (w : Fin N → ℝ)
    (T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t v : ℝ),
    IsWeightVec w ∧ (∀ i, IsAdmMap P₀ f (T i)) ∧
    (∑ i, w i * ∫ x, ‖T i x - x‖ ^ 2 ∂P₀ < t) ∧
    (v < ∑ i, w i * ∫ x, f (T i x) ∂P₀) ∧
    z = WithLp.toLp 2 ![t - r ^ 2, pStar - v]}

private lemma w2SepSet_nonempty {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (r pStar : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f P₀) :
    (w2SepSet P₀ r pStar f).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 - r ^ 2, pStar - ((∫ x, f x ∂P₀) - 1)],
    1, fun _ ↦ 1, fun _ ↦ id, 1, (∫ x, f x ∂P₀) - 1,
    ⟨fun _ ↦ zero_le_one, by simp⟩, fun _ ↦ isAdmMap_id hf, ?_, ?_, rfl⟩ <;> simp

private lemma w2SepSet_convex {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r pStar : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ (w2SepSet P₀ r pStar f) := by
  rintro _ ⟨N₁, w₁, T₁, t₁, v₁, hw₁, hT₁, ht₁, hv₁, rfl⟩
    _ ⟨N₂, w₂, T₂, t₂, v₂, hw₂, hT₂, ht₂, hv₂, rfl⟩ a b ha hb hab
  let N : ℕ := N₁ + N₂
  let w : Fin N → ℝ := Fin.append (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
  let T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Fin.append T₁ T₂
  have hw_w : IsWeightVec w := by
    refine ⟨Fin.addCases (fun i ↦ by simp [w, mul_nonneg ha (hw₁.nonneg i)])
      (fun j ↦ by simp [w, mul_nonneg hb (hw₂.nonneg j)]), ?_⟩
    dsimp only [N, w]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw₁.sum_eq_one,
      hw₂.sum_eq_one, mul_one, hab]
  have hT_adm : ∀ k, IsAdmMap P₀ f (T k) :=
    Fin.addCases (fun i ↦ by simpa [T] using hT₁ i) (fun j ↦ by simpa [T] using hT₂ j)
  have hsplit (G : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → ℝ) :
      ∑ k : Fin N, w k * G (T k) = a * (∑ i, w₁ i * G (T₁ i)) + b * (∑ j, w₂ j * G (T₂ j)) := by
    dsimp only [N, w, T]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
  have ht_lt : ∑ k, w k * ∫ x, ‖T k x - x‖ ^ 2 ∂P₀ < a * t₁ + b * t₂ := by
    rw [hsplit (fun S ↦ ∫ x, ‖S x - x‖ ^ 2 ∂P₀)]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [ht₂]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁ ha_pos)
        (mul_le_mul_of_nonneg_left ht₂.le hb)
  have hv_lt : a * v₁ + b * v₂ < ∑ k, w k * ∫ x, f (T k x) ∂P₀ := by
    rw [hsplit (fun S ↦ ∫ x, f (S x) ∂P₀)]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hv₂]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv₁ ha_pos)
        (mul_le_mul_of_nonneg_left hv₂.le hb)
  refine ⟨N, w, T, a * t₁ + b * t₂, a * v₁ + b * v₂, hw_w, hT_adm, ht_lt, hv_lt, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k
  fin_cases k
  · simp only [Fin.isValue, Fin.zero_eta, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul]
    calc a * (t₁ - r ^ 2) + b * (t₂ - r ^ 2) = a * t₁ + b * t₂ - (a + b) * r ^ 2 := by ring
      _ = a * t₁ + b * t₂ - r ^ 2 := by rw [hab, one_mul]
  · simp only [Fin.isValue, Fin.mk_one, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    calc a * (pStar - v₁) + b * (pStar - v₂) = (a + b) * pStar - (a * v₁ + b * v₂) := by ring
      _ = pStar - (a * v₁ + b * v₂) := by rw [hab, one_mul]

private lemma w2SepSet_isOpen {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (r pStar : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsOpen (w2SepSet P₀ r pStar f) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨N, w, T, t₀, v₀, hw, hT, ht₀, hv₀, rfl⟩
  let δ : ℝ := min (t₀ - ∑ i, w i * ∫ x, ‖T i x - x‖ ^ 2 ∂P₀)
    ((∑ i, w i * ∫ x, f (T i x) ∂P₀) - v₀)
  refine ⟨δ, lt_min (sub_pos.mpr ht₀) (sub_pos.mpr hv₀), fun z hz_ball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hcoord : ∀ k : Fin 2, |(z - WithLp.toLp 2 ![t₀ - r ^ 2, pStar - v₀]).ofLp k| < δ :=
    fun k ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (z - WithLp.toLp 2 ![t₀ - r ^ 2, pStar - v₀]) k)
      hz_ball
  have ht_lt : ∑ i, w i * ∫ x, ‖T i x - x‖ ^ 2 ∂P₀ < r ^ 2 + z.ofLp 0 := by
    have h0 := hcoord 0
    have hsub : t₀ - (r ^ 2 + z.ofLp 0) =
        -(z - WithLp.toLp 2 ![t₀ - r ^ 2, pStar - v₀]).ofLp 0 := by
      simp only [PiLp.sub_apply, Matrix.cons_val_zero]; ring
    have := (le_abs_self (t₀ - (r ^ 2 + z.ofLp 0))).trans_lt
      (by rwa [hsub, abs_neg] : |t₀ - (r ^ 2 + z.ofLp 0)| < δ) |>.trans_le (min_le_left _ _)
    linarith
  have hv_lt : pStar - z.ofLp 1 < ∑ i, w i * ∫ x, f (T i x) ∂P₀ := by
    have h1 := hcoord 1
    have hsub : (pStar - z.ofLp 1) - v₀ =
        -(z - WithLp.toLp 2 ![t₀ - r ^ 2, pStar - v₀]).ofLp 1 := by
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have := (le_abs_self ((pStar - z.ofLp 1) - v₀)).trans_lt
      (by rwa [hsub, abs_neg] : |(pStar - z.ofLp 1) - v₀| < δ) |>.trans_le (min_le_right _ _)
    linarith
  refine ⟨N, w, T, r ^ 2 + z.ofLp 0, pStar - z.ofLp 1, hw, hT, ht_lt, hv_lt, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k; fin_cases k <;> simp

private lemma exists_dual_multiplier_admMap {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_P₀ : Integrable f P₀)
    (hbdd : BddAbove ((fun P ↦ ∫ z, f z ∂P) '' wasserstein2Ball P₀ r)) :
    let pStar : ℝ := sSup ((fun P ↦ ∫ z, f z ∂P) '' wasserstein2Ball P₀ r)
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ T, IsAdmMap P₀ f T →
      (∫ x, f (T x) ∂P₀) - γ * (∫ x, ‖T x - x‖ ^ 2 ∂P₀) ≤ pStar - γ * r ^ 2 := by
  intro pStar
  have : IsProbabilityMeasure P₀ := hP₀.1
  let W := w2SepSet P₀ r pStar f
  have hW_ne : W.Nonempty := w2SepSet_nonempty r pStar hf_P₀
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ W := by
    rintro ⟨N, w, T, t, v, hw, hT, ht, hv, heq⟩
    have ht_eq : t = r ^ 2 :=
      sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 0)
    have hv_eq : v = pStar :=
      (sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 1)).symm
    let Q : Measure (EuclideanSpace ℝ (Fin d)) := ∑ i : Fin N, ENNReal.ofReal (w i) • P₀.map (T i)
    have hQ_mem : Q ∈ wasserstein2Ball P₀ r :=
      map_mem_wasserstein2Ball_of_fin hP₀ hr.le w hw T hT (ht_eq ▸ ht.le)
    have hQ_int : ∫ x, f x ∂Q = ∑ i, w i * ∫ x, f (T i x) ∂P₀ := by
      have hint_map : ∀ i : Fin N, Integrable f (P₀.map (T i)) := fun i ↦
        (integrable_map_measure hf_meas.aestronglyMeasurable (hT i).1.aemeasurable).mpr (hT i).2.2
      rw [integral_finsetSum_measure (fun i _ ↦ (hint_map i).smul_measure ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.nonneg i), smul_eq_mul,
        integral_map (hT i).1.aemeasurable hf_meas.aestronglyMeasurable]
    have hle : ∫ x, f x ∂Q ≤ pStar := le_csSup hbdd ⟨Q, hQ_mem, rfl⟩
    linarith [hQ_int, hv_eq, hv]
  obtain ⟨φ, hφW⟩ := geometric_hahn_banach_point_open (w2SepSet_convex P₀ r pStar f)
    (w2SepSet_isOpen P₀ r pStar f) h0_not_mem
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let c : ℝ := φ e0
  let d_coeff : ℝ := φ e1
  have hphi_eq : ∀ x y : ℝ, φ (WithLp.toLp 2 ![x, y]) = c * x + d_coeff * y := fun x y ↦ by
    have hvec : WithLp.toLp 2 ![x, y] = x • e0 + y • e1 := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext k
      fin_cases k <;> simp [e0, e1]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hne : c ≠ 0 ∨ d_coeff ≠ 0 := by
    by_contra h0
    rw [not_or, not_ne_iff, not_ne_iff] at h0
    obtain ⟨z₀, hz₀⟩ := hW_ne
    have hlt := hφW z₀ hz₀
    have hcomp : z₀ = WithLp.toLp 2 ![z₀.ofLp 0, z₀.ofLp 1] := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext k
      fin_cases k <;> rfl
    rw [map_zero, hcomp, hphi_eq, h0.1, h0.2, zero_mul, zero_mul, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hsep : ∀ (N : ℕ) (w : Fin N → ℝ)
      (T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsWeightVec w → (∀ i, IsAdmMap P₀ f (T i)) →
      ∀ (t v : ℝ), ∑ i, w i * ∫ x, ‖T i x - x‖ ^ 2 ∂P₀ ≤ t →
      v < ∑ i, w i * ∫ x, f (T i x) ∂P₀ →
      0 ≤ c * (t - r ^ 2) + d_coeff * (pStar - v) := by
    intro N w T hw hT t v ht hv
    refine neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ ?_)
    have h_pos : ∀ δ : ℝ, 0 < δ → 0 ≤ c * (t - r ^ 2) + d_coeff * (pStar - v) + |c| * δ :=
      fun δ hδ ↦ by
        have ht' : ∑ i, w i * ∫ x, ‖T i x - x‖ ^ 2 ∂P₀ < t + δ :=
          ht.trans_lt (lt_add_of_pos_right t hδ)
        have hlt := hφW _ ⟨N, w, T, t + δ, v, hw, hT, ht', hv, rfl⟩
        rw [map_zero, hphi_eq] at hlt
        have hcδ : c * δ ≤ |c| * δ := mul_le_mul_of_nonneg_right (le_abs_self c) hδ.le
        linarith
    rcases eq_or_ne c 0 with hc0 | hc_ne
    · have h1 := h_pos 1 zero_lt_one
      rw [hc0] at h1 ⊢
      simp only [abs_zero, zero_mul, add_zero, zero_add] at h1 ⊢
      linarith
    · have hδ_pos : 0 < η / |c| := div_pos hη (abs_pos.mpr hc_ne)
      have hmul := h_pos (η / |c|) hδ_pos
      have hcab : |c| * (η / |c|) = η := mul_div_cancel₀ η (abs_pos.mpr hc_ne).ne'
      linarith
  have hw1 : IsWeightVec (fun _ : Fin 1 ↦ (1 : ℝ)) := ⟨fun _ ↦ zero_le_one, by simp⟩
  have hT1 : ∀ _ : Fin 1, IsAdmMap P₀ f id := fun _ ↦ isAdmMap_id hf_P₀
  have hc_nonneg : 0 ≤ c := by
    by_contra hc_lt
    push Not at hc_lt
    have hmc : 0 < -c := neg_pos.mpr hc_lt
    let v₀ : ℝ := (∫ x, f x ∂P₀) - 1
    let t₀ : ℝ := max 1 ((d_coeff * (pStar - v₀) + 1) / (-c)) + r ^ 2
    have ht_ge : ∑ _ : Fin 1, (1 : ℝ) * ∫ x, ‖id x - x‖ ^ 2 ∂P₀ ≤ t₀ := by
      simp only [id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero, mul_zero, Finset.sum_const_zero]
      dsimp only [t₀]
      have : 0 ≤ max 1 ((d_coeff * (pStar - v₀) + 1) / (-c)) := zero_le_one.trans (le_max_left _ _)
      positivity
    have hv_lt : v₀ < ∑ _ : Fin 1, (1 : ℝ) * ∫ x, f (id x) ∂P₀ := by simp [v₀]
    have h0 := hsep 1 (fun _ ↦ 1) (fun _ ↦ id) hw1 hT1 t₀ v₀ ht_ge hv_lt
    have ht_sub : t₀ - r ^ 2 ≥ (d_coeff * (pStar - v₀) + 1) / (-c) := by
      dsimp only [t₀]; linarith [le_max_right (1 : ℝ) ((d_coeff * (pStar - v₀) + 1) / (-c))]
    have hmul : d_coeff * (pStar - v₀) + 1 ≤ (-c) * (t₀ - r ^ 2) :=
      (div_le_iff₀ hmc).mp ht_sub |>.trans_eq (mul_comm _ _)
    linarith
  have hd_nonneg : 0 ≤ d_coeff := by
    by_contra hd_lt
    push Not at hd_lt
    have hmd : 0 < -d_coeff := neg_pos.mpr hd_lt
    let v₀ : ℝ := min ((∫ x, f x ∂P₀) - 1) (pStar - (c * (0 - r ^ 2) + 1) / (-d_coeff))
    have ht_ge : ∑ _ : Fin 1, (1 : ℝ) * ∫ x, ‖id x - x‖ ^ 2 ∂P₀ ≤ 0 := by simp
    have hv_lt : v₀ < ∑ _ : Fin 1, (1 : ℝ) * ∫ x, f (id x) ∂P₀ := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, id_eq, one_mul,
        Finset.sum_singleton]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h0 := hsep 1 (fun _ ↦ 1) (fun _ ↦ id) hw1 hT1 0 v₀ ht_ge hv_lt
    have hv_le : v₀ ≤ pStar - (c * (0 - r ^ 2) + 1) / (-d_coeff) := min_le_right _ _
    have hpv : (c * (0 - r ^ 2) + 1) / (-d_coeff) ≤ pStar - v₀ := by linarith
    have hmul : c * (0 - r ^ 2) + 1 ≤ (-d_coeff) * (pStar - v₀) :=
      (div_le_iff₀ hmd).mp hpv |>.trans_eq (mul_comm _ _)
    linarith
  have hd_pos : 0 < d_coeff := by
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · exfalso
      have hc_pos : 0 < c :=
        lt_of_le_of_ne hc_nonneg (hne.resolve_right (not_not.mpr hd0.symm)).symm
      have ht_ge : ∑ _ : Fin 1, (1 : ℝ) * ∫ x, ‖id x - x‖ ^ 2 ∂P₀ ≤ r ^ 2 / 2 := by
        simp only [id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero, mul_zero, Finset.sum_const_zero]
        positivity
      have hv_lt : (∫ x, f x ∂P₀) - 1 < ∑ _ : Fin 1, (1 : ℝ) * ∫ x, f (id x) ∂P₀ := by simp
      have h0 :=
        hsep 1 (fun _ ↦ 1) (fun _ ↦ id) hw1 hT1 (r ^ 2 / 2) ((∫ x, f x ∂P₀) - 1) ht_ge hv_lt
      rw [← hd0, zero_mul, add_zero] at h0
      nlinarith [sq_pos_of_pos hr]
    · exact hd_pos
  refine ⟨c / d_coeff, div_nonneg hc_nonneg hd_pos.le, fun T hT ↦ ?_⟩
  have hraw :
      0 ≤ c * ((∫ x, ‖T x - x‖ ^ 2 ∂P₀) - r ^ 2) + d_coeff * (pStar - ∫ x, f (T x) ∂P₀) := by
    refine neg_nonpos.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hε' : 0 < ε / d_coeff := div_pos hε hd_pos
    have h0 := hsep 1 (fun _ ↦ 1) (fun _ ↦ T) hw1 (fun _ ↦ hT)
      (∫ x, ‖T x - x‖ ^ 2 ∂P₀) ((∫ x, f (T x) ∂P₀) - ε / d_coeff) (by simp) (by simp [hε'])
    have hcancel : d_coeff * (ε / d_coeff) = ε := mul_div_cancel₀ ε hd_pos.ne'
    have hrew : c * ((∫ x, ‖T x - x‖ ^ 2 ∂P₀) - r ^ 2) +
        d_coeff * (pStar - ((∫ x, f (T x) ∂P₀) - ε / d_coeff)) =
        c * ((∫ x, ‖T x - x‖ ^ 2 ∂P₀) - r ^ 2) + d_coeff * (pStar - ∫ x, f (T x) ∂P₀) + ε := by
      calc c * ((∫ x, ‖T x - x‖ ^ 2 ∂P₀) - r ^ 2) +
            d_coeff * (pStar - ((∫ x, f (T x) ∂P₀) - ε / d_coeff))
          = c * ((∫ x, ‖T x - x‖ ^ 2 ∂P₀) - r ^ 2) +
              d_coeff * (pStar - ∫ x, f (T x) ∂P₀) + d_coeff * (ε / d_coeff) := by ring
        _ = c * ((∫ x, ‖T x - x‖ ^ 2 ∂P₀) - r ^ 2) + d_coeff * (pStar - ∫ x, f (T x) ∂P₀) + ε := by
            rw [hcancel]
    linarith
  have hdiv := div_nonneg hraw hd_pos.le
  rw [add_div, mul_div_right_comm, mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv
  linarith

end Separation

/-! ### 3. Finite-net approximation and monotone convergence -/

section NetApproximation

private def mkPiecewiseMap {d : ℕ} :
    {J : ℕ} → (Fin J → Set (EuclideanSpace ℝ (Fin d))) →
    (Fin J → EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, _, _, z => z
  | _ + 1, A, v, z =>
      @ite _ (z ∈ A 0) (Classical.propDecidable _) (v 0)
        (mkPiecewiseMap (fun j ↦ A j.succ) (fun j ↦ v j.succ) z)

private lemma measurable_mkPiecewiseMap {d : ℕ} :
    ∀ {J : ℕ} {A : Fin J → Set (EuclideanSpace ℝ (Fin d))}
      {v : Fin J → EuclideanSpace ℝ (Fin d)},
      (∀ j, MeasurableSet (A j)) → Measurable (mkPiecewiseMap A v)
  | 0, _, _, _ => measurable_id
  | _ + 1, A, v, hA => by
      classical
      change Measurable fun z ↦
        if z ∈ A 0 then v 0 else mkPiecewiseMap (fun j ↦ A j.succ) (fun j ↦ v j.succ) z
      exact Measurable.ite (hA 0) measurable_const (measurable_mkPiecewiseMap fun j ↦ hA j.succ)

private lemma mkPiecewiseMap_eq_of_norm_gt {d : ℕ} :
    ∀ {J : ℕ} {A : Fin J → Set (EuclideanSpace ℝ (Fin d))}
      {v : Fin J → EuclideanSpace ℝ (Fin d)} {R : ℝ},
      (∀ j, A j ⊆ Metric.closedBall 0 R) → ∀ z, R < ‖z‖ → mkPiecewiseMap A v z = z
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, A, v, R, hsub, z, hz => by
      classical
      have hnot : z ∉ A 0 := by
        intro hmem
        have := hsub 0 hmem
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith
      simp only [mkPiecewiseMap, hnot, ↓reduceIte]
      exact mkPiecewiseMap_eq_of_norm_gt (fun j ↦ hsub j.succ) z hz

private lemma norm_mkPiecewiseMap_le {d : ℕ} :
    ∀ {J : ℕ} {A : Fin J → Set (EuclideanSpace ℝ (Fin d))}
      {v : Fin J → EuclideanSpace ℝ (Fin d)} {R M : ℝ},
      0 ≤ R → (∀ j, ‖v j‖ ≤ M) → ∀ z, ‖z‖ ≤ R → ‖mkPiecewiseMap A v z‖ ≤ max R M
  | 0, _, _, R, _, _, _, z, hz => hz.trans (le_max_left R _)
  | _ + 1, A, v, R, M, hR, hv, z, hz => by
      classical
      dsimp only [mkPiecewiseMap]
      split_ifs
      · exact (hv 0).trans (le_max_right R M)
      · exact norm_mkPiecewiseMap_le hR (fun j ↦ hv j.succ) z hz

private lemma integrable_comp_mkPiecewiseMap {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f P₀) :
    ∀ {J : ℕ} {A : Fin J → Set (EuclideanSpace ℝ (Fin d))}
      {v : Fin J → EuclideanSpace ℝ (Fin d)},
      (∀ j, MeasurableSet (A j)) → Integrable (fun z ↦ f (mkPiecewiseMap A v z)) P₀
  | 0, _, _, _ => hf
  | _ + 1, A, v, hA => by
      classical
      have heq : (fun z ↦ f (mkPiecewiseMap A v z)) =
          (A 0).piecewise (fun _ ↦ f (v 0))
            (fun z ↦ f (mkPiecewiseMap (fun j ↦ A j.succ) (fun j ↦ v j.succ) z)) := by
        ext z
        simp only [mkPiecewiseMap, Set.piecewise]
        split_ifs <;> rfl
      rw [heq]
      exact Integrable.piecewise (hA 0).nullMeasurableSet (integrable_const _).integrableOn
        (integrable_comp_mkPiecewiseMap hf (fun j ↦ hA j.succ)).integrableOn

private lemma mkPiecewiseMap_eq_of_mem {d : ℕ} :
    ∀ {J : ℕ} {A : Fin J → Set (EuclideanSpace ℝ (Fin d))}
      {v : Fin J → EuclideanSpace ℝ (Fin d)},
      Pairwise (Disjoint on A) → ∀ {j : Fin J} {z : EuclideanSpace ℝ (Fin d)},
      z ∈ A j → mkPiecewiseMap A v z = v j
  | 0, _, _, _, j, _, _ => Fin.elim0 j
  | _ + 1, A, v, hdisj, j, z, hz => by
      classical
      dsimp only [mkPiecewiseMap]
      revert hz
      refine Fin.cases ?_ ?_ j
      · intro hz
        simp [hz]
      · intro k hz
        have hd : Disjoint (A k.succ) (A 0) := @hdisj k.succ 0 (Fin.succ_ne_zero k)
        have hnot : z ∉ A 0 := fun hz0 ↦ Set.disjoint_left.mp hd hz hz0
        simp only [hnot, ↓reduceIte]
        exact mkPiecewiseMap_eq_of_mem
          (fun i₁ i₂ hne ↦ @hdisj i₁.succ i₂.succ (Fin.succ_inj.ne.mpr hne)) hz

private def ballEnvelope {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦ f v - γ * ‖v - z‖ ^ 2) '' Metric.closedBall 0 (n : ℝ))

private lemma bddAbove_ball_image {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_usc : UpperSemicontinuous f) (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun v : EuclideanSpace ℝ (Fin d) ↦ f v - γ * ‖v - z‖ ^ 2) ''
      Metric.closedBall 0 (n : ℝ)) := by
  obtain ⟨M, hM⟩ := UpperSemicontinuousOn.bddAbove_of_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))
    (hf_usc.upperSemicontinuousOn _)
  refine ⟨M, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hfv : f v ≤ M := hM ⟨v, hv, rfl⟩
  have hsub : 0 ≤ γ * ‖v - z‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
  linarith

private lemma quad_diff_bound {d : ℕ} (γ : ℝ) (hγ : 0 ≤ γ) {n : ℕ} {B : ℝ}
    {v x y : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ (n : ℝ)) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    γ * ‖v - y‖ ^ 2 - γ * ‖v - x‖ ^ 2 ≤ γ * ‖x - y‖ * (2 * (n : ℝ) + 2 * B) := by
  have habs : |‖v - y‖ - ‖v - x‖| ≤ ‖x - y‖ := by
    simpa [sub_sub_sub_cancel_left, norm_sub_rev] using abs_norm_sub_norm_le (v - y) (v - x)
  have h1 : ‖v - y‖ - ‖v - x‖ ≤ ‖x - y‖ := (le_abs_self _).trans habs
  have hsum : ‖v - y‖ + ‖v - x‖ ≤ 2 * (n : ℝ) + 2 * B := by
    have := norm_sub_le v y
    have := norm_sub_le v x
    linarith
  have hnonneg : 0 ≤ ‖v - y‖ + ‖v - x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc γ * ‖v - y‖ ^ 2 - γ * ‖v - x‖ ^ 2
      = γ * ((‖v - y‖ - ‖v - x‖) * (‖v - y‖ + ‖v - x‖)) := by ring
    _ ≤ γ * (‖x - y‖ * (2 * (n : ℝ) + 2 * B)) := by
        refine mul_le_mul_of_nonneg_left ?_ hγ
        exact mul_le_mul h1 hsum hnonneg (norm_nonneg _)
    _ = γ * ‖x - y‖ * (2 * (n : ℝ) + 2 * B) := by ring

private lemma continuous_ballEnvelope {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_usc : UpperSemicontinuous f) (γ : ℝ) (hγ : 0 ≤ γ) (n : ℕ) :
    Continuous (ballEnvelope f γ n) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := γ * (2 * (n : ℝ) + 2 * (‖z₀‖ + 1)) + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun z hz ↦ ?_⟩
  have hz1 : ‖z - z₀‖ < 1 := (dist_eq_norm z z₀) ▸ hz.trans_le (min_le_left _ _)
  have hzL : ‖z - z₀‖ < ε / L := (dist_eq_norm z z₀) ▸ hz.trans_le (min_le_right _ _)
  have hnorm_z : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel] at this
    linarith
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg n)⟩
  have hstep : ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ ‖z₀‖ + 1 → ‖y‖ ≤ ‖z₀‖ + 1 →
      ballEnvelope f γ n x ≤
        ballEnvelope f γ n y + γ * ‖x - y‖ * (2 * (n : ℝ) + 2 * (‖z₀‖ + 1)) := by
    intro x y hx hy
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_norm : ‖v‖ ≤ (n : ℝ) := by simpa [Metric.mem_closedBall] using hv
    have hdiff := quad_diff_bound γ hγ hv_norm hx hy
    have hle : f v - γ * ‖v - y‖ ^ 2 ≤ ballEnvelope f γ n y :=
      le_csSup (bddAbove_ball_image hf_usc γ hγ n y) ⟨v, hv, rfl⟩
    dsimp only
    linarith
  have h1 := hstep z z₀ hnorm_z (by linarith [norm_nonneg z₀])
  have h2 := hstep z₀ z (by linarith [norm_nonneg z₀]) hnorm_z
  rw [norm_sub_rev z₀ z] at h2
  have hmul : γ * ‖z - z₀‖ * (2 * (n : ℝ) + 2 * (‖z₀‖ + 1)) < ε := by
    have hlt : ‖z - z₀‖ * L < ε := (lt_div_iff₀ hL).mp hzL
    have hle_L : γ * (2 * (n : ℝ) + 2 * (‖z₀‖ + 1)) ≤ L := by dsimp only [L]; linarith
    calc γ * ‖z - z₀‖ * (2 * (n : ℝ) + 2 * (‖z₀‖ + 1))
        = ‖z - z₀‖ * (γ * (2 * (n : ℝ) + 2 * (‖z₀‖ + 1))) := by ring
      _ ≤ ‖z - z₀‖ * L := mul_le_mul_of_nonneg_left hle_L (norm_nonneg _)
      _ < ε := hlt
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma ballEnvelope_monotone {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_usc : UpperSemicontinuous f) (γ : ℝ) (hγ : 0 ≤ γ) (z : EuclideanSpace ℝ (Fin d)) :
    Monotone (fun n : ℕ ↦ ballEnvelope f γ n z) := by
  intro m n hmn
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg m)⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv' : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) :=
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hv
  exact le_csSup (bddAbove_ball_image hf_usc γ hγ n z) ⟨v, hv', rfl⟩

private lemma le_ballEnvelope_of_norm_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_usc : UpperSemicontinuous f) (γ : ℝ) (hγ : 0 ≤ γ) {n : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z‖ ≤ (n : ℝ)) :
    f z ≤ ballEnvelope f γ n z := by
  have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ) := by
    simpa [Metric.mem_closedBall] using hz
  simpa [ballEnvelope] using le_csSup (bddAbove_ball_image hf_usc γ hγ n z) ⟨z, hz_mem, rfl⟩

private lemma iSup_ballEnvelope_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_usc : UpperSemicontinuous f) (γ : ℝ) (hγ : 0 ≤ γ) (m : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (⨆ k : ℕ, ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0)) =
      ((⨆ v : EuclideanSpace ℝ (Fin d), ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)) -
        (f z : EReal)).toENNReal := by
  let ψ : EReal := ⨆ v : EuclideanSpace ℝ (Fin d), ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)
  change (⨆ k : ℕ, ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0)) =
    (ψ - (f z : EReal)).toENNReal
  have hf_le_ψ : (f z : EReal) ≤ ψ := by
    refine le_iSup_of_le z ?_
    simp
  have hle : (⨆ k : ℕ, ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0)) ≤
      (ψ - (f z : EReal)).toENNReal := by
    refine iSup_le fun k ↦ ?_
    have henv_le : ((ballEnvelope f γ (m + k) z : ℝ) : EReal) ≤ ψ := by
      have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + k : ℕ) : ℝ)).Nonempty :=
        ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg _)⟩
      have hcs : ballEnvelope f γ (m + k) z ≤ ψ.toReal ∨ ψ = ⊤ := by
        by_cases htop : ψ = ⊤
        · exact Or.inr htop
        · left
          have hbot : ψ ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (f z)) hf_le_ψ).ne'
          refine csSup_le (hne.image _) ?_
          rintro _ ⟨v, _, rfl⟩
          have hv_le : ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) ≤ ψ :=
            le_iSup (fun v ↦ ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)) v
          rw [← EReal.coe_toReal htop hbot] at hv_le
          exact EReal.coe_le_coe_iff.mp hv_le
      rcases hcs with hreal | htop
      · by_cases htop' : ψ = ⊤
        · simp [htop']
        · have hbot : ψ ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (f z)) hf_le_ψ).ne'
          rw [← EReal.coe_toReal htop' hbot]
          exact EReal.coe_le_coe_iff.mpr hreal
      · simp [htop]
    rcases le_or_gt (ballEnvelope f γ (m + k) z - f z) 0 with hsub | hsub
    · simp [max_eq_right hsub]
    · rw [max_eq_left hsub.le]
      have hdiff_le : ((ballEnvelope f γ (m + k) z - f z : ℝ) : EReal) ≤ ψ - (f z : EReal) := by
        rw [EReal.coe_sub]
        exact EReal.sub_le_sub henv_le le_rfl
      have hconv := EReal.toENNReal_le_toENNReal hdiff_le
      rwa [EReal.real_coe_toENNReal] at hconv
  refine le_antisymm hle ?_
  by_cases htop : ψ = ⊤
  · rw [htop, EReal.top_sub_coe, EReal.toENNReal_top]
    by_contra hlt
    push Not at hlt
    set S_sup : ℝ≥0∞ := ⨆ k : ℕ, ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0)
    obtain ⟨R, hR⟩ := exists_nat_gt (S_sup.toReal + f z + 1)
    have hlt_top : (R : EReal) < ⨆ v, ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal) := by
      change (R : EReal) < ψ
      rw [htop]
      exact EReal.coe_lt_top _
    obtain ⟨v, hv⟩ := lt_iSup_iff.mp hlt_top
    have hv_real : (R : ℝ) < f v - γ * ‖v - z‖ ^ 2 := EReal.coe_lt_coe_iff.mp hv
    obtain ⟨k, hk⟩ := exists_nat_ge ‖v‖
    have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + k : ℕ) : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hk.trans (Nat.cast_le.mpr (Nat.le_add_left k m))
    have hfv_le : f v - γ * ‖v - z‖ ^ 2 ≤ ballEnvelope f γ (m + k) z :=
      le_csSup (bddAbove_ball_image hf_usc γ hγ (m + k) z) ⟨v, hv_mem, rfl⟩
    have hc_le : ENNReal.ofReal (S_sup.toReal + 1) ≤ S_sup := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (le_iSup (fun j : ℕ ↦ ENNReal.ofReal (max (ballEnvelope f γ (m + j) z - f z) 0)) k)
      exact le_max_of_le_left (by linarith)
    rw [← ENNReal.ofReal_toReal hlt.ne] at hc_le
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hc_le
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hreal_le
    linarith
  · have hbot : ψ ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (f z)) hf_le_ψ).ne'
    have hψ_eq : ψ = ((ψ.toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hψ_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt_ψ : ((ψ.toReal - (ε : ℝ) : ℝ) : EReal) < ψ := by
      conv_rhs => rw [hψ_eq]
      exact EReal.coe_lt_coe_iff.mpr (by linarith [NNReal.coe_pos.mpr hε])
    obtain ⟨v, hv⟩ := lt_iSup_iff.mp
      (hlt_ψ : _ < ⨆ v, ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal))
    have hv_real : ψ.toReal - (ε : ℝ) < f v - γ * ‖v - z‖ ^ 2 := EReal.coe_lt_coe_iff.mp hv
    obtain ⟨k, hk⟩ := exists_nat_ge ‖v‖
    have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + k : ℕ) : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hk.trans (Nat.cast_le.mpr (Nat.le_add_left k m))
    have hfv_le : f v - γ * ‖v - z‖ ^ 2 ≤ ballEnvelope f γ (m + k) z :=
      le_csSup (bddAbove_ball_image hf_usc γ hγ (m + k) z) ⟨v, hv_mem, rfl⟩
    have hsub_le : ψ.toReal - f z ≤ max (ballEnvelope f γ (m + k) z - f z) 0 + (ε : ℝ) := by
      linarith [le_max_left (ballEnvelope f γ (m + k) z - f z) 0]
    calc ENNReal.ofReal (ψ.toReal - f z)
        ≤ ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0 + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hsub_le
      _ = ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (le_max_right _ _) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ j : ℕ, ENNReal.ofReal (max (ballEnvelope f γ (m + j) z - f z) 0)) + (ε : ℝ≥0∞) := by
          gcongr
          exact le_iSup (fun j : ℕ ↦ ENNReal.ofReal (max (ballEnvelope f γ (m + j) z - f z) 0)) k

private lemma lintegral_ballEnvelope_sub_le {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_meas : Measurable f) (hf_P₀ : Integrable f P₀) {γ C : ℝ} (hγ : 0 ≤ γ)
    (hadm : ∀ T, IsAdmMap P₀ f T →
      (∫ x, f (T x) ∂P₀) - γ * (∫ x, ‖T x - x‖ ^ 2 ∂P₀) ≤ C)
    (m n : ℕ) (hmn : m ≤ n) :
    ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ),
      ENNReal.ofReal (max (ballEnvelope f γ n z - f z) 0) ∂P₀ ≤
      ENNReal.ofReal (C - ∫ z, f z ∂P₀) := by
  classical
  let Bm : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (m : ℝ)
  let Bn : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (n : ℝ)
  have hBm_meas : MeasurableSet Bm := measurableSet_closedBall
  have hBm_comp : IsCompact Bm := isCompact_closedBall 0 (m : ℝ)
  have hBn_ne : Bn.Nonempty := ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg n)⟩
  have hdiff_nn : 0 ≤ C - ∫ z, f z ∂P₀ := by
    have := hadm id (isAdmMap_id hf_P₀)
    simp only [id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, mul_zero, sub_zero] at this
    linarith
  have hint_env : IntegrableOn (ballEnvelope f γ n) Bm P₀ :=
    (continuous_ballEnvelope hf_usc γ hγ n).continuousOn.integrableOn_compact hBm_comp
  have hint_sub : IntegrableOn (fun z ↦ ballEnvelope f γ n z - f z) Bm P₀ :=
    hint_env.sub hf_P₀.integrableOn
  have hae_nonneg : ∀ᵐ z ∂(P₀.restrict Bm), 0 ≤ ballEnvelope f γ n z - f z := by
    rw [ae_restrict_iff' hBm_meas]
    refine ae_of_all P₀ fun z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ (m : ℝ) := by simpa [Bm, Metric.mem_closedBall] using hz
    exact sub_nonneg.mpr (le_ballEnvelope_of_norm_le hf_usc γ hγ
      (hz_norm.trans (Nat.cast_le.mpr hmn)))
  have hcongr : ∫⁻ z in Bm, ENNReal.ofReal (max (ballEnvelope f γ n z - f z) 0) ∂P₀ =
      ∫⁻ z in Bm, ENNReal.ofReal (ballEnvelope f γ n z - f z) ∂P₀ := by
    refine setLIntegral_congr_fun hBm_meas fun z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ (m : ℝ) := by simpa [Bm, Metric.mem_closedBall] using hz
    have hge := le_ballEnvelope_of_norm_le hf_usc γ hγ (hz_norm.trans (Nat.cast_le.mpr hmn))
    rw [max_eq_left (sub_nonneg.mpr hge)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_sub hae_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  let L : ℝ := γ * (2 * (n : ℝ) + 2 * ((m : ℝ) + 1)) + 1
  have hL : 0 < L := by positivity
  let δ : ℝ := min 1 (ε' / L)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε' hL)
  obtain ⟨s, hs_sub⟩ := hBm_comp.elim_nhds_subcover (fun z ↦ Metric.ball z δ)
    (fun z _ ↦ Metric.ball_mem_nhds z hδ)
  let J : ℕ := s.card
  let e : Fin J ≃ s := (Finset.equivFinOfCardEq rfl).symm
  let U : Fin J → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ Metric.ball (e j).1 δ
  let A : Fin J → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ (Bm ∩ U j) \ ⋃ k < j, U k
  have hA_meas : ∀ j : Fin J, MeasurableSet (A j) := fun j ↦
    (hBm_meas.inter measurableSet_ball).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_ball)
  have hA_sub : ∀ j : Fin J, A j ⊆ Bm := fun _ _ hz ↦ hz.1.1
  have hA_disj : Pairwise (Disjoint on A) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hz₂.2 (Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr ⟨hlt, hz₁.1.2⟩⟩)
    · exact hz₁.2 (Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion.mpr ⟨hgt, hz₂.1.2⟩⟩)
  have hA_cover : ∀ z ∈ Bm, ∃ j : Fin J, z ∈ A j := by
    intro z hz
    have hz_u : z ∈ ⋃ y ∈ s, Metric.ball y δ := hs_sub.2 hz
    rw [Set.mem_iUnion₂] at hz_u
    obtain ⟨y, hy_s, hy_ball⟩ := hz_u
    let S_idx : Finset (Fin J) := Finset.univ.filter (fun j : Fin J ↦ z ∈ U j)
    have hS_ne : S_idx.Nonempty :=
      ⟨e.symm ⟨y, hy_s⟩, by simpa [S_idx, U] using Metric.mem_ball.mp hy_ball⟩
    let j₀ : Fin J := S_idx.min' hS_ne
    have hj₀_mem : j₀ ∈ S_idx := Finset.min'_mem S_idx hS_ne
    refine ⟨j₀, ⟨hz, (Finset.mem_filter.mp hj₀_mem).2⟩, ?_⟩
    intro hlt_u
    rw [Set.mem_iUnion₂] at hlt_u
    obtain ⟨k, hkj₀, hk_mem⟩ := hlt_u
    have hk_S : k ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_mem⟩
    exact not_lt_of_ge (Finset.min'_le S_idx k hk_S) hkj₀
  have hv_ex : ∀ j : Fin J, ∃ v ∈ Bn,
      ballEnvelope f γ n (e j).1 - ε' < f v - γ * ‖v - (e j).1‖ ^ 2 := by
    intro j
    obtain ⟨y, ⟨v, hv_Bn, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hBn_ne.image _)
      (sub_lt_self (ballEnvelope f γ n (e j).1) hε')
    exact ⟨v, hv_Bn, hy⟩
  choose v hv_Bn hv_gt using hv_ex
  let Tnet := mkPiecewiseMap A v
  have hTnet_meas : Measurable Tnet := measurable_mkPiecewiseMap hA_meas
  let S_imp : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | f z ≤ f (Tnet z) - γ * ‖Tnet z - z‖ ^ 2}
  have hS_meas : MeasurableSet S_imp :=
    measurableSet_le hf_meas ((hf_meas.comp hTnet_meas).sub
      (measurable_const.mul ((hTnet_meas.sub measurable_id).norm.pow_const 2)))
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ if z ∈ S_imp then Tnet z else z
  have hT_adm : IsAdmMap P₀ f T := by
    refine ⟨Measurable.ite hS_meas hTnet_meas measurable_id, ?_, ?_⟩
    · refine ⟨(m : ℝ), max (m : ℝ) (n : ℝ), Nat.cast_nonneg m,
        le_max_of_le_left (Nat.cast_nonneg m), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · have hnet_z : Tnet z = z := mkPiecewiseMap_eq_of_norm_gt hA_sub z hz
        dsimp only [T]
        split_ifs <;> simp [hnet_z]
      · dsimp only [T]
        split_ifs
        · exact norm_mkPiecewiseMap_le (Nat.cast_nonneg m)
            (fun j ↦ by simpa [Bn, Metric.mem_closedBall] using hv_Bn j) z hz
        · exact hz.trans (le_max_left _ _)
    · have heq : (fun z ↦ f (T z)) = S_imp.piecewise (fun z ↦ f (Tnet z)) f := by
        ext z; simp only [T, Set.piecewise]; split_ifs <;> rfl
      rw [heq]
      exact Integrable.piecewise hS_meas.nullMeasurableSet
        (integrable_comp_mkPiecewiseMap hf_P₀ hA_meas).integrableOn hf_P₀.integrableOn
  have hT_ge_self : ∀ z, f z ≤ f (T z) - γ * ‖T z - z‖ ^ 2 := by
    intro z
    dsimp only [T]
    split_ifs with h
    · exact h
    · simp
  have hT_ge_net : ∀ z, f (Tnet z) - γ * ‖Tnet z - z‖ ^ 2 ≤ f (T z) - γ * ‖T z - z‖ ^ 2 := by
    intro z
    dsimp only [T]
    split_ifs with h
    · exact le_rfl
    · change ¬ (f z ≤ f (Tnet z) - γ * ‖Tnet z - z‖ ^ 2) at h
      push Not at h
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero]
      exact h.le
  have hBm_pt : ∀ z ∈ Bm,
      ballEnvelope f γ n z - ε ≤ f (T z) - γ * ‖T z - z‖ ^ 2 := by
    intro z hz
    obtain ⟨j, hj⟩ := hA_cover z hz
    have hnet_eq : Tnet z = v j := mkPiecewiseMap_eq_of_mem hA_disj hj
    have hz_norm : ‖z‖ ≤ (m : ℝ) := by simpa [Bm, Metric.mem_closedBall] using hz
    have hdist : ‖z - (e j).1‖ < δ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hj.1.2
    have hdist1 : ‖z - (e j).1‖ < 1 := hdist.trans_le (min_le_left _ _)
    have hdistL : ‖z - (e j).1‖ < ε' / L := hdist.trans_le (min_le_right _ _)
    have hej_norm : ‖(e j).1‖ ≤ (m : ℝ) + 1 := by
      have := norm_add_le ((e j).1 - z) z
      rw [sub_add_cancel, norm_sub_rev] at this
      linarith
    have hv_norm : ‖v j‖ ≤ (n : ℝ) := by simpa [Bn, Metric.mem_closedBall] using hv_Bn j
    have hmul : γ * ‖z - (e j).1‖ * (2 * (n : ℝ) + 2 * ((m : ℝ) + 1)) < ε' := by
      have hlt : ‖z - (e j).1‖ * L < ε' := (lt_div_iff₀ hL).mp hdistL
      have hle_L : γ * (2 * (n : ℝ) + 2 * ((m : ℝ) + 1)) ≤ L := by dsimp only [L]; linarith
      calc γ * ‖z - (e j).1‖ * (2 * (n : ℝ) + 2 * ((m : ℝ) + 1))
          = ‖z - (e j).1‖ * (γ * (2 * (n : ℝ) + 2 * ((m : ℝ) + 1))) := by ring
        _ ≤ ‖z - (e j).1‖ * L := mul_le_mul_of_nonneg_left hle_L (norm_nonneg _)
        _ < ε' := hlt
    have henv_le : ballEnvelope f γ n z ≤ ballEnvelope f γ n (e j).1 + ε' := by
      refine csSup_le (hBn_ne.image _) ?_
      rintro _ ⟨w, hw_Bn, rfl⟩
      have hw_norm : ‖w‖ ≤ (n : ℝ) := by simpa [Bn, Metric.mem_closedBall] using hw_Bn
      have hq := quad_diff_bound γ hγ hw_norm (hz_norm.trans (by linarith)) hej_norm
      have hle : f w - γ * ‖w - (e j).1‖ ^ 2 ≤ ballEnvelope f γ n (e j).1 :=
        le_csSup (bddAbove_ball_image hf_usc γ hγ n (e j).1) ⟨w, hw_Bn, rfl⟩
      dsimp only
      linarith
    have hq_rev := quad_diff_bound γ hγ hv_norm hej_norm (hz_norm.trans (by linarith))
    rw [norm_sub_rev (e j).1 z] at hq_rev
    have hnet_bound : ballEnvelope f γ n z - ε ≤ f (Tnet z) - γ * ‖Tnet z - z‖ ^ 2 := by
      rw [hnet_eq]
      have h3 : ε = 3 * ε' := by dsimp only [ε']; ring
      linarith [hv_gt j]
    exact hnet_bound.trans (hT_ge_net z)
  have hint_ind : Integrable (Bm.indicator fun z ↦ ballEnvelope f γ n z - f z - ε) P₀ :=
    (hint_sub.sub (integrable_const ε).integrableOn).integrable_indicator hBm_meas
  have hint_rhs : Integrable (fun z ↦ (f (T z) - γ * ‖T z - z‖ ^ 2) - f z) P₀ :=
    (hT_adm.2.2.sub ((integrable_norm_sub_sq_of_isAdmMap hT_adm).const_mul γ)).sub hf_P₀
  have hpt_all : ∀ z, Bm.indicator (fun z ↦ ballEnvelope f γ n z - f z - ε) z ≤
      (f (T z) - γ * ‖T z - z‖ ^ 2) - f z := by
    intro z
    by_cases hz : z ∈ Bm
    · rw [Set.indicator_of_mem hz]
      linarith [hBm_pt z hz]
    · rw [Set.indicator_of_notMem hz]
      linarith [hT_ge_self z]
  have hmono := integral_mono hint_ind hint_rhs hpt_all
  rw [integral_indicator hBm_meas, integral_sub hint_sub (integrable_const ε).integrableOn,
    setIntegral_const, smul_eq_mul] at hmono
  have h1 : Integrable (fun z ↦ f (T z) - γ * ‖T z - z‖ ^ 2) P₀ :=
    hT_adm.2.2.sub ((integrable_norm_sub_sq_of_isAdmMap hT_adm).const_mul γ)
  have h2 : Integrable (fun z ↦ γ * ‖T z - z‖ ^ 2) P₀ :=
    (integrable_norm_sub_sq_of_isAdmMap hT_adm).const_mul γ
  have hrhs_eq : ∫ z, ((f (T z) - γ * ‖T z - z‖ ^ 2) - f z) ∂P₀ =
      (∫ z, f (T z) ∂P₀ - γ * ∫ z, ‖T z - z‖ ^ 2 ∂P₀) - ∫ z, f z ∂P₀ := by
    rw [integral_sub h1 hf_P₀, integral_sub hT_adm.2.2 h2, integral_const_mul]
  rw [hrhs_eq] at hmono
  have hprob_le : P₀.real Bm ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ Bm)).trans_eq measure_univ)
  have heps_le : ε * P₀.real Bm ≤ ε := mul_le_of_le_one_right hε.le hprob_le
  linarith [hadm T hT_adm]

/-- **General type-2 Wasserstein expectation strong duality bound**: for `P₀ ∈ ℳ(ℝ^d)`, `r > 0`,
and upper semicontinuous `f : ℝ^d → ℝ` integrable across `wasserstein2Ball P₀ r` with
bounded-above positive-part expectations, there exists `γ ≥ 0` such that the dual objective with
Moreau envelope `sup_v { f(v) - γ ‖v - z‖^2 }` is at most `sup_{P ∈ 𝒫} E_P[f]`. -/
theorem exists_dual_le_sSup_integral_wasserstein2Ball {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_int : ∀ P ∈ wasserstein2Ball P₀ r, Integrable f P)
    (hbdd : BddAbove ((fun P ↦ ∫ z, f z ∂P) '' wasserstein2Ball P₀ r)) :
    let pStar : ℝ := sSup ((fun P ↦ ∫ z, f z ∂P) '' wasserstein2Ball P₀ r)
    ∃ γ : ℝ, 0 ≤ γ ∧
      ((∫ z, f z ∂P₀ : ℝ) : EReal) +
        ((∫⁻ z, ((⨆ v : EuclideanSpace ℝ (Fin d),
          ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)) - (f z : EReal)).toENNReal ∂P₀ : ℝ≥0∞) :
          EReal) +
        ((γ * r ^ 2 : ℝ) : EReal) ≤ (pStar : EReal) := by
  intro pStar
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hf_meas : Measurable f := hf_usc.measurable
  have hf_P₀ : Integrable f P₀ := hf_int P₀ (self_mem_wasserstein2Ball hP₀ r)
  obtain ⟨γ, hγ, hadm⟩ := exists_dual_multiplier_admMap hP₀ hr hf_meas hf_P₀ hbdd
  refine ⟨γ, hγ, ?_⟩
  let Δ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
    ((⨆ v : EuclideanSpace ℝ (Fin d),
      ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)) - (f z : EReal)).toENNReal
  have hm_env : ∀ n : ℕ, Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (max (ballEnvelope f γ n z - f z) 0) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (((continuous_ballEnvelope hf_usc γ hγ n).measurable.sub hf_meas).max measurable_const)
  have hBm_lint : ∀ m : ℕ,
      ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ), Δ z ∂P₀ ≤
        ENNReal.ofReal (pStar - γ * r ^ 2 - ∫ z, f z ∂P₀) := by
    intro m
    have hmono : Monotone fun k : ℕ ↦
        fun z ↦ ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0) := by
      intro k₁ k₂ hk z
      exact ENNReal.ofReal_le_ofReal (max_le_max_right 0
        (sub_le_sub_right (ballEnvelope_monotone f hf_usc γ hγ z (Nat.add_le_add_left hk m)) _))
    have hsup_eq : (fun z ↦ Δ z) =
        fun z ↦ ⨆ k : ℕ, ENNReal.ofReal (max (ballEnvelope f γ (m + k) z - f z) 0) := by
      ext z
      exact (iSup_ballEnvelope_eq hf_usc γ hγ m z).symm
    rw [hsup_eq, lintegral_iSup (fun k ↦ hm_env (m + k)) hmono]
    refine iSup_le fun k ↦ ?_
    exact lintegral_ballEnvelope_sub_le hf_usc hf_meas hf_P₀ hγ hadm m (m + k)
      (Nat.le_add_right m k)
  have hfull_lint : ∫⁻ z, Δ z ∂P₀ ≤ ENNReal.ofReal (pStar - γ * r ^ 2 - ∫ z, f z ∂P₀) := by
    let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun m ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)).indicator Δ
    have hg_meas : ∀ m : ℕ, Measurable (g m) := by
      intro m
      have hΔ_meas : Measurable Δ := by
        have heq : Δ = fun z ↦
            ⨆ k : ℕ, ENNReal.ofReal (max (ballEnvelope f γ (0 + k) z - f z) 0) := by
          ext z; exact (iSup_ballEnvelope_eq hf_usc γ hγ 0 z).symm
        rw [heq]
        exact Measurable.iSup fun k ↦ hm_env (0 + k)
      exact hΔ_meas.indicator measurableSet_closedBall
    have hg_mono : Monotone g := by
      intro m₁ m₂ hm z
      dsimp only [g]
      by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m₁ : ℝ)
      · rw [Set.indicator_of_mem hz,
          Set.indicator_of_mem (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm) hz)]
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
    have hg_sup : ∀ z, (⨆ m : ℕ, g m z) = Δ z := by
      intro z
      obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
      have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ) := by
        simpa [Metric.mem_closedBall] using hm
      refine le_antisymm (iSup_le fun k ↦ ?_) ?_
      · dsimp only [g]
        by_cases hzk : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ)
        · rw [Set.indicator_of_mem hzk]
        · rw [Set.indicator_of_notMem hzk]; exact zero_le
      · exact (Set.indicator_of_mem hz_mem Δ).symm.trans_le (le_iSup (fun k ↦ g k z) m)
    have h_eq : (fun z ↦ Δ z) = fun z ↦ ⨆ m : ℕ, g m z := funext fun z ↦ (hg_sup z).symm
    change ∫⁻ z, Δ z ∂P₀ ≤ _
    rw [h_eq, lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator measurableSet_closedBall]
    exact hBm_lint m
  have hdiff_nn : 0 ≤ pStar - γ * r ^ 2 - ∫ z, f z ∂P₀ := by
    have h_id := hadm id (isAdmMap_id hf_P₀)
    simp only [id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, mul_zero, sub_zero] at h_id
    linarith
  have hereal := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfull_lint
  rw [EReal.coe_ennreal_ofReal, max_eq_left hdiff_nn] at hereal
  calc ((∫ z, f z ∂P₀ : ℝ) : EReal) + ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) + ((γ * r ^ 2 : ℝ) : EReal)
      ≤ ((∫ z, f z ∂P₀ : ℝ) : EReal) + ((pStar - γ * r ^ 2 - ∫ z, f z ∂P₀ : ℝ) : EReal) +
          ((γ * r ^ 2 : ℝ) : EReal) := by
        gcongr
    _ = ((∫ z, f z ∂P₀ + (pStar - γ * r ^ 2 - ∫ z, f z ∂P₀) + γ * r ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add]
    _ = (pStar : EReal) := by
        congr 1; ring

/-- Corollary of `exists_dual_le_sSup_integral_wasserstein2Ball` for everywhere nonnegative upper
semicontinuous functions `f ≥ 0`, combining `E_{P₀}[f]` and the excess Lebesgue integral into the
single `ℝ≥0∞` Lebesgue integral `∫⁻ z, (sup_v { f(v) - γ ‖v - z‖^2 }).toENNReal ∂P₀`. -/
theorem exists_dual_le_sSup_integral_wasserstein2Ball_of_nonneg {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_int : ∀ P ∈ wasserstein2Ball P₀ r, Integrable f P)
    (hbdd : BddAbove ((fun P ↦ ∫ z, f z ∂P) '' wasserstein2Ball P₀ r)) :
    let pStar : ℝ := sSup ((fun P ↦ ∫ z, f z ∂P) '' wasserstein2Ball P₀ r)
    ∃ γ : ℝ, 0 ≤ γ ∧
      ((∫⁻ z, (⨆ v : EuclideanSpace ℝ (Fin d),
        ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)).toENNReal ∂P₀ : ℝ≥0∞) : EReal) +
        ((γ * r ^ 2 : ℝ) : EReal) ≤ (pStar : EReal) := by
  intro pStar
  have : IsProbabilityMeasure P₀ := hP₀.1
  have hf_meas : Measurable f := hf_usc.measurable
  have hf_P₀ : Integrable f P₀ := hf_int P₀ (self_mem_wasserstein2Ball hP₀ r)
  obtain ⟨γ, hγ, hbound⟩ := exists_dual_le_sSup_integral_wasserstein2Ball hP₀ hr hf_usc hf_int hbdd
  refine ⟨γ, hγ, ?_⟩
  let ψ : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦
    ⨆ v : EuclideanSpace ℝ (Fin d), ((f v - γ * ‖v - z‖ ^ 2 : ℝ) : EReal)
  let Δ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ (ψ z - (f z : EReal)).toENNReal
  have hsplit : (fun z ↦ (ψ z).toENNReal) = fun z ↦ ENNReal.ofReal (f z) + Δ z := by
    ext z
    have hfz_le : (f z : EReal) ≤ ψ z := by
      refine le_iSup_of_le z ?_
      simp
    by_cases htop : ψ z = ⊤
    · simp [Δ, htop]
    · have hbot : ψ z ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (f z)) hfz_le).ne'
      have hψ_eq : ψ z = (((ψ z).toReal : ℝ) : EReal) := (EReal.coe_toReal htop hbot).symm
      have hle_real : f z ≤ (ψ z).toReal := by
        rw [hψ_eq] at hfz_le
        exact EReal.coe_le_coe_iff.mp hfz_le
      dsimp only [Δ]
      rw [hψ_eq, EReal.real_coe_toENNReal, ← EReal.coe_sub, EReal.real_coe_toENNReal,
        ← ENNReal.ofReal_add (hf_nonneg z) (sub_nonneg.mpr hle_real), add_sub_cancel]
  have hlint_eq : ∫⁻ z, (ψ z).toENNReal ∂P₀ =
      ENNReal.ofReal (∫ z, f z ∂P₀) + ∫⁻ z, Δ z ∂P₀ := by
    have hm : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (f z) :=
      ENNReal.measurable_ofReal.comp hf_meas
    rw [hsplit, lintegral_add_left hm Δ,
      ← ofReal_integral_eq_lintegral_ofReal hf_P₀ (ae_of_all P₀ hf_nonneg)]
  have hint_nn : 0 ≤ ∫ z, f z ∂P₀ := integral_nonneg hf_nonneg
  have hereal_eq : ((∫⁻ z, (ψ z).toENNReal ∂P₀ : ℝ≥0∞) : EReal) =
      ((∫ z, f z ∂P₀ : ℝ) : EReal) + ((∫⁻ z, Δ z ∂P₀ : ℝ≥0∞) : EReal) := by
    rw [hlint_eq, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hint_nn]
  rw [hereal_eq]
  exact hbound

end NetApproximation

end Papers.arxiv_2604_18546
