module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Kraizberg, "Dynamic Averaging on
   Regular Graphs", arXiv:2607.00966, https://arxiv.org/abs/2607.00966. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2607_00966.MGFFoundation
public import Papers.arxiv_2607_00966.Model
public import Papers.arxiv_2607_00966.TailTools

import PaperLib.Combinatorics.ElectricalNetwork.Basic
import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
import PaperLib.Probability.GenericChaining.GammaAlpha
import PaperLib.Probability.GenericChaining.PartitionBridge
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pairwise Tail Concentration and Expected Gap Bounds

Pairwise mixed sub-Gaussian / sub-exponential tail estimates and generic-chaining expected gap
upper bounds for Dean Kraizberg's *Dynamic Averaging on Regular Graphs* (`arXiv:2607.00966`,
under standard Lean axioms), covering:

1. **Pairwise tail concentration**: Chernoff application of the global moment generating function
   estimate `mgf_bound` at scaled vertex differences `s • unitDemand v u`, yielding the explicit
   `1 / 12` pairwise tail bound `pairwise_tail_bound_one_twelfth` and its existential form
   `pairwise_tail_bound`.
2. **Expected gap upper bounds**: mixed-tail generic chaining applied to the resistance metric
   `resistanceMetric G d` and discrete jump metric `1_{u ≠ v}`, yielding `expected_gap_bound`
   in both the `γ₂(V, ρ)` and resistance-diameter `√(d * R_max(G) * log(2n))` forms, together
   with uniform time-boundedness `bddAbove_expected_gap`.

## Main declarations

- `Papers.arxiv_2607_00966.pairwise_tail_bound_one_twelfth`
- `Papers.arxiv_2607_00966.pairwise_tail_bound`
- `Papers.arxiv_2607_00966.expected_gap_bound`
- `Papers.arxiv_2607_00966.bddAbove_expected_gap`

## Source correspondence

Corresponds to `mainReg.tex`:
- Section 2 (`\label{thm:pairwise-tail}` and `\label{thm:general-upper}`).
- Section 3.2: Chernoff derivation of the pairwise tail bound.
- Section 3.3: mixed-tail generic chaining and diameter-entropy
  specialization for the expected gap bound.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph ElectricalNetwork
open scoped BigOperators Matrix Papers.arxiv_2607_00966

namespace Papers.arxiv_2607_00966

/-! ### 1. Degenerate Single-Vertex Edge-Sequence Helper -/

private lemma isEmpty_edgeSeq_of_not_two_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hnot : ¬ 2 ≤ Fintype.card V) : IsEmpty (ℕ → G.edgeSet) := by
  have hle1 : Fintype.card V ≤ 1 := by omega
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
  have hE : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v => exact G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim u v)⟩
  exact ⟨fun ω ↦ hE.false (ω 0)⟩

/-! ### 2. Pairwise Tail Bound -/

section PairwiseTail

private lemma dotProduct_unitDemand_self {V : Type*} [Fintype V] {a b : V} (hab : a ≠ b) :
    unitDemand b a ⬝ᵥ unitDemand b a = 2 := by
  have h := sum_mul_unitDemand (unitDemand b a) b a
  rw [unitDemand_apply_left hab.symm, unitDemand_apply_right hab.symm] at h
  simpa only [dotProduct] using h.trans (by norm_num)

private lemma sum_abs_unitDemand {V : Type*} [Fintype V] {a b : V} (hab : a ≠ b) :
    ∑ i : V, |unitDemand b a i| = 2 := by
  classical
  have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  rw [← Finset.add_sum_erase _ (fun i ↦ |unitDemand b a i|) (Finset.mem_univ b),
    ← Finset.add_sum_erase _ (fun i ↦ |unitDemand b a i|) ha_mem]
  have hrest : ∑ i ∈ (Finset.univ.erase b).erase a, |unitDemand b a i| = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      have hib : i ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [unitDemand_apply_of_ne hib hia, abs_zero]
  rw [hrest, unitDemand_apply_left hab.symm, unitDemand_apply_right hab.symm]
  norm_num

private lemma rQuad_smul_unitDemand {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (d : ℕ) {a b : V} (hab : a ≠ b) (s : ℝ) :
    4 * rQuad G d (s • unitDemand b a) =
      2 * ((d : ℝ) * G.effectiveResistance 1 a b + reParam G d + 2) * s ^ 2 := by
  have hNconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  set P := (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse
  have hP : unitDemand b a ⬝ᵥ P.mulVec (unitDemand b a) = G.effectiveResistance 1 a b := by
    rw [← ResistorNetwork.mpEffectiveResistance_def,
      ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hNconn,
      ResistorNetwork.effectiveResistance_symm, ← SimpleGraph.effectiveResistance_def]
  have hquad1 : (s • unitDemand b a) ⬝ᵥ P.mulVec (s • unitDemand b a) =
      s ^ 2 * G.effectiveResistance 1 a b := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hP]
    ring
  have hquad2 : (s • unitDemand b a) ⬝ᵥ (s • unitDemand b a) = 2 * s ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_unitDemand_self hab]
    ring
  rw [rQuad_def, hquad1, hquad2]
  ring

private lemma one_sided_tail_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) {w : ℕ → ℝ}
    (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) (t : ℕ) {a b : V} (hab : a ≠ b) {x : ℝ} (hx : 0 ≤ x) :
    (processMeasure G).real
        {ω | x ≤ centeredLoadVec G w t ω b - centeredLoadVec G w t ω a} ≤
      Real.exp (-(1 / 12 : ℝ) * min
        (x ^ 2 / ((d : ℝ) * G.effectiveResistance 1 a b + reParam G d + 2))
        (x / (reParam G d + 1))) := by
  have hProb : IsProbabilityMeasure (processMeasure G) :=
    isProbabilityMeasure_processMeasure hconn h2
  let Re : ℝ := reParam G d
  let r : ℝ := (d : ℝ) * G.effectiveResistance 1 a b + Re + 2
  have hRe_nn : 0 ≤ Re := reParam_nonneg G d
  have hRe1_pos : 0 < Re + 1 := by linarith
  have hReff_nn : 0 ≤ G.effectiveResistance 1 a b :=
    ResistorNetwork.effectiveResistance_nonneg _ a b
  have hr_ge : 2 ≤ r := by
    have : 0 ≤ (d : ℝ) * G.effectiveResistance 1 a b := mul_nonneg (Nat.cast_nonneg d) hReff_nn
    linarith
  have hr_pos : 0 < r := by linarith
  have hchernoff : ∀ {s : ℝ}, 0 ≤ s → s ≤ (6 * (Re + 1))⁻¹ →
      (processMeasure G).real
          {ω | x ≤ centeredLoadVec G w t ω b - centeredLoadVec G w t ω a} ≤
        Real.exp (-s * x + 2 * r * s ^ 2) := by
    intro s hs0 hs_ub
    let θ : V → ℝ := s • unitDemand b a
    have hθ_sum : ∑ i : V, θ i = 0 := by
      simp only [θ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_unitDemand, mul_zero]
    have hθ_l1 : ∑ i : V, |θ i| ≤ (3 * (Re + 1))⁻¹ := by
      have habs : ∑ i : V, |θ i| = 2 * s := by
        simp only [θ, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs0, ← Finset.mul_sum,
          sum_abs_unitDemand hab]
        ring
      rw [habs]
      have hmul := mul_le_mul_of_nonneg_left hs_ub (by norm_num : (0 : ℝ) ≤ 2)
      refine hmul.trans_eq ?_
      field_simp [hRe1_pos.ne']
      norm_num
    have hmgf := mgf_bound hconn h2 hreg hw t hθ_sum hθ_l1
    rw [mgf_def, rQuad_smul_unitDemand hconn d hab s] at hmgf
    have hdot : ∀ ω : ℕ → G.edgeSet,
        θ ⬝ᵥ centeredLoadVec G w t ω =
          s * (centeredLoadVec G w t ω b - centeredLoadVec G w t ω a) := fun ω ↦ by
      dsimp only [θ]
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, dotProduct,
        sum_mul_unitDemand (centeredLoadVec G w t ω) b a]
    let f : (ℕ → G.edgeSet) → ℝ := fun ω ↦ Real.exp (θ ⬝ᵥ centeredLoadVec G w t ω)
    have hf_nn : 0 ≤ᵐ[processMeasure G] f := ae_of_all _ fun ω ↦ (Real.exp_pos _).le
    have hf_int : Integrable f (processMeasure G) :=
      integrable_exp_dotProduct_centeredLoadVec hconn h2 w t θ
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nn hf_int
      (Real.exp (s * x))
    have hsub : {ω | x ≤ centeredLoadVec G w t ω b - centeredLoadVec G w t ω a} ⊆
        {ω | Real.exp (s * x) ≤ f ω} := fun ω (hω : x ≤ _) ↦ by
      change Real.exp (s * x) ≤ Real.exp (θ ⬝ᵥ centeredLoadVec G w t ω)
      rw [hdot ω]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs0)
    have hmeas_le : (processMeasure G).real
          {ω | x ≤ centeredLoadVec G w t ω b - centeredLoadVec G w t ω a} ≤
        (processMeasure G).real {ω | Real.exp (s * x) ≤ f ω} :=
      MeasureTheory.measureReal_mono hsub
    have hprod : Real.exp (s * x) * (processMeasure G).real
          {ω | x ≤ centeredLoadVec G w t ω b - centeredLoadVec G w t ω a} ≤
        Real.exp (2 * r * s ^ 2) := by
      calc Real.exp (s * x) * (processMeasure G).real
            {ω | x ≤ centeredLoadVec G w t ω b - centeredLoadVec G w t ω a}
          ≤ Real.exp (s * x) * (processMeasure G).real {ω | Real.exp (s * x) ≤ f ω} :=
            mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le
        _ ≤ ∫ ω, f ω ∂processMeasure G := by
            simpa only [MeasureTheory.measureReal_def] using hmarkov
        _ ≤ Real.exp (2 * r * s ^ 2) := hmgf
    have hexp_pos : 0 < Real.exp (s * x) := Real.exp_pos _
    have hdiv := (le_div_iff₀' hexp_pos).mpr hprod
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  by_cases hcase : x ≤ 2 * r / (3 * (Re + 1))
  · let s : ℝ := x / (4 * r)
    have hs0 : 0 ≤ s := div_nonneg hx (by positivity)
    have hs_ub : s ≤ (6 * (Re + 1))⁻¹ := by
      dsimp only [s]
      have hcalc : (2 * r / (3 * (Re + 1))) / (4 * r) = (6 * (Re + 1))⁻¹ := by
        field_simp [hr_pos.ne', hRe1_pos.ne']
        norm_num
      exact (div_le_div_of_nonneg_right hcase (by positivity)).trans_eq hcalc
    have hch := hchernoff hs0 hs_ub
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hquad : -s * x + 2 * r * s ^ 2 = -(1 / 8 : ℝ) * (x ^ 2 / r) := by
      dsimp only [s]
      field_simp [hr_pos.ne']
      ring
    rw [hquad]
    have hx2_nn : 0 ≤ x ^ 2 / r := div_nonneg (sq_nonneg x) hr_pos.le
    have h12 : -(1 / 8 : ℝ) * (x ^ 2 / r) ≤ -(1 / 12 : ℝ) * (x ^ 2 / r) := by
      nlinarith
    have hmin : min (x ^ 2 / r) (x / (Re + 1)) ≤ x ^ 2 / r := min_le_left _ _
    linarith
  · have hgt : 2 * r / (3 * (Re + 1)) < x := lt_of_not_ge hcase
    let s : ℝ := (6 * (Re + 1))⁻¹
    have hs0 : 0 ≤ s := by positivity
    have hch := hchernoff hs0 le_rfl
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hquad_lt : -s * x + 2 * r * s ^ 2 < -(1 / 12 : ℝ) * (x / (Re + 1)) := by
      have h2r : 2 * r < x * (3 * (Re + 1)) := (div_lt_iff₀ (by positivity)).mp hgt
      have hden_pos : 0 < 36 * (Re + 1) ^ 2 := by positivity
      have hterm : r / (18 * (Re + 1) ^ 2) < x / (12 * (Re + 1)) := by
        have hnum : 2 * r < 3 * (Re + 1) * x := by linarith
        have hdiv : 2 * r / (36 * (Re + 1) ^ 2) < 3 * (Re + 1) * x / (36 * (Re + 1) ^ 2) :=
          div_lt_div_of_pos_right hnum hden_pos
        have hl : 2 * r / (36 * (Re + 1) ^ 2) = r / (18 * (Re + 1) ^ 2) := by
          field_simp [hRe1_pos.ne']
          norm_num
        have hr_eq : 3 * (Re + 1) * x / (36 * (Re + 1) ^ 2) = x / (12 * (Re + 1)) := by
          field_simp [hRe1_pos.ne']
          ring
        linarith
      have heq : -s * x + 2 * r * s ^ 2 = -x / (6 * (Re + 1)) + r / (18 * (Re + 1) ^ 2) := by
        dsimp only [s]
        field_simp [hRe1_pos.ne']
        ring
      have heq2 : -(1 / 12 : ℝ) * (x / (Re + 1)) = -x / (6 * (Re + 1)) + x / (12 * (Re + 1)) := by
        field_simp [hRe1_pos.ne']
        ring
      linarith
    have hmin : min (x ^ 2 / r) (x / (Re + 1)) ≤ x / (Re + 1) := min_le_right _ _
    linarith

/-- Explicit pairwise sub-Gaussian / sub-exponential tail bound with constant `c = 1 / 12`. -/
theorem pairwise_tail_bound_one_twelfth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1)
    (t : ℕ) (u v : V) {x : ℝ} (hx : 0 ≤ x) :
    (processMeasure G).real
        {ω | x ≤ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω u|} ≤
      2 * Real.exp (-(1 / 12 : ℝ) * min
        (x ^ 2 / ((d : ℝ) * G.effectiveResistance 1 u v + reParam G d + 2))
        (x / (reParam G d + 1))) := by
  by_cases h2 : 2 ≤ Fintype.card V
  · have hProb : IsProbabilityMeasure (processMeasure G) :=
      isProbabilityMeasure_processMeasure hconn h2
    by_cases huv : u = v
    · subst huv
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · have hle1 : (processMeasure G).real
            {ω | (0 : ℝ) ≤ |centeredLoadVec G w t ω u - centeredLoadVec G w t ω u|} ≤ 1 := by
          simp
        have hrhs : 2 * Real.exp (-(1 / 12 : ℝ) * min
            ((0 : ℝ) ^ 2 / ((d : ℝ) * G.effectiveResistance 1 u u + reParam G d + 2))
            ((0 : ℝ) / (reParam G d + 1))) = 2 := by
          simp
        linarith
      · have hempty :
            {ω : ℕ → G.edgeSet |
              x ≤ |centeredLoadVec G w t ω u - centeredLoadVec G w t ω u|} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_empty_iff_false, iff_false,
            not_le]
          exact hx_pos
        rw [hempty, MeasureTheory.measureReal_empty]
        positivity
    · have hsub : {ω | x ≤ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω u|} ⊆
          {ω | x ≤ centeredLoadVec G w t ω v - centeredLoadVec G w t ω u} ∪
            {ω | x ≤ centeredLoadVec G w t ω u - centeredLoadVec G w t ω v} := by
        intro ω (hω : x ≤ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω u|)
        rcases abs_cases (centeredLoadVec G w t ω v - centeredLoadVec G w t ω u) with
          ⟨habs, _⟩ | ⟨habs, _⟩
        · exact Or.inl (by change x ≤ _; linarith)
        · exact Or.inr (by change x ≤ _; linarith)
      have h1 := one_sided_tail_bound hconn h2 hreg hw t huv hx
      have h2_tail := one_sided_tail_bound hconn h2 hreg hw t (Ne.symm huv) hx
      rw [SimpleGraph.effectiveResistance_def, ResistorNetwork.effectiveResistance_symm,
        ← SimpleGraph.effectiveResistance_def] at h2_tail
      have hunion := (MeasureTheory.measureReal_mono (μ := processMeasure G) hsub
        (MeasureTheory.measure_ne_top _ _)).trans (MeasureTheory.measureReal_union_le _ _)
      linarith
  · have hE : IsEmpty (ℕ → G.edgeSet) := isEmpty_edgeSeq_of_not_two_le G h2
    have hempty :
        {ω : ℕ → G.edgeSet |
          x ≤ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω u|} = ∅ :=
      Set.eq_empty_of_isEmpty _
    rw [hempty, MeasureTheory.measureReal_empty]
    positivity

/-- Pairwise tail bound: there exists a universal constant `c > 0` such that for every finite
connected `d`-regular graph, deterministic arrivals `0 ≤ w s ≤ 1`, time `t`, vertices `u, v`,
and `x ≥ 0`,
`P(|X_v(t) - X_u(t)| ≥ x) ≤ 2 exp(-c * min(x^2 / (d R_eff(u, v) + Re_G + 2), x / (Re_G + 1)))`. -/
theorem pairwise_tail_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {d : ℕ}, G.Connected → G.IsRegularOfDegree d →
        ∀ {w : ℕ → ℝ}, (∀ s, 0 ≤ w s ∧ w s ≤ 1) →
        ∀ (t : ℕ) (u v : V) {x : ℝ}, 0 ≤ x →
          (processMeasure G).real
              {ω | x ≤ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω u|} ≤
            2 * Real.exp (-c * min
              (x ^ 2 / ((d : ℝ) * G.effectiveResistance 1 u v + reParam G d + 2))
              (x / (reParam G d + 1))) :=
  ⟨1 / 12, by norm_num, fun hconn hreg _ hw t u v _ hx ↦
    pairwise_tail_bound_one_twelfth hconn hreg hw t u v hx⟩

end PairwiseTail

/-! ### 3. Expected Gap Upper Bound via Mixed-Tail Generic Chaining -/

section ExpectedGap

private lemma isPseudoQuasiMetric_discrete (V : Type*) [DecidableEq V] :
    ProbabilityTheory.IsPseudoQuasiMetric (fun u v : V ↦ if u = v then (0 : ℝ) else 1) 1 := by
  refine ⟨le_rfl, fun x y ↦ by split_ifs <;> norm_num, fun x ↦ by simp,
    fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm], fun x y z ↦ ?_⟩
  rw [one_mul]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hxz, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy
      simp [hxz]
    · simp only [hxy, ↓reduceIte]
      split_ifs <;> norm_num

private lemma gammaAlpha_const_mul_eq {X : Type*} (d : X → X → ℝ) (α : ℝ) (T : Set X)
    {c : ℝ} (hc : 0 ≤ c) :
    ProbabilityTheory.gammaAlpha (fun x y ↦ c * d x y) α T =
      c * ProbabilityTheory.gammaAlpha d α T := by
  rw [ProbabilityTheory.gammaAlpha_def, ProbabilityTheory.ennrealGammaAlpha_const_mul d α T hc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← ProbabilityTheory.gammaAlpha_def]

private lemma sqrt_add_two_mul_sqrt_log_le {Re L : ℝ} (hRe : 0 ≤ Re) (hL : 1 / 2 ≤ L) :
    Real.sqrt (Re + 2) * Real.sqrt L ≤ 2 * (Re + 1) * L := by
  have hL_nn : 0 ≤ L := by linarith
  have hRe_sq : Re + 2 ≤ 2 * (Re + 1) ^ 2 := by nlinarith
  have hL_ge : 1 ≤ 2 * L := by linarith
  have hprod : (Re + 2) * L ≤ (2 * (Re + 1) * L) ^ 2 := by
    calc (Re + 2) * L
        ≤ (2 * (Re + 1) ^ 2) * (2 * L * L) :=
          mul_le_mul hRe_sq (by nlinarith) hL_nn (by positivity)
      _ = (2 * (Re + 1) * L) ^ 2 := by ring
  rw [← Real.sqrt_mul (by linarith)]
  exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))

private lemma expected_gap_bound_explicit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) (t : ℕ) :
    (∫ ω, gap G w t ω ∂processMeasure G ≤
      884736 * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
        (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ)))) ∧
    (∫ ω, gap G w t ω ∂processMeasure G ≤
      7077888 * (Real.sqrt ((d : ℝ) * rMax G * Real.log (2 * (Fintype.card V : ℝ))) +
        (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ)))) := by
  have hRe_nn : 0 ≤ reParam G d := reParam_nonneg G d
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard_ge : (2 : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_pos
    linarith
  have hlog_ge : 1 / 2 ≤ Real.log (2 * (Fintype.card V : ℝ)) := by
    have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans (Real.log_le_log (by norm_num) hcard_ge)
  have hlog_nn : 0 ≤ Real.log (2 * (Fintype.card V : ℝ)) := by linarith
  have hgamma2_nn : 0 ≤ ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) :=
    ProbabilityTheory.gamma2_nonneg _ _
  by_cases h2 : 2 ≤ Fintype.card V
  · have hProb : IsProbabilityMeasure (processMeasure G) :=
      isProbabilityMeasure_processMeasure hconn h2
    let Re : ℝ := reParam G d
    let disc : V → V → ℝ := fun u v ↦ if u = v then 0 else 1
    let r₂ : V → V → ℝ := fun u v ↦ 4 * (resistanceMetric G d u v + Real.sqrt (Re + 2) * disc u v)
    let r₁ : V → V → ℝ := fun u v ↦ 12 * (Re + 1) * disc u v
    have hdisc_pqm : ProbabilityTheory.IsPseudoQuasiMetric disc 1 :=
      isPseudoQuasiMetric_discrete V
    have hr₁ : ProbabilityTheory.IsPseudoQuasiMetric r₁ 1 :=
      ProbabilityTheory.isPseudoQuasiMetric_const_mul hdisc_pqm (by linarith)
    have hr₂ : ProbabilityTheory.IsPseudoQuasiMetric r₂ 1 := by
      have hsum := ProbabilityTheory.isPseudoQuasiMetric_add
        (isPseudoQuasiMetric_resistanceMetric hconn d)
        (ProbabilityTheory.isPseudoQuasiMetric_const_mul hdisc_pqm (Real.sqrt_nonneg (Re + 2)))
      rw [max_self] at hsum
      exact ProbabilityTheory.isPseudoQuasiMetric_const_mul hsum (by norm_num)
    have htail : ∀ u v : V, u ≠ v → ∀ z : ℝ, 0 ≤ z →
        (processMeasure G).real
            {ω | Real.sqrt z * r₂ u v + z * r₁ u v ≤
              |centeredLoadVec G w t ω v - centeredLoadVec G w t ω u|} ≤
          2 * Real.exp (-z) := by
      intro u v huv z hz
      let x : ℝ := Real.sqrt z * r₂ u v + z * r₁ u v
      have hx_nn : 0 ≤ x :=
        add_nonneg (mul_nonneg (Real.sqrt_nonneg z) (hr₂.nonneg u v))
          (mul_nonneg hz (hr₁.nonneg u v))
      have hpw := pairwise_tail_bound_one_twelfth hconn hreg hw t u v hx_nn
      refine hpw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      let r : ℝ := (d : ℝ) * G.effectiveResistance 1 u v + Re + 2
      have hReff_nn : 0 ≤ G.effectiveResistance 1 u v :=
        ResistorNetwork.effectiveResistance_nonneg _ u v
      have hdR_nn : 0 ≤ (d : ℝ) * G.effectiveResistance 1 u v :=
        mul_nonneg (Nat.cast_nonneg d) hReff_nn
      have hr_pos : 0 < r := by dsimp only [r, Re]; linarith
      have hr1_eq : r₁ u v = 12 * (Re + 1) := by simp [r₁, disc, huv]
      have hr2_eq : r₂ u v = 4 * (resistanceMetric G d u v + Real.sqrt (Re + 2)) := by
        simp [r₂, disc, huv, Re]
      have h1_le : 12 * z ≤ x / (Re + 1) := by
        have hle : z * (12 * (Re + 1)) ≤ x := by
          have : 0 ≤ Real.sqrt z * r₂ u v := mul_nonneg (Real.sqrt_nonneg z) (hr₂.nonneg u v)
          dsimp only [x]
          rw [hr1_eq]
          linarith
        exact (le_div_iff₀ (by linarith : 0 < Re + 1)).mpr (by linarith)
      have h2_le : 12 * z ≤ x ^ 2 / r := by
        have hr2_sq : 16 * r ≤ r₂ u v ^ 2 := by
          rw [hr2_eq, resistanceMetric_def]
          have hsq : r ≤ (Real.sqrt ((d : ℝ) * G.effectiveResistance 1 u v) +
              Real.sqrt (Re + 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hdR_nn, Real.sq_sqrt (by linarith : 0 ≤ Re + 2)]
            have hcross : 0 ≤ 2 * Real.sqrt ((d : ℝ) * G.effectiveResistance 1 u v) *
                Real.sqrt (Re + 2) := by positivity
            dsimp only [r]
            linarith
          nlinarith
        have hx_ge : Real.sqrt z * r₂ u v ≤ x := by
          have : 0 ≤ z * r₁ u v := mul_nonneg hz (hr₁.nonneg u v)
          dsimp only [x]
          linarith
        have hx_sq : z * r₂ u v ^ 2 ≤ x ^ 2 := by
          have hnn1 : 0 ≤ Real.sqrt z * r₂ u v := mul_nonneg (Real.sqrt_nonneg z) (hr₂.nonneg u v)
          have hsq1 : (Real.sqrt z * r₂ u v) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hnn1 hx_ge 2
          rwa [mul_pow, Real.sq_sqrt hz] at hsq1
        have h12r : 12 * z * r ≤ x ^ 2 := by nlinarith
        exact (le_div_iff₀ hr_pos).mpr h12r
      have hmin : 12 * z ≤ min (x ^ 2 / r) (x / (Re + 1)) := le_min h2_le h1_le
      change -(1 / 12 : ℝ) * min (x ^ 2 / r) (x / (Re + 1)) ≤ -z
      linarith
    obtain ⟨o⟩ := ‹Nonempty V›
    have hY_meas : ∀ v : V, Measurable (fun ω ↦ centeredLoadVec G w t ω v) :=
      fun v ↦ measurable_centeredLoadVec_apply G w t v
    have hsup_int : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun v ↦ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω o|))
        (processMeasure G) :=
      mixed_generic_chaining_integrable o hr₁ hr₂ hY_meas htail
    have hgap_int : Integrable (gap G w t) (processMeasure G) := integrable_gap hconn h2 w t
    have hchain := mixed_generic_chaining o hr₁ hr₂ hY_meas htail
    have hgap_le_int : ∫ ω, gap G w t ω ∂processMeasure G ≤
        2 * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun v ↦ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω o|) ∂processMeasure G := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono hgap_int (hsup_int.const_mul 2)
        (fun ω ↦ gap_le_two_mul_sup_abs_sub G w t ω o)
    have hncard : (Set.univ : Set V).ncard = Fintype.card V := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have hg2_est : ProbabilityTheory.gamma2 Set.univ r₂ ≤
        12 * ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
          192 * (Re + 1) * Real.log (2 * (Fintype.card V : ℝ)) := by
      have hmul4 : ProbabilityTheory.gamma2 Set.univ r₂ =
          4 * ProbabilityTheory.gamma2 Set.univ
            (fun u v ↦ resistanceMetric G d u v + Real.sqrt (Re + 2) * disc u v) :=
        ProbabilityTheory.gamma2_const_mul Set.univ _ (by norm_num)
      rw [hmul4, ← ProbabilityTheory.gammaAlpha_two_eq_gamma2]
      have hadd := ProbabilityTheory.gammaAlpha_add_le
        (d₁ := resistanceMetric G d) (d₂ := fun u v ↦ Real.sqrt (Re + 2) * disc u v)
        (by norm_num : (0 : ℝ) < 2) (Set.finite_univ : (Set.univ : Set V).Finite)
        (fun x _ ↦ (resistanceMetric_self G d x).le)
        (fun x _ ↦ by simp [disc])
      have hconst : 1 + (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 3 := by
        rw [← Real.sqrt_eq_rpow]
        have hsqrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hsum_nn : 0 ≤ ProbabilityTheory.gammaAlpha (resistanceMetric G d) 2 Set.univ +
          ProbabilityTheory.gammaAlpha (fun u v ↦ Real.sqrt (Re + 2) * disc u v) 2 Set.univ :=
        add_nonneg (ProbabilityTheory.gammaAlpha_nonneg _ _ _)
          (ProbabilityTheory.gammaAlpha_nonneg _ _ _)
      have hdisc2 : ProbabilityTheory.gammaAlpha (fun u v ↦ Real.sqrt (Re + 2) * disc u v) 2
            Set.univ ≤
          16 * (Re + 1) * Real.log (2 * (Fintype.card V : ℝ)) := by
        rw [gammaAlpha_const_mul_eq disc 2 Set.univ (Real.sqrt_nonneg (Re + 2))]
        have hle := (ProbabilityTheory.gammaAlpha_discrete_two_le
          (Set.finite_univ : (Set.univ : Set V).Finite)).trans_eq (by rw [hncard])
        have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (Re + 2))
        have hsqrt_bd := sqrt_add_two_mul_sqrt_log_le hRe_nn hlog_ge
        nlinarith
      rw [ProbabilityTheory.gammaAlpha_two_eq_gamma2] at hadd hsum_nn
      have hadd3 : ProbabilityTheory.gammaAlpha
            (fun u v ↦ resistanceMetric G d u v + Real.sqrt (Re + 2) * disc u v) 2 Set.univ ≤
          3 * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
            ProbabilityTheory.gammaAlpha (fun u v ↦ Real.sqrt (Re + 2) * disc u v) 2 Set.univ) :=
        hadd.trans (mul_le_mul_of_nonneg_right hconst hsum_nn)
      linarith
    have hg1_est : ProbabilityTheory.gammaAlpha r₁ 1 Set.univ ≤
        96 * (Re + 1) * Real.log (2 * (Fintype.card V : ℝ)) := by
      rw [show r₁ = fun u v ↦ (12 * (Re + 1)) * disc u v from rfl,
        gammaAlpha_const_mul_eq disc 1 Set.univ (by linarith)]
      have hle := (ProbabilityTheory.gammaAlpha_discrete_one_le
        (Set.finite_univ : (Set.univ : Set V).Finite)).trans_eq (by rw [hncard])
      have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 12 * (Re + 1))
      linarith
    have hfirst : ∫ ω, gap G w t ω ∂processMeasure G ≤
        884736 * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
          (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ))) := by
      have hsum_est : ProbabilityTheory.gamma2 Set.univ r₂ + ProbabilityTheory.gammaAlpha r₁ 1
            Set.univ ≤
          288 * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
            (Re + 1) * Real.log (2 * (Fintype.card V : ℝ))) := by
        linarith
      linarith
    have hdiam_est : ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) ≤
        8 * Real.sqrt ((d : ℝ) * rMax G * Real.log (2 * (Fintype.card V : ℝ))) := by
      rw [← ProbabilityTheory.gammaAlpha_two_eq_gamma2]
      have hcard_bd := (ProbabilityTheory.gammaAlpha_le_mul_sqrt_log_card
        (Set.finite_univ : (Set.univ : Set V).Finite)
        (fun x _ ↦ (resistanceMetric_self G d x).le)).trans_eq (by rw [hncard])
      rw [quasiDiam_resistanceMetric_univ hconn d] at hcard_bd
      refine hcard_bd.trans_eq ?_
      rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) (rMax_nonneg G))]
    have hsecond : ∫ ω, gap G w t ω ∂processMeasure G ≤
        7077888 * (Real.sqrt ((d : ℝ) * rMax G * Real.log (2 * (Fintype.card V : ℝ))) +
          (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ))) := by
      have hre_log_nn : 0 ≤ (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ)) :=
        mul_nonneg (by linarith) hlog_nn
      linarith
    exact ⟨hfirst, hsecond⟩
  · have hE : IsEmpty (ℕ → G.edgeSet) := isEmpty_edgeSeq_of_not_two_le G h2
    have hint0 : ∫ ω, gap G w t ω ∂processMeasure G = 0 :=
      MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ (hE.false ω).elim)
    rw [hint0]
    refine ⟨mul_nonneg (by norm_num) (add_nonneg hgamma2_nn (mul_nonneg (by linarith) hlog_nn)),
      mul_nonneg (by norm_num)
        (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) hlog_nn))⟩

/-- General expected gap upper bound: there exists a universal constant `C > 0` such that for
every finite connected `d`-regular graph `G`, every deterministic arrival sequence `0 ≤ w s ≤ 1`,
and every `t : ℕ`,
`E[Gap(t)] ≤ C * (γ₂(V, ρ) + (Re_G + 1) * log(2n))` and
`E[Gap(t)] ≤ C * (√(d * R_max(G) * log(2n)) + (Re_G + 1) * log(2n))`. -/
theorem expected_gap_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ},
        G.Connected → G.IsRegularOfDegree d →
        ∀ {w : ℕ → ℝ}, (∀ s, 0 ≤ w s ∧ w s ≤ 1) →
        ∀ t : ℕ,
          (∫ ω, gap G w t ω ∂processMeasure G ≤
            C * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
              (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ)))) ∧
          (∫ ω, gap G w t ω ∂processMeasure G ≤
            C * (Real.sqrt ((d : ℝ) * rMax G * Real.log (2 * (Fintype.card V : ℝ))) +
              (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ)))) :=
  ⟨7077888, by norm_num, fun {V} _ _ _ {G} _ {d} hconn hreg {w} hw t ↦ by
    have h := expected_gap_bound_explicit hconn hreg hw t
    have hRe_nn : 0 ≤ reParam G d := reParam_nonneg G d
    have hcard_ge : (1 : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
      have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * (Fintype.card V : ℝ)) := Real.log_nonneg hcard_ge
    have hterm_nn : 0 ≤ ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
        (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ)) :=
      add_nonneg (ProbabilityTheory.gamma2_nonneg _ _) (mul_nonneg (by linarith) hlog_nn)
    exact ⟨h.1.trans (by linarith), h.2⟩⟩

/-- Uniform time-boundedness of `t ↦ E[Gap(t)]` for `0 ≤ w s ≤ 1`. -/
theorem bddAbove_expected_gap {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) :
    BddAbove (Set.range fun t ↦ ∫ ω, gap G w t ω ∂processMeasure G) := by
  obtain ⟨C, -, hC⟩ := expected_gap_bound
  refine ⟨C * (ProbabilityTheory.gamma2 Set.univ (resistanceMetric G d) +
    (reParam G d + 1) * Real.log (2 * (Fintype.card V : ℝ))), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (hC hconn hreg hw t).1

end ExpectedGap

end Papers.arxiv_2607_00966

end
