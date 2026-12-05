module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Papers.arxiv_2607_07572.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_07572.Hanneke
import Papers.arxiv_2607_07572.LowerBounds
import Papers.arxiv_2607_07572.TheoremLowerBound
import Papers.arxiv_2607_07572.UnambiguousDiscrimination

/-!
# Quantum Sample-Complexity Upper Bound for Linearly Independent States (Theorem 2)

This module formalizes Section 4 (`main.tex:385-410`) and Appendix E (`main.tex:955-1007`) of
`arXiv:2607.07572`, combining optimal unambiguous state discrimination (Lemma 1 in
`UnambiguousDiscrimination`) with Hanneke's optimal classical PAC learner (`Hanneke`) to prove
Theorem 2 and the `Λ_C(3 ε) = Ω(ε λ_min(G))` consequence.

## Main definitions

* `upperBoundC`: universal numerical constant in Theorem 2 (`4 * hannekeC + 40`).

## Main results

* `proposition_sufficient`: **Theorem 2** (`main.tex:390-402`), proving quantum PAC-learnability
  and the sample-complexity upper bound `t_{Q, C}(ε, δ) ≤ c_U * (d + ln(1 / δ)) / (ε λ_min(G))`
  for any concept class on linearly independent unit states.
* `lambda_ge_eps_mul_minEigenvalue`: **Eq. (404)** consequence `Λ_C(3 ε) = Ω(ε λ_min(G))`.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Multiplicative Bernoulli Chernoff lower tail -/

/-- Multiplicative Chernoff bound for `n` i.i.d. `Bernoulli(p)` trials (`0 ≤ p ≤ 1`):
`P(#successes ≤ n * p / 2) ≤ exp(-n * p / 8)`. -/
private theorem bernoulli_lower_tail_half (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ s : Fin n → Bool,
      if (∑ j : Fin n, if s j then (1 : ℝ) else 0) ≤ (n : ℝ) * p / 2
      then ∏ j : Fin n, (if s j then p else 1 - p) else 0) ≤
    Real.exp (-((n : ℝ) * p) / 8) := by
  have hexp_half : Real.exp (-1 / 2 : ℝ) ≤ 5 / 8 := by
    have h1 : (8 / 5 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have hsq : ((8 / 5 : ℝ)) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
        linarith [Real.exp_one_gt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
      (by norm_num)]
    linarith
  have hmgf_one : (1 - p) + p * Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-3 / 8 * p) := by
    have h1 : (1 - p) + p * Real.exp (-1 / 2 : ℝ) ≤ 1 - 3 / 8 * p := by nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (-3 / 8 * p)])
  have hmarkov : ∀ s : Fin n → Bool,
      (if (∑ j : Fin n, if s j then (1 : ℝ) else 0) ≤ (n : ℝ) * p / 2
        then ∏ j : Fin n, (if s j then p else 1 - p) else 0) ≤
      Real.exp ((n : ℝ) * p / 4) *
        ∏ j : Fin n,
          ((if s j then p else 1 - p) * Real.exp (-(1 / 2) * if s j then 1 else 0)) := by
    intro s
    have hprod_nn : 0 ≤ ∏ j : Fin n, (if s j then p else 1 - p) :=
      Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
    have hexp_prod : ∏ j : Fin n, ((if s j then p else 1 - p) *
        Real.exp (-(1 / 2) * if s j then 1 else 0)) =
        (∏ j : Fin n, (if s j then p else 1 - p)) *
        Real.exp (-(1 / 2) * ∑ j : Fin n, if s j then (1 : ℝ) else 0) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    rw [hexp_prod, ← mul_assoc, mul_comm (Real.exp ((n : ℝ) * p / 4)), mul_assoc,
      ← Real.exp_add]
    split_ifs with hle
    · refine le_mul_of_one_le_right hprod_nn ?_
      exact Real.one_le_exp (by linarith)
    · exact mul_nonneg hprod_nn (Real.exp_pos _).le
  calc
    (∑ s : Fin n → Bool,
        if (∑ j : Fin n, if s j then (1 : ℝ) else 0) ≤ (n : ℝ) * p / 2
        then ∏ j : Fin n, (if s j then p else 1 - p) else 0)
      ≤ ∑ s : Fin n → Bool, Real.exp ((n : ℝ) * p / 4) *
          ∏ j : Fin n, ((if s j then p else 1 - p) *
            Real.exp (-(1 / 2) * if s j then 1 else 0)) :=
        Finset.sum_le_sum fun s _ => hmarkov s
    _ = Real.exp ((n : ℝ) * p / 4) *
          ∏ _ : Fin n, ∑ b : Bool,
            ((if b then p else 1 - p) * Real.exp (-(1 / 2) * if b then 1 else 0)) := by
        rw [← Finset.mul_sum, (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
          (if b then p else 1 - p) * Real.exp (-(1 / 2) * if b then 1 else 0))).symm]
    _ = Real.exp ((n : ℝ) * p / 4) * ((1 - p) + p * Real.exp (-1 / 2 : ℝ)) ^ n := by
        congr 1
        simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
          Real.exp_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring_nf
    _ ≤ Real.exp ((n : ℝ) * p / 4) * (Real.exp (-3 / 8 * p)) ^ n := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hmgf_one n) (Real.exp_pos _).le
        have : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
        nlinarith
    _ = Real.exp (-((n : ℝ) * p) / 8) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring

/-! ### Theorem 2 (`proposition_sufficient`, `main.tex:390-402`, Appendix E) -/

/-- Universal constant `c_U = 4 * hannekeC + 40` for Theorem 2 (`main.tex:394`). -/
def upperBoundC : ℝ := 4 * hannekeC + 40

/-- Extract the first `tH` conclusive pairs from `ω : Fin tQ → Option (Fin N) × Bool`. -/
private noncomputable def extractConclusive {N tQ : ℕ} [NeZero N] (tH : ℕ)
    (ω : Fin tQ → Option (Fin N) × Bool) : Fin tH → Fin N × Bool :=
  fun k =>
    let I : Finset (Fin tQ) := Finset.univ.filter fun j => (ω j).1.isSome
    if h : tH ≤ I.card then
      let j : Fin tQ := I.orderEmbOfFin rfl ⟨k.1, lt_of_lt_of_le k.2 h⟩
      ((ω j).1.get (by
        have hj : j ∈ I := Finset.orderEmbOfFin_mem I rfl ⟨k.1, lt_of_lt_of_le k.2 h⟩
        exact (Finset.mem_filter.mp hj).2), (ω j).2)
    else (0, false)

/-- **Theorem 2 (`proposition_sufficient`, `main.tex:390-402`, Appendix E)**:
let `ψ : Fin N → EuclideanSpace ℂ ι` (`N ≥ 1`) be linearly independent unit quantum states and
`X = Set.range ψ`. Then every concept class `C : ConceptClass X Bool` is quantum PAC-learnable,
has finite VC-dimension (`evcDim C ≤ N`), and for all `0 < ε` and `0 < δ ≤ 1`,
`t_{Q, C}(ε, δ) ≤ upperBoundC * (evcDim C + ln(1 / δ)) / (ε * λ_min(G))`. -/
theorem proposition_sufficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] {ψ : Fin N → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) (hli : LinearIndependent ℂ ψ)
    (C : ConceptClass (Set.range ψ) Bool) :
    let X : Set (EuclideanSpace ℂ ι) := Set.range ψ
    let hX : ∀ x ∈ X, ‖x‖ = 1 := by rintro _ ⟨i, rfl⟩; exact hψ i
    let hG := (stateGramMatrix_posSemidef ψ).isHermitian
    IsQuantumPACLearnable hX C ∧
    HasFiniteVCDim C ∧
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 →
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) ≤
        ENNReal.ofReal upperBoundC *
          (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
            (ENNReal.ofReal ε * ENNReal.ofReal (minEigenvalue hG))) := by
  classical
  intro X hX hG
  have hψ_inj : Function.Injective ψ := hli.injective
  let eX : Fin N ≃ X := Equiv.ofBijective (fun i => ⟨ψ i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => hψ_inj (congrArg Subtype.val h), fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  have hlam_pos : 0 < minEigenvalue hG := minEigenvalue_pos_of_linearIndependent hli
  have hlam_le1 : minEigenvalue hG ≤ 1 := minEigenvalue_le_one_of_unit hψ
  -- Finite VC-dimension `evcDim C = d ≤ N`.
  have hX_fin : Fintype X := Fintype.ofEquiv (Fin N) eX
  have hevc_le : evcDim C ≤ (N : ℕ∞) := by
    refine evcDim_le_iff.mpr fun W _ => ?_
    have hcard : W.card ≤ N := by
      calc
        W.card ≤ Fintype.card X := Finset.card_le_univ W
        _ = N := by rw [← Fintype.card_of_bijective eX.bijective, Fintype.card_fin]
    exact Nat.cast_le.mpr hcard
  have hfin : HasFiniteVCDim C := by
    by_contra hnot
    have htop := evcDim_eq_top_iff.mpr hnot
    rw [htop] at hevc_le
    exact (ENat.natCast_ne_top N) (top_unique hevc_le)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, evcDim C = d :=
    (ENat.ne_top_iff_exists.mp (by intro h; exact (evcDim_eq_top_iff.mp h) hfin)).imp
      fun _ h => h.symm
  -- Core sample-complexity bound for every `0 < ε` and `0 < δ ≤ 1`.
  have hbound : ∀ ε δ : ℝ, 0 < ε → 0 < δ → δ ≤ 1 →
      ∃ t : ℕ, IsQuantumPACLearnerFor hX t ε δ C ∧
        (t : ℝ≥0∞) ≤ ENNReal.ofReal upperBoundC *
          (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
            (ENNReal.ofReal ε * ENNReal.ofReal (minEigenvalue hG))) := by
    intro ε δ hε0 hδ0 hδ1
    -- Degenerate cases `1 ≤ ε`, `δ = 1`, or `d = 0`: `t = 0` suffices.
    have htrivial_t0 : ∀ (h0 : IsQuantumPACLearnerFor hX 0 ε δ C),
        ∃ t : ℕ, IsQuantumPACLearnerFor hX t ε δ C ∧
          (t : ℝ≥0∞) ≤ ENNReal.ofReal upperBoundC *
            (((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) /
              (ENNReal.ofReal ε * ENNReal.ofReal (minEigenvalue hG))) := fun h0 =>
      ⟨0, h0, by simp⟩
    by_cases hdeg : 1 ≤ ε ∨ δ = 1 ∨ d = 0
    · refine htrivial_t0 ?_
      rw [isQuantumPACLearnerFor_iff]
      rcases hdeg with hε1 | rfl | hd0
      · -- `1 ≤ ε`: error is always `≤ 1 ≤ ε`.
        let M0 : POVM Unit (Fin 0 → ι × Bool) :=
          { effect := fun _ => 1
            posSemidef := fun _ => Matrix.PosSemidef.one
            sum_effect := by simp }
        refine ⟨QuantumLearner.ofPOVM M0 (fun _ _ => false), fun D c _ => ?_⟩
        have hemp : {ω : Unit | ε < D.conceptDist (fun _ => false) c} = ∅ := by
          ext _; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (D.conceptDist_le_one _ _).trans hε1
        refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal M0 (fun _ _ => false)
          (isDensityMatrix_matrixTensorPower 0 (isDensityMatrix_exampleState hX D c))
          {ω : Unit | ε < D.conceptDist (fun _ => false) c})).trans ?_
        rw [hemp]; simp [hδ0.le]
      · -- `δ = 1`: probability of any event is `≤ 1 = δ`.
        let M0 : POVM Unit (Fin 0 → ι × Bool) :=
          { effect := fun _ => 1
            posSemidef := fun _ => Matrix.PosSemidef.one
            sum_effect := by simp }
        refine ⟨QuantumLearner.ofPOVM M0 (fun _ _ => false), fun D c _ => ?_⟩
        refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal M0 (fun _ _ => false)
          (isDensityMatrix_matrixTensorPower 0 (isDensityMatrix_exampleState hX D c))
          {ω : Unit | ε < D.conceptDist (fun _ => false) c})).trans ?_
        have hρ0 := isDensityMatrix_matrixTensorPower 0 (isDensityMatrix_exampleState hX D c)
        have hle : ∑ ω ∈ ({ω : Unit | ε < D.conceptDist (fun _ => false) c}).toFinite.toFinset,
            M0.densityProb (matrixTensorPower 0 (exampleState D c)) ω ≤
            ∑ ω : Unit, M0.densityProb (matrixTensorPower 0 (exampleState D c)) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun ω _ _ => M0.densityProb_nonneg hρ0.posSemidef ω
        rw [M0.sum_densityProb _, hρ0.trace_eq_one, Complex.one_re] at hle
        exact hle
      · -- `d = 0`: `C` contains at most one concept, so outputting it (if any) gives error `0`.
        let M0 : POVM Unit (Fin 0 → ι × Bool) :=
          { effect := fun _ => 1
            posSemidef := fun _ => Matrix.PosSemidef.one
            sum_effect := by simp }
        by_cases hCne : C.Nonempty
        · obtain ⟨c₀, hc₀⟩ := hCne
          have huniq : ∀ c ∈ C, c = c₀ := by
            intro c hc; funext x; by_contra hne
            have hsh : SetShatters C ({x} : Set X) := by
              intro T hT
              by_cases hxT : x ∈ T
              · cases hc1 : c x
                · have hc01 : c₀ x = true := by cases h : c₀ x <;> simp_all
                  refine ⟨c₀, hc₀, Set.ext fun y => ?_⟩
                  by_cases hyx : y = x
                  · subst hyx; simp [hc01, hxT]
                  · simp [hyx, show y ∉ T from fun h => hyx (Set.mem_singleton_iff.mp (hT h))]
                · refine ⟨c, hc, Set.ext fun y => ?_⟩
                  by_cases hyx : y = x
                  · subst hyx; simp [hc1, hxT]
                  · simp [hyx, show y ∉ T from fun h => hyx (Set.mem_singleton_iff.mp (hT h))]
              · cases hc1 : c x
                · refine ⟨c, hc, Set.ext fun y => ?_⟩
                  by_cases hyx : y = x
                  · subst hyx; simp [hc1, hxT]
                  · simp [hyx, show y ∉ T from fun h => hyx (Set.mem_singleton_iff.mp (hT h))]
                · have hc00 : c₀ x = false := by cases h : c₀ x <;> simp_all
                  refine ⟨c₀, hc₀, Set.ext fun y => ?_⟩
                  by_cases hyx : y = x
                  · subst hyx; simp [hc00, hxT]
                  · simp [hyx, show y ∉ T from fun h => hyx (Set.mem_singleton_iff.mp (hT h))]
            have h1 := SetShatters.card_le_evcDim (W := {x}) (by simpa using hsh)
            rw [hd, hd0] at h1; simp at h1
          refine ⟨QuantumLearner.ofPOVM M0 (fun _ => c₀), fun D c hc => ?_⟩
          rw [huniq c hc]
          have hemp : {ω : Unit | ε < D.conceptDist c₀ c₀} = ∅ := by
            ext _; simp [hε0.le]
          refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal M0 (fun _ => c₀)
            (isDensityMatrix_matrixTensorPower 0 (isDensityMatrix_exampleState hX D c₀))
            {ω : Unit | ε < D.conceptDist c₀ c₀})).trans ?_
          rw [hemp]; simp [hδ0.le]
        · refine ⟨QuantumLearner.ofPOVM M0 (fun _ _ => false), fun _ c hc =>
            absurd ⟨c, hc⟩ hCne⟩
    -- Main regime: `0 < ε < 1`, `0 < δ < 1`, and `1 ≤ d`.
    push Not at hdeg
    obtain ⟨hε1, hδne1, hd0⟩ := hdeg
    have hδ_lt1 : δ < 1 := lt_of_le_of_ne hδ1 hδne1
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    -- Pull `C` back to `Fin N` as `C'`.
    let C' : ConceptClass (Fin N) Bool := { fun i => c (eX i) | c ∈ C }
    have hC'_vc : ∀ W : Finset (Fin N), SetShatters C' ↑W → W.card ≤ d := by
      intro W hW
      have hshX : SetShatters C ↑(W.image eX) := by
        intro T hT
        let T' : Set (Fin N) := eX ⁻¹' T
        have hT' : T' ⊆ ↑W := by
          intro i hi
          have hmem := hT hi
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hmem
          obtain ⟨j, hjW, hj⟩ := hmem
          rwa [← eX.injective hj]
        obtain ⟨c', ⟨c, hcC, rfl⟩, hc'⟩ := hW T' hT'
        refine ⟨c, hcC, Set.ext fun x => ?_⟩
        have h1 := Set.ext_iff.mp hc' (eX.symm x)
        simp only [Set.mem_inter_iff, Equiv.apply_symm_apply, T',
          Set.mem_preimage, Finset.mem_coe] at h1 ⊢
        rw [Finset.mem_image]
        constructor
        · rintro ⟨hcx, ⟨i, hiW, rfl⟩⟩
          exact h1.mp ⟨hcx, by simpa using hiW⟩
        · intro hxT
          obtain ⟨hcx, hiW⟩ := h1.mpr hxT
          exact ⟨hcx, eX.symm x, hiW, eX.apply_symm_apply x⟩
      have hle := SetShatters.card_le_evcDim hshX
      rw [hd, Finset.card_image_of_injective W eX.injective] at hle
      exact Nat.cast_le.mp hle
    -- Sample sizes `tH` (Hanneke) and `tQ` (quantum copies).
    let lam := minEigenvalue hG
    let tH : ℕ := ⌈hannekeC * ((d : ℝ) + Real.log (2 / δ)) / ε⌉₊
    have htH_ge : hannekeC * ((d : ℝ) + Real.log (2 / δ)) / ε ≤ (tH : ℝ) := Nat.le_ceil _
    have hlog2d_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have htH_pos : 1 ≤ tH := by
      by_contra h0; have : tH = 0 := by omega
      have hpos : 0 < hannekeC * ((d : ℝ) + Real.log (2 / δ)) / ε := by
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have := hannekeC_pos; positivity
      rw [this, Nat.cast_zero] at htH_ge; linarith
    let tQ : ℕ := ⌈2 * (tH : ℝ) / lam⌉₊
    have htQ_ge : 2 * (tH : ℝ) / lam ≤ (tQ : ℝ) := Nat.le_ceil _
    have htQ_mul : 2 * (tH : ℝ) ≤ (tQ : ℝ) * lam := (div_le_iff₀ hlam_pos).mp htQ_ge
    -- Obtain optimal unambiguous POVM `M_usd` from Lemma 1.
    obtain ⟨⟨M_usd, hunamb, hsucc, hinc⟩, -⟩ := lemma_unambiguous_discrimination hψ hli
    -- Single-copy POVM `M₁ = M_usd ⊗ₖ basis(Bool)` on `Option (Fin N) × Bool`.
    let M₁ : POVM (Option (Fin N) × Bool) (ι × Bool) :=
      { effect := fun ob => M_usd.effect ob.1 ⊗ₖ pureState (ketBool ob.2)
        posSemidef := fun ob => (M_usd.posSemidef ob.1).kronecker (posSemidef_pureState _)
        sum_effect := by
          rw [Fintype.sum_prod_type]
          have hsum_b : pureState (ketBool false) + pureState (ketBool true) = 1 := by
            ext i j; cases i <;> cases j <;> simp [pureState_ketBool]
          have hinner : ∀ o : Option (Fin N),
              ∑ b : Bool, M_usd.effect o ⊗ₖ pureState (ketBool b) =
                M_usd.effect o ⊗ₖ (1 : Matrix Bool Bool ℂ) := fun o => by
            rw [Fintype.sum_bool, ← Matrix.kronecker_add, add_comm, hsum_b]
          simp_rw [hinner]
          have hsum_kron : (∑ o : Option (Fin N), M_usd.effect o ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
              (∑ o : Option (Fin N), M_usd.effect o) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
            ext ⟨i, b⟩ ⟨j, b'⟩
            simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
          rw [hsum_kron, M_usd.sum_effect, one_kronecker_one] }
    -- Product `tQ`-copy POVM `MtQ` on `Fin tQ → Option (Fin N) × Bool`.
    let MtQ : POVM (Fin tQ → Option (Fin N) × Bool) (Fin tQ → ι × Bool) :=
      { effect := fun ω u v => ∏ j : Fin tQ, M₁.effect (ω j) (u j) (v j)
        posSemidef := fun ω => by
          let F : Fin tQ → Matrix (ι × Bool) (ι × Bool) ℂ := fun j => CFC.sqrt (M₁.effect (ω j))
          have hFF : ∀ j, (F j)ᴴ * F j = M₁.effect (ω j) := fun j => by
            have hpsd := M₁.posSemidef (ω j)
            have hFh : (F j)ᴴ = F j := by
              have hpsdF := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (a := M₁.effect (ω j)))
              simpa [F] using hpsdF.isHermitian.eq
            rw [hFh]; exact CFC.sqrt_mul_sqrt_self (M₁.effect (ω j)) hpsd.nonneg
          let Gmat : Matrix (Fin tQ → ι × Bool) (Fin tQ → ι × Bool) ℂ :=
            fun u v => ∏ j : Fin tQ, F j (u j) (v j)
          have hGmat : Gmatᴴ * Gmat = fun u v => ∏ j : Fin tQ, M₁.effect (ω j) (u j) (v j) := by
            ext u v; rw [Matrix.mul_apply]
            have hterm : ∀ w, Gmatᴴ u w * Gmat w v =
                ∏ j : Fin tQ, ((F j)ᴴ (u j) (w j) * F j (w j) (v j)) := fun w => by
              rw [Matrix.conjTranspose_apply]
              dsimp only [Gmat]
              rw [star_prod, ← Finset.prod_mul_distrib]
              simp only [Matrix.conjTranspose_apply]
            simp_rw [hterm]
            rw [(Fintype.prod_sum (fun (j : Fin tQ) (x : ι × Bool) =>
              (F j)ᴴ (u j) x * F j x (v j))).symm]
            exact Finset.prod_congr rfl fun j _ => by rw [← Matrix.mul_apply, hFF j]
          rw [← hGmat]; exact posSemidef_conjTranspose_mul_self Gmat
        sum_effect := by
          ext u v
          have hsum : (∑ a : Fin tQ → Option (Fin N) × Bool,
              (fun u v => ∏ j : Fin tQ, M₁.effect (a j) (u j) (v j) :
                Matrix (Fin tQ → ι × Bool) (Fin tQ → ι × Bool) ℂ)) u v =
              ∑ a : Fin tQ → Option (Fin N) × Bool, ∏ j : Fin tQ, M₁.effect (a j) (u j) (v j) :=
            Matrix.sum_apply u v Finset.univ _
          refine hsum.trans ?_
          rw [(Fintype.prod_sum (fun (j : Fin tQ) (ob : Option (Fin N) × Bool) =>
              M₁.effect ob (u j) (v j))).symm]
          have hrow : ∀ j : Fin tQ, ∑ ob : Option (Fin N) × Bool, M₁.effect ob (u j) (v j) =
              (1 : Matrix (ι × Bool) (ι × Bool) ℂ) (u j) (v j) := fun j => by
            rw [← Matrix.sum_apply, M₁.sum_effect]
          simp_rw [hrow]
          by_cases huv : u = v
          · subst huv; simp
          · rw [Matrix.one_apply_ne huv]
            have hex : ∃ j : Fin tQ, u j ≠ v j := by
              by_contra hall; push Not at hall; exact huv (funext hall)
            obtain ⟨j, hj⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj) }
    -- Decoder: if at least `tH` conclusive samples, run `hannekeLearner C'` on the first `tH`.
    let decode : (Fin tQ → Option (Fin N) × Bool) → X → Bool := fun ω x =>
      if tH ≤ (Finset.univ.filter fun j : Fin tQ => (ω j).1.isSome).card then
        hannekeLearner C' (extractConclusive tH ω) (eX.symm x)
      else false
    refine ⟨tQ, ?_, ?_⟩
    · -- Prove `IsQuantumPACLearnerFor hX tQ ε δ C` for `QuantumLearner.ofPOVM MtQ decode`.
      rw [isQuantumPACLearnerFor_iff]
      refine ⟨QuantumLearner.ofPOVM MtQ decode, fun D c hcC => ?_⟩
      let c' : Fin N → Bool := fun i => c (eX i)
      have hc'C : c' ∈ C' := ⟨c, hcC, rfl⟩
      -- Construct the classical PMF `pD` on `Fin N` matching `D`.
      have hD_sum : ∑ i : Fin N, ENNReal.ofReal (D.prob (eX i)) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => D.prob_nonneg _)]
        have h1 : ∑ i : Fin N, D.prob (eX i) = 1 := by
          rw [← D.sum_prob_of_supp_subset (Finset.subset_univ D.supp)]
          exact eX.sum_comp (fun x : X => D.prob x)
        rw [h1, ENNReal.ofReal_one]
      let pD : PMF (Fin N) := PMF.ofFintype (fun i => ENNReal.ofReal (D.prob (eX i))) hD_sum
      have hpD_toReal : ∀ i : Fin N, (pD i).toReal = D.prob (eX i) := fun i => by
        simp [pD, ENNReal.toReal_ofReal (D.prob_nonneg _)]
      -- Compute single-copy `M₁` probabilities on `ρ := exampleState D c`.
      let ρ := exampleState D c
      have hρ : IsDensityMatrix ρ := isDensityMatrix_exampleState hX D c
      have hM1_some : ∀ (i : Fin N) (b : Bool),
          M₁.densityProb ρ (some i, b) = if b = c' i then lam * D.prob (eX i) else 0 := by
        intro i b
        change ((M_usd.effect (some i) ⊗ₖ pureState (ketBool b)) * exampleState D c).trace.re = _
        rw [exampleState_eq_sum_of_subset D (Finset.subset_univ D.supp) c, Matrix.mul_sum,
          trace_sum, Complex.re_sum, ← eX.sum_comp]
        have hterm : ∀ j : Fin N,
            ((M_usd.effect (some i) ⊗ₖ pureState (ketBool b)) *
              (D.prob (eX j) • (pureState (eX j).1 ⊗ₖ pureState (ketBool (c (eX j)))))).trace.re =
            if j = i ∧ b = c' i then lam * D.prob (eX i) else 0 := fun j => by
          rw [Matrix.mul_smul, ← mul_kronecker_mul, trace_smul, Matrix.trace_kronecker]
          have htr_b : (pureState (ketBool b) * pureState (ketBool (c (eX j)))).trace =
              if b = c' j then 1 else 0 := by
            cases b <;> cases hcj : c (eX j) <;>
              simp [c', hcj, pureState_ketBool, Matrix.trace]
          rw [htr_b]
          have hre_eq : (M_usd.effect (some i) * pureState (eX j).1).trace.re =
              if j = i then lam else 0 := by
            change M_usd.densityProb (pureState (ψ j)) (some i) = _
            by_cases hji : j = i
            · subst hji; rw [ite_eq_left rfl, hsucc j]
            · rw [ite_eq_right hji, hunamb j i hji]
          by_cases hji : j = i
          · subst hji
            by_cases hbc : b = c' j
            · rw [ite_eq_left hbc, ite_eq_left ⟨rfl, hbc⟩, mul_one, Complex.smul_re, smul_eq_mul,
                hre_eq, ite_eq_left rfl, mul_comm]
            · rw [ite_eq_right hbc, ite_eq_right (fun h => hbc h.2), mul_zero, smul_zero,
                Complex.zero_re]
          · by_cases hbc : b = c' j
            · rw [ite_eq_left hbc, ite_eq_right (fun h => hji h.1), mul_one, Complex.smul_re,
                smul_eq_mul, hre_eq, ite_eq_right hji, mul_zero]
            · rw [ite_eq_right hbc, ite_eq_right (fun h => hji h.1), mul_zero, smul_zero,
                Complex.zero_re]
        simp_rw [hterm]
        by_cases hbc : b = c' i
        · rw [ite_eq_left hbc, Finset.sum_eq_single i
            (fun j _ hji => by rw [ite_eq_right (fun h => hji h.1)])
            (fun h => absurd (Finset.mem_univ i) h), ite_eq_left ⟨rfl, hbc⟩]
        · rw [ite_eq_right hbc, Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hbc h.2)]
      have hM1_none_sum : ∑ b : Bool, M₁.densityProb ρ (none, b) = 1 - lam := by
        have hsum_all := M₁.sum_densityProb ρ
        rw [Fintype.sum_prod_type, Fintype.sum_option, hρ.trace_eq_one, Complex.one_re] at hsum_all
        have hsum_some : ∑ i : Fin N, ∑ b : Bool, M₁.densityProb ρ (some i, b) = lam := by
          have hi : ∀ i : Fin N,
              ∑ b : Bool, M₁.densityProb ρ (some i, b) = lam * D.prob (eX i) := by
            intro i; simp_rw [hM1_some i]; rw [Fintype.sum_bool]; cases c' i <;> simp
          simp_rw [hi, ← Finset.mul_sum]
          have hD1 : ∑ i : Fin N, D.prob (eX i) = 1 := by
            rw [← D.sum_prob_of_supp_subset (Finset.subset_univ D.supp)]
            exact eX.sum_comp (fun x : X => D.prob x)
          rw [hD1, mul_one]
        linarith
      -- Product probability factorization for `MtQ`.
      have hMtQ_prob : ∀ ω : Fin tQ → Option (Fin N) × Bool,
          MtQ.densityProb (matrixTensorPower tQ ρ) ω = ∏ j : Fin tQ, M₁.densityProb ρ (ω j) := by
        intro ω
        have htr : (MtQ.effect ω * matrixTensorPower tQ ρ).trace =
            ∏ j : Fin tQ, (M₁.effect (ω j) * ρ).trace := by
          rw [Matrix.trace]
          have hdiag : ∀ u : Fin tQ → ι × Bool,
              (MtQ.effect ω * matrixTensorPower tQ ρ) u u =
                ∏ j : Fin tQ, (M₁.effect (ω j) * ρ) (u j) (u j) := fun u => by
            rw [Matrix.mul_apply]
            have hterm : ∀ w, MtQ.effect ω u w * matrixTensorPower tQ ρ w u =
                ∏ j : Fin tQ, (M₁.effect (ω j) (u j) (w j) * ρ (w j) (u j)) := fun w => by
              simp only [MtQ, matrixTensorPower_apply, ← Finset.prod_mul_distrib]
            simp_rw [hterm]
            rw [(Fintype.prod_sum (fun (j : Fin tQ) (x : ι × Bool) =>
              M₁.effect (ω j) (u j) x * ρ x (u j))).symm]
            exact Finset.prod_congr rfl fun j _ => (Matrix.mul_apply ..).symm
          simp_rw [Matrix.diag_apply, hdiag]
          rw [(Fintype.prod_sum (fun (j : Fin tQ) (x : ι × Bool) =>
            (M₁.effect (ω j) * ρ) x x)).symm]
          rfl
        have hreal : ∀ j : Fin tQ,
            (M₁.effect (ω j) * ρ).trace = ((M₁.densityProb ρ (ω j) : ℝ) : ℂ) := fun j =>
          Complex.ext rfl
            (Complex.nonneg_iff.mp
              ((M₁.posSemidef (ω j)).trace_mul_nonneg hρ.posSemidef)).2.symm
        change (MtQ.effect ω * matrixTensorPower tQ ρ).trace.re = _
        rw [htr]; simp_rw [hreal]; rw [← Complex.ofReal_prod, Complex.ofReal_re]
      -- Express failure probability as a finite sum over `ω`, then condition on the mask `I`.
      refine (le_of_eq (QuantumLearner.ofPOVM_prob_toReal MtQ decode
        (isDensityMatrix_matrixTensorPower tQ hρ)
        {ω : Fin tQ → Option (Fin N) × Bool | ε < D.conceptDist (decode ω) c})).trans ?_
      have hsum_fail : ∑ ω ∈ ({ω : Fin tQ → Option (Fin N) × Bool |
          ε < D.conceptDist (decode ω) c}).toFinite.toFinset,
            MtQ.densityProb (matrixTensorPower tQ ρ) ω =
          ∑ I : Finset (Fin tQ), ∑ ω : Fin tQ → Option (Fin N) × Bool,
            if (Finset.univ.filter fun j => (ω j).1.isSome) = I ∧
               ε < D.conceptDist (decode ω) c
            then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0 := by
        have h1 : ∑ ω ∈ ({ω : Fin tQ → Option (Fin N) × Bool |
            ε < D.conceptDist (decode ω) c}).toFinite.toFinset,
              MtQ.densityProb (matrixTensorPower tQ ρ) ω =
            ∑ ω : Fin tQ → Option (Fin N) × Bool,
              if ε < D.conceptDist (decode ω) c
              then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext ω; simp) fun ω _ => hMtQ_prob ω
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (Finset.univ.filter fun j => (ω j).1.isSome)]
        · simp
        · intro I _ hIne; rw [ite_eq_right (fun h => hIne h.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_fail]
      -- Split `∑ I` into `I.card < tH` (Chernoff `≤ δ / 2`) and `tH ≤ I.card` (Hanneke `≤ δ / 2`).
      let maskWeight : Finset (Fin tQ) → ℝ := fun I =>
        lam ^ I.card * (1 - lam) ^ (tQ - I.card)
      have hmask_total : ∀ I : Finset (Fin tQ),
          (∑ ω : Fin tQ → Option (Fin N) × Bool,
            if (Finset.univ.filter fun j => (ω j).1.isSome) = I
            then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) = maskWeight I := by
        intro I
        have h1 : (∑ ω : Fin tQ → Option (Fin N) × Bool,
            if (Finset.univ.filter fun j => (ω j).1.isSome) = I
            then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) =
            ∑ ω : Fin tQ → Option (Fin N) × Bool,
              ∏ j : Fin tQ, (if (ω j).1.isSome = decide (j ∈ I)
                then M₁.densityProb ρ (ω j) else 0) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          have hiff : (Finset.univ.filter fun j => (ω j).1.isSome) = I ↔
              ∀ j : Fin tQ, (ω j).1.isSome = decide (j ∈ I) := by
            constructor
            · intro h j
              have hj := Finset.ext_iff.mp h j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              by_cases hI : j ∈ I
              · simp only [decide_eq_true hI]; exact hj.mpr hI
              · simp only [decide_eq_false hI]
                exact Bool.eq_false_iff.mpr fun h1 => hI (hj.mp h1)
            · intro h; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hj := h j
              by_cases hI : j ∈ I
              · rw [decide_eq_true hI] at hj; exact iff_of_true hj hI
              · rw [decide_eq_false hI] at hj; exact iff_of_false (by rw [hj]; decide) hI
          by_cases h : (Finset.univ.filter fun j => (ω j).1.isSome) = I
          · rw [ite_eq_left h]
            exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hiff.mp h j)).symm
          · rw [ite_eq_right h]
            have hex : ∃ j, (ω j).1.isSome ≠ decide (j ∈ I) := by
              by_contra hall; push Not at hall; exact h (hiff.mpr hall)
            obtain ⟨j, hj⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm
        rw [h1, (Fintype.prod_sum (fun (j : Fin tQ) (ob : Option (Fin N) × Bool) =>
          if ob.1.isSome = decide (j ∈ I) then M₁.densityProb ρ ob else 0)).symm]
        have hfactor : ∀ j : Fin tQ,
            (∑ ob : Option (Fin N) × Bool,
              if ob.1.isSome = decide (j ∈ I) then M₁.densityProb ρ ob else 0) =
            if j ∈ I then lam else 1 - lam := fun j => by
          rw [Fintype.sum_prod_type, Fintype.sum_option]
          by_cases hj : j ∈ I
          · rw [ite_eq_left hj]
            simp only [decide_eq_true hj, Option.isSome_none, Option.isSome_some,
              Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero, zero_add]
            have hi : ∀ i : Fin N,
                ∑ b : Bool, M₁.densityProb ρ (some i, b) = lam * D.prob (eX i) := by
              intro i; simp_rw [hM1_some i]; rw [Fintype.sum_bool]; cases c' i <;> simp
            simp_rw [hi, ← Finset.mul_sum]
            have hD1 : ∑ i : Fin N, D.prob (eX i) = 1 := by
              rw [← D.sum_prob_of_supp_subset (Finset.subset_univ D.supp)]
              exact eX.sum_comp (fun x : X => D.prob x)
            rw [hD1, mul_one]
          · rw [ite_eq_right hj]
            simp only [decide_eq_false hj, Option.isSome_none, Option.isSome_some,
              Bool.true_eq_false, ite_true, ite_false, Finset.sum_const_zero, add_zero]
            exact hM1_none_sum
        simp_rw [hfactor]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin tQ => j ∈ I)]
        have hA : (∏ j ∈ Finset.univ.filter (fun j : Fin tQ => j ∈ I),
            if j ∈ I then lam else 1 - lam) = lam ^ I.card := by
          have hfilt : Finset.univ.filter (fun j : Fin tQ => j ∈ I) = I := by ext j; simp
          rw [hfilt, Finset.prod_congr rfl fun j hj => ite_eq_left hj, Finset.prod_const]
        have hB : (∏ j ∈ Finset.univ.filter (fun j : Fin tQ => j ∉ I),
            if j ∈ I then lam else 1 - lam) = (1 - lam) ^ (tQ - I.card) := by
          have hcard : (Finset.univ.filter fun j : Fin tQ => j ∉ I).card = tQ - I.card := by
            have hsd : Finset.univ \ I = Finset.univ.filter (fun j : Fin tQ => j ∉ I) := by
              ext j; simp
            rw [← hsd, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          rw [Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_filter.mp hj).2,
            Finset.prod_const, hcard]
        rw [hA, hB]
      -- Bound part 1: `∑_{I : I.card < tH} maskWeight I ≤ δ / 2`.
      have hpart1 : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => I.card < tH),
          ∑ ω : Fin tQ → Option (Fin N) × Bool,
            if (Finset.univ.filter fun j => (ω j).1.isSome) = I ∧
               ε < D.conceptDist (decode ω) c
            then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) ≤ δ / 2 := by
        have hle1 : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => I.card < tH),
            ∑ ω : Fin tQ → Option (Fin N) × Bool,
              if (Finset.univ.filter fun j => (ω j).1.isSome) = I ∧
                 ε < D.conceptDist (decode ω) c
              then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) ≤
            ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => I.card < tH), maskWeight I := by
          refine Finset.sum_le_sum fun I _ => ?_
          rw [← hmask_total I]
          refine Finset.sum_le_sum fun ω _ => ?_
          have hnn : 0 ≤ ∏ j : Fin tQ, M₁.densityProb ρ (ω j) :=
            Finset.prod_nonneg fun j _ => M₁.densityProb_nonneg hρ.posSemidef _
          split_ifs with h1 h2 <;> try linarith
          exact absurd h1.1 h2
        refine hle1.trans ?_
        -- Convert sum over `I : Finset (Fin tQ)` to sum over `s : Fin tQ → Bool`.
        let toBool : Finset (Fin tQ) ≃ (Fin tQ → Bool) :=
          { toFun := fun I j => decide (j ∈ I)
            invFun := fun s => Finset.univ.filter fun j => s j = true
            left_inv := fun I => by ext j; simp
            right_inv := fun s => by funext j; cases hs : s j <;> simp [hs] }
        have hconv : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => I.card < tH),
            maskWeight I) ≤
            ∑ s : Fin tQ → Bool,
              if (∑ j : Fin tQ, if s j then (1 : ℝ) else 0) ≤ (tQ : ℝ) * lam / 2
              then ∏ j : Fin tQ, (if s j then lam else 1 - lam) else 0 := by
          rw [← toBool.sum_comp, Finset.sum_filter]
          have hle_pt : ∀ I : Finset (Fin tQ),
              (if I.card < tH then maskWeight I else 0) ≤
              if (∑ j : Fin tQ, if toBool I j then (1 : ℝ) else 0) ≤ (tQ : ℝ) * lam / 2
              then ∏ j : Fin tQ, (if toBool I j then lam else 1 - lam) else 0 := fun I => by
            have hprod_eq : (∏ j : Fin tQ, if toBool I j then lam else 1 - lam) = maskWeight I := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin tQ => j ∈ I)]
              have hA : (∏ j ∈ Finset.univ.filter (fun j : Fin tQ => j ∈ I),
                  if toBool I j then lam else 1 - lam) = lam ^ I.card := by
                have hf : Finset.univ.filter (fun j : Fin tQ => j ∈ I) = I := by ext j; simp
                have hrew : (∏ j ∈ I, if toBool I j then lam else 1 - lam) = ∏ _j ∈ I, lam :=
                  Finset.prod_congr rfl fun j hj => by simp [toBool, hj]
                rw [hf, hrew, Finset.prod_const]
              have hB : (∏ j ∈ Finset.univ.filter (fun j : Fin tQ => j ∉ I),
                  if toBool I j then lam else 1 - lam) = (1 - lam) ^ (tQ - I.card) := by
                have hcard : (Finset.univ.filter fun j : Fin tQ => j ∉ I).card = tQ - I.card := by
                  have hsd : Finset.univ \ I = Finset.univ.filter (fun j : Fin tQ => j ∉ I) := by
                    ext j; simp
                  rw [← hsd, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                    Fintype.card_fin]
                have hrew : (∏ j ∈ Finset.univ.filter (fun j : Fin tQ => j ∉ I),
                    if toBool I j then lam else 1 - lam) =
                    ∏ _j ∈ Finset.univ.filter (fun j : Fin tQ => j ∉ I), (1 - lam) :=
                  Finset.prod_congr rfl fun j hj => by simp [toBool, (Finset.mem_filter.mp hj).2]
                rw [hrew, Finset.prod_const, hcard]
              rw [hA, hB]
            rw [hprod_eq]
            have hcnt : (∑ j : Fin tQ, if toBool I j then (1 : ℝ) else 0) = (I.card : ℝ) := by
              simp [toBool]
            rw [hcnt]
            have hnn : 0 ≤ maskWeight I :=
              mul_nonneg (pow_nonneg hlam_pos.le _) (pow_nonneg (by linarith) _)
            by_cases hlt : I.card < tH
            · have hle : (I.card : ℝ) ≤ (tQ : ℝ) * lam / 2 := by
                have : (I.card : ℝ) < (tH : ℝ) := Nat.cast_lt.mpr hlt
                linarith
              rw [ite_eq_left hlt, ite_eq_left hle]
            · rw [ite_eq_right hlt]; split_ifs <;> linarith
          exact Finset.sum_le_sum fun I _ => hle_pt I
        refine hconv.trans ((bernoulli_lower_tail_half tQ hlam_pos.le hlam_le1).trans ?_)
        have hexp_le : -((tQ : ℝ) * lam) / 8 ≤ -Real.log (2 / δ) := by
          have htH_log : 4 * Real.log (2 / δ) ≤ (tH : ℝ) := by
            have h1 : 4 * Real.log (2 / δ) ≤ hannekeC * ((d : ℝ) + Real.log (2 / δ)) / ε := by
              have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
              rw [le_div_iff₀ hε0]
              have := hannekeC_ge_four
              nlinarith
            exact h1.trans htH_ge
          linarith
        calc
          Real.exp (-((tQ : ℝ) * lam) / 8) ≤ Real.exp (-Real.log (2 / δ)) :=
            Real.exp_le_exp.mpr hexp_le
          _ = δ / 2 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      -- Bound part 2: for each `I` with `tH ≤ I.card`, conditional failure prob is `≤ δ / 2`.
      have hpart2_fiber : ∀ I : Finset (Fin tQ), tH ≤ I.card →
          (∑ ω : Fin tQ → Option (Fin N) × Bool,
            if (Finset.univ.filter fun j => (ω j).1.isSome) = I ∧
               ε < D.conceptDist (decode ω) c
            then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) ≤
          (δ / 2) * maskWeight I := by
        intro I hIcard
        -- Split `Fin tQ` into the first `tH` indices of `I` and the rest `R`.
        let emb : Fin tH ↪ Fin tQ :=
          { toFun := fun k => I.orderEmbOfFin rfl ⟨k.1, lt_of_lt_of_le k.2 hIcard⟩
            inj' := fun k₁ k₂ h => by
              have h1 := (I.orderEmbOfFin rfl).injective h
              exact Fin.ext (congrArg (fun x : Fin I.card => x.1) h1) }
        let Hset : Finset (Fin tQ) := Finset.univ.image emb
        have hH_sub : Hset ⊆ I := by
          intro j hj
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.orderEmbOfFin_mem I rfl ⟨k.1, lt_of_lt_of_le k.2 hIcard⟩
        have hH_card : Hset.card = tH := by
          rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
        let R : Finset (Fin tQ) := Finset.univ \ Hset
        -- Bijection `(Fin tQ → α) ≃ (Fin tH → α) × (R → α)`.
        let α := Option (Fin N) × Bool
        let eH : Fin tH ≃ Hset := Equiv.ofBijective
          (fun k => ⟨emb k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
          ⟨fun a b h => emb.injective (congrArg (Subtype.val : Hset → Fin tQ) h), fun ⟨j, hj⟩ => by
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, rfl⟩⟩
        let splitH : (Fin tQ → α) ≃ (Fin tH → α) × (R → α) :=
          { toFun := fun ω => (fun k => ω (emb k), fun r => ω r.1)
            invFun := fun ⟨y, z⟩ j =>
              if hj : j ∈ Hset then y (eH.symm ⟨j, hj⟩)
              else z ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
            left_inv := fun ω => by
              funext j; dsimp only
              by_cases hj : j ∈ Hset
              · rw [dite_eq_left hj]
                have := eH.apply_symm_apply ⟨j, hj⟩
                exact congrArg ω (congrArg Subtype.val this)
              · rw [dite_eq_right hj]
            right_inv := fun ⟨y, z⟩ => Prod.ext
              (funext fun k => by
                dsimp only
                have hk : emb k ∈ Hset := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
                rw [dite_eq_left hk]
                have : eH.symm ⟨emb k, hk⟩ = k := eH.symm_apply_apply k
                rw [this])
              (funext fun r => by
                dsimp only
                have hr : r.1 ∉ Hset := (Finset.mem_sdiff.mp r.2).2
                rw [dite_eq_right hr]) }
        -- Rewrite the fiber sum via `splitH.symm` and factor into head `y` and tail `z`.
        rw [← splitH.symm.sum_comp, Fintype.sum_prod_type]
        have hmask_iff : ∀ (y : Fin tH → α) (z : R → α),
            (Finset.univ.filter fun j => (splitH.symm (y, z) j).1.isSome) = I ↔
            (∀ k : Fin tH, (y k).1.isSome = true) ∧
            (∀ r : R, (z r).1.isSome = decide (r.1 ∈ I)) := fun y z => by
          constructor
          · intro h
            refine ⟨fun k => ?_, fun r => ?_⟩
            · have hk : emb k ∈ Hset := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
              have hmem := (Finset.ext_iff.mp h (emb k)).mpr (hH_sub hk)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              have heq : splitH.symm (y, z) (emb k) = y k := by
                have := congrArg (fun p : (Fin tH → α) × (R → α) => p.1 k)
                  (splitH.right_inv (y, z))
                exact this
              rwa [heq] at hmem
            · have hmem := Finset.ext_iff.mp h r.1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              have heq : splitH.symm (y, z) r.1 = z r := by
                have := congrArg (fun p : (Fin tH → α) × (R → α) => p.2 r)
                  (splitH.right_inv (y, z))
                exact this
              rw [heq] at hmem
              by_cases hrI : r.1 ∈ I
              · simp only [decide_eq_true hrI]; exact hmem.mpr hrI
              · simp only [decide_eq_false hrI]
                exact Bool.eq_false_iff.mpr fun h1 => hrI (hmem.mp h1)
          · rintro ⟨hy, hz⟩
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ Hset
            · have heq : splitH.symm (y, z) j = y (eH.symm ⟨j, hj⟩) := by
                dsimp only [splitH, Equiv.coe_fn_symm_mk]; rw [dite_eq_left hj]
              rw [heq, hy _]
              simp [hH_sub hj]
            · have hr : j ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
              have heq : splitH.symm (y, z) j = z ⟨j, hr⟩ := by
                dsimp only [splitH, Equiv.coe_fn_symm_mk]; rw [dite_eq_right hj]
              rw [heq, hz ⟨j, hr⟩]
              by_cases hjI : j ∈ I <;> simp [hjI]
        -- Tail marginal weight `λ^(I.card - tH) * (1 - λ)^(tQ - I.card)`.
        have htail_sum : (∑ z : R → α,
            if ∀ r : R, (z r).1.isSome = decide (r.1 ∈ I)
            then ∏ r : R, M₁.densityProb ρ (z r) else 0) =
            lam ^ (I.card - tH) * (1 - lam) ^ (tQ - I.card) := by
          have h1 : (∑ z : R → α,
              if ∀ r : R, (z r).1.isSome = decide (r.1 ∈ I)
              then ∏ r : R, M₁.densityProb ρ (z r) else 0) =
              ∑ z : R → α, ∏ r : R,
                (if (z r).1.isSome = decide (r.1 ∈ I) then M₁.densityProb ρ (z r) else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : ∀ r : R, (z r).1.isSome = decide (r.1 ∈ I)
            · rw [ite_eq_left hz]
              exact Finset.prod_congr rfl fun r _ => (ite_eq_left (hz r)).symm
            · rw [ite_eq_right hz]
              push Not at hz; obtain ⟨r, hr⟩ := hz
              exact (Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)).symm
          rw [h1, (Fintype.prod_sum (fun (r : R) (ob : α) =>
            if ob.1.isSome = decide (r.1 ∈ I) then M₁.densityProb ρ ob else 0)).symm]
          have hfac : ∀ r : R,
              (∑ ob : α, if ob.1.isSome = decide (r.1 ∈ I) then M₁.densityProb ρ ob else 0) =
              if r.1 ∈ I then lam else 1 - lam := fun r => by
            rw [Fintype.sum_prod_type, Fintype.sum_option]
            by_cases hrI : r.1 ∈ I
            · rw [ite_eq_left hrI]
              simp only [decide_eq_true hrI, Option.isSome_none, Option.isSome_some,
                Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero, zero_add]
              have hi : ∀ i : Fin N,
                  ∑ b : Bool, M₁.densityProb ρ (some i, b) = lam * D.prob (eX i) := by
                intro i; simp_rw [hM1_some i]; rw [Fintype.sum_bool]; cases c' i <;> simp
              simp_rw [hi, ← Finset.mul_sum]
              have hD1 : ∑ i : Fin N, D.prob (eX i) = 1 := by
                rw [← D.sum_prob_of_supp_subset (Finset.subset_univ D.supp)]
                exact eX.sum_comp (fun x : X => D.prob x)
              rw [hD1, mul_one]
            · rw [ite_eq_right hrI]
              simp only [decide_eq_false hrI, Option.isSome_none, Option.isSome_some,
                Bool.true_eq_false, ite_true, ite_false, Finset.sum_const_zero, add_zero]
              exact hM1_none_sum
          simp_rw [hfac]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : R => r.1 ∈ I)]
          have hcard1 : (Finset.univ.filter fun r : R => r.1 ∈ I).card = I.card - tH := by
            have hbij : (Finset.univ.filter fun r : R => r.1 ∈ I).card = (I \ Hset).card := by
              refine Finset.card_bij (fun r _ => r.1) (fun r hr => ?_)
                (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ?_)
              · exact Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_filter.mp hr).2, (Finset.mem_sdiff.mp r.2).2⟩
              · obtain ⟨hjI, hjH⟩ := Finset.mem_sdiff.mp hj
                exact ⟨⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjI⟩, rfl⟩
            rw [hbij, Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub, hH_card]
          have hcard2 : (Finset.univ.filter fun r : R => r.1 ∉ I).card = tQ - I.card := by
            have hbij : (Finset.univ.filter fun r : R => r.1 ∉ I).card = (Finset.univ \ I).card :=
              by
              refine Finset.card_bij (fun r _ => r.1) (fun r hr => ?_)
                (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ?_)
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
              · have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
                exact ⟨⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun h => hjI (hH_sub h)⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjI⟩, rfl⟩
            rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          rw [Finset.prod_congr rfl fun r hr => ite_eq_left (Finset.mem_filter.mp hr).2,
            Finset.prod_congr rfl fun r hr => ite_eq_right (Finset.mem_filter.mp hr).2,
            Finset.prod_const, Finset.prod_const, hcard1, hcard2]
        -- Factor `∏ j, M₁(splitH.symm (y, z) j)` as `(∏ k, M₁(y k)) * (∏ r, M₁(z r))`.
        have hprod_split : ∀ (y : Fin tH → α) (z : R → α),
            (∏ j : Fin tQ, M₁.densityProb ρ (splitH.symm (y, z) j)) =
              (∏ k : Fin tH, M₁.densityProb ρ (y k)) * (∏ r : R, M₁.densityProb ρ (z r)) := by
          intro y z
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin tQ => j ∈ Hset)]
          congr 1
          · have hf : Finset.univ.filter (fun j : Fin tQ => j ∈ Hset) = Hset := by ext j; simp
            rw [hf, ← Finset.prod_coe_sort Hset, ← eH.prod_comp]
            refine Finset.prod_congr rfl fun k _ => ?_
            have heq : splitH.symm (y, z) (eH k).1 = y k := by
              have := congrArg (fun p : (Fin tH → α) × (R → α) => p.1 k)
                (splitH.right_inv (y, z))
              exact this
            rw [heq]
          · have hf : Finset.univ.filter (fun j : Fin tQ => j ∉ Hset) = R := by
              ext j; simp [R]
            rw [hf, ← Finset.prod_coe_sort R]
            refine Finset.prod_congr rfl fun r _ => ?_
            have heq : splitH.symm (y, z) r.1 = z r := by
              have := congrArg (fun p : (Fin tH → α) × (R → α) => p.2 r)
                (splitH.right_inv (y, z))
              exact this
            rw [heq]
        let headSample : (Fin tH → α) → Fin tH → Fin N × Bool := fun y k =>
          ((y k).1.getD 0, (y k).2)
        have hhead_eq_decode : ∀ (y : Fin tH → α) (z : R → α),
            (Finset.univ.filter fun j => (splitH.symm (y, z) j).1.isSome) = I →
            D.conceptDist (decode (splitH.symm (y, z))) c =
              ∑ x : Fin N, if hannekeLearner C' (headSample y) x ≠ c' x
                then D.prob (eX x) else 0 := by
          intro y z hmask
          have hdec : decode (splitH.symm (y, z)) =
              fun x => hannekeLearner C' (headSample y) (eX.symm x) := by
            funext x
            dsimp only [decode]
            rw [hmask, ite_eq_left hIcard]
            congr 1
            funext k
            dsimp only [extractConclusive, headSample]
            have hcardJ : tH ≤ (Finset.univ.filter fun j =>
                (splitH.symm (y, z) j).1.isSome).card := by
              rw [hmask]; exact hIcard
            rw [dite_eq_left hcardJ]
            have hj_eq : ∀ (J : Finset (Fin tQ)) (_ : J = I) (hJ : tH ≤ J.card),
                J.orderEmbOfFin rfl ⟨k.1, lt_of_lt_of_le k.2 hJ⟩ = emb k := by
              rintro J rfl hJ; rfl
            have heq : splitH.symm (y, z) (emb k) = y k :=
              congrArg (fun p : (Fin tH → α) × (R → α) => p.1 k) (splitH.right_inv (y, z))
            have hval : splitH.symm (y, z) ((Finset.univ.filter fun j =>
                (splitH.symm (y, z) j).1.isSome).orderEmbOfFin rfl
                  ⟨k.1, lt_of_lt_of_le k.2 hcardJ⟩) = y k := by
              rw [hj_eq _ hmask hcardJ]; exact heq
            have hsome : (y k).1.isSome = true := (hmask_iff y z).mp hmask |>.1 k
            obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
            refine Prod.ext ?_ (congrArg (Prod.snd : α → Bool) hval)
            have hopt : (splitH.symm (y, z) ((Finset.univ.filter fun j =>
                (splitH.symm (y, z) j).1.isSome).orderEmbOfFin rfl
                  ⟨k.1, lt_of_lt_of_le k.2 hcardJ⟩)).1 = some i := by
              rw [hval, hi]
            simp only [hi, Option.getD_some]
            exact Option.some.inj (by rw [Option.some_get, hopt])
          rw [hdec, D.conceptDist_eq_sum_of_subset (Finset.subset_univ D.supp), ← eX.sum_comp]
          refine Finset.sum_congr rfl fun i _ => by simp [c']
        -- Rewrite the double sum as `(head bad sum) * (tail sum)`.
        have hfactor_sum : (∑ y : Fin tH → α, ∑ z : R → α,
            if (Finset.univ.filter fun j => (splitH.symm (y, z) j).1.isSome) = I ∧
               ε < D.conceptDist (decode (splitH.symm (y, z))) c
            then ∏ j : Fin tQ, M₁.densityProb ρ (splitH.symm (y, z) j) else 0) =
            (∑ y : Fin tH → α,
              if (∀ k : Fin tH, (y k).1.isSome = true) ∧
                 ε < ∑ x : Fin N, if hannekeLearner C' (headSample y) x ≠ c' x
                   then D.prob (eX x) else 0
              then ∏ k : Fin tH, M₁.densityProb ρ (y k) else 0) *
            (∑ z : R → α,
              if ∀ r : R, (z r).1.isSome = decide (r.1 ∈ I)
              then ∏ r : R, M₁.densityProb ρ (z r) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hprod_split]
          by_cases hmask : (Finset.univ.filter fun j => (splitH.symm (y, z) j).1.isSome) = I
          · obtain ⟨hy, hz⟩ := (hmask_iff y z).mp hmask
            rw [hhead_eq_decode y z hmask]
            by_cases herr : ε < ∑ x : Fin N, if hannekeLearner C' (headSample y) x ≠ c' x
                then D.prob (eX x) else 0
            · rw [ite_eq_left ⟨hmask, herr⟩, ite_eq_left ⟨hy, herr⟩, ite_eq_left hz]
            · rw [ite_eq_right (fun h => herr h.2), ite_eq_right (fun h => herr h.2), zero_mul]
          · rw [ite_eq_right (fun h => hmask h.1)]
            by_cases hy : ∀ k : Fin tH, (y k).1.isSome = true
            · have hnz : ¬ ∀ r : R, (z r).1.isSome = decide (r.1 ∈ I) := fun hz =>
                hmask ((hmask_iff y z).mpr ⟨hy, hz⟩)
              rw [ite_eq_right hnz, mul_zero]
            · rw [ite_eq_right (fun h => hy h.1), zero_mul]
        rw [hfactor_sum, htail_sum]
        -- Bound the head sum via `hanneke_pac_upper_bound` with confidence `δ / 2`.
        have hhead_hanneke : (∑ y : Fin tH → α,
            if (∀ k : Fin tH, (y k).1.isSome = true) ∧
               ε < ∑ x : Fin N, if hannekeLearner C' (headSample y) x ≠ c' x
                 then D.prob (eX x) else 0
            then ∏ k : Fin tH, M₁.densityProb ρ (y k) else 0) ≤ (δ / 2) * lam ^ tH := by
          have hcollapse : (∑ y : Fin tH → α,
              if (∀ k : Fin tH, (y k).1.isSome = true) ∧
                 ε < ∑ x : Fin N, if hannekeLearner C' (headSample y) x ≠ c' x
                   then D.prob (eX x) else 0
              then ∏ k : Fin tH, M₁.densityProb ρ (y k) else 0) =
              lam ^ tH * ∑ xs : Fin tH → Fin N,
                if ε < ∑ x : Fin N,
                  if hannekeLearner C' (fun k => (xs k, c' (xs k))) x ≠ c' x
                  then (pD x).toReal else 0
                then ∏ k : Fin tH, (pD (xs k)).toReal else 0 := by
            let embed : (Fin tH → Fin N) → (Fin tH → α) :=
              fun xs k => (some (xs k), c' (xs k))
            have hembed_inj : Function.Injective embed := fun xs₁ xs₂ h => by
              funext k
              have hk := congrArg (fun f => (f k).1) h
              exact Option.some.inj hk
            have hnonzero : ∀ y : Fin tH → α, y ∉ Set.range embed →
                (if (∀ k : Fin tH, (y k).1.isSome = true) ∧
                   ε < ∑ x : Fin N, if hannekeLearner C' (headSample y) x ≠ c' x
                     then D.prob (eX x) else 0
                then ∏ k : Fin tH, M₁.densityProb ρ (y k) else 0) = 0 := fun y hy => by
              split_ifs with hcond
              · obtain ⟨hsome, -⟩ := hcond
                have hex : ∃ k : Fin tH, (y k).2 ≠ c' ((y k).1.getD 0) := by
                  by_contra hall; push Not at hall
                  refine hy ⟨fun k => (y k).1.getD 0, funext fun k => ?_⟩
                  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hsome k)
                  ext
                  · simp [embed, hi]
                  · have hk := hall k
                    rw [hi, Option.getD_some] at hk
                    simp [embed, hi, hk]
                obtain ⟨k, hk⟩ := hex
                obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hsome k)
                refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                have hyk : y k = (some i, (y k).2) := Prod.ext hi rfl
                rw [hyk, hM1_some i (y k).2, ite_eq_right (by simpa [hi] using hk)]
              · rfl
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))
              (fun y _ hy => hnonzero y (by simpa using hy)),
              Finset.sum_image (fun _ _ _ _ h => hembed_inj h), Finset.mul_sum]
            refine Finset.sum_congr rfl fun xs _ => ?_
            have hhs : headSample (embed xs) = fun k => (xs k, c' (xs k)) := by
              funext k; simp [headSample, embed]
            have hsome_emb : ∀ k : Fin tH, (embed xs k).1.isSome = true := fun _ => rfl
            by_cases herr : ε < ∑ x : Fin N,
                if hannekeLearner C' (fun k => (xs k, c' (xs k))) x ≠ c' x
                then D.prob (eX x) else 0
            · have herrL : (∀ k : Fin tH, (embed xs k).1.isSome = true) ∧
                  ε < ∑ x : Fin N,
                    if hannekeLearner C' (headSample (embed xs)) x ≠ c' x
                    then D.prob (eX x) else 0 := ⟨hsome_emb, by rwa [hhs]⟩
              have herrR : ε < ∑ x : Fin N,
                  if hannekeLearner C' (fun k => (xs k, c' (xs k))) x ≠ c' x
                  then (pD x).toReal else 0 := by simpa only [hpD_toReal] using herr
              rw [ite_eq_left herrL, ite_eq_left herrR]
              have hterm : ∀ k : Fin tH,
                  M₁.densityProb ρ (embed xs k) = lam * D.prob (eX (xs k)) :=
                fun k => by simp [embed, hM1_some]
              simp_rw [hterm, hpD_toReal, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
            · have herrL : ¬ ((∀ k : Fin tH, (embed xs k).1.isSome = true) ∧
                  ε < ∑ x : Fin N,
                    if hannekeLearner C' (headSample (embed xs)) x ≠ c' x
                    then D.prob (eX x) else 0) := by
                rintro ⟨-, h2⟩; exact herr (by rwa [hhs] at h2)
              have herrR : ¬ (ε < ∑ x : Fin N,
                  if hannekeLearner C' (fun k => (xs k, c' (xs k))) x ≠ c' x
                  then (pD x).toReal else 0) := by simpa only [hpD_toReal] using herr
              rw [ite_eq_right herrL, ite_eq_right herrR, mul_zero]
          rw [hcollapse]
          have hhan := hanneke_pac_upper_bound hC'_vc hε0 (by linarith : 0 < δ / 2)
            (by linarith : δ / 2 < 1)
            (by
              rw [show (1 : ℝ) / (δ / 2) = 2 / δ by field_simp]
              exact htH_ge)
            pD hc'C
          have hsum_eq_han : (∑ xs : Fin tH → Fin N,
              if ε < ∑ x : Fin N,
                if hannekeLearner C' (fun k => (xs k, c' (xs k))) x ≠ c' x
                then (pD x).toReal else 0
              then ∏ k : Fin tH, (pD (xs k)).toReal else 0) =
              ((Cslib.Probability.PMF.pi (fun _ : Fin tH => pD)).toOuterMeasure
                {xs : Fin tH → Fin N |
                  ε < ∑ x : Fin N,
                    if hannekeLearner C' (fun k => (xs k, c' (xs k))) x ≠ c' x
                    then (pD x).toReal else 0}).toReal := by
            rw [PMF.toOuterMeasure_apply_fintype,
              ENNReal.toReal_sum (fun xs _ => by
                rw [Set.indicator_apply]; split_ifs
                · exact (Cslib.Probability.PMF.pi fun _ : Fin tH => pD).apply_ne_top xs
                · exact ENNReal.zero_ne_top)]
            refine Finset.sum_congr rfl fun xs _ => ?_
            by_cases h : ε < ∑ x : Fin N,
                if hannekeLearner C' (fun k => (xs k, c' (xs k))) x ≠ c' x
                then (pD x).toReal else 0
            · rw [ite_eq_left h, Set.indicator_of_mem h, Cslib.Probability.PMF.pi_apply,
                ENNReal.toReal_prod]
            · rw [ite_eq_right h, Set.indicator_of_notMem h, ENNReal.toReal_zero]
          rw [hsum_eq_han, mul_comm (δ / 2)]
          exact mul_le_mul_of_nonneg_left hhan (pow_nonneg hlam_pos.le _)
        have htail_nn : 0 ≤ lam ^ (I.card - tH) * (1 - lam) ^ (tQ - I.card) :=
          mul_nonneg (pow_nonneg hlam_pos.le _) (pow_nonneg (by linarith) _)
        calc
          _ ≤ ((δ / 2) * lam ^ tH) * (lam ^ (I.card - tH) * (1 - lam) ^ (tQ - I.card)) :=
            mul_le_mul_of_nonneg_right hhead_hanneke htail_nn
          _ = (δ / 2) * ((lam ^ tH * lam ^ (I.card - tH)) * (1 - lam) ^ (tQ - I.card)) := by ring
          _ = (δ / 2) * maskWeight I := by
            rw [← pow_add, Nat.add_sub_of_le hIcard]
      -- Combine Part 1 (`≤ δ / 2`) and Part 2 (`≤ (δ / 2) * ∑ maskWeight I ≤ δ / 2`).
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun I : Finset (Fin tQ) => I.card < tH)]
      have hpart2 : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => ¬ I.card < tH),
          ∑ ω : Fin tQ → Option (Fin N) × Bool,
            if (Finset.univ.filter fun j => (ω j).1.isSome) = I ∧
               ε < D.conceptDist (decode ω) c
            then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) ≤ δ / 2 := by
        have hle2 : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => ¬ I.card < tH),
            ∑ ω : Fin tQ → Option (Fin N) × Bool,
              if (Finset.univ.filter fun j => (ω j).1.isSome) = I ∧
                 ε < D.conceptDist (decode ω) c
              then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) ≤
            (δ / 2) * ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => ¬ I.card < tH),
              maskWeight I := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun I hI =>
            hpart2_fiber I (not_lt.mp (Finset.mem_filter.mp hI).2)
        have hsum_mask_le1 : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin tQ) => ¬ I.card < tH),
            maskWeight I ≤ 1 := by
          have htot1 : ∑ I : Finset (Fin tQ), maskWeight I = 1 := by
            simp_rw [← hmask_total]
            rw [Finset.sum_comm]
            have h1 : ∀ ω : Fin tQ → Option (Fin N) × Bool,
                (∑ I : Finset (Fin tQ),
                  if (Finset.univ.filter fun j => (ω j).1.isSome) = I
                  then ∏ j : Fin tQ, M₁.densityProb ρ (ω j) else 0) =
                ∏ j : Fin tQ, M₁.densityProb ρ (ω j) := fun ω => by
              rw [Finset.sum_eq_single (Finset.univ.filter fun j => (ω j).1.isSome)]
              · simp
              · intro I _ hne; exact ite_eq_right hne.symm
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h1]
            rw [(Fintype.prod_sum (fun (_ : Fin tQ) (ob : Option (Fin N) × Bool) =>
              M₁.densityProb ρ ob)).symm]
            refine Finset.prod_eq_one fun _ _ => by
              rw [M₁.sum_densityProb ρ, hρ.trace_eq_one, Complex.one_re]
          rw [← htot1]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun I _ _ => mul_nonneg (pow_nonneg hlam_pos.le _) (pow_nonneg (by linarith) _)
        nlinarith
      linarith
    · -- Bound `(tQ : ℝ≥0∞) ≤ upperBoundC * (d + ln(1 / δ)) / (ε * lam)`.
      have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1)
      have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hlog2d_le : (d : ℝ) + Real.log (2 / δ) ≤ 2 * ((d : ℝ) + Real.log (1 / δ)) := by
        rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
        linarith
      have htH_le : (tH : ℝ) ≤ (2 * hannekeC + 1) * ((d : ℝ) + Real.log (1 / δ)) / ε := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ hannekeC * ((d : ℝ) + Real.log (2 / δ)) / ε by
          have := hannekeC_pos; positivity)
        have h1le : (1 : ℝ) ≤ ((d : ℝ) + Real.log (1 / δ)) / ε := by
          rw [one_le_div hε0]; linarith
        have h2 : hannekeC * ((d : ℝ) + Real.log (2 / δ)) / ε ≤
            2 * hannekeC * ((d : ℝ) + Real.log (1 / δ)) / ε := by
          have : hannekeC * ((d : ℝ) + Real.log (2 / δ)) ≤
              2 * hannekeC * ((d : ℝ) + Real.log (1 / δ)) := by
            have := hannekeC_pos; nlinarith
          exact div_le_div_of_nonneg_right this hε0.le
        have hrew : (2 * hannekeC + 1) * ((d : ℝ) + Real.log (1 / δ)) / ε =
            2 * hannekeC * ((d : ℝ) + Real.log (1 / δ)) / ε +
            ((d : ℝ) + Real.log (1 / δ)) / ε := by ring
        linarith
      have htQ_le : (tQ : ℝ) ≤ upperBoundC * (((d : ℝ) + Real.log (1 / δ)) / (ε * lam)) := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * (tH : ℝ) / lam by positivity)
        have h1le : (1 : ℝ) ≤ ((d : ℝ) + Real.log (1 / δ)) / (ε * lam) := by
          rw [one_le_div (mul_pos hε0 hlam_pos)]
          nlinarith
        have h2 : 2 * (tH : ℝ) / lam ≤
            (4 * hannekeC + 2) * (((d : ℝ) + Real.log (1 / δ)) / (ε * lam)) := by
          have hmul := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htH_le (by norm_num : (0 : ℝ) ≤ 2)) hlam_pos.le
          have hrew : 2 * ((2 * hannekeC + 1) * ((d : ℝ) + Real.log (1 / δ)) / ε) / lam =
              (4 * hannekeC + 2) * (((d : ℝ) + Real.log (1 / δ)) / (ε * lam)) := by ring
          linarith
        have hrew2 : upperBoundC * (((d : ℝ) + Real.log (1 / δ)) / (ε * lam)) =
            (4 * hannekeC + 40) * (((d : ℝ) + Real.log (1 / δ)) / (ε * lam)) := rfl
        have hpos_q : 0 ≤ ((d : ℝ) + Real.log (1 / δ)) / (ε * lam) := by positivity
        nlinarith
      rw [hd]
      have hd_cast : ((d : ℕ∞) : ℝ≥0∞) = (d : ℝ≥0∞) := by simp
      rw [hd_cast, ← ENNReal.ofReal_natCast tQ, ← ENNReal.ofReal_natCast d,
        ← ENNReal.ofReal_add (Nat.cast_nonneg d) hlog_nn,
        ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_div_of_pos (mul_pos hε0 hlam_pos),
        ← ENNReal.ofReal_mul (by unfold upperBoundC; linarith [hannekeC_pos])]
      exact ENNReal.ofReal_le_ofReal htQ_le
  refine ⟨?_, hfin, ?_⟩
  · rw [isQuantumPACLearnable_iff]
    intro ε δ hε0 _ hδ0 hδ1
    obtain ⟨t, ht, -⟩ := hbound ε δ hε0 hδ0 hδ1.le
    exact ⟨t, ht⟩
  · intro ε δ hε0 hδ0 hδ1
    obtain ⟨t, ht, htle⟩ := hbound ε δ hε0 hδ0 hδ1
    exact (by exact_mod_cast quantumSampleComplexity_le_of_isLearner ht :
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) ≤ (t : ℝ≥0∞)).trans htle

/-- **Section 4 consequence (`main.tex:404`)**: for any concept class `C` on linearly independent
unit states `ψ : Fin N → EuclideanSpace ℂ ι` (`N ≥ 1`) and any `0 < ε`,
`Λ_C(3 ε) ≥ ε * λ_min(G) / (8 * upperBoundC)` (independent of `N` and `evcDim C`). -/
theorem lambda_ge_eps_mul_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] {ψ : Fin N → EuclideanSpace ℂ ι}
    (hψ : ∀ i, ‖ψ i‖ = 1) (hli : LinearIndependent ℂ ψ)
    (C : ConceptClass (Set.range ψ) Bool) {ε : ℝ} (hε0 : 0 < ε) :
    let hG := (stateGramMatrix_posSemidef ψ).isHermitian
    ENNReal.ofReal (ε * minEigenvalue hG / (8 * upperBoundC)) ≤ lambdaFunc C (3 * ε) := by
  intro hG
  have hX : ∀ x ∈ Set.range ψ, ‖x‖ = 1 := by rintro _ ⟨i, rfl⟩; exact hψ i
  obtain ⟨-, hfin, hupper⟩ := proposition_sufficient hψ hli C
  obtain ⟨d, hd⟩ : ∃ d : ℕ, evcDim C = d :=
    (ENat.ne_top_iff_exists.mp (by intro h; exact (evcDim_eq_top_iff.mp h) hfin)).imp
      fun _ h => h.symm
  -- Choose `δ = exp(-(d + 10)) ≤ 1 / 100` so `d ≤ ln(1 / δ)` and `d + ln(1 / δ) ≤ 2 ln(1 / δ)`.
  let δ : ℝ := Real.exp (-((d : ℝ) + 10))
  have hδ0 : 0 < δ := Real.exp_pos _
  have hlog_inv : Real.log (1 / δ) = (d : ℝ) + 10 := by
    rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hδ_le : δ ≤ 1 / 100 := by
    have hlog100 : Real.log 100 ≤ (d : ℝ) + 10 := by
      have h100 : (100 : ℝ) ≤ Real.exp 10 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc
          (100 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he.le 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have := (Real.log_le_iff_le_exp (by norm_num)).mpr h100
      linarith [Nat.cast_nonneg (α := ℝ) d]
    rw [show δ = (Real.exp ((d : ℝ) + 10))⁻¹ by dsimp only [δ]; rw [Real.exp_neg],
      inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 100 : ℝ)⁻¹ = 100 by norm_num]
    exact (Real.log_le_iff_le_exp (by norm_num)).mp hlog100
  have hlam_pos : 0 < minEigenvalue hG := minEigenvalue_pos_of_linearIndependent hli
  have hU_pos : 0 < upperBoundC := by unfold upperBoundC; linarith [hannekeC_pos]
  have hlb := lambda_sample_complexity_lower_bound (hX := hX) (C := C) (ε := ε) hδ0 (by linarith)
  have hub := hupper ε δ hε0 hδ0 (by linarith)
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hhalf : ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) ≤
      negLogENNReal (4 * δ * (1 - δ)) := by
    rw [negLogENNReal_pos h4pos]
    exact ENNReal.ofReal_le_ofReal (half_log_inv_le_negLog_four_delta hδ0 hδ_le)
  have hlog_pos : 0 < Real.log (1 / δ) := by rw [hlog_inv]; positivity
  -- Chain: `(1/2) ln(1/δ) / (2 Λ) ≤ t_Q ≤ 2 * c_U * ln(1/δ) / (ε λ)`.
  have hchain : ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) / (2 * lambdaFunc C (3 * ε)) ≤
      ENNReal.ofReal (2 * upperBoundC * Real.log (1 / δ) / (ε * minEigenvalue hG)) := by
    refine (ENNReal.div_le_div_right hhalf _).trans (hlb.trans (hub.trans ?_))
    rw [hd]
    have hd_cast : ((d : ℕ∞) : ℝ≥0∞) = (d : ℝ≥0∞) := by simp
    rw [hd_cast, ← ENNReal.ofReal_natCast d,
      ← ENNReal.ofReal_add (Nat.cast_nonneg d) hlog_pos.le,
      ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_div_of_pos (mul_pos hε0 hlam_pos),
      ← ENNReal.ofReal_mul hU_pos.le]
    apply ENNReal.ofReal_le_ofReal
    have hd_le : (d : ℝ) + Real.log (1 / δ) ≤ 2 * Real.log (1 / δ) := by rw [hlog_inv]; linarith
    have hmul := mul_le_mul_of_nonneg_left hd_le hU_pos.le
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hε0 hlam_pos).le
  -- Cancel `ln(1 / δ) > 0` to isolate `λ_min(G) ε / (8 c_U) ≤ Λ_C(3 ε)`.
  by_cases hLtop : lambdaFunc C (3 * ε) = ⊤
  · rw [hLtop]; exact le_top
  by_cases hL0 : lambdaFunc C (3 * ε) = 0
  · exfalso
    rw [hL0, mul_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hchain
    exact ENNReal.ofReal_ne_top (top_unique hchain)
  have h2L0 : 2 * lambdaFunc C (3 * ε) ≠ 0 := mul_ne_zero (by norm_num) hL0
  have h2Lt : 2 * lambdaFunc C (3 * ε) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hLtop
  rw [ENNReal.div_le_iff h2L0 h2Lt] at hchain
  have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2Lt) hchain
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htoR
  have hL_ge : ε * minEigenvalue hG / (8 * upperBoundC) ≤ (lambdaFunc C (3 * ε)).toReal := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : (1 / 2 : ℝ) * Real.log (1 / δ) * (ε * minEigenvalue hG) ≤
        2 * upperBoundC * Real.log (1 / δ) * (2 * (lambdaFunc C (3 * ε)).toReal) := by
      have := mul_le_mul_of_nonneg_right htoR (mul_pos hε0 hlam_pos).le
      rwa [mul_right_comm _ (2 * (lambdaFunc C (3 * ε)).toReal),
        div_mul_cancel₀ _ (mul_pos hε0 hlam_pos).ne'] at this
    nlinarith
  exact (ENNReal.ofReal_le_iff_le_toReal hLtop).mpr hL_ge

end Papers.arxiv_2607_07572
