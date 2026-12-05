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
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Papers.arxiv_2607_07572.ClassicalBounds
public import Papers.arxiv_2607_07572.Defs
public import Papers.arxiv_2607_07572.LowerBounds
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_07572.QuantumChernoff

/-!
# BB84 Unlearnability (Proposition 3) and General Lower Bound (Theorem 1)

This module formalizes Proposition 3 (`main.tex:195-210`) and Theorem 1 (`main.tex:234-261`,
Appendix B `main.tex:568-658`) of `arXiv:2607.07572`.

## Main definitions

* `ketPlus`, `ketMinus`, `bb84Domain`: the four-state BB84 domain `{|0⟩, |1⟩, |+⟩, |-⟩} ⊂ ℂ²`.

## Main results

* `proposition_unlearnability_PAC`: **Proposition 3** (`unlernability_PAC`, `main.tex:195-210`),
  exhibiting a concept class on `{|0⟩, |1⟩, |+⟩, |-⟩}` with `d = 4` and `F = 1 / 2` that is not
  quantum PAC-learnable.
* `chernoff_pair_lower_bound_of_isQuantumPACLearnerFor`: per-pair Chernoff lower bound.
* `lambda_sample_complexity_lower_bound`: unconditional `Λ_C(3 ε)` lower bound
  `ln(1 / (4 δ (1 - δ))) / (2 Λ_C(3 ε)) ≤ t_{Q, C}(ε, δ)`.
* `theorem_lower_bound`: **Theorem 1** (`theorem_lower_bound`, `main.tex:234-254`), repaired
  with `IsNontrivial C` (plus `theorem_lower_bound_of_two_le_evcDim`,
  `not_isQuantumPACLearnable_of_exampleState_eq`, and
  `theorem_lower_bound_counterexample_trivial`).
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset MeasureTheory Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Proposition 3 (`unlernability_PAC`, `main.tex:195-210`) -/

/-- The `|+⟩` qubit state `(1 / √2)(|0⟩ + |1⟩)`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)

theorem ketPlus_apply (b : Bool) : ketPlus.ofLp b = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- The `|-⟩` qubit state `(1 / √2)(|0⟩ - |1⟩)`. -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if b then ((-(1 / Real.sqrt 2) : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ)

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_bool]
  simp only [ketPlus, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_bool]
  simp only [ketMinus, ite_true, Bool.false_eq_true, ite_false, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The BB84 four-state domain `{|0⟩, |1⟩, |+⟩, |-⟩} ⊂ ℂ²` from Proposition 3 (`main.tex:202`). -/
noncomputable def bb84Domain : Set (EuclideanSpace ℂ Bool) :=
  {ketBool false, ketBool true, ketPlus, ketMinus}

theorem bb84Domain_norm : ∀ ψ ∈ bb84Domain, ‖ψ‖ = 1 := by
  rintro ψ (rfl | rfl | rfl | rfl)
  · exact norm_ketBool false
  · exact norm_ketBool true
  · exact norm_ketPlus
  · exact norm_ketMinus

/-- **Proposition 3 (`unlernability_PAC`, `main.tex:195-210`)**: on `X = {|0⟩, |1⟩, |+⟩, |-⟩}`,
the full concept class `C = 2^X` has finite VC-dimension (`d = 4`) and finite `-ln F` (`F = 1 / 2`,
so `-ln F = ln 2 < ∞`), yet is **not** quantum PAC-learnable because the concepts
`c₁ = {|0⟩, |1⟩}` and `c₂ = {|+⟩, |-⟩}` yield identical example states `σ_D^{c₁} = σ_D^{c₂}`
under the uniform distribution `D`. -/
theorem proposition_unlearnability_PAC :
    let C : ConceptClass bb84Domain Bool := Set.univ
    evcDim C = 4 ∧
    HasFiniteVCDim C ∧
    maxOppositeFidelity C = 1 / 2 ∧
    negLogENNReal (maxOppositeFidelity C) < ⊤ ∧
    ¬ IsQuantumPACLearnable bb84Domain_norm C := by
  classical
  intro C
  let x0 : bb84Domain := ⟨ketBool false, Or.inl rfl⟩
  let x1 : bb84Domain := ⟨ketBool true, Or.inr (Or.inl rfl)⟩
  let xp : bb84Domain := ⟨ketPlus, Or.inr (Or.inr (Or.inl rfl))⟩
  let xm : bb84Domain := ⟨ketMinus, Or.inr (Or.inr (Or.inr rfl))⟩
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h01 : x0 ≠ x1 := fun h => ketBool_false_ne_true (congrArg Subtype.val h)
  have h0p : x0 ≠ xp := fun h => by
    have h1 := congrArg (fun v : bb84Domain => (v.1.ofLp true).re) h
    simp [x0, xp, ketBool_apply, ketPlus] at h1; linarith
  have h0m : x0 ≠ xm := fun h => by
    have h1 := congrArg (fun v : bb84Domain => (v.1.ofLp true).re) h
    simp [x0, xm, ketBool_apply, ketMinus] at h1
  have h1p : x1 ≠ xp := fun h => by
    have h1 := congrArg (fun v : bb84Domain => (v.1.ofLp false).re) h
    simp [x1, xp, ketBool_apply, ketPlus] at h1; linarith
  have h1m : x1 ≠ xm := fun h => by
    have h1 := congrArg (fun v : bb84Domain => (v.1.ofLp false).re) h
    simp [x1, xm, ketBool_apply, ketMinus] at h1; linarith
  have hpm : xp ≠ xm := fun h => by
    have h1 := congrArg (fun v : bb84Domain => (v.1.ofLp true).re) h
    simp [xp, xm, ketPlus, ketMinus] at h1; linarith
  have hov_01 : ‖inner ℂ (ketBool false) (ketBool true)‖ ^ 2 = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]; simp [ketBool_apply]
  have hov_pm : ‖inner ℂ ketPlus ketMinus‖ ^ 2 = 0 := by
    have h0 : inner ℂ ketPlus ketMinus = 0 := by
      rw [PiLp.inner_apply, Fintype.sum_bool]
      simp only [ketPlus, ketMinus, WithLp.ofLp_toLp, RCLike.inner_apply, ite_true,
        Bool.false_eq_true, ite_false, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [h0, norm_zero, zero_pow two_ne_zero]
  have hov_0p : ‖inner ℂ (ketBool false) ketPlus‖ ^ 2 = 1 / 2 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [ketBool_apply, ketPlus, RCLike.inner_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hov_0m : ‖inner ℂ (ketBool false) ketMinus‖ ^ 2 = 1 / 2 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [ketBool_apply, ketMinus, RCLike.inner_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hov_1p : ‖inner ℂ (ketBool true) ketPlus‖ ^ 2 = 1 / 2 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [ketBool_apply, ketPlus, RCLike.inner_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hov_1m : ‖inner ℂ (ketBool true) ketMinus‖ ^ 2 = 1 / 2 := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    simp [ketBool_apply, ketMinus, RCLike.inner_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let W4 : Finset bb84Domain := {x0, x1, xp, xm}
  have hW4_card : W4.card = 4 := by
    simp [W4, h01, h0p, h0m, h1p, h1m, hpm]
  have hevc : evcDim C = 4 := by
    refine le_antisymm ?_ ?_
    · refine evcDim_le_iff.mpr fun W _ => ?_
      have hsub : W ⊆ W4 := fun x _ => by
        have hx := x.2
        simp only [bb84Domain, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp only [W4, x0, x1, xp, xm, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
        exact hx
      exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans hW4_card.le)
    · refine le_trans ?_ (SetShatters.card_le_evcDim (W := W4) ?_)
      · simp [hW4_card]
      · intro T hT
        exact ⟨fun x => decide (x ∈ T), Set.mem_univ _, Set.ext fun x => by
          by_cases hx : x ∈ (W4 : Set bb84Domain)
          · simp [hx]
          · simp [hx, show x ∉ T from fun h => hx (hT h)]⟩
  have hfin : HasFiniteVCDim C := by
    by_contra hnot
    have := evcDim_eq_top_iff.mpr hnot
    rw [hevc] at this; cases this
  have hF_eq : maxOppositeFidelity C = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine maxOppositeFidelity_le_of_forall (by norm_num) fun a b hab => ?_
      obtain ⟨c, -, c', -, hc1, hc2, hc3, -⟩ := isOppositePair_iff.mp hab
      have hne : a ≠ b := fun h => by rw [h, hc3] at hc1; cases hc1
      rcases a.2 with ha | ha | ha | ha <;> rcases b.2 with hb | hb | hb | hb
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
      · rw [ha, hb, hov_01]; norm_num
      · rw [ha, hb, hov_0p]
      · rw [ha, hb, hov_0m]
      · rw [ha, hb, norm_inner_symm, hov_01]; norm_num
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
      · rw [ha, hb, hov_1p]
      · rw [ha, hb, hov_1m]
      · rw [ha, hb, norm_inner_symm, hov_0p]
      · rw [ha, hb, norm_inner_symm, hov_1p]
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
      · rw [ha, hb, hov_pm]; norm_num
      · rw [ha, hb, norm_inner_symm, hov_0m]
      · rw [ha, hb, norm_inner_symm, hov_1m]
      · rw [ha, hb, norm_inner_symm, hov_pm]; norm_num
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
    · rw [← hov_0p]
      refine le_maxOppositeFidelity bb84Domain_norm (ψ := x0) (ψ' := xp) ?_
      rw [isOppositePair_iff]
      exact ⟨fun x => decide (x = x0), Set.mem_univ _, fun x => decide (x = xp), Set.mem_univ _,
        by simp, by simp, by simp [h0p.symm], by simp [h0p]⟩
  have hneg_lt : negLogENNReal (maxOppositeFidelity C) < ⊤ := by
    rw [hF_eq, negLogENNReal_pos (by norm_num)]
    exact ENNReal.ofReal_lt_top
  have hnot_learn : ¬ IsQuantumPACLearnable bb84Domain_norm C := by
    intro hlearn
    let D : FinDist bb84Domain := FinDist.ofFinsetWeights W4 (fun _ => 1 / 4)
      (fun _ _ => by norm_num) (by simp [hW4_card])
    let c₁ : bb84Domain → Bool := fun x => decide (x = x0 ∨ x = x1)
    let c₂ : bb84Domain → Bool := fun x => decide (x = xp ∨ x = xm)
    have hsupp : D.supp ⊆ W4 := FinDist.ofFinsetWeights_supp_subset _ _
    have hprob_mem : ∀ x ∈ W4, D.prob x = 1 / 4 := fun x hx => by
      dsimp only [D]
      rw [FinDist.ofFinsetWeights_prob, ite_eq_left hx]
    have hsum01 : pureState (ketBool false) + pureState (ketBool true) = 1 := by
      ext i j; cases i <;> cases j <;> simp [pureState_ketBool]
    have hsumpm : pureState ketPlus + pureState ketMinus = 1 := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      ext i j
      cases i <;> cases j
      · simp [pureState_apply, ketPlus, ketMinus]; ring_nf; rw [inv_pow, hsq]; norm_num
      · simp [pureState_apply, ketPlus, ketMinus]
      · simp [pureState_apply, ketPlus, ketMinus]
      · simp [pureState_apply, ketPlus, ketMinus]; ring_nf; rw [inv_pow, hsq]; norm_num
    have hσ_eq : exampleState D c₁ = exampleState D c₂ := by
      rw [exampleState_eq_sum_of_subset D hsupp c₁, exampleState_eq_sum_of_subset D hsupp c₂]
      simp only [W4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h0p, h0m,
        h1p, h1m, hpm, or_self, not_false_eq_true, Finset.sum_singleton]
      rw [hprob_mem x0 (by simp [W4]), hprob_mem x1 (by simp [W4]),
        hprob_mem xp (by simp [W4]), hprob_mem xm (by simp [W4])]
      have hc1_vals : c₁ x0 = true ∧ c₁ x1 = true ∧ c₁ xp = false ∧ c₁ xm = false := by
        simp [c₁, h0p.symm, h0m.symm, h1p.symm, h1m.symm]
      have hc2_vals : c₂ x0 = false ∧ c₂ x1 = false ∧ c₂ xp = true ∧ c₂ xm = true := by
        simp [c₂, h0p, h0m, h1p, h1m]
      rw [hc1_vals.1, hc1_vals.2.1, hc1_vals.2.2.1, hc1_vals.2.2.2,
        hc2_vals.1, hc2_vals.2.1, hc2_vals.2.2.1, hc2_vals.2.2.2]
      have hfactor : ∀ (A B C D : Matrix Bool Bool ℂ),
          (1 / 4 : ℝ) • (A ⊗ₖ pureState (ketBool true)) +
          ((1 / 4 : ℝ) • (B ⊗ₖ pureState (ketBool true)) +
           ((1 / 4 : ℝ) • (C ⊗ₖ pureState (ketBool false)) +
            (1 / 4 : ℝ) • (D ⊗ₖ pureState (ketBool false)))) =
          (1 / 4 : ℝ) • ((A + B) ⊗ₖ pureState (ketBool true)) +
          (1 / 4 : ℝ) • ((C + D) ⊗ₖ pureState (ketBool false)) := fun A B C D => by
        rw [Matrix.add_kronecker, Matrix.add_kronecker, smul_add, smul_add]; abel
      have hfactor2 : ∀ (A B C D : Matrix Bool Bool ℂ),
          (1 / 4 : ℝ) • (A ⊗ₖ pureState (ketBool false)) +
          ((1 / 4 : ℝ) • (B ⊗ₖ pureState (ketBool false)) +
           ((1 / 4 : ℝ) • (C ⊗ₖ pureState (ketBool true)) +
            (1 / 4 : ℝ) • (D ⊗ₖ pureState (ketBool true)))) =
          (1 / 4 : ℝ) • ((C + D) ⊗ₖ pureState (ketBool true)) +
          (1 / 4 : ℝ) • ((A + B) ⊗ₖ pureState (ketBool false)) := fun A B C D => by
        rw [Matrix.add_kronecker, Matrix.add_kronecker, smul_add, smul_add]; abel
      rw [hfactor, hfactor2]
      change (1 / 4 : ℝ) • ((pureState (ketBool false) + pureState (ketBool true)) ⊗ₖ _) +
        (1 / 4 : ℝ) • ((pureState ketPlus + pureState ketMinus) ⊗ₖ _) =
        (1 / 4 : ℝ) • ((pureState ketPlus + pureState ketMinus) ⊗ₖ _) +
        (1 / 4 : ℝ) • ((pureState (ketBool false) + pureState (ketBool true)) ⊗ₖ _)
      rw [hsum01, hsumpm]
    have hdist12 : D.conceptDist c₁ c₂ = 1 := by
      rw [D.conceptDist_eq_sum_of_subset hsupp]
      simp only [W4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h0p, h0m,
        h1p, h1m, hpm, or_self, not_false_eq_true, Finset.sum_singleton]
      rw [hprob_mem x0 (by simp [W4]), hprob_mem x1 (by simp [W4]),
        hprob_mem xp (by simp [W4]), hprob_mem xm (by simp [W4])]
      simp [c₁, c₂, h0p, h0m, h1p, h1m, h0p.symm, h0m.symm, h1p.symm, h1m.symm]
      norm_num
    obtain ⟨t, ht⟩ := (isQuantumPACLearnable_iff.mp hlearn) (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨L, hL⟩ := isQuantumPACLearnerFor_iff.mp ht
    have hhel := helstrom_from_disjoint_succ (hX := bb84Domain_norm) L
      (hL D c₁ (Set.mem_univ _)) (hL D c₂ (Set.mem_univ _))
      fun ω hle => by
        have htri := D.conceptDist_triangle c₁ (L.decode ω) c₂
        rw [D.conceptDist_comm c₁ (L.decode ω)] at htri
        linarith
    rw [hσ_eq, traceDistance_self] at hhel
    linarith
  exact ⟨hevc, hfin, hF_eq, hneg_lt, hnot_learn⟩

/-! ### Theorem 1 (`theorem_lower_bound`, `main.tex:234-254`, Appendix B) -/

/-- Unconditional per-pair Chernoff lower bound (`main.tex:648`): for any `(ε, δ)`-quantum PAC
learner with `t` samples (`0 < ε`, `0 < δ < 1 / 2`) and any qualifying pair `(D, c), (D', c')`
with `3 ε < dist_{D, D'}(c, c')` and `d_TV(D, D') ≤ ε / 2`,
`ln(1 / (4 δ (1 - δ))) ≤ 2 * t * C_Q(σ_D^c, σ_{D'}^{c'})`. -/
theorem chernoff_pair_lower_bound_of_isQuantumPACLearnerFor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} {t : ℕ} {ε δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hlearn : IsQuantumPACLearnerFor hX t ε δ C)
    {D D' : FinDist X} {c c' : X → Bool} (hc : c ∈ C) (hc' : c' ∈ C)
    (hdist : 3 * ε < D.minConceptDist D' c c') (htv : D.tvDist D' ≤ (3 * ε) / 6) :
    negLogENNReal (4 * δ * (1 - δ)) ≤
      (2 * (t : ℝ≥0∞)) * quantumChernoffDist (exampleState D c) (exampleState D' c') := by
  obtain ⟨L, hL⟩ := isQuantumPACLearnerFor_iff.mp hlearn
  have hhel := helstrom_from_disjoint_succ (hX := hX) L (hL D c hc) (hL D' c' hc') fun ω hle => by
    by_contra hle'
    push Not at hle'
    have hε0 : 0 ≤ ε := (D.conceptDist_nonneg (L.decode ω) c).trans hle
    have hdiff := D.abs_conceptDist_sub_le_tvDist D' (L.decode ω) c'
    have hDc' : D.conceptDist (L.decode ω) c' ≤ 2 * ε := by
      have := (abs_le.mp hdiff).2; linarith
    have htri := D.conceptDist_triangle c (L.decode ω) c'
    rw [D.conceptDist_comm c (L.decode ω)] at htri
    have hmin : D.minConceptDist D' c c' ≤ D.conceptDist c c' := D.minConceptDist_le_left D' c c'
    linarith
  have hσ := isDensityMatrix_exampleState hX D c
  have hσ' := isDensityMatrix_exampleState hX D' c'
  have htd := traceDistance_matrixTensorPower_le_sqrt_one_sub_quantumChernoffOverlap_pow t hσ hσ'
  have hQ0 := quantumChernoffOverlap_nonneg hσ.posSemidef.isHermitian hσ'.posSemidef.isHermitian
  have hQ1 := quantumChernoffOverlap_le_one hσ hσ'
  have hQpow : (quantumChernoffOverlap (exampleState D c) (exampleState D' c')) ^ (2 * t) ≤
      4 * δ * (1 - δ) :=
    pow_le_four_mul_of_one_sub_two_le_sqrt hδ_lt (pow_nonneg hQ0 _) (pow_le_one₀ hQ0 hQ1)
      (hhel.trans htd)
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have h4lt1 : 4 * δ * (1 - δ) < 1 := by nlinarith
  rw [quantumChernoffDist_eq_negLog, negLogENNReal_pos h4pos]
  by_cases hQpos : 0 < quantumChernoffOverlap (exampleState D c) (exampleState D' c')
  · by_cases hQlt1 : quantumChernoffOverlap (exampleState D c) (exampleState D' c') < 1
    · rw [negLogENNReal_pos hQpos,
        show (2 * (t : ℝ≥0∞)) = ENNReal.ofReal ((2 * t : ℕ) : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hlog := Real.log_le_log (pow_pos hQpos (2 * t)) hQpow
      rw [Real.log_pow] at hlog
      push_cast at hlog ⊢
      linarith
    · have hQeq1 : quantumChernoffOverlap (exampleState D c) (exampleState D' c') = 1 :=
        le_antisymm hQ1 (not_lt.mp hQlt1)
      rw [hQeq1, one_pow] at hQpow
      linarith
  · have hQ0' : quantumChernoffOverlap (exampleState D c) (exampleState D' c') = 0 :=
      le_antisymm (not_lt.mp hQpos) hQ0
    have ht_pos : 1 ≤ t := by
      by_contra h0t; have ht0 : t = 0 := by omega
      subst ht0; simp at hQpow; linarith
    rw [hQ0', negLogENNReal_zero]
    have h2t_ne : (2 * (t : ℝ≥0∞)) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h2 | ht0
      · norm_num at h2
      · have : t = 0 := Nat.cast_eq_zero.mp ht0
        omega
    rw [ENNReal.mul_top h2t_ne]
    exact le_top

/-- Unconditional `Λ_C(3 ε)` sample-complexity lower bound (`main.tex:654`, holds for EVERY
concept class `C` without `IsNontrivial C`): for all `0 < ε` and `0 < δ < 1 / 2`,
`ln(1 / (4 δ (1 - δ))) / (2 * Λ_C(3 ε)) ≤ t_{Q, C}(ε, δ)`. -/
theorem lambda_sample_complexity_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} {ε δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 2) :
    negLogENNReal (4 * δ * (1 - δ)) / (2 * lambdaFunc C (3 * ε)) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
  by_cases hLtop : lambdaFunc C (3 * ε) = ⊤
  · rw [hLtop, ENNReal.mul_top (by norm_num), ENNReal.div_top]; exact bot_le
  refine le_quantumSampleComplexity_toENNReal fun t ht => ?_
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have h4lt1 : 4 * δ * (1 - δ) < 1 := by nlinarith
  have hpos : 0 < negLogENNReal (4 * δ * (1 - δ)) := by
    rw [negLogENNReal_pos h4pos]
    exact ENNReal.ofReal_pos.mpr (neg_pos.mpr (Real.log_neg h4pos h4lt1))
  have ht_pos : 1 ≤ t := by
    by_contra h0t
    have ht0 : t = 0 := by omega
    subst ht0
    have hex : ∃ (D D' : FinDist X) (c c' : X → Bool), c ∈ C ∧ c' ∈ C ∧
        3 * ε < D.minConceptDist D' c c' ∧ D.tvDist D' ≤ (3 * ε) / 6 := by
      by_contra hall
      push Not at hall
      have htop' : lambdaFunc C (3 * ε) = ⊤ :=
        top_unique (le_lambdaFunc fun D D' c c' hc hc' hdist htv =>
          absurd htv (not_le.mpr (hall D D' c c' hc hc' hdist)))
      exact hLtop htop'
    obtain ⟨D, D', c, c', hc, hc', hdist, htv⟩ := hex
    have hle := chernoff_pair_lower_bound_of_isQuantumPACLearnerFor hδ0 hδ_lt ht hc hc' hdist htv
    rw [Nat.cast_zero, mul_zero, zero_mul, le_zero_iff] at hle
    exact hpos.ne' hle
  have h2t0 : (2 * (t : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hmul_le : negLogENNReal (4 * δ * (1 - δ)) ≤
      (2 * (t : ℝ≥0∞)) * lambdaFunc C (3 * ε) := by
    rw [mul_comm (2 * (t : ℝ≥0∞)),
      ← ENNReal.div_le_iff h2t0 (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top t))]
    refine le_lambdaFunc fun D D' c c' hc hc' hdist htv => ?_
    rw [ENNReal.div_le_iff h2t0 (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top t)),
      mul_comm _ (2 * (t : ℝ≥0∞))]
    exact chernoff_pair_lower_bound_of_isQuantumPACLearnerFor hδ0 hδ_lt ht hc hc' hdist htv
  by_cases hL0 : lambdaFunc C (3 * ε) = 0
  · exfalso
    rw [hL0, mul_zero] at hmul_le
    exact not_lt_of_ge hmul_le hpos
  · have h2L0 : 2 * lambdaFunc C (3 * ε) ≠ 0 := mul_ne_zero (by norm_num) hL0
    have h2Lt : 2 * lambdaFunc C (3 * ε) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hLtop
    rw [ENNReal.div_le_iff h2L0 h2Lt]
    calc
      negLogENNReal (4 * δ * (1 - δ)) ≤ (2 * (t : ℝ≥0∞)) * lambdaFunc C (3 * ε) := hmul_le
      _ = (t : ℝ≥0∞) * (2 * lambdaFunc C (3 * ε)) := by ring

/-- **Theorem 1 (`theorem_lower_bound`, `main.tex:234-254`)**, repaired with `IsNontrivial C`
(automatic whenever `2 ≤ evcDim C`): for `0 < ε ≤ 1 / 8` and `0 < δ ≤ 1 / 100`, with universal
constant `c_L = 1 / 256`,
`c_L * (d / ε + ln(1 / δ) * (1 / ε + 1 / Λ_C(3 ε))) ≤ t_{Q, C}(ε, δ)`. -/
theorem theorem_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hnt : IsNontrivial C)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ENNReal.ofReal (1 / 256) *
        ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
          ENNReal.ofReal (Real.log (1 / δ)) *
            ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
              (1 : ℝ≥0∞) / lambdaFunc C (3 * ε))) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
  have hcl := classical_sample_complexity_lower_bound (hX := hX) hnt hε0 hε_le hδ0 hδ_le
  have hqu := lambda_sample_complexity_lower_bound (hX := hX) (C := C) (ε := ε) hδ0 (by linarith)
  have h4pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hhalf_log : ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) ≤
      negLogENNReal (4 * δ * (1 - δ)) := by
    rw [negLogENNReal_pos h4pos]
    exact ENNReal.ofReal_le_ofReal (half_log_inv_le_negLog_four_delta hδ0 hδ_le)
  have hqu2 : ENNReal.ofReal (1 / 4) *
      (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / lambdaFunc C (3 * ε))) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
    calc
      ENNReal.ofReal (1 / 4) *
          (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / lambdaFunc C (3 * ε)))
          = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.log (1 / δ))) /
              (2 * lambdaFunc C (3 * ε)) := by
        rw [show ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞)⁻¹ by
          rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]; norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num]
        rw [one_div (lambdaFunc C (3 * ε)), ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        ring
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 / δ)) / (2 * lambdaFunc C (3 * ε)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ negLogENNReal (4 * δ * (1 - δ)) / (2 * lambdaFunc C (3 * ε)) :=
        ENNReal.div_le_div_right hhalf_log _
      _ ≤ (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := hqu
  set T : ℝ≥0∞ := (quantumSampleComplexity hX C ε δ : ℝ≥0∞)
  have hA : ENNReal.ofReal (1 / 256) *
      ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
        ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / ENNReal.ofReal ε)) ≤
      ENNReal.ofReal (1 / 2) * T := by
    have hsplit : (evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
        ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / ENNReal.ofReal ε) =
        ((evcDim C : ℝ≥0∞) + ENNReal.ofReal (Real.log (1 / δ))) / ENNReal.ofReal ε := by
      rw [mul_one_div, ENNReal.add_div]
    rw [hsplit, show ENNReal.ofReal (1 / 256) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 128) by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num, mul_assoc]
    exact mul_le_mul_right hcl _
  have hB : ENNReal.ofReal (1 / 256) *
      (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / lambdaFunc C (3 * ε))) ≤
      ENNReal.ofReal (1 / 2) * T := by
    have hc : ENNReal.ofReal (1 / 256) ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc
      _ ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 4)) *
            (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / lambdaFunc C (3 * ε))) :=
        mul_le_mul_left hc _
      _ = ENNReal.ofReal (1 / 2) *
            (ENNReal.ofReal (1 / 4) *
              (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / lambdaFunc C (3 * ε)))) := by
        rw [mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 2) * T := mul_le_mul_right hqu2 _
  have hsum : ENNReal.ofReal (1 / 2) * T + ENNReal.ofReal (1 / 2) * T = T := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  calc
    ENNReal.ofReal (1 / 256) *
        ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
          ENNReal.ofReal (Real.log (1 / δ)) *
            ((1 : ℝ≥0∞) / ENNReal.ofReal ε + (1 : ℝ≥0∞) / lambdaFunc C (3 * ε)))
      = ENNReal.ofReal (1 / 256) *
          ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
            ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / ENNReal.ofReal ε)) +
        ENNReal.ofReal (1 / 256) *
          (ENNReal.ofReal (Real.log (1 / δ)) * ((1 : ℝ≥0∞) / lambdaFunc C (3 * ε))) := by ring
    _ ≤ ENNReal.ofReal (1 / 2) * T + ENNReal.ofReal (1 / 2) * T := add_le_add hA hB
    _ = T := hsum

/-- Corollary of Theorem 1: when `2 ≤ evcDim C`, `IsNontrivial C` holds automatically. -/
theorem theorem_lower_bound_of_two_le_evcDim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} (hd : (2 : ℕ∞) ≤ evcDim C)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ENNReal.ofReal (1 / 256) *
        ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
          ENNReal.ofReal (Real.log (1 / δ)) *
            ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
              (1 : ℝ≥0∞) / lambdaFunc C (3 * ε))) ≤
      (quantumSampleComplexity hX C ε δ : ℝ≥0∞) :=
  theorem_lower_bound (isNontrivial_of_two_le_evcDim hd) hε0 hε_le hδ0 hδ_le

/-- Remark (`main.tex:261`): if `c, c' ∈ C` satisfy `dist_D(c, c') = α₀ > 0` and
`σ_D^c = σ_D^{c'}`, then `Λ_C(α) = 0` for all `α < α₀`, hence `t_{Q, C}(ε, δ) = ⊤` for all
`0 < ε < α₀ / 3` and `0 < δ < 1 / 2`, and `C` is not quantum PAC-learnable. -/
theorem not_isQuantumPACLearnable_of_exampleState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} {D : FinDist X} {c c' : X → Bool}
    (hc : c ∈ C) (hc' : c' ∈ C) (hpos : 0 < D.conceptDist c c')
    (hσ : exampleState D c = exampleState D c') :
    (∀ α : ℝ, 0 ≤ α → α < D.conceptDist c c' → lambdaFunc C α = 0) ∧
    ¬ IsQuantumPACLearnable hX C := by
  have hlam : ∀ α : ℝ, 0 ≤ α → α < D.conceptDist c c' → lambdaFunc C α = 0 := by
    intro α hα0 hlt
    refine le_antisymm ?_ bot_le
    have hle := lambdaFunc_le (C := C) (α := α) (D := D) (D' := D) hc hc'
      (by rw [D.minConceptDist_self]; exact hlt) (by rw [D.tvDist_self]; linarith)
    have hself : quantumChernoffDist (exampleState D c') (exampleState D c') = 0 := by
      have hle0 := quantumChernoffDist_le_negLog_one_sub_traceDistance
        (isDensityMatrix_exampleState hX D c') (isDensityMatrix_exampleState hX D c')
      rw [traceDistance_self, sub_zero, negLogENNReal_one] at hle0
      exact le_antisymm hle0 bot_le
    rw [hσ, hself] at hle
    exact hle
  refine ⟨hlam, fun hlearn => ?_⟩
  let ε := min (1 / 2) (D.conceptDist c c' / 6)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h3ε : 3 * ε < D.conceptDist c c' := by
    have : ε ≤ D.conceptDist c c' / 6 := min_le_right _ _
    linarith
  obtain ⟨t, ht⟩ := (isQuantumPACLearnable_iff.mp hlearn) ε (1 / 4) hε0 hε1
    (by norm_num) (by norm_num)
  have hlb := lambda_sample_complexity_lower_bound (hX := hX) (C := C) (ε := ε)
    (δ := 1 / 4) (by norm_num) (by norm_num)
  rw [hlam (3 * ε) (by positivity) h3ε, mul_zero] at hlb
  have h4pos : (0 : ℝ) < 4 * (1 / 4) * (1 - 1 / 4) := by norm_num
  have hne0 : negLogENNReal (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ≠ 0 := by
    rw [negLogENNReal_pos h4pos]
    exact (ENNReal.ofReal_pos.mpr (neg_pos.mpr (Real.log_neg h4pos (by norm_num)))).ne'
  rw [ENNReal.div_zero hne0] at hlb
  have hle_t : (quantumSampleComplexity hX C ε (1 / 4) : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
    exact_mod_cast quantumSampleComplexity_le_of_isLearner ht
  exact ENNReal.natCast_ne_top t (top_unique (hlb.trans hle_t))

/-- **Case-1 refutation of unguarded Theorem 1 (`main.tex:234-254`)**: without `IsNontrivial C`,
there is a concept class `C` (`evcDim C = 1`) that violates
`c_L * (d / ε + ln(1 / δ) * (1 / ε + 1 / Λ_C(3 ε))) ≤ t_{Q, C}(ε, δ)` for every `c_L > 0`. -/
theorem theorem_lower_bound_counterexample_trivial :
    ∀ cL : ℝ, 0 < cL →
      ∃ (X : Set (EuclideanSpace ℂ Bool)) (hX : ∀ ψ ∈ X, ‖ψ‖ = 1) (C : ConceptClass X Bool),
        ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧
          (quantumSampleComplexity hX C ε δ : ℝ≥0∞) <
            ENNReal.ofReal cL *
              ((evcDim C : ℝ≥0∞) / ENNReal.ofReal ε +
                ENNReal.ofReal (Real.log (1 / δ)) *
                  ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
                    (1 : ℝ≥0∞) / lambdaFunc C (3 * ε))) := by
  intro cL hcL
  refine ⟨orthDomain, orthDomain_norm, trivialOppositeClass,
    min (1 / 8) (cL / 2), 1 / 100, lt_min (by norm_num) (by positivity),
    min_le_left _ _, by norm_num, le_rfl, ?_⟩
  set ε := min (1 / 8 : ℝ) (cL / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ cL / 2 := min_le_right _ _
  have hq_le : (quantumSampleComplexity orthDomain_norm trivialOppositeClass ε (1 / 100) : ℝ≥0∞) ≤
      (1 : ℝ≥0∞) := by
    exact_mod_cast quantumSampleComplexity_le_of_isLearner
      (trivialOppositeClass_learner ε (1 / 100) hε0 (by norm_num))
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal cL *
      ((evcDim trivialOppositeClass : ℝ≥0∞) / ENNReal.ofReal ε) := by
    rw [trivialOppositeClass_has_opp_and_evcDim.2, ENat.toENNReal_one,
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_div_of_pos hε0,
      ← ENNReal.ofReal_mul hcL.le]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    rw [mul_one_div, lt_div_iff₀ hε0]
    linarith
  calc
    (quantumSampleComplexity orthDomain_norm trivialOppositeClass ε (1 / 100) : ℝ≥0∞) ≤ 1 := hq_le
    _ < ENNReal.ofReal cL * ((evcDim trivialOppositeClass : ℝ≥0∞) / ENNReal.ofReal ε) := hlt
    _ ≤ ENNReal.ofReal cL *
          ((evcDim trivialOppositeClass : ℝ≥0∞) / ENNReal.ofReal ε +
            ENNReal.ofReal (Real.log (1 / (1 / 100))) *
              ((1 : ℝ≥0∞) / ENNReal.ofReal ε +
                (1 : ℝ≥0∞) / lambdaFunc trivialOppositeClass (3 * ε))) :=
      mul_le_mul_right le_self_add _

end Papers.arxiv_2607_07572
