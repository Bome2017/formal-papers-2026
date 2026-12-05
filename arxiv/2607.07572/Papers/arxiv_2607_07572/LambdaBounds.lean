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
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_07572.QuantumChernoff

/-!
# Properties of `Λ_C(α)` (Propositions 4–6)

This module formalizes Propositions 4, 5, and 6 of Section 3 (`main.tex:265-360`,
Appendix C `main.tex:660-760`) of `arXiv:2607.07572`.

## Main results

* `proposition_lambda_two_state`: **Proposition 4** (`proposition_example`, `main.tex:265-272`),
  `min (-ln F) (α (1 - F)) ≤ Λ_C(α) ≤ -ln F` for `C = 2^{{|ψ₀⟩, |ψ₁⟩}}`.
* `proposition_lambda_upper_bound`: **Proposition 5** (`upper_bound_proposition`,
  `main.tex:280-320`), `Λ_C(α) ≤ min (-ln F) (2 α)` whenever `2 ≤ evcDim C` and `0 ≤ α ≤ 1 / 2`.
* `proposition_lambda_le_mixedOppositeBound`: **Proposition 6** (`main.tex:350-359`),
  `Λ_C(α) ≤ B_C` for `0 ≤ α < 1`.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Shared pure-state `posPow` and Chernoff helpers -/

private theorem posPow_smul_pureState {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ψ : EuclideanSpace ℂ κ} (hψ : ‖ψ‖ = 1) {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    posPow (c • pureState ψ) s = (if 0 < c then c ^ s else 0) • pureState ψ := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_left hpos, posPow_smul_pos (posSemidef_pureState ψ) hpos s, posPow_pureState hψ s]

private theorem re_trace_pureState_mul_pureState {κ : Type*} [Fintype κ]
    (ψ φ : EuclideanSpace ℂ κ) :
    (pureState ψ * pureState φ).trace.re = ‖inner ℂ ψ φ‖ ^ 2 := by
  have htr : (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : pureState ψ * pureState φ =
        (inner ℂ ψ φ) • vecMulVec ψ.ofLp (star φ.ofLp) := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
    have hdot : ψ.ofLp ⬝ᵥ star φ.ofLp = star (inner ℂ ψ φ) := by
      simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
        Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hdot, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [htr, Complex.ofReal_re]

private theorem exampleState_twoPoint_eq {ι : Type*}
    {X : Set (EuclideanSpace ℂ ι)} {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : X → Bool) :
    exampleState (FinDist.twoPoint hne hp0 hp1) c =
      p • (pureState x₀.1 ⊗ₖ pureState (ketBool (c x₀))) +
      (1 - p) • (pureState x₁.1 ⊗ₖ pureState (ketBool (c x₁))) := by
  classical
  have hsub : (FinDist.twoPoint hne hp0 hp1).supp ⊆ {x₀, x₁} := fun z hz => by
    have := FinDist.twoPoint_supp_subset hne hp0 hp1 hz; simpa using this
  rw [exampleState_eq_sum_of_subset _ hsub c, Finset.sum_pair hne,
    FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd]

private theorem quantumChernoffDist_oppositePair_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    {x₀ x₁ : X} (hne : x₀ ≠ x₁) {c c' : X → Bool}
    (hc0 : c x₀ = true) (hc1 : c x₁ = false) (hc'0 : c' x₀ = false) (hc'1 : c' x₁ = true) :
    let D := FinDist.twoPoint hne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    quantumChernoffDist (exampleState D c) (exampleState D c') =
      negLogENNReal (‖inner ℂ x₀.1 x₁.1‖ ^ 2) := by
  intro D
  have hσ₁ : exampleState D c =
      ((1 / 2 : ℝ) • pureState x₁.1) ⊗ₖ pureState (ketBool false) +
      ((1 / 2 : ℝ) • pureState x₀.1) ⊗ₖ pureState (ketBool true) := by
    rw [exampleState_twoPoint_eq hne _ _ c, hc0, hc1, Matrix.smul_kronecker, Matrix.smul_kronecker,
      add_comm]
    norm_num
  have hσ₂ : exampleState D c' =
      ((1 / 2 : ℝ) • pureState x₀.1) ⊗ₖ pureState (ketBool false) +
      ((1 / 2 : ℝ) • pureState x₁.1) ⊗ₖ pureState (ketBool true) := by
    rw [exampleState_twoPoint_eq hne _ _ c', hc'0, hc'1, Matrix.smul_kronecker,
      Matrix.smul_kronecker]
    norm_num
  have htr : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (posPow (exampleState D c) s * posPow (exampleState D c') (1 - s)).trace.re =
        ‖inner ℂ x₀.1 x₁.1‖ ^ 2 := by
    intro s _
    have hA1 : ((1 / 2 : ℝ) • pureState x₁.1).IsHermitian :=
      ((posSemidef_pureState x₁.1).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).isHermitian
    have hB1 : ((1 / 2 : ℝ) • pureState x₀.1).IsHermitian :=
      ((posSemidef_pureState x₀.1).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).isHermitian
    rw [hσ₁, hσ₂, re_trace_posPow_block_kronecker hA1 hB1 hB1 hA1 s,
      posPow_smul_pureState (hX x₁.1 x₁.2) (by norm_num) s,
      posPow_smul_pureState (hX x₀.1 x₀.2) (by norm_num) (1 - s),
      posPow_smul_pureState (hX x₀.1 x₀.2) (by norm_num) s,
      posPow_smul_pureState (hX x₁.1 x₁.2) (by norm_num) (1 - s)]
    simp only [show (0 : ℝ) < 1 / 2 by norm_num, ite_true, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, trace_smul, Complex.smul_re, smul_eq_mul, re_trace_pureState_mul_pureState,
      norm_inner_symm x₁.1 x₀.1]
    have hpow : (1 / 2 : ℝ) ^ (1 - s) * (1 / 2 : ℝ) ^ s = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
    rw [hpow]; ring
  have hQ : quantumChernoffOverlap (exampleState D c) (exampleState D c') =
      ‖inner ℂ x₀.1 x₁.1‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · calc
        quantumChernoffOverlap (exampleState D c) (exampleState D c') ≤
            (posPow (exampleState D c) (1 / 2) *
              posPow (exampleState D c') (1 - 1 / 2)).trace.re :=
          quantumChernoffOverlap_le (isDensityMatrix_exampleState hX D c).posSemidef.isHermitian
            (isDensityMatrix_exampleState hX D c').posSemidef.isHermitian
            ⟨by norm_num, by norm_num⟩
        _ = ‖inner ℂ x₀.1 x₁.1‖ ^ 2 := htr (1 / 2) ⟨by norm_num, by norm_num⟩
    · exact le_quantumChernoffOverlap fun s hs => (htr s hs).ge
  rw [quantumChernoffDist_eq_negLog, hQ]

private theorem lambdaFunc_le_negLog_of_isOppositePair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    {C : ConceptClass X Bool} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ψ ψ' : X} (hopp : IsOppositePair C ψ ψ') :
    lambdaFunc C α ≤ negLogENNReal (‖inner ℂ ψ.1 ψ'.1‖ ^ 2) := by
  obtain ⟨c, hc, c', hc', hc1, hc2, hc3, hc4⟩ := isOppositePair_iff.mp hopp
  have hne : ψ ≠ ψ' := fun h => by rw [h, hc3] at hc1; cases hc1
  let D := FinDist.twoPoint hne (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hsub : D.supp ⊆ {ψ, ψ'} := fun z hz => by
    have := FinDist.twoPoint_supp_subset hne (by norm_num) (by norm_num) hz; simpa using this
  have hdist : D.conceptDist c c' = 1 := by
    rw [D.conceptDist_eq_sum_of_subset hsub, Finset.sum_pair hne,
      FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd]
    simp [hc1, hc2, hc3, hc4]
  have hle := lambdaFunc_le (C := C) (α := α) (D := D) (D' := D) hc hc'
    (by rw [D.minConceptDist_self, hdist]; exact hα1)
    (by rw [D.tvDist_self]; linarith)
  rw [quantumChernoffDist_oppositePair_uniform hX hne hc1 hc3 hc4 hc2] at hle
  exact hle

/-! ### Proposition 4 (`proposition_example`, `main.tex:265-272`, Appendix C) -/

private theorem twoPoint_chernoff_single_disagree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    {u v : X} (huv : u ≠ v) (hX2 : ∀ x : X, x = u ∨ x = v)
    {D D' : FinDist X} {c c' : X → Bool} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hdist : α < D.minConceptDist D' c c')
    (hcu : c u = c' u) (hcv : c v ≠ c' v) (hc_const : c u = c v) :
    ENNReal.ofReal (α * (1 - ‖inner ℂ u.1 v.1‖ ^ 2)) ≤
      quantumChernoffDist (exampleState D c) (exampleState D' c') := by
  have hsuppD : D.supp ⊆ {u, v} := fun z _ => by
    rcases hX2 z with rfl | rfl <;> simp
  have hsuppD' : D'.supp ⊆ {u, v} := fun z _ => by
    rcases hX2 z with rfl | rfl <;> simp
  have hsumD : D.prob u + D.prob v = 1 := by
    have := D.sum_prob_of_supp_subset hsuppD
    rwa [Finset.sum_pair huv] at this
  have hpv_gt : α < D.prob v := by
    have hDdist : D.conceptDist c c' = D.prob v := by
      rw [D.conceptDist_eq_sum_of_subset hsuppD, Finset.sum_pair huv]
      simp [hcu, hcv]
    have hmin : D.minConceptDist D' c c' ≤ D.conceptDist c c' := D.minConceptDist_le_left D' c c'
    linarith
  have hF_le : ‖inner ℂ u.1 v.1‖ ^ 2 ≤ 1 := by
    have h1 : ‖inner ℂ u.1 v.1‖ ≤ 1 := by
      calc
        ‖inner ℂ u.1 v.1‖ ≤ ‖u.1‖ * ‖v.1‖ := norm_inner_le_norm u.1 v.1
        _ = 1 := by rw [hX u.1 u.2, hX v.1 v.2, mul_one]
    nlinarith [norm_nonneg (inner ℂ u.1 v.1)]
  have hF_nn : 0 ≤ ‖inner ℂ u.1 v.1‖ ^ 2 := sq_nonneg _
  -- Compute `Re Tr(posPow (exampleState D c) 1 * posPow (exampleState D' c') 0)`.
  set M := D.prob u • pureState u.1 + D.prob v • pureState v.1
  have hM_psd : M.PosSemidef :=
    ((posSemidef_pureState u.1).smul (D.prob_nonneg u)).add
      ((posSemidef_pureState v.1).smul (D.prob_nonneg v))
  have hA' : (D'.prob u • pureState u.1).IsHermitian :=
    ((posSemidef_pureState u.1).smul (D'.prob_nonneg u)).isHermitian
  have hB' : (D'.prob v • pureState v.1).IsHermitian :=
    ((posSemidef_pureState v.1).smul (D'.prob_nonneg v)).isHermitian
  have htr_le : (posPow (exampleState D c) 1 * posPow (exampleState D' c') 0).trace.re ≤
      1 - α * (1 - ‖inner ℂ u.1 v.1‖ ^ 2) := by
    have hblock : (posPow (exampleState D c) 1 * posPow (exampleState D' c') 0).trace.re =
        (posPow M 1 * posPow (D'.prob u • pureState u.1) 0).trace.re := by
      cases hcb : c u
      · have hcv0 : c v = false := by rw [← hc_const, hcb]
        have hc'u0 : c' u = false := by rw [← hcu, hcb]
        have hc'v1 : c' v = true := by cases h : c' v <;> simp_all
        have hσ₁ : exampleState D c =
            M ⊗ₖ pureState (ketBool false) + (0 : Matrix ι ι ℂ) ⊗ₖ pureState (ketBool true) := by
          rw [exampleState_eq_sum_of_subset D hsuppD c, Finset.sum_pair huv, hcb, hcv0,
            Matrix.zero_kronecker, add_zero, Matrix.add_kronecker, Matrix.smul_kronecker,
            Matrix.smul_kronecker]
        have hσ₂ : exampleState D' c' =
            (D'.prob u • pureState u.1) ⊗ₖ pureState (ketBool false) +
            (D'.prob v • pureState v.1) ⊗ₖ pureState (ketBool true) := by
          rw [exampleState_eq_sum_of_subset D' hsuppD' c', Finset.sum_pair huv, hc'u0, hc'v1,
            Matrix.smul_kronecker, Matrix.smul_kronecker]
        rw [hσ₁, hσ₂, show (0 : ℝ) = 1 - 1 by norm_num,
          re_trace_posPow_block_kronecker hM_psd.isHermitian isHermitian_zero hA' hB' 1]
        simp
      · have hcv1 : c v = true := by rw [← hc_const, hcb]
        have hc'u1 : c' u = true := by rw [← hcu, hcb]
        have hc'v0 : c' v = false := by cases h : c' v <;> simp_all
        have hσ₁ : exampleState D c =
            (0 : Matrix ι ι ℂ) ⊗ₖ pureState (ketBool false) + M ⊗ₖ pureState (ketBool true) := by
          rw [exampleState_eq_sum_of_subset D hsuppD c, Finset.sum_pair huv, hcb, hcv1,
            Matrix.zero_kronecker, zero_add, Matrix.add_kronecker, Matrix.smul_kronecker,
            Matrix.smul_kronecker]
        have hσ₂ : exampleState D' c' =
            (D'.prob v • pureState v.1) ⊗ₖ pureState (ketBool false) +
            (D'.prob u • pureState u.1) ⊗ₖ pureState (ketBool true) := by
          rw [exampleState_eq_sum_of_subset D' hsuppD' c', Finset.sum_pair huv, hc'u1, hc'v0,
            Matrix.smul_kronecker, Matrix.smul_kronecker, add_comm]
        rw [hσ₁, hσ₂, show (0 : ℝ) = 1 - 1 by norm_num,
          re_trace_posPow_block_kronecker isHermitian_zero hM_psd.isHermitian hB' hA' 1]
        simp
    rw [hblock, posPow_one hM_psd, posPow_smul_pureState (hX u.1 u.2) (D'.prob_nonneg u) 0]
    by_cases hqu : 0 < D'.prob u
    · rw [ite_eq_left hqu, Real.rpow_zero, one_smul]
      simp only [M, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
        Complex.smul_re, smul_eq_mul, re_trace_pureState_mul_pureState]
      have huu : ‖inner ℂ u.1 u.1‖ ^ 2 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hX u.1 u.2]; simp
      rw [huu, norm_inner_symm v.1 u.1]
      nlinarith
    · rw [ite_eq_right hqu, zero_smul, Matrix.mul_zero, trace_zero, Complex.zero_re]
      nlinarith
  have hQ_le : quantumChernoffOverlap (exampleState D c) (exampleState D' c') ≤
      1 - α * (1 - ‖inner ℂ u.1 v.1‖ ^ 2) :=
    (quantumChernoffOverlap_le (isDensityMatrix_exampleState hX D c).posSemidef.isHermitian
      (isDensityMatrix_exampleState hX D' c').posSemidef.isHermitian ⟨zero_le_one, le_rfl⟩).trans
      (by simpa using htr_le)
  have hpos : 0 < 1 - α * (1 - ‖inner ℂ u.1 v.1‖ ^ 2) := by nlinarith
  rw [quantumChernoffDist_eq_negLog]
  refine le_trans ?_ (negLogENNReal_antitone hQ_le)
  rw [negLogENNReal_pos hpos]
  apply ENNReal.ofReal_le_ofReal
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- **Proposition 4 (`proposition_example`, `main.tex:265-272`, Appendix C)**:
for `X = {ψ₀, ψ₁}` with `ψ₀ ≠ ψ₁`, `C = 2^X`, and `0 ≤ α < 1`,
`min (-ln F) (α (1 - F)) ≤ Λ_C(α) ≤ -ln F`. -/
theorem proposition_lambda_two_state {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ₀ ψ₁ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) (hψne : ψ₀ ≠ ψ₁)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let X : Set (EuclideanSpace ℂ ι) := {ψ₀, ψ₁}
    let C : ConceptClass X Bool := Set.univ
    min (negLogENNReal (maxOppositeFidelity C))
        (ENNReal.ofReal (α * (1 - maxOppositeFidelity C))) ≤ lambdaFunc C α ∧
      lambdaFunc C α ≤ negLogENNReal (maxOppositeFidelity C) := by
  classical
  intro X C
  have hX : ∀ ψ ∈ X, ‖ψ‖ = 1 := by rintro ψ (rfl | rfl) <;> assumption
  let x₀ : X := ⟨ψ₀, Or.inl rfl⟩
  let x₁ : X := ⟨ψ₁, Or.inr rfl⟩
  have hxne : x₀ ≠ x₁ := fun h => hψne (congrArg Subtype.val h)
  have hX2 : ∀ x : X, x = x₀ ∨ x = x₁ := fun x => by
    rcases x.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hF_eq : maxOppositeFidelity C = ‖inner ℂ ψ₀ ψ₁‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · refine maxOppositeFidelity_le_of_forall (sq_nonneg _) fun a b hab => ?_
      obtain ⟨c, -, c', -, hc1, hc2, hc3, -⟩ := isOppositePair_iff.mp hab
      have hne : a ≠ b := fun h => by rw [h, hc3] at hc1; cases hc1
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
      · rw [ha, hb]
      · rw [ha, hb, norm_inner_symm]
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
    · refine le_maxOppositeFidelity hX (ψ := x₀) (ψ' := x₁) ?_
      rw [isOppositePair_iff]
      exact ⟨fun x => decide (x = x₀), Set.mem_univ _, fun x => decide (x = x₁), Set.mem_univ _,
        by simp, by simp, by simp [hxne.symm], by simp [hxne]⟩
  have hF_le : ‖inner ℂ ψ₀ ψ₁‖ ^ 2 ≤ 1 := by
    have h1 : ‖inner ℂ ψ₀ ψ₁‖ ≤ 1 := by
      calc
        ‖inner ℂ ψ₀ ψ₁‖ ≤ ‖ψ₀‖ * ‖ψ₁‖ := norm_inner_le_norm ψ₀ ψ₁
        _ = 1 := by rw [hψ₀, hψ₁, mul_one]
    nlinarith [norm_nonneg (inner ℂ ψ₀ ψ₁)]
  constructor
  · rw [hF_eq]
    refine le_lambdaFunc fun D D' c c' _ _ hdist _ => ?_
    have hsuppD : D.supp ⊆ {x₀, x₁} := fun z _ => by rcases hX2 z with rfl | rfl <;> simp
    have hsuppD' : D'.supp ⊆ {x₀, x₁} := fun z _ => by rcases hX2 z with rfl | rfl <;> simp
    have hsumD : D.prob x₀ + D.prob x₁ = 1 := by
      have := D.sum_prob_of_supp_subset hsuppD; rwa [Finset.sum_pair hxne] at this
    have hsumD' : D'.prob x₀ + D'.prob x₁ = 1 := by
      have := D'.sum_prob_of_supp_subset hsuppD'; rwa [Finset.sum_pair hxne] at this
    -- Helper for opposite non-constant concepts via `s = 1 / 2` and AM-GM.
    have hopp_case : ∀ {D₁ D₂ : FinDist X} {f g : X → Bool},
        f x₀ = true → f x₁ = false → g x₀ = false → g x₁ = true →
        negLogENNReal (‖inner ℂ ψ₀ ψ₁‖ ^ 2) ≤
          quantumChernoffDist (exampleState D₁ f) (exampleState D₂ g) := by
      intro D₁ D₂ f g hf0 hf1 hg0 hg1
      have hsupp1 : D₁.supp ⊆ {x₀, x₁} := fun z _ => by rcases hX2 z with rfl | rfl <;> simp
      have hsupp2 : D₂.supp ⊆ {x₀, x₁} := fun z _ => by rcases hX2 z with rfl | rfl <;> simp
      have hsum1 : D₁.prob x₀ + D₁.prob x₁ = 1 := by
        have := D₁.sum_prob_of_supp_subset hsupp1; rwa [Finset.sum_pair hxne] at this
      have hsum2 : D₂.prob x₀ + D₂.prob x₁ = 1 := by
        have := D₂.sum_prob_of_supp_subset hsupp2; rwa [Finset.sum_pair hxne] at this
      have hσ₁ : exampleState D₁ f =
          (D₁.prob x₁ • pureState ψ₁) ⊗ₖ pureState (ketBool false) +
          (D₁.prob x₀ • pureState ψ₀) ⊗ₖ pureState (ketBool true) := by
        rw [exampleState_eq_sum_of_subset D₁ hsupp1 f, Finset.sum_pair hxne, hf0, hf1,
          Matrix.smul_kronecker, Matrix.smul_kronecker, add_comm]
      have hσ₂ : exampleState D₂ g =
          (D₂.prob x₀ • pureState ψ₀) ⊗ₖ pureState (ketBool false) +
          (D₂.prob x₁ • pureState ψ₁) ⊗ₖ pureState (ketBool true) := by
        rw [exampleState_eq_sum_of_subset D₂ hsupp2 g, Finset.sum_pair hxne, hg0, hg1,
          Matrix.smul_kronecker, Matrix.smul_kronecker]
      have hQ_le : quantumChernoffOverlap (exampleState D₁ f) (exampleState D₂ g) ≤
          ‖inner ℂ ψ₀ ψ₁‖ ^ 2 := by
        refine (quantumChernoffOverlap_le (s := 1 / 2)
          (isDensityMatrix_exampleState hX D₁ f).posSemidef.isHermitian
          (isDensityMatrix_exampleState hX D₂ g).posSemidef.isHermitian
          ⟨by norm_num, by norm_num⟩).trans ?_
        have hA1 := ((posSemidef_pureState ψ₁).smul (D₁.prob_nonneg x₁)).isHermitian
        have hB1 := ((posSemidef_pureState ψ₀).smul (D₁.prob_nonneg x₀)).isHermitian
        have hA2 := ((posSemidef_pureState ψ₀).smul (D₂.prob_nonneg x₀)).isHermitian
        have hB2 := ((posSemidef_pureState ψ₁).smul (D₂.prob_nonneg x₁)).isHermitian
        rw [hσ₁, hσ₂,
          re_trace_posPow_block_kronecker hA1 hB1 hA2 hB2 (1 / 2),
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
          posPow_smul_pureState hψ₁ (D₁.prob_nonneg x₁) (1 / 2),
          posPow_smul_pureState hψ₀ (D₂.prob_nonneg x₀) (1 / 2),
          posPow_smul_pureState hψ₀ (D₁.prob_nonneg x₀) (1 / 2),
          posPow_smul_pureState hψ₁ (D₂.prob_nonneg x₁) (1 / 2)]
        have hprod_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
            (if 0 < a then a ^ (1 / 2 : ℝ) else 0) * (if 0 < b then b ^ (1 / 2 : ℝ) else 0) ≤
              (a + b) / 2 := fun a b ha hb => by
          by_cases ha' : 0 < a
          · by_cases hb' : 0 < b
            · rw [ite_eq_left ha', ite_eq_left hb', ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
              nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
            · rw [ite_eq_right hb', mul_zero]; linarith
          · rw [ite_eq_right ha', zero_mul]; linarith
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Complex.smul_re,
          smul_eq_mul, re_trace_pureState_mul_pureState, norm_inner_symm ψ₁ ψ₀]
        have h1 := hprod_le (D₁.prob x₁) (D₂.prob x₀) (D₁.prob_nonneg x₁) (D₂.prob_nonneg x₀)
        have h2 := hprod_le (D₁.prob x₀) (D₂.prob x₁) (D₁.prob_nonneg x₀) (D₂.prob_nonneg x₁)
        nlinarith [sq_nonneg ‖inner ℂ ψ₀ ψ₁‖]
      rw [quantumChernoffDist_eq_negLog]
      exact negLogENNReal_antitone hQ_le
    -- Helper for opposite constant concepts: `Q = 0`, hence `C_Q = ⊤`.
    have hconst_opp : ∀ {D₁ D₂ : FinDist X} {f g : X → Bool},
        f x₀ = false → f x₁ = false → g x₀ = true → g x₁ = true →
        quantumChernoffDist (exampleState D₁ f) (exampleState D₂ g) = ⊤ := by
      intro D₁ D₂ f g hf0 hf1 hg0 hg1
      have hsupp1 : D₁.supp ⊆ {x₀, x₁} := fun z _ => by rcases hX2 z with rfl | rfl <;> simp
      have hsupp2 : D₂.supp ⊆ {x₀, x₁} := fun z _ => by rcases hX2 z with rfl | rfl <;> simp
      have hσ₁ : exampleState D₁ f =
          (D₁.prob x₀ • pureState ψ₀ + D₁.prob x₁ • pureState ψ₁) ⊗ₖ pureState (ketBool false) +
          (0 : Matrix ι ι ℂ) ⊗ₖ pureState (ketBool true) := by
        rw [exampleState_eq_sum_of_subset D₁ hsupp1 f, Finset.sum_pair hxne, hf0, hf1,
          Matrix.zero_kronecker, add_zero, Matrix.add_kronecker, Matrix.smul_kronecker,
          Matrix.smul_kronecker]
      have hσ₂ : exampleState D₂ g =
          (0 : Matrix ι ι ℂ) ⊗ₖ pureState (ketBool false) +
          (D₂.prob x₀ • pureState ψ₀ + D₂.prob x₁ • pureState ψ₁) ⊗ₖ pureState (ketBool true) := by
        rw [exampleState_eq_sum_of_subset D₂ hsupp2 g, Finset.sum_pair hxne, hg0, hg1,
          Matrix.zero_kronecker, zero_add, Matrix.add_kronecker, Matrix.smul_kronecker,
          Matrix.smul_kronecker]
      have hQ0 : quantumChernoffOverlap (exampleState D₁ f) (exampleState D₂ g) = 0 := by
        refine le_antisymm ?_ (quantumChernoffOverlap_nonneg
          (isDensityMatrix_exampleState hX D₁ f).posSemidef.isHermitian
          (isDensityMatrix_exampleState hX D₂ g).posSemidef.isHermitian)
        refine (quantumChernoffOverlap_le (s := 1 / 2)
          (isDensityMatrix_exampleState hX D₁ f).posSemidef.isHermitian
          (isDensityMatrix_exampleState hX D₂ g).posSemidef.isHermitian
          ⟨by norm_num, by norm_num⟩).trans ?_
        have hM1 := (((posSemidef_pureState ψ₀).smul (D₁.prob_nonneg x₀)).add
          ((posSemidef_pureState ψ₁).smul (D₁.prob_nonneg x₁))).isHermitian
        have hM2 := (((posSemidef_pureState ψ₀).smul (D₂.prob_nonneg x₀)).add
          ((posSemidef_pureState ψ₁).smul (D₂.prob_nonneg x₁))).isHermitian
        rw [hσ₁, hσ₂, re_trace_posPow_block_kronecker hM1 isHermitian_zero isHermitian_zero hM2]
        simp
      rw [quantumChernoffDist_eq_negLog, hQ0, negLogENNReal_zero]
    have hdist_comm : α < D'.minConceptDist D c' c := by
      rwa [← D.minConceptDist_comm_dist D' c c']
    -- Case-split on all 16 truth-table combinations `(c x₀, c x₁, c' x₀, c' x₁)`.
    cases hc0 : c x₀ <;> cases hc1 : c x₁ <;> cases hc'0 : c' x₀ <;> cases hc'1 : c' x₁
    · exfalso
      have h0 : D.conceptDist c c' = 0 := by
        rw [D.conceptDist_eq_sum_of_subset hsuppD, Finset.sum_pair hxne]
        simp [hc0, hc1, hc'0, hc'1]
      linarith [D.minConceptDist_le_left D' c c']
    · exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne hX2 hα0 hα1 hdist
        (by rw [hc0, hc'0]) (by rw [hc1, hc'1]; decide) (by rw [hc0, hc1]))
    · rw [norm_inner_symm]
      exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne.symm
        (fun x => (hX2 x).symm) hα0 hα1 hdist (by rw [hc1, hc'1]) (by rw [hc0, hc'0]; decide)
        (by rw [hc1, hc0]))
    · rw [hconst_opp hc0 hc1 hc'0 hc'1]; exact le_top
    · rw [quantumChernoffDist_comm]
      exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne hX2 hα0 hα1
        hdist_comm (by rw [hc'0, hc0]) (by rw [hc'1, hc1]; decide) (by rw [hc'0, hc'1]))
    · exfalso
      have h0 : D.conceptDist c c' = 0 := by
        rw [D.conceptDist_eq_sum_of_subset hsuppD, Finset.sum_pair hxne]
        simp [hc0, hc1, hc'0, hc'1]
      linarith [D.minConceptDist_le_left D' c c']
    · rw [quantumChernoffDist_comm]
      exact (min_le_left _ _).trans (hopp_case hc'0 hc'1 hc0 hc1)
    · rw [quantumChernoffDist_comm, norm_inner_symm]
      exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne.symm
        (fun x => (hX2 x).symm) hα0 hα1 hdist_comm
        (by rw [hc'1, hc1]) (by rw [hc'0, hc0]; decide) (by rw [hc'1, hc'0]))
    · rw [quantumChernoffDist_comm, norm_inner_symm]
      exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne.symm
        (fun x => (hX2 x).symm) hα0 hα1 hdist_comm
        (by rw [hc'1, hc1]) (by rw [hc'0, hc0]; decide) (by rw [hc'1, hc'0]))
    · exact (min_le_left _ _).trans (hopp_case hc0 hc1 hc'0 hc'1)
    · exfalso
      have h0 : D.conceptDist c c' = 0 := by
        rw [D.conceptDist_eq_sum_of_subset hsuppD, Finset.sum_pair hxne]
        simp [hc0, hc1, hc'0, hc'1]
      linarith [D.minConceptDist_le_left D' c c']
    · rw [quantumChernoffDist_comm]
      exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne hX2 hα0 hα1
        hdist_comm (by rw [hc'0, hc0]) (by rw [hc'1, hc1]; decide) (by rw [hc'0, hc'1]))
    · rw [quantumChernoffDist_comm, hconst_opp hc'0 hc'1 hc0 hc1]; exact le_top
    · rw [norm_inner_symm]
      exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne.symm
        (fun x => (hX2 x).symm) hα0 hα1 hdist (by rw [hc1, hc'1]) (by rw [hc0, hc'0]; decide)
        (by rw [hc1, hc0]))
    · exact (min_le_right _ _).trans (twoPoint_chernoff_single_disagree hX hxne hX2 hα0 hα1 hdist
        (by rw [hc0, hc'0]) (by rw [hc1, hc'1]; decide) (by rw [hc0, hc1]))
    · exfalso
      have h0 : D.conceptDist c c' = 0 := by
        rw [D.conceptDist_eq_sum_of_subset hsuppD, Finset.sum_pair hxne]
        simp [hc0, hc1, hc'0, hc'1]
      linarith [D.minConceptDist_le_left D' c c']
  · rw [hF_eq]
    refine lambdaFunc_le_negLog_of_isOppositePair hX hα0 hα1 (ψ := x₀) (ψ' := x₁) ?_
    rw [isOppositePair_iff]
    exact ⟨fun x => decide (x = x₀), Set.mem_univ _, fun x => decide (x = x₁), Set.mem_univ _,
      by simp, by simp, by simp [hxne.symm], by simp [hxne]⟩

/-! ### Proposition 5 (`upper_bound_proposition`, `main.tex:280-320`) -/

/-- **Proposition 5 (`upper_bound_proposition`, `main.tex:280-320`)**: for any concept class `C`
with `2 ≤ evcDim C` and any `0 ≤ α ≤ 1 / 2`,
`Λ_C(α) ≤ min (-ln F) (2 α)`. -/
theorem proposition_lambda_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    {C : ConceptClass X Bool} (hd : (2 : ℕ∞) ≤ evcDim C)
    {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ 1 / 2) :
    lambdaFunc C α ≤
      min (negLogENNReal (maxOppositeFidelity C)) (ENNReal.ofReal (2 * α)) := by
  refine le_min ?_ ?_
  · -- First bound: `Λ_C(α) ≤ -ln F`.
    by_cases hF0 : maxOppositeFidelity C ≤ 0
    · rw [negLogENNReal_nonpos hF0]; exact le_top
    · push Not at hF0
      obtain ⟨ψ₀, ψ₁, hopp0⟩ := exists_isOppositePair_of_two_le_evcDim hd
      have hF_le1 : maxOppositeFidelity C ≤ 1 := maxOppositeFidelity_le_one hX C
      -- For every `r < F` with `0 < r`, there is an opposite pair with overlap `> r`.
      have hle_of_lt : ∀ r : ℝ, 0 < r → r < maxOppositeFidelity C →
          lambdaFunc C α ≤ negLogENNReal r := by
        intro r hr0 hrlt
        have hex : ∃ ψ ψ' : X, IsOppositePair C ψ ψ' ∧ r < ‖inner ℂ ψ.1 ψ'.1‖ ^ 2 := by
          by_contra hall
          push Not at hall
          have hsup : maxOppositeFidelity C ≤ r := maxOppositeFidelity_le_of_forall hr0.le hall
          linarith
        obtain ⟨ψ, ψ', hopp, hlt⟩ := hex
        exact (lambdaFunc_le_negLog_of_isOppositePair hX hα0 (by linarith) hopp).trans
          (negLogENNReal_antitone hlt.le)
      -- Pass to the limit `r → F⁻` using `ENNReal.le_of_forall_pos_le_add`.
      rw [negLogENNReal_pos hF0]
      by_contra hnot
      push Not at hnot
      have hlt_top : ENNReal.ofReal (-Real.log (maxOppositeFidelity C)) < ⊤ := ENNReal.ofReal_lt_top
      have hfin : lambdaFunc C α ≠ ⊤ := by
        have h1 := hle_of_lt (maxOppositeFidelity C / 2) (by linarith) (by linarith)
        rw [negLogENNReal_pos (by linarith)] at h1
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
      set L := (lambdaFunc C α).toReal
      have hL_gt : -Real.log (maxOppositeFidelity C) < L := by
        have hlog_nn : 0 ≤ -Real.log (maxOppositeFidelity C) :=
          neg_nonneg.mpr (Real.log_nonpos hF0.le hF_le1)
        have h' := (ENNReal.ofReal_lt_iff_lt_toReal hlog_nn hfin).mp hnot
        exact h'
      -- Choose `r = F * exp(-(L - (-ln F)) / 2) < F`.
      let δ := (L - (-Real.log (maxOppositeFidelity C))) / 2
      have hδ0 : 0 < δ := by dsimp only [δ]; linarith
      let r := maxOppositeFidelity C * Real.exp (-δ)
      have hr0 : 0 < r := mul_pos hF0 (Real.exp_pos _)
      have hrlt : r < maxOppositeFidelity C := by
        have hexp : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        nlinarith
      have hle_r := hle_of_lt r hr0 hrlt
      rw [negLogENNReal_pos hr0] at hle_r
      have hlog_r : -Real.log r = -Real.log (maxOppositeFidelity C) + δ := by
        rw [Real.log_mul hF0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hL_le : L ≤ -Real.log r := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_r
        rw [ENNReal.toReal_ofReal (by
          rw [hlog_r]; linarith [neg_nonneg.mpr (Real.log_nonpos hF0.le hF_le1)])]
          at this
        exact this
      dsimp only [δ] at hlog_r; linarith
  · -- Second bound: `Λ_C(α) ≤ 2 α` via nontrivial pair `x₀, x₁` and `D = D'` with `P(x₁) = α + η`.
    obtain ⟨c₁, hc₁, c₂, hc₂, x₀, x₁, heq, hne⟩ :=
      isNontrivial_iff.mp (isNontrivial_of_two_le_evcDim hd)
    have hxne : x₀ ≠ x₁ := fun h => hne (h ▸ heq)
    have hle_eta : ∀ η : ℝ, 0 < η → η < 1 / 4 →
        lambdaFunc C α ≤ ENNReal.ofReal (-Real.log (1 - (α + η))) := by
      intro η hη0 hη4
      have hp0 : 0 ≤ 1 - (α + η) := by linarith
      have hp1 : 1 - (α + η) ≤ 1 := by linarith
      let D := FinDist.twoPoint hxne hp0 hp1
      have hsub : D.supp ⊆ {x₀, x₁} := fun z hz => by
        have := FinDist.twoPoint_supp_subset hxne hp0 hp1 hz; simpa using this
      have hdist : D.conceptDist c₁ c₂ = α + η := by
        rw [D.conceptDist_eq_sum_of_subset hsub, Finset.sum_pair hxne,
          FinDist.twoPoint_prob_fst, FinDist.twoPoint_prob_snd]
        simp [heq, hne]
      have hlam_le := lambdaFunc_le (C := C) (α := α) (D := D) (D' := D) hc₁ hc₂
        (by rw [D.minConceptDist_self, hdist]; linarith)
        (by rw [D.tvDist_self]; linarith)
      have htd_le : traceDistance (exampleState D c₁) (exampleState D c₂) ≤ α + η := by
        have hdiff : exampleState D c₁ - exampleState D c₂ =
            (α + η) • (pureState x₁.1 ⊗ₖ pureState (ketBool (c₁ x₁)) -
              pureState x₁.1 ⊗ₖ pureState (ketBool (c₂ x₁))) := by
          rw [exampleState_twoPoint_eq hxne hp0 hp1 c₁, exampleState_twoPoint_eq hxne hp0 hp1 c₂,
            heq, sub_sub_cancel]
          simp only [sub_smul, smul_sub]
          abel
        have hρ₁ : IsDensityMatrix (pureState x₁.1 ⊗ₖ pureState (ketBool (c₁ x₁))) :=
          ⟨(posSemidef_pureState _).kronecker (posSemidef_pureState _), by
            rw [Matrix.trace_kronecker, trace_pureState, trace_pureState, hX x₁.1 x₁.2,
              norm_ketBool]; norm_num⟩
        have hρ₂ : IsDensityMatrix (pureState x₁.1 ⊗ₖ pureState (ketBool (c₂ x₁))) :=
          ⟨(posSemidef_pureState _).kronecker (posSemidef_pureState _), by
            rw [Matrix.trace_kronecker, trace_pureState, trace_pureState, hX x₁.1 x₁.2,
              norm_ketBool]; norm_num⟩
        rw [traceDistance, hdiff,
          show (α + η) • (pureState x₁.1 ⊗ₖ pureState (ketBool (c₁ x₁)) -
              pureState x₁.1 ⊗ₖ pureState (ketBool (c₂ x₁))) =
            ((α + η : ℝ) : ℂ) • (pureState x₁.1 ⊗ₖ pureState (ketBool (c₁ x₁)) -
              pureState x₁.1 ⊗ₖ pureState (ketBool (c₂ x₁))) from rfl,
          Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          mul_div_assoc]
        have h1 := traceDistance_le_one hρ₁ hρ₂
        rw [traceDistance] at h1
        nlinarith
      have hpos : 0 < 1 - (α + η) := by linarith
      refine hlam_le.trans ((quantumChernoffDist_le_negLog_one_sub_traceDistance
        (isDensityMatrix_exampleState hX D c₁) (isDensityMatrix_exampleState hX D c₂)).trans ?_)
      rw [← negLogENNReal_pos hpos]
      exact negLogENNReal_antitone (by linarith)
    -- Pass `η → 0⁺` to get `Λ_C(α) ≤ -ln(1 - α) ≤ 2 α`.
    have h1m_pos : 0 < 1 - α := by linarith
    have hle_log : lambdaFunc C α ≤ ENNReal.ofReal (-Real.log (1 - α)) := by
      by_contra hnot
      push Not at hnot
      have hfin : lambdaFunc C α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (hle_eta (1 / 8) (by norm_num) (by norm_num))
      set L := (lambdaFunc C α).toReal
      have hlog_nn : 0 ≤ -Real.log (1 - α) :=
        neg_nonneg.mpr (Real.log_nonpos h1m_pos.le (by linarith))
      have hL_gt : -Real.log (1 - α) < L := (ENNReal.ofReal_lt_iff_lt_toReal hlog_nn hfin).mp hnot
      let δ := (L - (-Real.log (1 - α))) / 2
      have hδ0 : 0 < δ := by dsimp only [δ]; linarith
      let η := min (1 / 8) ((1 - α) * (1 - Real.exp (-δ)))
      have hη0 : 0 < η := lt_min (by norm_num) (mul_pos h1m_pos
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
      have hη4 : η < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
      have hη_le : η ≤ (1 - α) * (1 - Real.exp (-δ)) := min_le_right _ _
      have h1m_ge : (1 - α) * Real.exp (-δ) ≤ 1 - (α + η) := by linarith
      have hle_r := hle_eta η hη0 hη4
      have hL_le : L ≤ -Real.log (1 - (α + η)) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_r
        rwa [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))]
          at this
      have hlog_mono : Real.log ((1 - α) * Real.exp (-δ)) ≤ Real.log (1 - (α + η)) :=
        Real.log_le_log (mul_pos h1m_pos (Real.exp_pos _)) h1m_ge
      rw [Real.log_mul h1m_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_mono
      dsimp only [δ] at hlog_mono; linarith
    refine hle_log.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
    rw [Real.log_inv] at hlog
    have halg : (1 - α)⁻¹ - 1 ≤ 2 * α := by
      have hrew : (1 - α)⁻¹ - 1 = α / (1 - α) := by field_simp; ring
      rw [hrew, div_le_iff₀ h1m_pos]
      nlinarith
    linarith

/-! ### Proposition 6 (`main.tex:350-359`) -/

/-- **Proposition 6 (`main.tex:350-359`)**: for any concept class `C` and `0 ≤ α < 1`,
`Λ_C(α) ≤ B_C` where `B_C = mixedOppositeBound C`. -/
theorem proposition_lambda_le_mixedOppositeBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {C : ConceptClass X Bool}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    lambdaFunc C α ≤ mixedOppositeBound C := by
  classical
  refine le_mixedOppositeBound fun σ σ' hopp η hη0 hη1 => ?_
  obtain ⟨D₁, D₂, c, c', hc, hc', h1, h2, hσ, hσ'⟩ :=
    isOppositeDensityPair_iff.mp hopp
  let W : Finset X := D₁.supp ∪ D₂.supp
  let w : X → ℝ := fun x => η * D₁.prob x + (1 - η) * D₂.prob x
  have hw_nn : ∀ x ∈ W, 0 ≤ w x := fun x _ =>
    add_nonneg (mul_nonneg hη0 (D₁.prob_nonneg x)) (mul_nonneg (by linarith) (D₂.prob_nonneg x))
  have hw_sum : ∑ x ∈ W, w x = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [D₁.sum_prob_of_supp_subset Finset.subset_union_left,
      D₂.sum_prob_of_supp_subset Finset.subset_union_right]
    ring
  let D : FinDist X := FinDist.ofFinsetWeights W w hw_nn hw_sum
  have hD_supp : D.supp ⊆ W := FinDist.ofFinsetWeights_supp_subset _ _
  have hD_prob : ∀ x ∈ W, D.prob x = w x := fun x hx => by
    dsimp only [D]; rw [FinDist.ofFinsetWeights_prob, ite_eq_left hx]
  have hdisj : Disjoint D₁.supp D₂.supp := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    have ha := (h1 x hx1).1
    have hb := (h2 x hx2).1
    rw [ha] at hb; cases hb
  have hdist : D.conceptDist c c' = 1 := by
    rw [D.conceptDist_eq_sum_of_subset hD_supp, ← hw_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : c x ≠ c' x := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rw [(h1 x hx1).1, (h1 x hx1).2]; decide
      · rw [(h2 x hx2).1, (h2 x hx2).2]; decide
    rw [ite_eq_left hne, hD_prob x hx]
  have hsum_kron : ∀ (s : Finset X) (f : X → Matrix ι ι ℂ) (B : Matrix Bool Bool ℂ),
      (∑ x ∈ s, f x) ⊗ₖ B = ∑ x ∈ s, f x ⊗ₖ B := fun s f B => by
    ext ⟨i, b⟩ ⟨j, b'⟩
    simp [Matrix.sum_apply, Finset.sum_mul]
  have hσ_eq : exampleState D c =
      η • (σ ⊗ₖ pureState (ketBool true)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool false)) := by
    rw [exampleState_eq_sum_of_subset D hD_supp c, hσ, hσ',
      hsum_kron, hsum_kron, Finset.smul_sum, Finset.smul_sum]
    rw [Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x ∉ D₂.supp := Finset.disjoint_left.mp hdisj hx
      have hp2 : D₂.prob x = 0 := D₂.prob_eq_zero_of_notMem_supp hx2
      rw [hD_prob x (Finset.mem_union_left _ hx), (h1 x hx).1]
      simp only [w, hp2, mul_zero, add_zero, Matrix.smul_kronecker, smul_smul]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x ∉ D₁.supp := Finset.disjoint_right.mp hdisj hx
      have hp1 : D₁.prob x = 0 := D₁.prob_eq_zero_of_notMem_supp hx1
      rw [hD_prob x (Finset.mem_union_right _ hx), (h2 x hx).1]
      simp only [w, hp1, mul_zero, zero_add, Matrix.smul_kronecker, smul_smul]
  have hσ'_eq : exampleState D c' =
      η • (σ ⊗ₖ pureState (ketBool false)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool true)) := by
    rw [exampleState_eq_sum_of_subset D hD_supp c', hσ, hσ',
      hsum_kron, hsum_kron, Finset.smul_sum, Finset.smul_sum]
    rw [Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x ∉ D₂.supp := Finset.disjoint_left.mp hdisj hx
      have hp2 : D₂.prob x = 0 := D₂.prob_eq_zero_of_notMem_supp hx2
      rw [hD_prob x (Finset.mem_union_left _ hx), (h1 x hx).2]
      simp only [w, hp2, mul_zero, add_zero, Matrix.smul_kronecker, smul_smul]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x ∉ D₁.supp := Finset.disjoint_right.mp hdisj hx
      have hp1 : D₁.prob x = 0 := D₁.prob_eq_zero_of_notMem_supp hx1
      rw [hD_prob x (Finset.mem_union_right _ hx), (h2 x hx).2]
      simp only [w, hp1, mul_zero, zero_add, Matrix.smul_kronecker, smul_smul]
  rw [← hσ_eq, ← hσ'_eq]
  exact lambdaFunc_le (C := C) (α := α) (D := D) (D' := D) hc hc'
    (by rw [D.minConceptDist_self, hdist]; exact hα1) (by rw [D.tvDist_self]; linarith)


end Papers.arxiv_2607_07572
