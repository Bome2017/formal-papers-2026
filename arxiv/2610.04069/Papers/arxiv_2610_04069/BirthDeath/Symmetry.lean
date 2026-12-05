module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_04069.BirthDeath.MSEAsymptotics
public import Papers.arxiv_2610_04069.BirthDeath.ParameterEstimator
public import Papers.arxiv_2610_04069.ParametricKernel.DataPartition

import Mathlib.Data.Fin.Rev
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Birth-and-Death Process: `Fin.rev` Symmetry (`θ > 1/2`) and Parametric Regularity

Formalizes two bridge components of Section 4.1 (`sec-application-birth-death.tex:126`) and
Appendix 3.4 (`appendix3.tex:560-610`) of `arXiv:2610.04069v1`:

* **`Fin.rev` symmetry (`1 / 2 < θ < 1`)**: `bdKernel_map_fin_rev`, `bdKernel_pow_map_fin_rev`,
  `lookAheadContrib_bdKernel_fin_rev`, `bdPiGeneral_map_fin_rev`, `bdPiGeneral_fin_rev_eq_bdPi`,
  `asymptoticVarPt_bdKernel_fin_rev`, `sum_asymptoticVarPt_bdKernel_gt_half_eq`,
  `prop_4_2_birth_death_mse_pi0_gt_half`, `prop_4_3_birth_death_mse_pi1_gt_half`, and
  `prop_4_4_birth_death_parameter_gt_half`.
* **Parametric regularity and sensitivity trace (`0 < θ < 1 / 2`)**: `bdParamFamily`,
  `bdParamSet`, `bdKernel_real_apply_sub_eq`, `conditionA_bdKernel`, `conditionB_bdKernel`,
  `gradCovTrace_bdKernel_eq`, and `deriv_bind_bdPi_bdKernel_eq_one_sub_mul`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. `Fin.rev` Symmetry for `θ > 1 / 2` -/

section FinRevSymmetry

private lemma fin_val_rev_eq {L : ℕ} (x : Fin (L + 1)) : (Fin.rev x).val = L - x.val := by
  simp only [Fin.val_rev]; omega

private lemma preimage_fin_rev_singleton {L : ℕ} (y : Fin (L + 1)) :
    (Fin.rev ⁻¹' {y} : Set (Fin (L + 1))) = {Fin.rev y} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact Fin.rev_eq_iff

/-- Reversing states via `Fin.rev` conjugates `bdKernel L θ ε` to `bdKernel L (1 - θ) ε`. -/
theorem bdKernel_map_fin_rev {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (_hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1)
    (_hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1) (x : Fin (L + 1)) :
    (bdKernel L θ ε x).map Fin.rev = bdKernel L (1 - θ) ε (Fin.rev x) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_of_countable Fin.rev) (measurableSet_singleton y),
    preimage_fin_rev_singleton, bdKernel_apply_singleton hL, bdKernel_apply_singleton hL]
  have hx := fin_val_rev_eq x
  have hy := fin_val_rev_eq y
  have hxy : x.val ≤ L := Nat.le_of_lt_succ x.isLt
  have hyy : y.val ≤ L := Nat.le_of_lt_succ y.isLt
  rw [hx, hy]
  by_cases hx0 : x.val = 0
  · conv_lhs => rw [ite_eq_left hx0]
    conv_rhs => rw [ite_eq_right (by omega : L - x.val ≠ 0),
      ite_eq_left (by omega : L - x.val = L)]
    have h1 : (L - y.val = 0) ↔ (y.val = L) := by omega
    have h2 : (L - y.val = 1) ↔ (y.val = L - 1) := by omega
    simp only [h1, h2]
  · by_cases hxL : x.val = L
    · conv_lhs => rw [ite_eq_right hx0, ite_eq_left hxL]
      conv_rhs => rw [ite_eq_left (by omega : L - x.val = 0)]
      have h1 : (L - y.val = L) ↔ (y.val = 0) := by omega
      have h2 : (L - y.val = L - 1) ↔ (y.val = 1) := by omega
      simp only [h1, h2]
    · conv_lhs => rw [ite_eq_right hx0, ite_eq_right hxL]
      conv_rhs => rw [ite_eq_right (by omega : L - x.val ≠ 0),
        ite_eq_right (by omega : L - x.val ≠ L)]
      have h1 : (L - y.val = x.val - 1) ↔ (y.val = L - x.val + 1) := by omega
      have h2 : (L - y.val = x.val) ↔ (y.val = L - x.val) := by omega
      have h3 : (L - y.val = x.val + 1) ↔ (y.val = L - x.val - 1) := by omega
      simp only [h1, h2, h3]
      split_ifs <;> first | omega | (rw [sub_sub_cancel]) | rfl

/-- Multi-step transition kernels commute with `Fin.rev` pushforward under `θ ↦ 1 - θ`. -/
theorem bdKernel_pow_map_fin_rev {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (x : Fin (L + 1)) :
    ((bdKernel L θ ε ^ k) x).map Fin.rev = (bdKernel L (1 - θ) ε ^ k) (Fin.rev x) := by
  have := isMarkovKernel_bdKernel (L := L) hθ0 hθ1 hε0 hε1
  have := isMarkovKernel_bdKernel (L := L) (sub_nonneg.mpr hθ1) (sub_le_self 1 hθ0) hε0 hε1
  induction k generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' (measurable_of_countable Fin.rev)]
  | succ k ih =>
    have hpow1 : (bdKernel L θ ε ^ (k + 1) : Kernel (Fin (L + 1)) (Fin (L + 1))) =
        bdKernel L θ ε ∘ₖ (bdKernel L θ ε ^ k) := by
      rw [show k + 1 = 1 + k by omega, Kernel.pow_add, pow_one]
    have hpow2 : (bdKernel L (1 - θ) ε ^ (k + 1) : Kernel (Fin (L + 1)) (Fin (L + 1))) =
        bdKernel L (1 - θ) ε ∘ₖ (bdKernel L (1 - θ) ε ^ k) := by
      rw [show k + 1 = 1 + k by omega, Kernel.pow_add, pow_one]
    rw [hpow1, hpow2, Kernel.comp_apply, Kernel.comp_apply]
    change (((bdKernel L θ ε ^ k) x).bind (bdKernel L θ ε)).map Fin.rev =
      ((bdKernel L (1 - θ) ε ^ k) (Fin.rev x)).bind (bdKernel L (1 - θ) ε)
    rw [Measure.map_bind (bdKernel L θ ε).aemeasurable
      (measurable_of_countable Fin.rev).aemeasurable]
    simp_rw [bdKernel_map_fin_rev hL hθ0 hθ1 hε0 hε1]
    rw [← Measure.bind_map (measurable_of_countable Fin.rev).aemeasurable
      (bdKernel L (1 - θ) ε).aemeasurable, ih x]

/-- Look-ahead probabilities satisfy `P_{θ,ε}^k(x | y) = P_{1-θ,ε}^k(rev x | rev y)`. -/
theorem lookAheadContrib_bdKernel_fin_rev {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) (x y : Fin (L + 1)) :
    lookAheadContrib (bdKernel L θ ε) k x y =
      lookAheadContrib (bdKernel L (1 - θ) ε) k (Fin.rev x) (Fin.rev y) := by
  rw [lookAheadContrib_def, lookAheadContrib_def,
    ← bdKernel_pow_map_fin_rev hL hθ0 hθ1 hε0 hε1 k y, Measure.real, Measure.real,
    Measure.map_apply (measurable_of_countable Fin.rev) (measurableSet_singleton (Fin.rev x)),
    preimage_fin_rev_singleton, Fin.rev_rev]

/-- Pushing forward `bdPiGeneral L θ` along `Fin.rev` yields `bdPiGeneral L (1 - θ)`. -/
theorem bdPiGeneral_map_fin_rev {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (bdPiGeneral L θ).map Fin.rev = bdPiGeneral L (1 - θ) := by
  have := isProbabilityMeasure_bdPiGeneral hL hθ0.le hθ1
  have := isMarkovKernel_bdKernel (L := L) hθ0.le hθ1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have := isMarkovKernel_bdKernel (L := L) (sub_nonneg.mpr hθ1.le) (sub_le_self 1 hθ0.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hinv0 := invariant_bdKernel_bdPiGeneral hL hθ0.le hθ1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hinv : (bdKernel L (1 - θ) (1 / 2)).Invariant ((bdPiGeneral L θ).map Fin.rev) := by
    rw [Kernel.Invariant]
    rw [Measure.bind_map (measurable_of_countable Fin.rev).aemeasurable
      (bdKernel L (1 - θ) (1 / 2)).aemeasurable]
    simp_rw [← bdKernel_map_fin_rev hL hθ0.le hθ1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    rw [← Measure.map_bind (bdKernel L θ (1 / 2)).aemeasurable
      (measurable_of_countable Fin.rev).aemeasurable]
    exact congrArg (Measure.map Fin.rev) hinv0
  have : IsProbabilityMeasure ((bdPiGeneral L θ).map Fin.rev) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable Fin.rev).aemeasurable).mpr
      inferInstance
  exact eq_bdPiGeneral_of_invariant hL (sub_pos.mpr hθ1) (sub_lt_self 1 hθ0)
    (by norm_num) (by norm_num) hinv

/-- For `1 / 2 < θ < 1`, `(bdPiGeneral L θ).map Fin.rev` equals the closed-form law
`bdPi L (1 - θ)`. -/
theorem bdPiGeneral_fin_rev_eq_bdPi {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 1 / 2 < θ)
    (hθ1 : θ < 1) :
    (bdPiGeneral L θ).map Fin.rev = bdPi L (1 - θ) := by
  rw [bdPiGeneral_map_fin_rev hL (by linarith) hθ1,
    bdPiGeneral_eq_bdPi hL (sub_nonneg.mpr hθ1.le) (by linarith) (by linarith)]

private lemma bdPiGeneral_real_fin_rev {L : ℕ} (hL : 2 ≤ L) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (x : Fin (L + 1)) :
    (bdPiGeneral L (1 - θ)).real {Fin.rev x} = (bdPiGeneral L θ).real {x} := by
  rw [← bdPiGeneral_map_fin_rev hL hθ0 hθ1, Measure.real, Measure.real,
    Measure.map_apply (measurable_of_countable Fin.rev) (measurableSet_singleton (Fin.rev x)),
    preimage_fin_rev_singleton, Fin.rev_rev]

/-- Pointwise asymptotic variance `σ_k^2(x)` is preserved under `(θ, x) ↦ (1 - θ, Fin.rev x)`. -/
theorem asymptoticVarPt_bdKernel_fin_rev {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (x : Fin (L + 1)) :
    asymptoticVarPt (bdKernel L θ ε) (bdPiGeneral L θ) k x =
      asymptoticVarPt (bdKernel L (1 - θ) ε) (bdPiGeneral L (1 - θ)) k (Fin.rev x) := by
  rw [asymptoticVarPt_def, asymptoticVarPt_def]
  have hpi : (bdPiGeneral L θ).real {x} = (bdPiGeneral L (1 - θ)).real {Fin.rev x} :=
    (bdPiGeneral_real_fin_rev hL hθ0 hθ1 x).symm
  have h1 : (∑' y : Fin (L + 1), (bdPiGeneral L θ).real {y} *
        lookAheadContrib (bdKernel L θ ε) k x y ^ 2) =
      ∑' y : Fin (L + 1), (bdPiGeneral L (1 - θ)).real {y} *
        lookAheadContrib (bdKernel L (1 - θ) ε) k (Fin.rev x) y ^ 2 := by
    rw [← Equiv.tsum_eq Fin.revPerm]
    refine tsum_congr fun y ↦ ?_
    change (bdPiGeneral L θ).real {Fin.rev y} *
        lookAheadContrib (bdKernel L θ ε) k x (Fin.rev y) ^ 2 = _
    rw [← bdPiGeneral_real_fin_rev hL hθ0 hθ1 (Fin.rev y), Fin.rev_rev,
      lookAheadContrib_bdKernel_fin_rev hL hθ0.le hθ1.le hε0.le hε1.le k x (Fin.rev y),
      Fin.rev_rev]
  have h2 (i : ℕ) : (∑' y : Fin (L + 1), (bdPiGeneral L θ).real {y} *
        lookAheadContrib (bdKernel L θ ε) k x y *
          (lookAheadContrib (bdKernel L θ ε) (i + 1 + k) x y - (bdPiGeneral L θ).real {x})) =
      ∑' y : Fin (L + 1), (bdPiGeneral L (1 - θ)).real {y} *
        lookAheadContrib (bdKernel L (1 - θ) ε) k (Fin.rev x) y *
          (lookAheadContrib (bdKernel L (1 - θ) ε) (i + 1 + k) (Fin.rev x) y -
            (bdPiGeneral L (1 - θ)).real {Fin.rev x}) := by
    rw [← Equiv.tsum_eq Fin.revPerm]
    refine tsum_congr fun y ↦ ?_
    change (bdPiGeneral L θ).real {Fin.rev y} *
        lookAheadContrib (bdKernel L θ ε) k x (Fin.rev y) *
          (lookAheadContrib (bdKernel L θ ε) (i + 1 + k) x (Fin.rev y) -
            (bdPiGeneral L θ).real {x}) = _
    rw [← bdPiGeneral_real_fin_rev hL hθ0 hθ1 (Fin.rev y), Fin.rev_rev, hpi,
      lookAheadContrib_bdKernel_fin_rev hL hθ0.le hθ1.le hε0.le hε1.le k x (Fin.rev y),
      lookAheadContrib_bdKernel_fin_rev hL hθ0.le hθ1.le hε0.le hε1.le (i + 1 + k) x (Fin.rev y),
      Fin.rev_rev]
  rw [h1, hpi]
  congr 2
  exact tsum_congr fun i ↦ by rw [← hpi, h2 i, hpi]

/-- Total asymptotic variance `∑ x, σ_k^2(x)` for `1 / 2 < θ < 1` equals that at `1 - θ`. -/
theorem sum_asymptoticVarPt_bdKernel_gt_half_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 1 / 2 < θ)
    (hθ1 : θ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPiGeneral L θ) k x =
      ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L (1 - θ) ε) (bdPi L (1 - θ)) k x := by
  rw [← bdPiGeneral_eq_bdPi hL (sub_nonneg.mpr hθ1.le) (by linarith) (by linarith)]
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun x _ ↦ by
    change asymptoticVarPt (bdKernel L θ ε) (bdPiGeneral L θ) k (Fin.rev x) = _
    rw [asymptoticVarPt_bdKernel_fin_rev hL (by linarith) hθ1 hε0 hε1 k (Fin.rev x), Fin.rev_rev]

/-- **Proposition 4.2 (`prop:birth-death-MSE-pi0`, `θ > 1 / 2`)**: `L → ∞` empirical total
asymptotic variance limit via `θ ↦ 1 - θ`. -/
theorem prop_4_2_birth_death_mse_pi0_gt_half {θ ε : ℝ} (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun L : ℕ ↦
        ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPiGeneral L θ) 0 x)
      atTop (𝓝 (2 / (1 - ε) * ((1 + bdRho (1 - θ)) ^ 2 / (4 * (1 - bdRho (1 - θ)))) -
        (1 + bdRho (1 - θ)) / 2)) :=
  (prop_4_2_birth_death_mse_pi0 (by linarith) (by linarith) hε0 hε1).congr'
    (eventually_atTop.mpr ⟨2, fun L hL ↦
      (sum_asymptoticVarPt_bdKernel_gt_half_eq hL hθ0 hθ1 hε0 hε1 0).symm⟩)

/-- **Proposition 4.3 (`prop:birth-death-MSE-pi1`, `θ > 1 / 2`)**: `L → ∞` one-step look-ahead
total asymptotic variance limit via `θ ↦ 1 - θ`. -/
theorem prop_4_3_birth_death_mse_pi1_gt_half {θ ε : ℝ} (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun L : ℕ ↦
        ∑ x : Fin (L + 1), asymptoticVarPt (bdKernel L θ ε) (bdPiGeneral L θ) 1 x)
      atTop (𝓝 (2 / (1 - ε) * ((1 + bdRho (1 - θ)) ^ 2 / (4 * (1 - bdRho (1 - θ)))) -
        (1 + bdRho (1 - θ)) / 2 + 1 - ε ^ 2 - (1 - ε) ^ 2 / (1 + bdRho (1 - θ)) -
        2 * (ε + bdRho (1 - θ)))) :=
  (prop_4_3_birth_death_mse_pi1 (by linarith) (by linarith) hε0 hε1).congr'
    (eventually_atTop.mpr ⟨2, fun L hL ↦
      (sum_asymptoticVarPt_bdKernel_gt_half_eq hL hθ0 hθ1 hε0 hε1 1).symm⟩)

private lemma isMarkovScheme_fin_rev {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 1 / 2 < θ)
    (hθ1 : θ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    [IsMarkovKernel (bdKernel L (1 - θ) ε)]
    (hX : IsMarkovScheme X (bdPiGeneral L θ) (bdKernel L θ ε) Q) :
    IsMarkovScheme (fun i ω ↦ Fin.rev (X i ω)) (bdPi L (1 - θ)) (bdKernel L (1 - θ) ε) Q := by
  have := isProbabilityMeasure_bdPiGeneral hL (by linarith) hθ1
  have hX_law := isMarkovScheme_iff.mp hX
  let fseq : (ℕ → Fin (L + 1)) → ℕ → Fin (L + 1) := fun y m ↦ Fin.rev (y m)
  have hfseq : Measurable fseq :=
    measurable_pi_iff.mpr fun m ↦ (measurable_of_countable Fin.rev).comp (measurable_pi_apply m)
  rw [isMarkovScheme_iff]
  refine ⟨hfseq.aemeasurable.comp_aemeasurable hX_law.aemeasurable, ?_⟩
  change Measure.map (fseq ∘ (fun ω m ↦ X (m + 1) ω)) Q = _
  rw [← AEMeasurable.map_map_of_aemeasurable hfseq.aemeasurable hX_law.aemeasurable,
    hX_law.map_eq]
  exact (Measure.markovChainLaw_map_comp (bdPiGeneral L θ) (bdKernel L θ ε)
    (bdKernel L (1 - θ) ε) (measurable_of_countable Fin.rev)
    (bdKernel_map_fin_rev hL (by linarith) hθ1.le hε0.le hε1.le)).trans
    (by rw [bdPiGeneral_fin_rev_eq_bdPi hL hθ0 hθ1])

private lemma bdJumpCount_fin_rev_eq {L : ℕ} {Ω : Type*} (X : ℕ → Ω → Fin (L + 1))
    (n : ℕ) (ω : Ω) :
    bdJumpCount L (fun i ω ↦ Fin.rev (X i ω)) n ω = bdJumpCount L X n ω := by
  rw [bdJumpCount_def, bdJumpCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, fin_val_rev_eq, Fin.rev_injective.ne_iff]
  have h1 : (X i ω).val ≤ L := Nat.le_of_lt_succ (X i ω).isLt
  have h2 : (L - (X i ω).val ≠ 0 ∧ L - (X i ω).val ≠ L) ↔
      ((X i ω).val ≠ 0 ∧ (X i ω).val ≠ L) := by omega
  tauto

private lemma ae_nearest_neighbor_of_isMarkovScheme {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω} [IsMarkovKernel (bdKernel L θ ε)]
    (hX : IsMarkovScheme X (bdPiGeneral L θ) (bdKernel L θ ε) Q) :
    ∀ᵐ ω ∂Q, ∀ i ≥ 1, (X (i + 1) ω).val = (X i ω).val + 1 ∨
      (X i ω).val = (X (i + 1) ω).val + 1 ∨ X (i + 1) ω = X i ω := by
  have := isProbabilityMeasure_bdPiGeneral hL hθ0.le hθ1
  have hinv := invariant_bdKernel_bdPiGeneral hL hθ0.le hθ1 hε0 hε1
  have hX_law := isMarkovScheme_iff.mp hX
  let bad : Set (Fin (L + 1) × Fin (L + 1)) :=
    {p | p.1.val + 1 < p.2.val ∨ p.2.val + 1 < p.1.val}
  have hm_bad (m : ℕ) :
      ∀ᵐ ω ∂Q, ¬ ((X (m + 1) ω).val + 1 < (X (m + 2) ω).val ∨
        (X (m + 2) ω).val + 1 < (X (m + 1) ω).val) := by
    have hpair : HasLaw (fun ω ↦ (X (m + 1) ω, X (m + 2) ω))
        (((bdKernel L θ ε ^ m : Kernel (Fin (L + 1)) (Fin (L + 1))) ∘ₘ bdPiGeneral L θ) ⊗ₘ
          bdKernel L θ ε) Q :=
      ProbabilityTheory.HasLaw.pair_succ_markovChainLaw
        (ν := bdPiGeneral L θ) (κ := bdKernel L θ ε) hX_law m
    rw [hinv.pow_comp m] at hpair
    have hnull : Q {ω | (X (m + 1) ω, X (m + 2) ω) ∈ bad} = 0 := by
      have hm_eq : Q {ω | (X (m + 1) ω, X (m + 2) ω) ∈ bad} =
          (bdPiGeneral L θ ⊗ₘ bdKernel L θ ε) bad :=
        hpair.measure_eq (Set.to_countable bad).measurableSet
      rw [hm_eq, Measure.compProd_apply (Set.to_countable bad).measurableSet]
      have hconst : ∀ u : Fin (L + 1), bdKernel L θ ε u (Prod.mk u ⁻¹' bad) = 0 := fun u ↦ by
        have hsub : Prod.mk u ⁻¹' bad =
            ⋃ v ∈ Finset.univ.filter (fun v : Fin (L + 1) ↦
              u.val + 1 < v.val ∨ v.val + 1 < u.val), {v} := by
          ext v; simp [bad]
        rw [hsub, measure_biUnion_finset (fun a _ b _ h ↦ Set.disjoint_singleton.mpr h)
          fun _ _ ↦ measurableSet_singleton _]
        exact Finset.sum_eq_zero fun v hv ↦
          bdKernel_apply_singleton_eq_zero_of_dist hL θ ε (Finset.mem_filter.mp hv).2
      simp_rw [hconst]
      simp
    simpa only [ae_iff, bad, Set.mem_ofPred_eq, not_not] using hnull
  filter_upwards [ae_all_iff.mpr hm_bad] with ω hω i hi
  have hstep := hω (i - 1)
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hstep
  push Not at hstep
  rcases lt_trichotomy (X i ω).val (X (i + 1) ω).val with h1 | h2 | h3
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Fin.ext h2.symm))
  · exact Or.inr (Or.inl (by omega))

private lemma bdUpJumpCount_fin_rev_add_eq {L : ℕ} {Ω : Type*} (X : ℕ → Ω → Fin (L + 1))
    (n : ℕ) (ω : Ω)
    (hnn : ∀ i ≥ 1, (X (i + 1) ω).val = (X i ω).val + 1 ∨
      (X i ω).val = (X (i + 1) ω).val + 1 ∨ X (i + 1) ω = X i ω) :
    bdUpJumpCount L (fun i ω ↦ Fin.rev (X i ω)) n ω + bdUpJumpCount L X n ω =
      bdJumpCount L X n ω := by
  let X' : ℕ → Ω → Fin (L + 1) := fun i ω ↦ Fin.rev (X i ω)
  let S := (Finset.Ico 1 n).filter fun i ↦
    (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ X (i + 1) ω ≠ X i ω
  let S_dn := (Finset.Ico 1 n).filter fun i ↦
    (X' i ω).val ≠ 0 ∧ (X' i ω).val ≠ L ∧ (X' (i + 1) ω).val = (X' i ω).val + 1
  let S_up := (Finset.Ico 1 n).filter fun i ↦
    (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ (X (i + 1) ω).val = (X i ω).val + 1
  have hdisj : Disjoint S_dn S_up := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [S_dn, S_up, X', Finset.mem_filter, fin_val_rev_eq] at hi1 hi2
    have h1 := Nat.le_of_lt_succ (X i ω).isLt
    have h2 := Nat.le_of_lt_succ (X (i + 1) ω).isLt
    omega
  have hunion : S_dn ∪ S_up = S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, S_dn, S_up, S, X',
      fin_val_rev_eq]
    constructor
    · intro h
      rcases h with ⟨⟨hi1, hi2⟩, h1, h2, h3⟩ | ⟨⟨hi1, hi2⟩, h1, h2, h3⟩
      · have hxi := Nat.le_of_lt_succ (X i ω).isLt
        have hxj := Nat.le_of_lt_succ (X (i + 1) ω).isLt
        have hne : X (i + 1) ω ≠ X i ω := fun h ↦ by
          have := congrArg Fin.val h; omega
        exact ⟨⟨hi1, hi2⟩, by omega, by omega, hne⟩
      · have hne : X (i + 1) ω ≠ X i ω := fun h ↦ by
          have := congrArg Fin.val h; omega
        exact ⟨⟨hi1, hi2⟩, h1, h2, hne⟩
    · intro h
      rcases h with ⟨⟨hi1, hi2⟩, h1, h2, hne⟩
      rcases hnn i hi1 with h_up | h_dn | h_eq
      · exact Or.inr ⟨⟨hi1, hi2⟩, h1, h2, h_up⟩
      · have hx := Nat.le_of_lt_succ (X i ω).isLt
        have hy := Nat.le_of_lt_succ (X (i + 1) ω).isLt
        exact Or.inl ⟨⟨hi1, hi2⟩, by omega, by omega, by omega⟩
      · exact absurd h_eq hne
  rw [bdUpJumpCount_def, bdUpJumpCount_def, bdJumpCount_def]
  exact (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)

private lemma tendsto_measureReal_bdJumpCount_eq_zero {L : ℕ} (hL : 2 ≤ L) {θ' ε : ℝ}
    (hθ0 : 0 < θ') (hθ1 : θ' < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) {Ω : Type*}
    [MeasurableSpace Ω] {X' : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω}
    [IsMarkovKernel (bdKernel L θ' ε)] (hX' : IsMarkovScheme X' (bdPi L θ') (bdKernel L θ' ε) Q) :
    Tendsto (fun n : ℕ ↦ Q.real {ω | bdJumpCount L X' n ω = 0}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  have := isMarkovKernel_bdPairKernel (L := L) hθ0.le (by linarith) hε0.le hε1.le
  have := hX'.isProbabilityMeasure
  let μ_pair := bdPi L θ' ⊗ₘ bdKernel L θ' ε
  let Q_pair := markovChainLaw μ_pair (bdPairKernel L θ' ε)
  let Y' : Ω → ℕ → Fin (L + 1) × Fin (L + 1) := fun ω m ↦ (X' (m + 1) ω, X' (m + 2) ω)
  have hY' := hasLaw_bdPair_of_isMarkovScheme hL hθ0 hθ1 hX'
  obtain ⟨n₁, hn₁, δ, hδ, ν, _, hD⟩ :=
    exists_isDoeblinMinorized_bdPairKernel hL hθ0 hθ1 hε0 hε1
  have hinv := invariant_bdPairKernel hL hθ0.le hθ1 hε0.le hε1.le
  have hlln := Kernel.tendsto_integral_abs_cesaro_of_isDoeblinMinorized (μ₀ := μ_pair) hD hn₁ hδ
    hinv (measurable_of_countable (bdJumpInd L)) (abs_bdJumpInd_le L)
  rw [integral_bdJumpInd_eq hL hθ0.le hθ1 hε0.le hε1.le] at hlln
  set c : ℝ := (1 - ε) * (1 - (bdPi L θ').real {0} - (bdPi L θ').real {Fin.last L})
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hε1) (one_sub_bdPi_boundary_pos hL hθ0 hθ1)
  have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in atTop, Q.real {ω | bdJumpCount L X' n ω = 0} ≤
      (c / 2)⁻¹ * ∫ y, |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m) - c| ∂Q_pair := by
    filter_upwards [(tendsto_order.mp hinv0).2 (c / 2) (half_pos hc_pos), eventually_ge_atTop 1]
      with n hn_inv hn1
    let g : (ℕ → Fin (L + 1) × Fin (L + 1)) → ℝ := fun y ↦
      |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m) - c|
    have hg_meas : Measurable g :=
      ((measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
        (measurable_of_countable (bdJumpInd L)).comp (measurable_pi_apply m))).sub
        measurable_const).norm
    have hg_int : Integrable g Q_pair := Integrable.of_bound hg_meas.aestronglyMeasurable
      (1 + |c|) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hsum : |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, bdJumpInd L (y m)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
          calc (n : ℝ)⁻¹ * |∑ m ∈ Finset.range n, bdJumpInd L (y m)|
              ≤ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, |bdJumpInd L (y m)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hnR.le)
            _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun _ _ ↦ abs_bdJumpInd_le L _) (inv_nonneg.mpr hnR.le)
            _ = 1 := by simp [hnR.ne']
        exact (abs_sub _ _).trans (add_le_add hsum le_rfl))
    have hsub : {ω | bdJumpCount L X' n ω = 0} ⊆ {ω | c / 2 ≤ g (Y' ω)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcast : ∑ m ∈ Finset.range (n - 1), bdJumpInd L (Y' ω m) = 0 := by
        rw [← bdJumpCount_cast_eq_sum X' n ω, hω, Nat.cast_zero]
      have hstep : ∑ m ∈ Finset.range n, bdJumpInd L (Y' ω m) = bdJumpInd L (Y' ω (n - 1)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [show k.succ - 1 = k by omega] at hcast ⊢
        rw [Finset.sum_range_succ, hcast, zero_add]
      have hle1 : |(n : ℝ)⁻¹ * bdJumpInd L (Y' ω (n - 1))| ≤ (n : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg n)) (abs_bdJumpInd_le L _)
      have hsub_le := (abs_sub_abs_le_abs_sub c ((n : ℝ)⁻¹ * bdJumpInd L (Y' ω (n - 1)))).trans_eq
        (abs_sub_comm _ _)
      dsimp only [g]
      rw [hstep]
      rw [abs_of_pos hc_pos] at hsub_le
      linarith
    have hS : MeasurableSet {y | c / 2 ≤ g y} := measurableSet_le measurable_const hg_meas
    have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) hg_int (c / 2)
    have hmk' : Q_pair.real {y | c / 2 ≤ g y} ≤ (c / 2)⁻¹ * ∫ y, g y ∂Q_pair := by
      rw [inv_mul_eq_div, le_div_iff₀' (half_pos hc_pos)]; exact hmk
    exact (measureReal_mono hsub).trans ((hY'.measureReal_eq hS).symm ▸ hmk')
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    (by simpa only [mul_zero] using hlln.const_mul (c / 2)⁻¹)

/-- **Proposition 4.4 (`prop:birth-death-MSE-parameter`, `θ > 1 / 2`)**: finite-`L` CLT and
large-`L` variance limit for `bdThetaHat` when `1 / 2 < θ < 1`, obtained by state reversal
`X' = Fin.rev ∘ X`. -/
theorem prop_4_4_birth_death_parameter_gt_half {θ ε : ℝ} (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ sSq : ℕ → ℝ,
      (∀ (L : ℕ) (hL : 2 ≤ L), ∃ hs : 0 ≤ sSq L,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → Fin (L + 1)} {Q : Measure Ω}
          [IsMarkovKernel (bdKernel L θ ε)]
          (hX : IsMarkovScheme X (bdPiGeneral L θ) (bdKernel L θ ε) Q),
          ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
            {Z : Ω' → ℝ}, HasLaw Z (gaussianReal 0 ⟨sSq L, hs⟩) P' →
            @TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ Ω) (fun _ ↦ inferInstance) inferInstance
              inferInstance inferInstance inferInstance
              (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ))
              atTop Z (fun _ ↦ Q) (fun _ ↦ @IsMarkovScheme.isProbabilityMeasure _ _ _ _ _ _ _ _ _
                (isProbabilityMeasure_bdPiGeneral hL (by linarith) hθ1) hX)
              P' inferInstance) ∧
      Tendsto sSq atTop (𝓝 (2 * bdRho (1 - θ) / ((1 - ε) * (1 + bdRho (1 - θ)) ^ 3))) := by
  refine ⟨fun L ↦ (1 - θ) * (1 - (1 - θ)) /
      ((1 - ε) * (1 - (bdPi L (1 - θ)).real {0} - (bdPi L (1 - θ)).real {Fin.last L})), ?_,
    prop_4_4_asymptotic_var_tendsto (by linarith) (by linarith) hε1⟩
  intro L hL
  refine ⟨bdParamAsympVar_nonneg hL (by linarith) (by linarith) hε1, ?_⟩
  intro Ω _ X Q _ hX Ω' _ P' _ Z hZ
  have := isProbabilityMeasure_bdPiGeneral hL (by linarith) hθ1
  have := isProbabilityMeasure_bdPi hL (by linarith : 0 ≤ 1 - θ) (by linarith : 1 - θ < 1 / 2)
  have := isMarkovKernel_bdKernel (L := L) (by linarith : 0 ≤ 1 - θ) (by linarith) hε0.le hε1.le
  have hQ : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  let X' : ℕ → Ω → Fin (L + 1) := fun i ω ↦ Fin.rev (X i ω)
  have hX' := isMarkovScheme_fin_rev hL hθ0 hθ1 hε0 hε1 hX
  have hZ_neg : HasLaw (-Z) (gaussianReal 0 ⟨(1 - θ) * (1 - (1 - θ)) /
      ((1 - ε) * (1 - (bdPi L (1 - θ)).real {0} - (bdPi L (1 - θ)).real {Fin.last L})),
      bdParamAsympVar_nonneg hL (by linarith) (by linarith) hε1⟩) P' := by
    simpa only [neg_zero] using gaussianReal_neg hZ
  have hT' := prop_4_4_birth_death_parameter_exact hL (by linarith) (by linarith) hε0 hε1 hX'
    hZ_neg
  have hT_neg : TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ -(Real.sqrt (n : ℝ) * (bdThetaHat L X' n ω - (1 - θ))))
      atTop Z (fun _ ↦ Q) P' := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using hT'.continuous_comp continuous_neg
  have hae_nn := ae_nearest_neighbor_of_isMarkovScheme hL (by linarith) hθ1 hε0.le hε1.le hX
  have h_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ)) Q := by
    have hU : AEMeasurable (fun ω ↦ (bdUpJumpCount L X n ω : ℝ)) Q := by
      have heq : (fun ω ↦ (bdUpJumpCount L X n ω : ℝ)) = ∑ i ∈ Finset.Ico 1 n, fun ω ↦
          if (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ (X (i + 1) ω).val = (X i ω).val + 1 then
            (1 : ℝ) else 0 := by
        ext ω
        simp only [bdUpJumpCount_def, Finset.card_filter, Nat.cast_sum, Finset.sum_apply,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [heq]; refine Finset.aemeasurable_sum _ fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hXi := (hX.hasLaw_of_one_le hi1).aemeasurable
      have hXi1 := (hX.hasLaw_succ i).aemeasurable
      exact (measurable_of_countable (fun p : Fin (L + 1) × Fin (L + 1) ↦
          if p.1.val ≠ 0 ∧ p.1.val ≠ L ∧ p.2.val = p.1.val + 1 then (1 : ℝ) else 0
        )).comp_aemeasurable (hXi.prodMk hXi1)
    have hN : AEMeasurable (fun ω ↦ (bdJumpCount L X n ω : ℝ)) Q := by
      have heq : (fun ω ↦ (bdJumpCount L X n ω : ℝ)) = ∑ i ∈ Finset.Ico 1 n, fun ω ↦
          if (X i ω).val ≠ 0 ∧ (X i ω).val ≠ L ∧ X (i + 1) ω ≠ X i ω then (1 : ℝ) else 0 := by
        ext ω
        simp only [bdJumpCount_def, Finset.card_filter, Nat.cast_sum, Finset.sum_apply,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [heq]; refine Finset.aemeasurable_sum _ fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hXi := (hX.hasLaw_of_one_le hi1).aemeasurable
      have hXi1 := (hX.hasLaw_succ i).aemeasurable
      exact (measurable_of_countable (fun p : Fin (L + 1) × Fin (L + 1) ↦
          if p.1.val ≠ 0 ∧ p.1.val ≠ L ∧ p.2 ≠ p.1 then (1 : ℝ) else 0
        )).comp_aemeasurable (hXi.prodMk hXi1)
    have hsub_eq : (fun ω ↦ Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ)) =
        fun ω ↦ Real.sqrt (n : ℝ) *
          ((bdUpJumpCount L X n ω : ℝ) / (bdJumpCount L X n ω : ℝ) - θ) := by
      ext ω; rw [bdThetaHat_def]
    rw [hsub_eq]
    exact aemeasurable_const.mul ((hU.div hN).sub aemeasurable_const)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hT_neg h_aem fun η hη ↦ ?_
  have hzero := tendsto_measureReal_bdJumpCount_eq_zero hL (by linarith) (by linarith) hε0 hε1 hX'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hzero
  filter_upwards with n
  let bad_nn : Set Ω := {ω | ¬ ∀ i ≥ 1,
    (X (i + 1) ω).val = (X i ω).val + 1 ∨ (X i ω).val = (X (i + 1) ω).val + 1 ∨
      X (i + 1) ω = X i ω}
  have hbad_nn : Q.real bad_nn = 0 := by
    rw [Measure.real, ae_iff.mp hae_nn, ENNReal.toReal_zero]
  have hsub : {ω | η ≤ dist (Real.sqrt (n : ℝ) * (bdThetaHat L X n ω - θ))
      (-(Real.sqrt (n : ℝ) * (bdThetaHat L X' n ω - (1 - θ))))} ⊆
      bad_nn ∪ {ω | bdJumpCount L X' n ω = 0} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot
    obtain ⟨hnn, hpos_nat⟩ := hnot
    have hnn' : ∀ i ≥ 1, (X (i + 1) ω).val = (X i ω).val + 1 ∨
        (X i ω).val = (X (i + 1) ω).val + 1 ∨ X (i + 1) ω = X i ω := by
      simpa only [bad_nn, Set.mem_ofPred_eq, not_not] using hnn
    have hpos : (0 : ℝ) < (bdJumpCount L X' n ω : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos_nat)
    have hN_eq : (bdJumpCount L X n ω : ℝ) = (bdJumpCount L X' n ω : ℝ) := by
      rw [bdJumpCount_fin_rev_eq]
    have hU_eq : (bdUpJumpCount L X' n ω : ℝ) + (bdUpJumpCount L X n ω : ℝ) =
        (bdJumpCount L X' n ω : ℝ) := by
      exact_mod_cast (bdUpJumpCount_fin_rev_add_eq X n ω hnn').trans
        (bdJumpCount_fin_rev_eq X n ω).symm
    have hdiff : bdThetaHat L X n ω - θ = -(bdThetaHat L X' n ω - (1 - θ)) := by
      rw [bdThetaHat_def, bdThetaHat_def, hN_eq]
      have hU : (bdUpJumpCount L X n ω : ℝ) =
          (bdJumpCount L X' n ω : ℝ) - (bdUpJumpCount L X' n ω : ℝ) := by linarith
      rw [hU]
      field_simp [hpos.ne']
      ring
    rw [hdiff, mul_neg, dist_self] at hω
    exact not_le_of_gt hη hω
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hbad_nn, zero_add]))

end FinRevSymmetry

/-! ### 2. Parametric Regularity (`ConditionA`, `ConditionB`) and `gradCovTrace` -/

section ParametricRegularity

/-- One-dimensional parametric family `ϑ ↦ bdKernel L (ϑ 0) ε` on
`EuclideanSpace ℝ (Fin 1)`. -/
def bdParamFamily (L : ℕ) (ε : ℝ) (ϑ : EuclideanSpace ℝ (Fin 1)) :
    Kernel (Fin (L + 1)) (Fin (L + 1)) :=
  bdKernel L (ϑ 0) ε

/-- Definitional unfolding of `bdParamFamily`. -/
theorem bdParamFamily_def (L : ℕ) (ε : ℝ) (ϑ : EuclideanSpace ℝ (Fin 1)) :
    bdParamFamily L ε ϑ = bdKernel L (ϑ 0) ε := by rfl

/-- Evaluation of `bdParamFamily` at a state `x`. -/
@[simp]
theorem bdParamFamily_apply (L : ℕ) (ε : ℝ) (ϑ : EuclideanSpace ℝ (Fin 1)) (x : Fin (L + 1)) :
    bdParamFamily L ε ϑ x = bdKernel L (ϑ 0) ε x := by rfl

/-- Compact convex parameter space `{ϑ | 0 ≤ ϑ 0 ∧ ϑ 0 ≤ 1}` in `EuclideanSpace ℝ (Fin 1)`. -/
def bdParamSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {ϑ | 0 ≤ ϑ 0 ∧ ϑ 0 ≤ 1}

/-- Definitional unfolding of `bdParamSet`. -/
theorem bdParamSet_def :
    bdParamSet = {ϑ : EuclideanSpace ℝ (Fin 1) | 0 ≤ ϑ 0 ∧ ϑ 0 ≤ 1} := by rfl

/-- Membership characterization for `bdParamSet`. -/
@[simp]
theorem mem_bdParamSet_iff (ϑ : EuclideanSpace ℝ (Fin 1)) :
    ϑ ∈ bdParamSet ↔ 0 ≤ ϑ 0 ∧ ϑ 0 ≤ 1 := by rfl

private def bdKernelSlope (L : ℕ) (ε : ℝ) (y x : Fin (L + 1)) : ℝ :=
  if 1 ≤ y.val ∧ y.val ≤ L - 1 then
    if x.val = y.val + 1 then 1 - ε else if x.val = y.val - 1 then -(1 - ε) else 0
  else 0

/-- Exact affine dependence of `bdKernel L (ϑ 0) ε` on `ϑ 0` for `ϑ ∈ bdParamSet`. -/
theorem bdKernel_real_apply_sub_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {ϑ : EuclideanSpace ℝ (Fin 1)} (hϑ : ϑ ∈ bdParamSet)
    (y x : Fin (L + 1)) :
    ((bdKernel L (ϑ 0) ε) y).real {x} - ((bdKernel L θ ε) y).real {x} =
      (ϑ 0 - θ) *
        (if 1 ≤ y.val ∧ y.val ≤ L - 1 then
          if x.val = y.val + 1 then 1 - ε else if x.val = y.val - 1 then -(1 - ε) else 0
        else 0) := by
  rw [mem_bdParamSet_iff] at hϑ
  rw [bdKernel_real_apply hL hϑ.1 hϑ.2 hε0 hε1 y x,
    bdKernel_real_apply hL hθ0.le (by linarith) hε0 hε1 y x]
  by_cases hy0 : y.val = 0
  · simp [hy0]
  · by_cases hyL : y.val = L
    · rw [ite_eq_right hy0, ite_eq_right hy0, ite_eq_left hyL, ite_eq_left hyL,
        ite_eq_right (by omega : ¬ (1 ≤ y.val ∧ y.val ≤ L - 1)), sub_self, mul_zero]
    · have hyint : 1 ≤ y.val ∧ y.val ≤ L - 1 := by omega
      rw [ite_eq_right hy0, ite_eq_right hy0, ite_eq_right hyL, ite_eq_right hyL,
        ite_eq_left hyint]
      by_cases hdn : x.val = y.val - 1
      · have hup : x.val ≠ y.val + 1 := by omega
        rw [ite_eq_left hdn, ite_eq_left hdn, ite_eq_right hup, ite_eq_left hdn]; ring
      · by_cases hself : x.val = y.val
        · have hup : x.val ≠ y.val + 1 := by omega
          rw [ite_eq_right hdn, ite_eq_right hdn, ite_eq_left hself, ite_eq_left hself,
            ite_eq_right hup, ite_eq_right hdn, sub_self, mul_zero]
        · by_cases hup : x.val = y.val + 1
          · rw [ite_eq_right hdn, ite_eq_right hdn, ite_eq_right hself, ite_eq_right hself,
              ite_eq_left hup, ite_eq_left hup, ite_eq_left hup]; ring
          · rw [ite_eq_right hdn, ite_eq_right hdn, ite_eq_right hself, ite_eq_right hself,
              ite_eq_right hup, ite_eq_right hup, ite_eq_right hup, ite_eq_right hdn,
              sub_self, mul_zero]

/-- **Condition A** holds for `bdParamFamily L ε` on `bdParamSet` at `EuclideanSpace.single 0 θ`
for `k = 1`. -/
theorem conditionA_bdKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ConditionA (bdParamFamily L ε) bdParamSet (EuclideanSpace.single 0 θ) 1 := by
  rw [conditionA_def]
  refine ⟨⟨(L + 1 : ℝ), fun ϑ hϑ ↦ ?_⟩, ⟨(L + 1 : ℝ) + 1, by positivity, fun ϑ hϑ ↦ ?_⟩⟩
  · rw [mem_bdParamSet_iff] at hϑ
    have := isMarkovKernel_bdKernel (L := L) hϑ.1 hϑ.2 hε0 hε1
    refine (residualNorm_le_frobenius _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : ∑ x : Fin (L + 1), ∑ y : Fin (L + 1),
        kernelEntry (bdParamFamily L ε ϑ) 1 x y ^ 2 ≤ ((L + 1 : ℝ)) ^ 2 := by
      calc ∑ x : Fin (L + 1), ∑ y : Fin (L + 1),
            kernelEntry (bdParamFamily L ε ϑ) 1 x y ^ 2
          ≤ ∑ _x : Fin (L + 1), ∑ _y : Fin (L + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
              rw [kernelEntry_def, bdParamFamily_def]
              have hnn := lookAheadContrib_nonneg (bdKernel L (ϑ 0) ε) 1 x y
              have hle := lookAheadContrib_le_one (bdKernel L (ϑ 0) ε) 1 x y
              nlinarith
        _ = (L + 1 : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one, mul_one, sq]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  · refine (residualNorm_le_frobenius _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnorm : |ϑ 0 - θ| ≤ ‖ϑ - EuclideanSpace.single 0 θ‖ := by
      have h0 := PiLp.norm_apply_le (ϑ - EuclideanSpace.single (0 : Fin 1) θ) 0
      simpa [Real.norm_eq_abs] using h0
    have hpt (x y : Fin (L + 1)) :
        |kernelDiff (bdParamFamily L ε ϑ)
          (bdParamFamily L ε (EuclideanSpace.single 0 θ)) 1 x y| ≤
          ‖ϑ - EuclideanSpace.single 0 θ‖ := by
      rw [kernelDiff_def, lookAheadContrib_def, lookAheadContrib_def, pow_one, pow_one,
        bdParamFamily_def, bdParamFamily_def,
        show (EuclideanSpace.single (0 : Fin 1) θ) 0 = θ by simp,
        bdKernel_real_apply_sub_eq hL hθ0 hθ1 hε0 hε1 hϑ y x, abs_mul]
      have hc : |if 1 ≤ y.val ∧ y.val ≤ L - 1 then
          if x.val = y.val + 1 then 1 - ε else if x.val = y.val - 1 then -(1 - ε) else 0
          else 0| ≤ 1 := by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      exact (mul_le_mul hnorm hc (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    have hsq : ∑ x : Fin (L + 1), ∑ y : Fin (L + 1),
        kernelDiff (bdParamFamily L ε ϑ)
          (bdParamFamily L ε (EuclideanSpace.single 0 θ)) 1 x y ^ 2 ≤
        ((L + 1 : ℝ) * ‖ϑ - EuclideanSpace.single 0 θ‖) ^ 2 := by
      calc ∑ x : Fin (L + 1), ∑ y : Fin (L + 1),
            kernelDiff (bdParamFamily L ε ϑ)
              (bdParamFamily L ε (EuclideanSpace.single 0 θ)) 1 x y ^ 2
          ≤ ∑ _x : Fin (L + 1), ∑ _y : Fin (L + 1), ‖ϑ - EuclideanSpace.single 0 θ‖ ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x y) 2
        _ = ((L + 1 : ℝ) * ‖ϑ - EuclideanSpace.single 0 θ‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]; ring
    calc Real.sqrt (∑ x : Fin (L + 1), ∑ y : Fin (L + 1),
          kernelDiff (bdParamFamily L ε ϑ)
            (bdParamFamily L ε (EuclideanSpace.single 0 θ)) 1 x y ^ 2)
        ≤ (L + 1 : ℝ) * ‖ϑ - EuclideanSpace.single 0 θ‖ :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      _ ≤ ((L + 1 : ℝ) + 1) * ‖ϑ - EuclideanSpace.single 0 θ‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma hasGradientAt_const_add_inner_sub (c : ℝ)
    (g θ_star : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun ϑ ↦ c + ⟪g, ϑ - θ_star⟫_ℝ) g θ_star := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) g
  have heq : (fun ϑ ↦ c + ⟪g, ϑ - θ_star⟫_ℝ) = fun ϑ ↦ c + (L ϑ - L θ_star) := by
    ext ϑ
    simp only [L, InnerProductSpace.toDual_apply_apply, inner_sub_right]
  rw [heq]
  exact ((L.hasFDerivAt.sub (hasFDerivAt_const (L θ_star) θ_star)).const_add c).congr_fderiv
    (by simp [L])

private lemma hasGradientAt_bdParamFamily_pt {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Fin (L + 1)) :
    HasGradientAt (fun ϑ ↦ lookAheadContrib (bdParamFamily L ε ϑ) 1 x y)
      (EuclideanSpace.single 0 (bdKernelSlope L ε y x)) (EuclideanSpace.single 0 θ) := by
  set θ_star := EuclideanSpace.single (0 : Fin 1) θ
  set r : ℝ := min θ (1 - θ)
  have hr : 0 < r := lt_min hθ0 (by linarith)
  have hcongr : (fun ϑ ↦ lookAheadContrib (bdParamFamily L ε ϑ) 1 x y) =ᶠ[𝓝 θ_star]
      fun ϑ ↦ ((bdKernel L θ ε) y).real {x} +
        ⟪EuclideanSpace.single 0 (bdKernelSlope L ε y x), ϑ - θ_star⟫_ℝ := by
    filter_upwards [Metric.ball_mem_nhds θ_star hr] with ϑ hϑ
    have h0 : |ϑ 0 - θ| < r := by
      have h1 := PiLp.norm_apply_le (ϑ - θ_star) 0
      simp only [PiLp.sub_apply, θ_star, PiLp.single_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hϑ)
    have hmem : ϑ ∈ bdParamSet := by
      rw [mem_bdParamSet_iff]
      have h_abs := abs_lt.mp h0
      constructor <;> linarith [min_le_left θ (1 - θ), min_le_right θ (1 - θ)]
    have hsub := bdKernel_real_apply_sub_eq hL hθ0 hθ1 hε0 hε1 hmem y x
    rw [lookAheadContrib_def, pow_one, bdParamFamily_def]
    have hin : ⟪EuclideanSpace.single (0 : Fin 1) (bdKernelSlope L ε y x), ϑ - θ_star⟫_ℝ =
        (ϑ 0 - θ) * bdKernelSlope L ε y x := by
      rw [EuclideanSpace.inner_single_left]
      simp [θ_star, mul_comm]
    rw [hin]
    change ((bdKernel L (ϑ 0) ε) y).real {x} = ((bdKernel L θ ε) y).real {x} +
      (ϑ 0 - θ) * bdKernelSlope L ε y x
    dsimp only [bdKernelSlope] at hsub ⊢
    linarith
  exact (hasGradientAt_const_add_inner_sub (((bdKernel L θ ε) y).real {x})
    (EuclideanSpace.single 0 (bdKernelSlope L ε y x)) θ_star).congr_of_eventuallyEq hcongr

/-- **Condition B** holds for `bdParamFamily L ε` at `EuclideanSpace.single 0 θ` (`k = 1`), with
exact zero cubic remainder on `bdParamSet`. -/
theorem conditionB_bdKernel {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ConditionB (bdParamFamily L ε) (bdPi L θ) bdParamSet (EuclideanSpace.single 0 θ) 1 := by
  have := isProbabilityMeasure_bdPi hL hθ0.le hθ1
  set θ_star := EuclideanSpace.single (0 : Fin 1) θ
  set r : ℝ := min θ (1 - θ)
  have hr : 0 < r := lt_min hθ0 (by linarith)
  have hpt (x y : Fin (L + 1)) := hasGradientAt_bdParamFamily_pt hL hθ0 hθ1 hε0 hε1 x y
  have hdiff (x y : Fin (L + 1)) :
      DifferentiableAt ℝ (fun ϑ ↦ lookAheadContrib (bdParamFamily L ε ϑ) 1 x y) θ_star :=
    (hpt x y).differentiableAt
  have hgrad_bind (x : Fin (L + 1)) :
      HasGradientAt (fun ϑ ↦ ((bdParamFamily L ε ϑ ^ 1 :
          Kernel (Fin (L + 1)) (Fin (L + 1))) ∘ₘ bdPi L θ).real {x})
        (∑' y : Fin (L + 1), (bdPi L θ).real {y} •
          ∇ (fun ϑ ↦ lookAheadContrib (bdParamFamily L ε ϑ) 1 x y) θ_star) θ_star := by
    have hcongr : (fun ϑ ↦ ((bdParamFamily L ε ϑ ^ 1 :
          Kernel (Fin (L + 1)) (Fin (L + 1))) ∘ₘ bdPi L θ).real {x}) =ᶠ[𝓝 θ_star]
        fun ϑ ↦ ∑ y : Fin (L + 1),
          (bdPi L θ).real {y} * lookAheadContrib (bdParamFamily L ε ϑ) 1 x y := by
      filter_upwards [Metric.ball_mem_nhds θ_star hr] with ϑ hϑ
      have h0 : |ϑ 0 - θ| < r := by
        have h1 := PiLp.norm_apply_le (ϑ - θ_star) 0
        simp only [PiLp.sub_apply, θ_star, PiLp.single_apply, Real.norm_eq_abs] at h1
        exact h1.trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hϑ)
      have h_abs := abs_lt.mp h0
      have := isMarkovKernel_bdKernel (L := L)
        (by linarith [min_le_left θ (1 - θ)]) (by linarith [min_le_right θ (1 - θ)]) hε0 hε1
      have : IsMarkovKernel (bdParamFamily L ε ϑ) := by rw [bdParamFamily_def]; infer_instance
      rw [bind_pow_real_singleton, tsum_fintype]
    rw [hasGradientAt_iff_hasFDerivAt, tsum_fintype, map_sum]
    refine (HasFDerivAt.fun_sum fun y _ ↦
      (((hdiff x y).hasGradientAt.hasFDerivAt.const_smul ((bdPi L θ).real {y})).congr_fderiv
        (by ext v; simp))).congr_of_eventuallyEq hcongr
  rw [conditionB_def]
  refine ⟨hdiff, fun _ ↦ Summable.of_finite, hgrad_bind, ⟨1, zero_lt_one, fun ϑ hϑ ↦ ?_⟩⟩
  refine ⟨Summable.of_finite, Summable.of_finite, ?_⟩
  simp_rw [tsum_fintype]
  have hmem := hϑ
  rw [mem_bdParamSet_iff] at hmem
  have := isMarkovKernel_bdKernel (L := L) hmem.1 hmem.2 hε0 hε1
  have := isMarkovKernel_bdKernel (L := L) hθ0.le (by linarith) hε0 hε1
  have hm1 : IsMarkovKernel (bdParamFamily L ε ϑ) := by rw [bdParamFamily_def]; infer_instance
  have hm0 : IsMarkovKernel (bdParamFamily L ε θ_star) := by
    rw [bdParamFamily_def, show θ_star 0 = θ by simp [θ_star]]; infer_instance
  have hzero (x : Fin (L + 1)) :
      ((bdParamFamily L ε ϑ ^ 1 : Kernel (Fin (L + 1)) (Fin (L + 1))) ∘ₘ bdPi L θ).real {x} -
        ((bdParamFamily L ε θ_star ^ 1 :
          Kernel (Fin (L + 1)) (Fin (L + 1))) ∘ₘ bdPi L θ).real {x} =
      ⟪kernelPiGrad (bdParamFamily L ε) (bdPi L θ) 1 θ_star x, ϑ - θ_star⟫_ℝ := by
    rw [bind_pow_real_singleton, bind_pow_real_singleton, tsum_fintype, tsum_fintype,
      ← Finset.sum_sub_distrib, kernelPiGrad_def, (hgrad_bind x).gradient, tsum_fintype,
      sum_inner]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [(hpt x y).gradient, inner_smul_left, EuclideanSpace.inner_single_left,
      ← mul_sub, lookAheadContrib_def, lookAheadContrib_def, pow_one, pow_one, bdParamFamily_def,
      bdParamFamily_def, show θ_star 0 = θ by simp [θ_star],
      bdKernel_real_apply_sub_eq hL hθ0 hθ1 hε0 hε1 hϑ y x]
    simp only [θ_star, PiLp.sub_apply, PiLp.single_apply, ite_true, conj_trivial]
    dsimp only [bdKernelSlope]; ring
  simp_rw [hzero, sub_self, abs_zero]
  exact mul_nonneg zero_le_one (pow_nonneg (norm_nonneg _) 3)

/-- Exact scalar form of `gradCovTrace` for the 1-parameter birth-and-death model. -/
theorem gradCovTrace_bdKernel_eq {L : ℕ} (hL : 2 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (sSq : ℝ) :
    gradCovTrace (bdParamFamily L ε) (bdPi L θ) 1 (EuclideanSpace.single 0 θ)
        (Matrix.of fun _ _ ↦ sSq) =
      sSq * ∑ x : Fin (L + 1), deriv (fun ϑ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x}) θ ^ 2 := by
  have hB := conditionB_bdKernel hL hθ0 hθ1 hε0 hε1
  rw [conditionB_def] at hB
  set θ_star := EuclideanSpace.single (0 : Fin 1) θ
  have hcoord (x : Fin (L + 1)) :
      kernelPiGrad (bdParamFamily L ε) (bdPi L θ) 1 θ_star x 0 =
        deriv (fun ϑ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x}) θ := by
    have hg := (hB.2.2.1 x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t)
        (EuclideanSpace.single (0 : Fin 1) 1) θ := by
      have heq : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
          fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) 1 := by
        ext t i; fin_cases i; simp
      rw [heq]
      simpa using (hasDerivAt_id θ).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hcomp : HasDerivAt (fun ϑ : ℝ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x})
        (⟪kernelPiGrad (bdParamFamily L ε) (bdPi L θ) 1 θ_star x,
          EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ) θ := by
      have h1 : HasDerivAt (fun ϑ : ℝ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x})
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
            (∑' y : Fin (L + 1), (bdPi L θ).real {y} •
              ∇ (fun ϑ ↦ lookAheadContrib (bdParamFamily L ε ϑ) 1 x y) θ_star)
            (EuclideanSpace.single (0 : Fin 1) 1)) θ :=
        (hg.comp_hasDerivAt θ hline).congr_of_eventuallyEq (.of_forall fun t ↦ by
          simp only [Function.comp_def, pow_one, bdParamFamily_def,
            show (EuclideanSpace.single (0 : Fin 1) t) 0 = t by simp])
      rwa [InnerProductSpace.toDual_apply_apply, ← (hB.2.2.1 x).gradient,
        ← kernelPiGrad_def] at h1
    rw [EuclideanSpace.inner_single_right] at hcomp
    simpa using hcomp.deriv.symm
  rw [gradCovTrace_eq_trace_of_fintype, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, kernelPiGradMatrix_def,
    Matrix.of_apply, Fin.sum_univ_one, hcoord]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Factoring `(1 - ε)` out of the stationary-pushforward parameter derivative (`4 ≤ L`). -/
theorem deriv_bind_bdPi_bdKernel_eq_one_sub_mul {L : ℕ} (hL : 4 ≤ L) {θ ε : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Fin (L + 1)) :
    deriv (fun ϑ ↦ ((bdKernel L ϑ ε) ∘ₘ bdPi L θ).real {x}) θ =
      (1 - ε) * deriv (fun ϑ ↦ ((bdKernel L ϑ 0) ∘ₘ bdPi L θ).real {x}) θ := by
  rw [deriv_bind_bdPi_bdKernel_eq hL hθ0 hθ1 hε0 hε1 x,
    deriv_bind_bdPi_bdKernel_eq hL hθ0 hθ1 le_rfl zero_le_one x, sub_zero, one_mul]

end ParametricRegularity

end Papers.arxiv_2610_04069

end
end
