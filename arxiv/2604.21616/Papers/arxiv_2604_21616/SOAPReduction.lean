module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Convergence Rate
   Analysis of SOAP with Arbitrary Orthogonal Projection Matrices", arXiv:2604.21616,
   https://arxiv.org/abs/2604.21616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_21616.Defs
public import Papers.arxiv_2604_21616.TrajectoryProperties

import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Reduction of Original SOAP to Generalized SOAP

Symmetry preservation of the Kronecker preconditioners `L_k, R_k` along Algorithm 1 (SOAP),
trajectory-level reduction of Algorithm 1 to Algorithm 2 (Generalized SOAP), filtration
adaptedness of the periodic eigenvector projection matrices `P_k, Q_k`, and canonical eigenvector
selection via `Matrix.IsHermitian.eigenvectorUnitary` on arbitrary filtrations over countable
sample spaces.

## Main declarations

- **Preconditioner symmetry**: `Papers.arxiv_2604_21616.isHermitian_soapL`,
  `Papers.arxiv_2604_21616.isHermitian_soapR`.
- **Reduction of SOAP to Generalized SOAP**:
  `Papers.arxiv_2604_21616.soapX_eq_gsoapX`, `Papers.arxiv_2604_21616.soapM_eq_gsoapM`,
  `Papers.arxiv_2604_21616.soapV_eq_gsoapV`, `Papers.arxiv_2604_21616.soapG_eq_gsoapG`.
- **Filtration adaptedness of `soapP` and `soapQ`**:
  `Papers.arxiv_2604_21616.soapP_stronglyMeasurable`,
  `Papers.arxiv_2604_21616.soapQ_stronglyMeasurable`.
- **Canonical eigenvector selector and countable-sample-space adaptedness**:
  `Papers.arxiv_2604_21616.soapEigenvectorUnitary`,
  `Papers.arxiv_2604_21616.soapEigenvectorUnitary_of_isHermitian`,
  `Papers.arxiv_2604_21616.soapP_eigenvectorUnitary_eq`,
  `Papers.arxiv_2604_21616.soapQ_eigenvectorUnitary_eq`,
  `Papers.arxiv_2604_21616.soapP_stronglyMeasurable_of_countable`,
  `Papers.arxiv_2604_21616.soapQ_stronglyMeasurable_of_countable`,
  `Papers.arxiv_2604_21616.soap_integrable_of_countable`.

## Source correspondence

- `SOAP.tex`: Algorithm `\label{soap}` and Algorithm
  `\label{gsoap}` (lines 163–213), where Algorithm 2 generalizes Algorithm 1 to arbitrary
  `ℱ_{k-1}`-measurable orthogonal projection matrices `P_{k-1}, Q_{k-1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory
open scoped Matrix

private instance instPseudoMetrizableMatrixSR {p q : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstanceAs <| TopologicalSpace.PseudoMetrizableSpace (Fin p → Fin q → ℝ)

private instance instSecondCountableMatrixSR {p q : ℕ} :
    SecondCountableTopology (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstanceAs <| SecondCountableTopology (Fin p → Fin q → ℝ)

private instance instOpensMeasurableMatrixSR {p q : ℕ} :
    OpensMeasurableSpace (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstanceAs <| OpensMeasurableSpace (Fin p → Fin q → ℝ)

private instance instMeasurableSingletonMatrixSR {p q : ℕ} :
    MeasurableSingletonClass (Matrix (Fin p) (Fin q) ℝ) :=
  inferInstanceAs <| MeasurableSingletonClass (Fin p → Fin q → ℝ)

/-! ### 1. Measurability Helpers -/

section MeasurabilityHelpers

private lemma measurable_matrix_transpose_sr {p q : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin p) (Fin q) ℝ → Matrix (Fin q) (Fin p) ℝ) :=
  Measurable.of_eval_matrix _ fun i j ↦ Matrix.measurable_apply (i := j) (j := i)

private lemma stronglyMeasurable_matrix_mul_sr {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q r : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} {B : Ω → Matrix (Fin q) (Fin r) ℝ}
    (hA : StronglyMeasurable[m₀] A) (hB : StronglyMeasurable[m₀] B) :
    StronglyMeasurable[m₀] (fun ω ↦ A ω * B ω) :=
  (TauCeti.measurable_matrix_mul.comp (hA.measurable.prodMk hB.measurable)).stronglyMeasurable

private lemma stronglyMeasurable_matrix_transpose_sr {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {p q : ℕ} {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) :
    StronglyMeasurable[m₀] (fun ω ↦ (A ω)ᵀ) :=
  (measurable_matrix_transpose_sr.comp hA.measurable).stronglyMeasurable

private lemma stronglyMeasurable_entrySq_sr {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) :
    StronglyMeasurable[m₀] (fun ω ↦ entrySq (A ω)) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entrySq_apply]
  exact hA.measurable.eval_matrix.pow_const 2

private lemma stronglyMeasurable_entryAddConst_sr {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) (c : ℝ) :
    StronglyMeasurable[m₀] (fun ω ↦ entryAddConst (A ω) c) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entryAddConst_apply]
  exact hA.measurable.eval_matrix.add_const c

private lemma stronglyMeasurable_entrySqrt_sr {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : StronglyMeasurable[m₀] A) :
    StronglyMeasurable[m₀] (fun ω ↦ entrySqrt (A ω)) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entrySqrt_apply]
  exact hA.measurable.eval_matrix.sqrt

private lemma stronglyMeasurable_entryDiv_sr {Ω : Type*} {m₀ : MeasurableSpace Ω} {p q : ℕ}
    {A B : Ω → Matrix (Fin p) (Fin q) ℝ}
    (hA : StronglyMeasurable[m₀] A) (hB : StronglyMeasurable[m₀] B) :
    StronglyMeasurable[m₀] (fun ω ↦ entryDiv (A ω) (B ω)) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).stronglyMeasurable
  simp only [entryDiv_apply]
  exact hA.measurable.eval_matrix.div hB.measurable.eval_matrix

private lemma stronglyMeasurable_comp_of_countable {Ω : Type*} [Countable Ω]
    {m₀ : MeasurableSpace Ω} {p q : ℕ}
    (g : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin q) (Fin q) ℝ)
    {f : Ω → Matrix (Fin p) (Fin p) ℝ} (hf : StronglyMeasurable[m₀] f) :
    StronglyMeasurable[m₀] (fun ω ↦ g (f ω)) := by
  classical
  have hm : @Measurable Ω (Matrix (Fin q) (Fin q) ℝ) m₀ inferInstance (fun ω ↦ g (f ω)) := by
    intro s _
    have h_eq : (fun ω ↦ g (f ω)) ⁻¹' s =
        ⋃ ω : Ω, if g (f ω) ∈ s then f ⁻¹' {f ω} else ∅ := by
      ext ω'
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨ω', by simp only [h, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff]⟩
      · rintro ⟨ω, h⟩
        split_ifs at h with hg
        · simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
          rwa [h]
        · exact False.elim h
    rw [h_eq]
    exact @MeasurableSet.iUnion Ω _ m₀ _ _ fun ω ↦ by
      split_ifs
      · exact hf.measurable (measurableSet_singleton (f ω))
      · exact @MeasurableSet.empty Ω m₀
  exact hm.stronglyMeasurable

end MeasurabilityHelpers

/-! ### 2. Symmetry Preservation and Trajectory Equivalence -/

section SOAPGeneral

variable {m n : ℕ} {Ω : Type*} (cfg : SOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
  (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
  (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
  (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
  (eigL : Matrix (Fin m) (Fin m) ℝ → Matrix.orthogonalGroup (Fin m) ℝ)
  (eigR : Matrix (Fin n) (Fin n) ℝ → Matrix.orthogonalGroup (Fin n) ℝ)

/-- Symmetry of the left Kronecker preconditioner `soapL` is preserved along SOAP iterations
whenever `L₀` is symmetric. -/
theorem isHermitian_soapL (hL₀ : L₀.IsHermitian) (k : ℕ) (ω : Ω) :
    (soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).IsHermitian := by
  induction k with
  | zero => rw [soapL_zero]; exact hL₀
  | succ s ih =>
    rw [soapL_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω]
    have hGG : (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω *
        (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω)ᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self
          (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω)
    exact (ih.smul (star_trivial cfg.beta)).add (hGG.smul (star_trivial (1 - cfg.beta)))

/-- Symmetry of the right Kronecker preconditioner `soapR` is preserved along SOAP iterations
whenever `R₀` is symmetric. -/
theorem isHermitian_soapR (hR₀ : R₀.IsHermitian) (k : ℕ) (ω : Ω) :
    (soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).IsHermitian := by
  induction k with
  | zero => rw [soapR_zero]; exact hR₀
  | succ s ih =>
    rw [soapR_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω]
    have hGG : ((soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω)ᵀ *
        soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self
          (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω)
    exact (ih.smul (star_trivial cfg.beta)).add (hGG.smul (star_trivial (1 - cfg.beta)))

private lemma soap_eq_gsoap_triple (k : ℕ) (ω : Ω) :
    (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k + 1) ω = gsoapX cfg.toGSOAP X₁ gradOracle
      (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)
      (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR) (k + 1) ω) ∧
    (soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω = gsoapM cfg.toGSOAP X₁ gradOracle
      (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)
      (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR) k ω) ∧
    (soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω = gsoapV cfg.toGSOAP X₁ gradOracle
      (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)
      (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR) k ω) := by
  let P := soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
  let Q := soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [soapX_one, gsoapX_one]
    · rw [soapM_zero, gsoapM_zero]
    · rw [soapV_zero, gsoapV_zero]
  | succ s ih =>
    rcases ih with ⟨hX, hM, hV⟩
    have hG : soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω =
        gsoapG cfg.toGSOAP X₁ gradOracle P Q (s + 1) ω := by
      rw [soapG_def, gsoapG_def, hX]
    have hMs1 : soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω =
        gsoapM cfg.toGSOAP X₁ gradOracle P Q (s + 1) ω := by
      rw [soapM_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω,
        gsoapM_step cfg.toGSOAP X₁ gradOracle P Q (Nat.succ_pos s) ω]
      simp only [Nat.succ_sub_one]; rw [hM, hG]; rfl
    have hVs1 : soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω =
        gsoapV cfg.toGSOAP X₁ gradOracle P Q (s + 1) ω := by
      rw [soapV_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω,
        gsoapV_step cfg.toGSOAP X₁ gradOracle P Q (Nat.succ_pos s) ω,
        gsoapGProj_def cfg.toGSOAP X₁ gradOracle P Q (s + 1) ω]
      simp only [Nat.succ_sub_one]; rw [hV, hG]; rfl
    have hXs2 : soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 2) ω =
        gsoapX cfg.toGSOAP X₁ gradOracle P Q (s + 2) ω := by
      rw [soapX_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω,
        gsoapX_step cfg.toGSOAP X₁ gradOracle P Q (Nat.succ_pos s) ω,
        gsoapMProj_def cfg.toGSOAP X₁ gradOracle P Q (s + 1) ω]
      simp only [Nat.succ_sub_one]; rw [hX, hMs1, hVs1]; rfl
    exact ⟨hXs2, hMs1, hVs1⟩

/-- The primal iterates `soapX` coincide with `gsoapX` for `cfg.toGSOAP` and projection processes
`soapP`, `soapQ`. -/
theorem soapX_eq_gsoapX (k : ℕ) (ω : Ω) :
    soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω = gsoapX cfg.toGSOAP X₁ gradOracle
      (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)
      (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR) k ω := by
  cases k with
  | zero => rw [soapX_zero, gsoapX_zero]
  | succ s => exact (soap_eq_gsoap_triple cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω).1

/-- The first-moment iterates `soapM` coincide with `gsoapM` for `cfg.toGSOAP` and projection
processes `soapP`, `soapQ`. -/
theorem soapM_eq_gsoapM (k : ℕ) (ω : Ω) :
    soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω = gsoapM cfg.toGSOAP X₁ gradOracle
      (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)
      (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR) k ω :=
  (soap_eq_gsoap_triple cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.1

/-- The second-moment iterates `soapV` coincide with `gsoapV` for `cfg.toGSOAP` and projection
processes `soapP`, `soapQ`. -/
theorem soapV_eq_gsoapV (k : ℕ) (ω : Ω) :
    soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω = gsoapV cfg.toGSOAP X₁ gradOracle
      (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)
      (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR) k ω :=
  (soap_eq_gsoap_triple cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω).2.2

/-- The stochastic gradients `soapG` coincide with `gsoapG` for `cfg.toGSOAP` and projection
processes `soapP`, `soapQ`. -/
theorem soapG_eq_gsoapG (k : ℕ) (ω : Ω) :
    soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω = gsoapG cfg.toGSOAP X₁ gradOracle
      (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)
      (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR) k ω := by
  rw [soapG_def, gsoapG_def, soapX_eq_gsoapX]

private lemma stronglyMeasurable_soapState_aux {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (heigL : ∀ {s : ℕ} {L : Ω → Matrix (Fin m) (Fin m) ℝ}, StronglyMeasurable[ℱ s] L →
      StronglyMeasurable[ℱ s] (fun ω ↦ (eigL (L ω) : Matrix (Fin m) (Fin m) ℝ)))
    (heigR : ∀ {s : ℕ} {R : Ω → Matrix (Fin n) (Fin n) ℝ}, StronglyMeasurable[ℱ s] R →
      StronglyMeasurable[ℱ s] (fun ω ↦ (eigR (R ω) : Matrix (Fin n) (Fin n) ℝ)))
    {k : ℕ}
    (hGrad : ∀ s, 1 ≤ s → s ≤ k → @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω)
      (Matrix (Fin m) (Fin n) ℝ) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gradOracle s))) :
    StronglyMeasurable[ℱ k] (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k + 1)) ∧
    StronglyMeasurable[ℱ k] (soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k) ∧
    StronglyMeasurable[ℱ k] (soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k) ∧
    StronglyMeasurable[ℱ k] (soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k) ∧
    StronglyMeasurable[ℱ k] (soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k) ∧
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω : Matrix (Fin m) (Fin m) ℝ)) ∧
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω : Matrix (Fin n) (Fin n) ℝ)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 1 = fun _ ↦ X₁ from
        funext (soapX_one cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)]; exact stronglyMeasurable_const
    · rw [show soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 = fun _ ↦ 0 from
        funext (soapM_zero cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)]; exact stronglyMeasurable_const
    · rw [show soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 = fun _ ↦ 0 from
        funext (soapV_zero cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)]; exact stronglyMeasurable_const
    · rw [show soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 = fun _ ↦ L₀ from
        funext (soapL_zero cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)]; exact stronglyMeasurable_const
    · rw [show soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 = fun _ ↦ R₀ from
        funext (soapR_zero cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR)]; exact stronglyMeasurable_const
    · rw [show (fun ω ↦ (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω :
        Matrix (Fin m) (Fin m) ℝ)) = fun _ ↦ (P₀ : Matrix (Fin m) (Fin m) ℝ) from by
        ext ω; rw [soapP_zero]]; exact stronglyMeasurable_const
    · rw [show (fun ω ↦ (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR 0 ω :
        Matrix (Fin n) (Fin n) ℝ)) = fun _ ↦ (Q₀ : Matrix (Fin n) (Fin n) ℝ) from by
        ext ω; rw [soapQ_zero]]; exact stronglyMeasurable_const
  | succ s ih =>
    rcases ih (fun r hr1 hrs ↦ hGrad r hr1 (hrs.trans (Nat.le_succ s))) with
      ⟨hXs1, hMs, hVs, hLs, hRs, hPs, hQs⟩
    have hle : ℱ s ≤ ℱ (s + 1) := ℱ.mono (Nat.le_succ s)
    have hXs1' := hXs1.mono hle; have hMs' := hMs.mono hle; have hVs' := hVs.mono hle
    have hLs' := hLs.mono hle; have hRs' := hRs.mono hle
    have hPs' := hPs.mono hle; have hQs' := hQs.mono hle
    have hGs1 : StronglyMeasurable[ℱ (s + 1)]
        (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1)) := by
      rw [show soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) = fun ω ↦ Function.uncurry
        (gradOracle (s + 1)) (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω, ω) from
        funext (soapG_def cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1))]
      exact ((hGrad (s + 1) (Nat.succ_pos s) le_rfl).comp
        (hXs1'.measurable.prodMk (@measurable_id Ω (ℱ (s + 1))))).stronglyMeasurable
    have hMs1 : StronglyMeasurable[ℱ (s + 1)]
        (soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1)) := by
      rw [show soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) = fun ω ↦ cfg.theta • soapM cfg
        X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω + (1 - cfg.theta) • soapG cfg X₁ L₀ R₀ P₀ Q₀
        gradOracle eigL eigR (s + 1) ω from
        funext (soapM_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s))]
      exact (hMs'.const_smul cfg.theta).add (hGs1.const_smul (1 - cfg.theta))
    have hGProj := stronglyMeasurable_matrix_mul_sr
      (stronglyMeasurable_matrix_mul_sr (stronglyMeasurable_matrix_transpose_sr hPs') hGs1) hQs'
    have hVs1 : StronglyMeasurable[ℱ (s + 1)]
        (soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1)) := by
      rw [show soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) = fun ω ↦ cfg.beta • soapV cfg
        X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω + (1 - cfg.beta) • entrySq ((soapP cfg X₁ L₀ R₀ P₀
        Q₀ gradOracle eigL eigR s ω : Matrix (Fin m) (Fin m) ℝ)ᵀ * soapG cfg X₁ L₀ R₀ P₀ Q₀
        gradOracle eigL eigR (s + 1) ω * (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :
        Matrix (Fin n) (Fin n) ℝ)) from
        funext (soapV_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s))]
      exact (hVs'.const_smul cfg.beta).add
        ((stronglyMeasurable_entrySq_sr hGProj).const_smul (1 - cfg.beta))
    have hMProj := stronglyMeasurable_matrix_mul_sr
      (stronglyMeasurable_matrix_mul_sr (stronglyMeasurable_matrix_transpose_sr hPs') hMs1) hQs'
    have hXs2 : StronglyMeasurable[ℱ (s + 1)]
        (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 2)) := by
      rw [show soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 2) = fun ω ↦ soapX cfg X₁ L₀ R₀
        P₀ Q₀ gradOracle eigL eigR (s + 1) ω - cfg.eta • ((soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        eigL eigR s ω : Matrix (Fin m) (Fin m) ℝ) * entryDiv ((soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        eigL eigR s ω : Matrix (Fin m) (Fin m) ℝ)ᵀ * soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
        (s + 1) ω * (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :
        Matrix (Fin n) (Fin n) ℝ)) (entrySqrt (entryAddConst (soapV cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        eigL eigR (s + 1) ω) cfg.eps)) * (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :
        Matrix (Fin n) (Fin n) ℝ)ᵀ) from
        funext (soapX_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s))]
      have hden :=
        stronglyMeasurable_entrySqrt_sr (stronglyMeasurable_entryAddConst_sr hVs1 cfg.eps)
      have hdiv := stronglyMeasurable_entryDiv_sr hMProj hden
      exact hXs1'.sub ((stronglyMeasurable_matrix_mul_sr
        (stronglyMeasurable_matrix_mul_sr hPs' hdiv)
        (stronglyMeasurable_matrix_transpose_sr hQs')).const_smul cfg.eta)
    have hLs1 : StronglyMeasurable[ℱ (s + 1)]
        (soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1)) := by
      rw [show soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) = fun ω ↦ cfg.beta • soapL cfg
        X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω + (1 - cfg.beta) • (soapG cfg X₁ L₀ R₀ P₀ Q₀
        gradOracle eigL eigR (s + 1) ω * (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
        (s + 1) ω)ᵀ) from
        funext (soapL_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s))]
      exact (hLs'.const_smul cfg.beta).add
        ((stronglyMeasurable_matrix_mul_sr hGs1
          (stronglyMeasurable_matrix_transpose_sr hGs1)).const_smul (1 - cfg.beta))
    have hRs1 : StronglyMeasurable[ℱ (s + 1)]
        (soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1)) := by
      rw [show soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) = fun ω ↦ cfg.beta • soapR cfg
        X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω + (1 - cfg.beta) • ((soapG cfg X₁ L₀ R₀ P₀ Q₀
        gradOracle eigL eigR (s + 1) ω)ᵀ * soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
        (s + 1) ω) from
        funext (soapR_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s))]
      exact (hRs'.const_smul cfg.beta).add
        ((stronglyMeasurable_matrix_mul_sr (stronglyMeasurable_matrix_transpose_sr hGs1)
          hGs1).const_smul (1 - cfg.beta))
    have hPs1 : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦
        (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω : Matrix (Fin m) (Fin m) ℝ)) := by
      by_cases hmod : (s + 1) % cfg.freq = 0
      · rw [show (fun ω ↦ (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω :
          Matrix (Fin m) (Fin m) ℝ)) = fun ω ↦ (eigL (soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
            (s + 1) ω) : Matrix (Fin m) (Fin m) ℝ) from by
          ext ω; rw [soapP_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω]
          simp only [Nat.succ_eq_add_one]; split_ifs; rfl]
        exact heigL hLs1
      · rw [show (fun ω ↦ (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω :
          Matrix (Fin m) (Fin m) ℝ)) = fun ω ↦ (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :
            Matrix (Fin m) (Fin m) ℝ) from by
          ext ω; rw [soapP_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω]
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; split_ifs; rfl]
        exact hPs'
    have hQs1 : StronglyMeasurable[ℱ (s + 1)] (fun ω ↦
        (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω : Matrix (Fin n) (Fin n) ℝ)) := by
      by_cases hmod : (s + 1) % cfg.freq = 0
      · rw [show (fun ω ↦ (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω :
          Matrix (Fin n) (Fin n) ℝ)) = fun ω ↦ (eigR (soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
            (s + 1) ω) : Matrix (Fin n) (Fin n) ℝ) from by
          ext ω; rw [soapQ_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω]
          simp only [Nat.succ_eq_add_one]; split_ifs; rfl]
        exact heigR hRs1
      · rw [show (fun ω ↦ (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (s + 1) ω :
          Matrix (Fin n) (Fin n) ℝ)) = fun ω ↦ (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR s ω :
            Matrix (Fin n) (Fin n) ℝ) from by
          ext ω; rw [soapQ_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (Nat.succ_pos s) ω]
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; split_ifs; rfl]
        exact hQs'
    exact ⟨hXs2, hMs1, hVs1, hLs1, hRs1, hPs1, hQs1⟩

/-- For every `k`, the left projection matrix `soapP ... k` is `ℱ k`-strongly measurable when
`gradOracle s` (`1 ≤ s ≤ k`), `eigL`, and `eigR` are measurable. -/
theorem soapP_stronglyMeasurable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {k : ℕ}
    (hGrad : ∀ s, 1 ≤ s → s ≤ k → @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω)
      (Matrix (Fin m) (Fin n) ℝ) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gradOracle s)))
    (heigL : Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ (eigL A : Matrix (Fin m) (Fin m) ℝ)))
    (heigR : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (eigR A : Matrix (Fin n) (Fin n) ℝ))) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω : Matrix (Fin m) (Fin m) ℝ)) :=
  (stronglyMeasurable_soapState_aux cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    (fun hL ↦ (heigL.comp hL.measurable).stronglyMeasurable)
    (fun hR ↦ (heigR.comp hR.measurable).stronglyMeasurable) hGrad).2.2.2.2.2.1

/-- For every `k`, the right projection matrix `soapQ ... k` is `ℱ k`-strongly measurable when
`gradOracle s` (`1 ≤ s ≤ k`), `eigL`, and `eigR` are measurable. -/
theorem soapQ_stronglyMeasurable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {k : ℕ}
    (hGrad : ∀ s, 1 ≤ s → s ≤ k → @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω)
      (Matrix (Fin m) (Fin n) ℝ) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gradOracle s)))
    (heigL : Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ (eigL A : Matrix (Fin m) (Fin m) ℝ)))
    (heigR : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (eigR A : Matrix (Fin n) (Fin n) ℝ))) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω : Matrix (Fin n) (Fin n) ℝ)) :=
  (stronglyMeasurable_soapState_aux cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
    (fun hL ↦ (heigL.comp hL.measurable).stronglyMeasurable)
    (fun hR ↦ (heigR.comp hR.measurable).stronglyMeasurable) hGrad).2.2.2.2.2.2

end SOAPGeneral

/-! ### 3. Canonical Eigenvector Selector and Countable Sample Spaces -/

/-- Canonical orthogonal eigenvector selector using `Matrix.IsHermitian.eigenvectorUnitary` on
Hermitian matrices and `1` otherwise. -/
def soapEigenvectorUnitary (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.orthogonalGroup (Fin m) ℝ := by
  classical
  exact if h : A.IsHermitian then h.eigenvectorUnitary else 1

/-- On a symmetric matrix `A`, `soapEigenvectorUnitary` evaluates to `hA.eigenvectorUnitary`. -/
theorem soapEigenvectorUnitary_of_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    soapEigenvectorUnitary m A = hA.eigenvectorUnitary := by
  classical
  rw [soapEigenvectorUnitary]
  split_ifs
  rfl

/-- When `L₀` is symmetric and `k % cfg.freq = 0` (`1 ≤ k`), `soapP` with `soapEigenvectorUnitary`
selects `(isHermitian_soapL ...).eigenvectorUnitary`. -/
theorem soapP_eigenvectorUnitary_eq {m n : ℕ} {Ω : Type*} (cfg : SOAP)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (hL₀ : L₀.IsHermitian) {k : ℕ} (hk : 1 ≤ k) (hmod : k % cfg.freq = 0) (ω : Ω) :
    soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) k ω =
      (isHermitian_soapL cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) hL₀ k ω).eigenvectorUnitary := by
  rw [soapP_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle (soapEigenvectorUnitary m)
    (soapEigenvectorUnitary n) hk ω]
  split_ifs
  exact soapEigenvectorUnitary_of_isHermitian _

/-- When `R₀` is symmetric and `k % cfg.freq = 0` (`1 ≤ k`), `soapQ` with `soapEigenvectorUnitary`
selects `(isHermitian_soapR ...).eigenvectorUnitary`. -/
theorem soapQ_eigenvectorUnitary_eq {m n : ℕ} {Ω : Type*} (cfg : SOAP)
    (X₁ : Matrix (Fin m) (Fin n) ℝ) (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (hR₀ : R₀.IsHermitian) {k : ℕ} (hk : 1 ≤ k) (hmod : k % cfg.freq = 0) (ω : Ω) :
    soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) k ω =
      (isHermitian_soapR cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) hR₀ k ω).eigenvectorUnitary := by
  rw [soapQ_step cfg X₁ L₀ R₀ P₀ Q₀ gradOracle (soapEigenvectorUnitary m)
    (soapEigenvectorUnitary n) hk ω]
  split_ifs
  exact soapEigenvectorUnitary_of_isHermitian _

/-- On any countable sample space `[Countable Ω]` equipped with an arbitrary filtration
`ℱ : Filtration ℕ mΩ`, `soapP` instantiated with `Matrix.IsHermitian.eigenvectorUnitary`
(`soapEigenvectorUnitary`) is `ℱ k`-strongly measurable whenever `gradOracle s` is adapted for
`1 ≤ s ≤ k`, without requiring Borel measurability of eigenvector selection. -/
theorem soapP_stronglyMeasurable_of_countable {m n : ℕ} {Ω : Type*} [Countable Ω]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} (cfg : SOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
    {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    (hGrad : ∀ s, 1 ≤ s → s ≤ k → @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω)
      (Matrix (Fin m) (Fin n) ℝ) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gradOracle s))) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) k ω : Matrix (Fin m) (Fin m) ℝ)) :=
  (stronglyMeasurable_soapState_aux cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
    (soapEigenvectorUnitary m) (soapEigenvectorUnitary n)
    (fun hL ↦ stronglyMeasurable_comp_of_countable
      (fun A ↦ (soapEigenvectorUnitary m A : Matrix (Fin m) (Fin m) ℝ)) hL)
    (fun hR ↦ stronglyMeasurable_comp_of_countable
      (fun A ↦ (soapEigenvectorUnitary n A : Matrix (Fin n) (Fin n) ℝ)) hR)
    hGrad).2.2.2.2.2.1

/-- On any countable sample space `[Countable Ω]` equipped with an arbitrary filtration
`ℱ : Filtration ℕ mΩ`, `soapQ` instantiated with `Matrix.IsHermitian.eigenvectorUnitary`
(`soapEigenvectorUnitary`) is `ℱ k`-strongly measurable whenever `gradOracle s` is adapted for
`1 ≤ s ≤ k`, without requiring Borel measurability of eigenvector selection. -/
theorem soapQ_stronglyMeasurable_of_countable {m n : ℕ} {Ω : Type*} [Countable Ω]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} (cfg : SOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (L₀ : Matrix (Fin m) (Fin m) ℝ) (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix.orthogonalGroup (Fin m) ℝ) (Q₀ : Matrix.orthogonalGroup (Fin n) ℝ)
    {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    (hGrad : ∀ s, 1 ≤ s → s ≤ k → @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω)
      (Matrix (Fin m) (Fin n) ℝ) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gradOracle s))) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ (soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
        (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) k ω : Matrix (Fin n) (Fin n) ℝ)) :=
  (stronglyMeasurable_soapState_aux cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
    (soapEigenvectorUnitary m) (soapEigenvectorUnitary n)
    (fun hL ↦ stronglyMeasurable_comp_of_countable
      (fun A ↦ (soapEigenvectorUnitary m A : Matrix (Fin m) (Fin m) ℝ)) hL)
    (fun hR ↦ stronglyMeasurable_comp_of_countable
      (fun A ↦ (soapEigenvectorUnitary n A : Matrix (Fin n) (Fin n) ℝ)) hR)
    hGrad).2.2.2.2.2.2

/-- On any countable probability space `[Countable Ω] [IsProbabilityMeasure μ]` equipped with an
arbitrary filtration `ℱ : Filtration ℕ mΩ`, automatic `L^2` and `L^1` integrability propagation
specializes directly to original SOAP with `Matrix.IsHermitian.eigenvectorUnitary`. -/
theorem soap_integrable_of_countable {m n : ℕ} {Ω : Type*} [Countable Ω] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {cfg : SOAP} {X₁ : Matrix (Fin m) (Fin n) ℝ}
    {L₀ : Matrix (Fin m) (Fin m) ℝ} {R₀ : Matrix (Fin n) (Fin n) ℝ}
    {P₀ : Matrix.orthogonalGroup (Fin m) ℝ} {Q₀ : Matrix.orthogonalGroup (Fin n) ℝ}
    {gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF)
    (heps : 0 < cfg.eps) (hbeta0 : 0 ≤ cfg.beta) (hbeta1 : cfg.beta ≤ 1)
    {K : ℕ}
    (hGrad : ∀ k, 1 ≤ k → k ≤ K → @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω)
      (Matrix (Fin m) (Fin n) ℝ) (@Prod.instMeasurableSpace _ _ inferInstance (ℱ k)) inferInstance
      (Function.uncurry (gradOracle k)))
    (hG_sq : ∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ frobeniusNorm
        (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
          (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) k ω -
          gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
            (soapEigenvectorUnitary m) (soapEigenvectorUnitary n) k ω)) ^ 2) μ) :
    let eigL := soapEigenvectorUnitary m
    let eigR := soapEigenvectorUnitary n
    open scoped Matrix.Norms.Frobenius in
    (∀ k, 1 ≤ k → k ≤ K → MemLp (soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k) 2 μ) ∧
    (∀ k, k ≤ K → MemLp (soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k) 2 μ) ∧
    (∀ k, k ≤ K → MemLp (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k + 1)) 2 μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 →
      MemLp (fun ω ↦ gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω)) 2 μ) ∧
    (∀ k, 1 ≤ k → k ≤ K + 1 →
      Integrable (fun ω ↦ f (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω)) μ) ∧
    (∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ Matrix.nuclearNorm
        (gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k ω))) μ) := by
  intro eigL eigR
  let P := soapP cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
  let Q := soapQ cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR
  let gO : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ :=
    fun s ↦ if 1 ≤ s ∧ s ≤ K then gradOracle s else fun _ _ ↦ 0
  let P' : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ :=
    fun s ↦ if s < K then P s else fun _ ↦ 1
  let Q' : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ :=
    fun s ↦ if s < K then Q s else fun _ ↦ 1
  have hP'_eq : ∀ r < K, P' r = P r := fun r hr ↦ by simp only [P', hr, ↓reduceIte]
  have hQ'_eq : ∀ r < K, Q' r = Q r := fun r hr ↦ by simp only [Q', hr, ↓reduceIte]
  have hgO_eq : ∀ r, 1 ≤ r → r ≤ K → gO r = gradOracle r := fun r hr1 hr2 ↦ by
    simp only [gO, hr1, hr2, and_self, ↓reduceIte]
  have hP'_sm : ∀ s, StronglyMeasurable[ℱ s] (fun ω ↦ (P' s ω : Matrix (Fin m) (Fin m) ℝ)) := by
    intro s
    by_cases hs : s < K
    · simp only [P', hs, ↓reduceIte]
      exact soapP_stronglyMeasurable_of_countable (ℱ := ℱ) cfg X₁ L₀ R₀ P₀ Q₀ fun r hr1 hrs ↦
        hGrad r hr1 (hrs.trans hs.le)
    · simp only [P', hs, ↓reduceIte]
      exact stronglyMeasurable_const
  have hQ'_sm : ∀ s, StronglyMeasurable[ℱ s] (fun ω ↦ (Q' s ω : Matrix (Fin n) (Fin n) ℝ)) := by
    intro s
    by_cases hs : s < K
    · simp only [Q', hs, ↓reduceIte]
      exact soapQ_stronglyMeasurable_of_countable (ℱ := ℱ) cfg X₁ L₀ R₀ P₀ Q₀ fun r hr1 hrs ↦
        hGrad r hr1 (hrs.trans hs.le)
    · simp only [Q', hs, ↓reduceIte]
      exact stronglyMeasurable_const
  have hgO_meas : ∀ s, @Measurable (Matrix (Fin m) (Fin n) ℝ × Ω) (Matrix (Fin m) (Fin n) ℝ)
      (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
      (Function.uncurry (gO s)) := by
    intro s
    by_cases hs : 1 ≤ s ∧ s ≤ K
    · simp only [gO, hs]
      exact hGrad s hs.1 hs.2
    · simp only [gO, hs]
      exact @measurable_const (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ × Ω)
        inferInstance (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) 0
  have hG_sq' : ∀ k, 1 ≤ k → k ≤ K →
      Integrable (fun ω ↦ frobeniusNorm
        (gsoapG cfg.toGSOAP X₁ gO P' Q' k ω -
          gradF (gsoapX cfg.toGSOAP X₁ gO P' Q' k ω)) ^ 2) μ := by
    intro k hk1 hkK
    have hG_eq : gsoapG cfg.toGSOAP X₁ gO P' Q' k =
        soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k :=
      (gsoapG_congr cfg.toGSOAP X₁ hk1 hkK hP'_eq hQ'_eq hgO_eq).trans
        (funext (soapG_eq_gsoapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k)).symm
    have hX_eq : gsoapX cfg.toGSOAP X₁ gO P' Q' k =
        soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k :=
      (gsoapX_congr cfg.toGSOAP X₁ (hkK.trans (Nat.le_succ K)) hP'_eq hQ'_eq hgO_eq).trans
        (funext (soapX_eq_gsoapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k)).symm
    simp_rw [congr_fun hG_eq, congr_fun hX_eq]
    exact hG_sq k hk1 hkK
  have hint := gsoap_integrable (ℱ := ℱ) (P := P') (Q := Q') (gradOracle := gO)
    hf heps hbeta0 hbeta1 hP'_sm hQ'_sm hgO_meas hG_sq'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hkK
    rw [show soapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k =
      gsoapG cfg.toGSOAP X₁ gO P' Q' k from (funext
        (soapG_eq_gsoapG cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k)).trans
        (gsoapG_congr cfg.toGSOAP X₁ hk1 hkK hP'_eq hQ'_eq hgO_eq).symm]
    exact hint.1 k hk1 hkK
  · intro k hk
    rw [show soapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k =
      gsoapM cfg.toGSOAP X₁ gO P' Q' k from (funext
        (soapM_eq_gsoapM cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k)).trans
        (gsoapM_congr cfg.toGSOAP X₁ hk hP'_eq hQ'_eq hgO_eq).symm]
    exact hint.2.1 k hk
  · intro k hk
    rw [show soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k + 1) =
      gsoapX cfg.toGSOAP X₁ gO P' Q' (k + 1) from (funext
        (soapX_eq_gsoapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR (k + 1))).trans
        (gsoapX_congr cfg.toGSOAP X₁ (Nat.succ_le_succ hk) hP'_eq hQ'_eq hgO_eq).symm]
    exact hint.2.2.1 k hk
  · intro k hk1 hkK
    have hx : soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k =
        gsoapX cfg.toGSOAP X₁ gO P' Q' k :=
      (funext (soapX_eq_gsoapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k)).trans
        (gsoapX_congr cfg.toGSOAP X₁ hkK hP'_eq hQ'_eq hgO_eq).symm
    simp_rw [congr_fun hx]
    exact hint.2.2.2.1 k hk1 hkK
  · intro k hk1 hkK
    have hx : soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k =
        gsoapX cfg.toGSOAP X₁ gO P' Q' k :=
      (funext (soapX_eq_gsoapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k)).trans
        (gsoapX_congr cfg.toGSOAP X₁ hkK hP'_eq hQ'_eq hgO_eq).symm
    simp_rw [congr_fun hx]
    exact hint.2.2.2.2.1 k hk1 hkK
  · intro k hk1 hkK
    have hx : soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k =
        gsoapX cfg.toGSOAP X₁ gO P' Q' k :=
      (funext (soapX_eq_gsoapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle eigL eigR k)).trans
        (gsoapX_congr cfg.toGSOAP X₁ (hkK.trans (Nat.le_succ K)) hP'_eq hQ'_eq hgO_eq).symm
    simp_rw [congr_fun hx]
    exact hint.2.2.2.2.2.2.2.2.2 k hk1 hkK

end Papers.arxiv_2604_21616

end
