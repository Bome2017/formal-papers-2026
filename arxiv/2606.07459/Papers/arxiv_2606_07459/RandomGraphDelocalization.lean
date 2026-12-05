module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07459.RandomGraphSpectra

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Leave-One-Out Perron Delocalization and Spectral Theorems for Erdős–Rényi and Balanced SBM

This module proves entrywise Perron eigenvector delocalization (`IsDelocalized`) via a
leave-one-out (`looMatrix`, `looVec`) Davis–Kahan bootstrap in Lean under standard Lean axioms, and
assembles the finite-`n` high-probability connectivity, maximum-degree, adjacency spectral radius,
spectral gap, and delocalization guarantees for Erdős–Rényi random graphs `G(V, p)` and balanced
`k`-community Stochastic Block Models (`balancedSBMMeasure`, `balancedSBMFin`) for
`\label{cor:er}` and `\label{lem:sbm-spectral}` of Joshua Steier, *Adjacency Spectral Radius
Under Laplacian Sparsification: Deterministic and Probabilistic Bounds* (`arXiv:2606.07459v1`).

## Main declarations

- **Leave-one-out delocalization**: `inhomogeneous_isDelocalized_probReal_ge`.
- **Erdős–Rényi spectral & delocalization bounds**: `er_spectral_and_delocalized_probReal_ge`.
- **Balanced SBM spectral & delocalization bounds**: `sbm_spectral_and_delocalized_probReal_ge`,
  `sbmFin_spectral_and_delocalized_probReal_ge`.

## Source correspondence

- `\label{cor:er}` (properties (i)–(iv) in the proof):
  `er_spectral_and_delocalized_probReal_ge`.
- `\label{lem:sbm-spectral}`:
  `sbm_spectral_and_delocalized_probReal_ge`, `sbmFin_spectral_and_delocalized_probReal_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Leave-One-Out Perron Delocalization Engine -/

section LeaveOneOutDelocalization

private abbrev OutIdx (V : Type*) [Fintype V] [DecidableEq V] (m₀ : V) :=
  {e : EdgeIdx V // m₀ ∉ e.1}

private abbrev InIdx (V : Type*) [Fintype V] [DecidableEq V] (m₀ : V) :=
  {e : EdgeIdx V // ¬ m₀ ∉ e.1}

private def outBoolMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) : Measure (OutIdx V m₀ → Bool) :=
  Measure.pi fun e : OutIdx V m₀ ↦ (bernoulliUnitPMF (p e.1.1)).toMeasure

private def inBoolMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) : Measure (InIdx V m₀ → Bool) :=
  Measure.pi fun e : InIdx V m₀ ↦ (bernoulliUnitPMF (p e.1.1)).toMeasure

private instance instIsProbOutBoolMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) : IsProbabilityMeasure (outBoolMeasure p m₀) := by
  dsimp [outBoolMeasure]; infer_instance

private instance instIsProbInBoolMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) : IsProbabilityMeasure (inBoolMeasure p m₀) := by
  dsimp [inBoolMeasure]; infer_instance

private lemma edgeBoolMeasure_real_le_of_cond {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V)
    {P : (OutIdx V m₀ → Bool) → (InIdx V m₀ → Bool) → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ ω_out : OutIdx V m₀ → Bool,
      (inBoolMeasure p m₀).real {ω_in | P ω_out ω_in} ≤ c) :
    (edgeBoolMeasure p).real
      {ω : EdgeIdx V → Bool | P (fun e ↦ ω e.1) (fun e ↦ ω e.1)} ≤ c := by
  let e_sp := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : EdgeIdx V ↦ Bool)
    (fun e : EdgeIdx V ↦ m₀ ∉ e.1)
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun e : EdgeIdx V ↦ (bernoulliUnitPMF (p e.1)).toMeasure) (fun e : EdgeIdx V ↦ m₀ ∉ e.1)
  set S_prod : Set ((OutIdx V m₀ → Bool) × (InIdx V m₀ → Bool)) := {x | P x.1 x.2}
  have hpre : {ω : EdgeIdx V → Bool | P (fun e ↦ ω e.1) (fun e ↦ ω e.1)} = e_sp ⁻¹' S_prod := rfl
  have hmS : MeasurableSet S_prod := (Set.toFinite S_prod).measurableSet
  have hen : (edgeBoolMeasure p) (e_sp ⁻¹' S_prod) ≤ ENNReal.ofReal c := by
    rw [edgeBoolMeasure_def, hmp.measure_preimage hmS.nullMeasurableSet]
    change ((outBoolMeasure p m₀).prod (inBoolMeasure p m₀)) S_prod ≤ _
    rw [Measure.prod_apply hmS]
    calc ∫⁻ ω_out, (inBoolMeasure p m₀) (Prod.mk ω_out ⁻¹' S_prod) ∂(outBoolMeasure p m₀)
        ≤ ∫⁻ _ω_out, ENNReal.ofReal c ∂(outBoolMeasure p m₀) := lintegral_mono fun ω_out ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (inBoolMeasure p m₀) _)]
          exact ENNReal.ofReal_le_ofReal (hcond ω_out)
      _ = ENNReal.ofReal c := by rw [lintegral_const, measure_univ, mul_one]
  rw [hpre, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hen).trans_eq (ENNReal.toReal_ofReal hc)

private def outNoiseMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if h : i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀ then
      have he : s(i, j) ∈ SimpleGraph.nonDiagSym2Finset V :=
        SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr h.1)
      have hout : m₀ ∉ (⟨s(i, j), he⟩ : EdgeIdx V).1 := by
        simp [h.2.1.symm, h.2.2.symm]
      (if ω_out ⟨⟨s(i, j), he⟩, hout⟩ then (1 : ℝ) else 0) - (p s(i, j) : ℝ)
    else 0

private def looMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool) : Matrix V V ℝ :=
  popAdjMatrix p + outNoiseMatrix p m₀ ω_out

private lemma outNoiseMatrix_apply_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool)
    {i j : V} (h : i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀) :
    outNoiseMatrix p m₀ ω_out i j =
      (if ω_out ⟨⟨s(i, j), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
        (Sym2.mk_isDiag_iff.not.mpr h.1)⟩, by simp [h.2.1.symm, h.2.2.symm]⟩
        then (1 : ℝ) else 0) - (p s(i, j) : ℝ) := by
  dsimp [outNoiseMatrix]
  by_cases h' : i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀
  · simp [h']
  · exact absurd h h'

private lemma outNoiseMatrix_apply_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool)
    {i j : V} (h : ¬ (i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀)) :
    outNoiseMatrix p m₀ ω_out i j = 0 := by
  dsimp [outNoiseMatrix]
  rw [dite_eq_right_iff.mpr fun hc ↦ absurd hc h]

private lemma isSymm_outNoiseMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool) :
    (outNoiseMatrix p m₀ ω_out).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases h : j ≠ i ∧ j ≠ m₀ ∧ i ≠ m₀
  · have h' : i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀ := ⟨h.1.symm, h.2.2, h.2.1⟩
    rw [outNoiseMatrix_apply_of_mem p m₀ ω_out h, outNoiseMatrix_apply_of_mem p m₀ ω_out h']
    have hidx : (⟨⟨s(j, i), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
        (Sym2.mk_isDiag_iff.not.mpr h.1)⟩, by simp [h.2.1.symm, h.2.2.symm]⟩ : OutIdx V m₀) =
        ⟨⟨s(i, j), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
        (Sym2.mk_isDiag_iff.not.mpr h'.1)⟩, by simp [h'.2.1.symm, h'.2.2.symm]⟩ :=
      Subtype.ext (Subtype.ext Sym2.eq_swap)
    rw [hidx, show p s(j, i) = p s(i, j) from congrArg p Sym2.eq_swap]
  · have h' : ¬ (i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀) := fun hc ↦ h ⟨hc.1.symm, hc.2.2, hc.2.1⟩
    rw [outNoiseMatrix_apply_of_not_mem p m₀ ω_out h,
      outNoiseMatrix_apply_of_not_mem p m₀ ω_out h']

private lemma isHermitian_looMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool) :
    (looMatrix p m₀ ω_out).IsHermitian :=
  (isHermitian_popAdjMatrix p).add
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_outNoiseMatrix p m₀ ω_out))

private def incNoiseVec {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_in : InIdx V m₀ → Bool) : V → ℝ :=
  fun j ↦ if hj : m₀ ≠ j then
    have he : s(m₀, j) ∈ SimpleGraph.nonDiagSym2Finset V :=
      SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hj)
    have hin : ¬ m₀ ∉ (⟨s(m₀, j), he⟩ : EdgeIdx V).1 := not_not.mpr (Sym2.mem_mk_left m₀ j)
    (if ω_in ⟨⟨s(m₀, j), he⟩, hin⟩ then (1 : ℝ) else 0) - (p s(m₀, j) : ℝ)
  else 0

private lemma incNoiseVec_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_in : InIdx V m₀ → Bool) {j : V} (hj : m₀ ≠ j) :
    incNoiseVec p m₀ ω_in j =
      (if ω_in ⟨⟨s(m₀, j), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
        (Sym2.mk_isDiag_iff.not.mpr hj)⟩, not_not.mpr (Sym2.mem_mk_left m₀ j)⟩
        then (1 : ℝ) else 0) - (p s(m₀, j) : ℝ) := by
  dsimp [incNoiseVec]
  by_cases h' : m₀ ≠ j
  · simp [h']
  · exact absurd hj h'

private lemma incNoiseVec_self {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_in : InIdx V m₀ → Bool) :
    incNoiseVec p m₀ ω_in m₀ = 0 := by simp [incNoiseVec]

private lemma noise_entry_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (ω : EdgeIdx V → Bool) {i j : V} (hij : i ≠ j) :
    (adjMatrixReal (graphOfBool ω) - popAdjMatrix p) i j =
      (if ω ⟨s(i, j), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
        (Sym2.mk_isDiag_iff.not.mpr hij)⟩ then (1 : ℝ) else 0) - (p s(i, j) : ℝ) := by
  have he : s(i, j) ∈ SimpleGraph.nonDiagSym2Finset V :=
    SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr hij)
  rw [Matrix.sub_apply, popAdjMatrix_apply_of_ne p hij]; congr 1
  cases hval : ω ⟨s(i, j), he⟩
  · have hnadj : ¬ (graphOfBool ω).Adj i j := fun hadj ↦ by
      obtain ⟨_, h1⟩ := (graphOfBool_adj ω).mp hadj; rw [hval] at h1; cases h1
    rw [adjMatrixReal_apply_of_not_adj hnadj]; simp
  · rw [adjMatrixReal_apply_of_adj ((graphOfBool_adj ω).mpr ⟨he, hval⟩)]; simp

private lemma incNoiseVec_eq_row {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω : EdgeIdx V → Bool) (j : V) :
    incNoiseVec p m₀ (fun e ↦ ω e.1) j =
      (adjMatrixReal (graphOfBool ω) - popAdjMatrix p) m₀ j := by
  by_cases hj : m₀ ≠ j
  · rw [incNoiseVec_apply_of_ne p m₀ (fun e ↦ ω e.1) hj, noise_entry_eq p ω hj]
  · push Not at hj; subst hj
    rw [incNoiseVec_self, Matrix.sub_apply,
      adjMatrixReal_apply_of_not_adj ((graphOfBool ω).loopless.irrefl m₀),
      popAdjMatrix_apply_same, sub_zero]

private lemma adjMatrixReal_sub_looMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω : EdgeIdx V → Bool) :
    adjMatrixReal (graphOfBool ω) - looMatrix p m₀ (fun e ↦ ω e.1) =
      symmRowColMatrix m₀ (incNoiseVec p m₀ (fun e ↦ ω e.1)) := by
  set W := adjMatrixReal (graphOfBool ω) - popAdjMatrix p
  have hsymW : W.IsSymm := (isSymm_adjMatrixReal _).sub (isSymm_popAdjMatrix p)
  have h1 : adjMatrixReal (graphOfBool ω) - looMatrix p m₀ (fun e ↦ ω e.1) =
      W - outNoiseMatrix p m₀ (fun e ↦ ω e.1) := by simp [looMatrix, W, sub_add_eq_sub_sub]
  rw [h1]; ext i j
  rw [Matrix.sub_apply, symmRowColMatrix_apply, incNoiseVec_eq_row, incNoiseVec_eq_row]
  have hWdiag : ∀ z : V, (adjMatrixReal (graphOfBool ω) - popAdjMatrix p) z z = 0 := fun z ↦ by
    rw [Matrix.sub_apply, adjMatrixReal_apply_of_not_adj ((graphOfBool ω).loopless.irrefl z),
      popAdjMatrix_apply_same, sub_zero]
  by_cases hij : i = j
  · subst hij; change W i i - outNoiseMatrix p m₀ (fun e ↦ ω e.1) i i = _
    rw [show W i i = 0 from hWdiag i, outNoiseMatrix_apply_of_not_mem p m₀ _ (fun h ↦ h.1 rfl),
      sub_zero]
    by_cases him : i = m₀
    · rw [him, hWdiag m₀]; simp
    · simp [him]
  · by_cases him : i = m₀
    · rw [him]
      change W m₀ j - outNoiseMatrix p m₀ (fun e ↦ ω e.1) m₀ j = _
      rw [outNoiseMatrix_apply_of_not_mem p m₀ _ (fun h ↦ h.2.1 rfl), sub_zero]
      have hij' : m₀ ≠ j := him ▸ hij
      have h0 : (Pi.single m₀ (1 : ℝ) : V → ℝ) m₀ = 1 := Pi.single_eq_same (M := fun _ ↦ ℝ) m₀ 1
      have h1 : (Pi.single m₀ (1 : ℝ) : V → ℝ) j = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hij'.symm 1
      rw [h0, h1, hWdiag m₀, one_mul, mul_zero, add_zero]
    · by_cases hjm : j = m₀
      · rw [hjm]
        change W i m₀ - outNoiseMatrix p m₀ (fun e ↦ ω e.1) i m₀ = _
        rw [outNoiseMatrix_apply_of_not_mem p m₀ _ (fun h ↦ h.2.2 rfl), sub_zero]
        have h0 : (Pi.single m₀ (1 : ℝ) : V → ℝ) m₀ = 1 := Pi.single_eq_same (M := fun _ ↦ ℝ) m₀ 1
        have h1 : (Pi.single m₀ (1 : ℝ) : V → ℝ) i = 0 :=
          Pi.single_eq_of_ne (M := fun _ ↦ ℝ) him 1
        rw [h0, h1, hWdiag m₀, zero_mul, mul_one, zero_add]
        exact (hsymW.apply i m₀).symm
      · have hh : i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀ := ⟨hij, him, hjm⟩
        change W i j - outNoiseMatrix p m₀ (fun e ↦ ω e.1) i j = _
        rw [outNoiseMatrix_apply_of_mem p m₀ _ hh]
        have hW : W i j =
            (if ω ⟨s(i, j), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
              (Sym2.mk_isDiag_iff.not.mpr hij)⟩ then (1 : ℝ) else 0) - (p s(i, j) : ℝ) :=
          noise_entry_eq p ω hij
        rw [hW, sub_self]; simp [him, hjm]

private lemma opNorm_outNoiseMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω : EdgeIdx V → Bool) :
    ‖outNoiseMatrix p m₀ (fun e ↦ ω e.1)‖ ≤
      ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p‖ := by
  set W := adjMatrixReal (graphOfBool ω) - popAdjMatrix p
  set W_out := outNoiseMatrix p m₀ (fun e ↦ ω e.1)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun xL ↦ ?_
  let x' : V → ℝ := fun j ↦ if j = m₀ then 0 else xL.ofLp j
  have hx'_le : ‖(WithLp.toLp 2 x' : EuclideanSpace ℝ V)‖ ≤ ‖xL‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp [x']; split_ifs <;> simp [sq_nonneg]
  have hmul_eq : ∀ i : V, (W_out *ᵥ xL.ofLp) i = if i = m₀ then 0 else (W *ᵥ x') i := fun i ↦ by
    by_cases him : i = m₀
    · rw [him, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have h0 : W_out m₀ j = 0 := outNoiseMatrix_apply_of_not_mem p m₀ _ (fun h ↦ h.2.1 rfl)
        rw [h0, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjm : j = m₀
      · rw [hjm]
        have h0 : W_out i m₀ = 0 := outNoiseMatrix_apply_of_not_mem p m₀ _ (fun h ↦ h.2.2 rfl)
        have hx0 : x' m₀ = 0 := by simp [x']
        rw [h0, hx0, zero_mul, mul_zero]
      · have hx : x' j = xL.ofLp j := ite_eq_right_iff.mpr fun h ↦ absurd h hjm
        rw [hx]
        by_cases hij : i = j
        · rw [hij]
          have h0 : W_out j j = 0 := outNoiseMatrix_apply_of_not_mem p m₀ _ (fun h ↦ h.1 rfl)
          have hWjj : W j j = 0 := by simp [W]
          rw [h0, hWjj]
        · have hh : i ≠ j ∧ i ≠ m₀ ∧ j ≠ m₀ := ⟨hij, him, hjm⟩
          have h1 : W_out i j = (if ω ⟨s(i, j), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
              (Sym2.mk_isDiag_iff.not.mpr hij)⟩ then (1 : ℝ) else 0) - (p s(i, j) : ℝ) :=
            outNoiseMatrix_apply_of_mem p m₀ _ hh
          have h2 : W i j = (if ω ⟨s(i, j), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
              (Sym2.mk_isDiag_iff.not.mpr hij)⟩ then (1 : ℝ) else 0) - (p s(i, j) : ℝ) :=
            noise_entry_eq p ω hij
          rw [h1, h2]
  have hnorm_le : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) W_out) xL‖ ≤
      ‖WithLp.toLp 2 (W *ᵥ x')‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖(W_out *ᵥ xL.ofLp) i‖ ^ 2 ≤ ‖(W *ᵥ x') i‖ ^ 2
    rw [hmul_eq i]
    split_ifs <;> simp [sq_nonneg]
  calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) W_out) xL‖
      ≤ ‖WithLp.toLp 2 (W *ᵥ x')‖ := hnorm_le
    _ ≤ ‖W‖ * ‖WithLp.toLp 2 x'‖ := norm_toLp_mulVec_le_opNorm W x'
    _ ≤ ‖W‖ * ‖xL‖ := mul_le_mul_of_nonneg_left hx'_le (norm_nonneg _)

private lemma norm_incNoiseVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω : EdgeIdx V → Bool) :
    ‖(WithLp.toLp 2 (incNoiseVec p m₀ (fun e ↦ ω e.1)) : EuclideanSpace ℝ V)‖ ≤
      ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p‖ := by
  set W := adjMatrixReal (graphOfBool ω) - popAdjMatrix p
  have hsymW : W.IsSymm := (isSymm_adjMatrixReal _).sub (isSymm_popAdjMatrix p)
  have hcol : incNoiseVec p m₀ (fun e ↦ ω e.1) = W *ᵥ (Pi.single m₀ 1 : V → ℝ) := by
    ext j; rw [incNoiseVec_eq_row, Matrix.mulVec_single_one]
    exact (hsymW.apply m₀ j).symm
  have h1 : ‖(WithLp.toLp 2 (Pi.single m₀ 1 : V → ℝ) : EuclideanSpace ℝ V)‖ = 1 := by
    rw [norm_toLp_eq_sqrt_dot]; simp
  rw [hcol]
  simpa only [h1, mul_one] using norm_toLp_mulVec_le_opNorm W (Pi.single m₀ 1)

private def looVec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool) : V → ℝ :=
  let u₀ := (exists_unit_maxEigenvector (isHermitian_looMatrix p m₀ ω_out)).choose
  if 0 ≤ uniformUnitVec V ⬝ᵥ u₀ then u₀ else -u₀

private lemma looVec_spec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool) :
    looVec p m₀ ω_out ⬝ᵥ looVec p m₀ ω_out = 1 ∧
      looMatrix p m₀ ω_out *ᵥ looVec p m₀ ω_out =
        (isHermitian_looMatrix p m₀ ω_out).maxEigenvalue • looVec p m₀ ω_out ∧
      0 ≤ uniformUnitVec V ⬝ᵥ looVec p m₀ ω_out := by
  let hspec := (exists_unit_maxEigenvector (isHermitian_looMatrix p m₀ ω_out)).choose_spec
  dsimp [looVec]; split_ifs with hsign
  · exact ⟨hspec.1, hspec.2, hsign⟩
  · refine ⟨by simp [hspec.1], ?_, by rw [dotProduct_neg]; linarith⟩
    rw [Matrix.mulVec_neg, hspec.2, smul_neg]

private def looScale {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : Sym2 V → unitInterval) (m₀ : V) (ω_out : OutIdx V m₀ → Bool) : ℝ :=
  max (1 / Real.sqrt (Fintype.card V : ℝ))
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |looVec p m₀ ω_out j|)

private lemma abs_looVec_self_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : Sym2 V → unitInterval) {p_hi : ℝ} (hp_nn : 0 ≤ p_hi)
    (hp_hi : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≤ p_hi) (m₀ : V) (ω_out : OutIdx V m₀ → Bool)
    {L₁ : ℝ} (hL₁_pos : 0 < L₁) (hL₁ : L₁ ≤ (isHermitian_looMatrix p m₀ ω_out).maxEigenvalue) :
    |looVec p m₀ ω_out m₀| ≤ Real.sqrt (Fintype.card V : ℝ) * p_hi / L₁ := by
  obtain ⟨hu_unit, hu_eig, _⟩ := looVec_spec p m₀ ω_out
  set u := looVec p m₀ ω_out
  set lam := (isHermitian_looMatrix p m₀ ω_out).maxEigenvalue
  have hlam_pos : 0 < lam := hL₁_pos.trans_le hL₁
  have hrow : (looMatrix p m₀ ω_out *ᵥ u) m₀ = (popAdjMatrix p *ᵥ u) m₀ := by
    simp only [looMatrix, Matrix.add_mulVec, Pi.add_apply]
    have h0 : (outNoiseMatrix p m₀ ω_out *ᵥ u) m₀ = 0 := by
      simp [Matrix.mulVec, dotProduct, outNoiseMatrix]
    rw [h0, add_zero]
  have heig_m0 : lam * u m₀ = (popAdjMatrix p *ᵥ u) m₀ := by
    have h1 := congrFun hu_eig m₀
    rw [Pi.smul_apply, smul_eq_mul, hrow] at h1
    exact h1.symm
  have hcs : |(popAdjMatrix p *ᵥ u) m₀| ≤ Real.sqrt (Fintype.card V : ℝ) * p_hi := by
    let r_vec : V → ℝ := popAdjMatrix p m₀
    have hinner : ⟪WithLp.toLp 2 u, WithLp.toLp 2 r_vec⟫_ℝ = (popAdjMatrix p *ᵥ u) m₀ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Matrix.mulVec, r_vec]
    have hr_sq : r_vec ⬝ᵥ r_vec ≤ (Fintype.card V : ℝ) * p_hi ^ 2 := by
      calc ∑ j : V, r_vec j * r_vec j
          ≤ ∑ _j : V, p_hi ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            dsimp [r_vec]
            by_cases hj : m₀ = j
            · subst hj; simp [sq_nonneg]
            · rw [popAdjMatrix_apply_of_ne p hj]
              have hle := hp_hi s(m₀, j) (Sym2.mk_isDiag_iff.not.mpr hj)
              nlinarith [(p s(m₀, j)).2.1]
        _ = (Fintype.card V : ℝ) * p_hi ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc |(popAdjMatrix p *ᵥ u) m₀| = |⟪WithLp.toLp 2 u, WithLp.toLp 2 r_vec⟫_ℝ| := by rw [hinner]
      _ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 r_vec‖ := abs_real_inner_le_norm _ _
      _ = Real.sqrt (r_vec ⬝ᵥ r_vec) := by
          rw [norm_toLp_eq_sqrt_dot u, norm_toLp_eq_sqrt_dot r_vec, hu_unit, Real.sqrt_one, one_mul]
      _ ≤ Real.sqrt ((Fintype.card V : ℝ) * p_hi ^ 2) := Real.sqrt_le_sqrt hr_sq
      _ = Real.sqrt (Fintype.card V : ℝ) * p_hi := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hp_nn]
  have hmul : L₁ * |u m₀| ≤ Real.sqrt (Fintype.card V : ℝ) * p_hi := by
    calc L₁ * |u m₀| ≤ lam * |u m₀| := mul_le_mul_of_nonneg_right hL₁ (abs_nonneg _)
      _ = |lam * u m₀| := by rw [abs_mul, abs_of_pos hlam_pos]
      _ ≤ Real.sqrt (Fintype.card V : ℝ) * p_hi := heig_m0 ▸ hcs
  rwa [le_div_iff₀' hL₁_pos]

private lemma edgeBool_loo_dotProduct_probReal_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (p : Sym2 V → unitInterval) {p_hi : ℝ} (hcard : 2 ≤ Fintype.card V)
    (hp_hi : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≤ p_hi)
    (hregime : 4 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * p_hi) :
    (edgeBoolMeasure p).real {ω : EdgeIdx V → Bool |
      ∃ m₀ : V, 4 * Real.sqrt ((Fintype.card V : ℝ) * p_hi * Real.log (Fintype.card V : ℝ)) *
          looScale p m₀ (fun e ↦ ω e.1) ≤
        |incNoiseVec p m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p m₀ (fun e ↦ ω e.1)|} ≤
      2 / (Fintype.card V : ℝ) := by
  set n_r : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
  have hn_pos : 0 < n_r := by linarith
  have hsqrt_pos : 0 < Real.sqrt n_r := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hp_hi_pos : 0 < p_hi := pos_of_mul_pos_right (by linarith : 0 < n_r * p_hi) hn_pos.le
  set τ : ℝ := 4 * Real.sqrt (n_r * p_hi * Real.log n_r)
  have hunion : {ω : EdgeIdx V → Bool |
        ∃ m₀ : V, τ * looScale p m₀ (fun e ↦ ω e.1) ≤
          |incNoiseVec p m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p m₀ (fun e ↦ ω e.1)|} =
      ⋃ m₀ ∈ (Finset.univ : Finset V), {ω |
        τ * looScale p m₀ (fun e ↦ ω e.1) ≤
          |incNoiseVec p m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p m₀ (fun e ↦ ω e.1)|} := by ext ω; simp
  rw [hunion]; refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
  have hsingle : ∀ m₀ : V, (edgeBoolMeasure p).real {ω |
      τ * looScale p m₀ (fun e ↦ ω e.1) ≤
        |incNoiseVec p m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p m₀ (fun e ↦ ω e.1)|} ≤
      2 / n_r ^ 2 := fun m₀ ↦ by
    refine edgeBoolMeasure_real_le_of_cond p m₀
      (P := fun ω_out ω_in ↦ τ * looScale p m₀ ω_out ≤ |incNoiseVec p m₀ ω_in ⬝ᵥ looVec p m₀ ω_out|)
      (c := 2 / n_r ^ 2) (div_nonneg (by norm_num) (sq_nonneg n_r)) fun ω_out ↦ ?_
    set u := looVec p m₀ ω_out
    set s := looScale p m₀ ω_out
    have hs_ge : 1 / Real.sqrt n_r ≤ s := le_max_left _ _
    have hs_pos : 0 < s := (div_pos zero_lt_one hsqrt_pos).trans_le hs_ge
    have hns_ge_one : 1 ≤ Real.sqrt n_r * s := by
      have h1 := mul_le_mul_of_nonneg_left hs_ge hsqrt_pos.le
      rwa [mul_one_div_cancel hsqrt_pos.ne'] at h1
    have hns_pos : 0 < Real.sqrt n_r * s := zero_lt_one.trans_le hns_ge_one
    let u_tilde : V → ℝ := fun j ↦ u j / (Real.sqrt n_r * s)
    have hut_bdd : ∀ j : V, |u_tilde j| ≤ 1 / Real.sqrt n_r := fun j ↦ by
      have huj_le : |u j| ≤ s := (Finset.le_sup' (fun k : V ↦ |u k|) (Finset.mem_univ j)).trans
        (le_max_right _ _)
      dsimp [u_tilde]; rw [abs_div, abs_of_pos hns_pos, div_le_div_iff₀ hns_pos hsqrt_pos]
      nlinarith
    have hut_sq : u_tilde ⬝ᵥ u_tilde ≤ 1 := by
      have hu1 := (looVec_spec p m₀ ω_out).1
      have hsum : u_tilde ⬝ᵥ u_tilde = (u ⬝ᵥ u) / (Real.sqrt n_r * s) ^ 2 := by
        simp only [u_tilde, dotProduct, div_pow, ← sq, ← Finset.sum_div]
      rw [hsum, hu1, div_le_one (sq_pos_of_pos hns_pos)]; nlinarith
    let incInEmb : {j : V // j ∈ Finset.univ.erase m₀} ↪ InIdx V m₀ :=
      ⟨fun j ↦ ⟨⟨s(m₀, j.1), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
        (Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase j.2).symm)⟩,
        not_not.mpr (Sym2.mem_mk_left m₀ j.1)⟩, fun j₁ j₂ h ↦ Subtype.ext <| by
          rcases Sym2.eq_iff.mp (congrArg (fun x : InIdx V m₀ ↦ x.1.1) h) with ⟨_, h12⟩ | ⟨hm2, _⟩
          · exact h12
          · exact absurd hm2.symm (Finset.ne_of_mem_erase j₂.2)⟩
    let s_idx : Finset (InIdx V m₀) := (Finset.univ.erase m₀).attach.map incInEmb
    let g_e : InIdx V m₀ → Bool → ℝ := fun e b ↦
      ((if b then (1 : ℝ) else 0) - (p e.1.1 : ℝ)) * u_tilde (Sym2.Mem.other (not_not.mp e.2))
    let X : InIdx V m₀ → (InIdx V m₀ → Bool) → ℝ := fun e ω_in ↦ g_e e (ω_in e)
    have hX_ind : iIndepFun X (inBoolMeasure p m₀) :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp g_e fun _ ↦ measurable_of_finite _
    have hX_meas : ∀ e, AEMeasurable (X e) (inBoolMeasure p m₀) := fun e ↦
      (measurable_of_finite (X e)).aemeasurable
    have hmp_in : ∀ (e : InIdx V m₀) (f : Bool → ℝ),
        ∫ ω_in, f (ω_in e) ∂(inBoolMeasure p m₀) =
          ∫ b, f b ∂(bernoulliUnitPMF (p e.1.1)).toMeasure := fun e f ↦ by
      have hmp := measurePreserving_eval
        (fun i : InIdx V m₀ ↦ (bernoulliUnitPMF (p i.1.1)).toMeasure) e
      change ∫ ω_in : InIdx V m₀ → Bool, f (ω_in e) ∂(Measure.pi _) = _
      rw [← hmp.map_eq, integral_map (measurable_pi_apply e).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable]
    have hX_mean : ∀ e ∈ s_idx, ∫ ω_in, X e ω_in ∂(inBoolMeasure p m₀) = 0 := fun e _ ↦ by
      rw [hmp_in e (g_e e)]; dsimp [g_e]
      rw [integral_mul_const, integral_centered_bernoulliUnitPMF, zero_mul]
    have hX_bdd : ∀ e ∈ s_idx, ∀ᵐ ω_in ∂(inBoolMeasure p m₀), |X e ω_in| ≤ 1 / Real.sqrt n_r :=
      fun e _ ↦ Filter.Eventually.of_forall fun ω_in ↦ by
        dsimp [X, g_e]; rw [abs_mul]
        calc |(if ω_in e then (1 : ℝ) else 0) - (p e.1.1 : ℝ)| * |u_tilde _|
            ≤ 1 * (1 / Real.sqrt n_r) := mul_le_mul
              (abs_centered_bernoulli_le_one (p e.1.1) _) (hut_bdd _) (abs_nonneg _) zero_le_one
          _ = 1 / Real.sqrt n_r := one_mul _
    have hother_eq : ∀ j : {j : V // j ∈ Finset.univ.erase m₀},
        Sym2.Mem.other (not_not.mp (incInEmb j).2) = j.1 := fun j ↦ by
      have hsp := Sym2.other_spec (not_not.mp (incInEmb j).2)
      change s(m₀, _) = s(m₀, j.1) at hsp
      rcases Sym2.eq_iff.mp hsp with ⟨_, h1⟩ | ⟨hmj, _⟩
      · exact h1
      · exact absurd hmj.symm (Finset.ne_of_mem_erase j.2)
    have hV_le : ∑ e ∈ s_idx, ∫ ω_in, (X e ω_in) ^ 2 ∂(inBoolMeasure p m₀) ≤ p_hi := by
      calc ∑ e ∈ s_idx, ∫ ω_in, (X e ω_in) ^ 2 ∂(inBoolMeasure p m₀)
          ≤ ∑ e ∈ s_idx, p_hi * (u_tilde (Sym2.Mem.other (not_not.mp e.2))) ^ 2 :=
            Finset.sum_le_sum fun e _ ↦ by
              rw [hmp_in e fun b ↦ (g_e e b) ^ 2]
              have hsq : (fun b : Bool ↦ (g_e e b) ^ 2) = fun b ↦
                  ((if b then (1 : ℝ) else 0) - (p e.1.1 : ℝ)) ^ 2 *
                    (u_tilde (Sym2.Mem.other (not_not.mp e.2))) ^ 2 := by
                ext b; dsimp [g_e]; ring
              rw [hsq, integral_mul_const]
              exact mul_le_mul_of_nonneg_right
                ((integral_sq_centered_bernoulliUnitPMF_le (p e.1.1)).trans
                  (hp_hi e.1.1 (SimpleGraph.mem_nonDiagSym2Finset_iff.mp e.1.2))) (sq_nonneg _)
        _ = ∑ j ∈ (Finset.univ.erase m₀).attach, p_hi * (u_tilde j.1) ^ 2 := by
            rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hother_eq j]
        _ = p_hi * ∑ j ∈ Finset.univ.erase m₀, (u_tilde j) ^ 2 := by
            rw [Finset.sum_attach (Finset.univ.erase m₀) fun j ↦ p_hi * (u_tilde j) ^ 2,
              Finset.mul_sum]
        _ ≤ p_hi * (u_tilde ⬝ᵥ u_tilde) := mul_le_mul_of_nonneg_left
            (by simpa only [dotProduct, sq] using Finset.sum_le_univ_sum_of_nonneg fun j ↦
              sq_nonneg (u_tilde j)) hp_hi_pos.le
        _ ≤ p_hi := by nlinarith
    set t_in : ℝ := 4 * Real.sqrt (p_hi * Real.log n_r)
    have hset : {ω_in : InIdx V m₀ → Bool | τ * s ≤ |incNoiseVec p m₀ ω_in ⬝ᵥ u|} =
        {ω_in | t_in ≤ |∑ e ∈ s_idx, X e ω_in|} := by
      ext ω_in; simp only [Set.mem_ofPred_eq]
      have hsum_eq : ∑ e ∈ s_idx, X e ω_in =
          (incNoiseVec p m₀ ω_in ⬝ᵥ u) / (Real.sqrt n_r * s) := by
        rw [Finset.sum_map]
        have h1 : ∀ j : {j : V // j ∈ Finset.univ.erase m₀},
            X (incInEmb j) ω_in = incNoiseVec p m₀ ω_in j.1 * u_tilde j.1 := fun j ↦ by
          dsimp [X, g_e]
          rw [hother_eq j]
          have hne : m₀ ≠ j.1 := (Finset.ne_of_mem_erase j.2).symm
          rw [incNoiseVec_apply_of_ne p m₀ ω_in hne]; rfl
        simp_rw [h1]
        rw [Finset.sum_attach (Finset.univ.erase m₀)
          fun j ↦ incNoiseVec p m₀ ω_in j * u_tilde j]
        have hmul_div : ∀ j : V, incNoiseVec p m₀ ω_in j * u_tilde j =
            (incNoiseVec p m₀ ω_in j * u j) / (Real.sqrt n_r * s) := fun j ↦ by
          dsimp [u_tilde]; ring
        simp_rw [hmul_div, ← Finset.sum_div]; congr 1
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀),
          incNoiseVec_self, zero_mul, zero_add]
      have hτ_eq : τ * s = t_in * (Real.sqrt n_r * s) := by
        dsimp [τ, t_in]
        rw [show n_r * p_hi * Real.log n_r = n_r * (p_hi * Real.log n_r) by ring,
          Real.sqrt_mul hn_pos.le]
        ring
      rw [hsum_eq, abs_div, abs_of_pos hns_pos, le_div_iff₀ hns_pos, hτ_eq]
    rw [hset]
    have hsb := probReal_abs_sum_ge_le_two_mul_exp (t := t_in) hX_ind hX_meas (by positivity)
      hp_hi_pos.le (by positivity) hX_mean hX_bdd hV_le
    have hbt : ((1 / Real.sqrt n_r) * t_in) ^ 2 ≤ (2 * p_hi) ^ 2 := by
      dsimp [t_in]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_pow,
        Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      nlinarith [mul_le_mul_of_nonneg_left hregime hp_hi_pos.le]
    have hexp := exp_bernstein_le_inv_cube hn2 (div_pos zero_lt_one hsqrt_pos) hp_hi_pos hbt
    calc (inBoolMeasure p m₀).real {ω_in | t_in ≤ |∑ e ∈ s_idx, X e ω_in|}
        ≤ 2 * (n_r ^ 3)⁻¹ := hsb.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
      _ = 2 / n_r ^ 3 := by ring
      _ ≤ 2 / n_r ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hn_pos)
          (by nlinarith)
  calc ∑ m₀ ∈ (Finset.univ : Finset V), (edgeBoolMeasure p).real {ω |
        τ * looScale p m₀ (fun e ↦ ω e.1) ≤
          |incNoiseVec p m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p m₀ (fun e ↦ ω e.1)|}
      ≤ ∑ _m₀ ∈ (Finset.univ : Finset V), (2 / n_r ^ 2) := Finset.sum_le_sum fun m₀ _ ↦ hsingle m₀
    _ = n_r * (2 / n_r ^ 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 / n_r := by field_simp [hn_pos.ne']

private lemma isDelocalized_graphOfBool_of_loo {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (p : Sym2 V → unitInterval) {p_hi τ lam₁ lam₂ K : ℝ}
    (hcard : 2 ≤ Fintype.card V) (hp_nn : 0 ≤ p_hi)
    (hp_hi : ∀ e, ¬ e.IsDiag → (p e : ℝ) ≤ p_hi)
    (hlam₁_eig : popAdjMatrix p *ᵥ uniformUnitVec V = lam₁ • uniformUnitVec V)
    (hlam₁_max : (isHermitian_popAdjMatrix p).maxEigenvalue = lam₁)
    (hlam₂ : ∀ w : V → ℝ, uniformUnitVec V ⬝ᵥ w = 0 →
      w ⬝ᵥ (popAdjMatrix p *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w))
    (hgap : 12 * τ ≤ lam₁ - lam₂) (hlam₁_ge : 4 * τ ≤ lam₁)
    (hK : (16 / 9) * ((Fintype.card V : ℝ) * p_hi / lam₁) ≤ K)
    {ω : EdgeIdx V → Bool} (hconn : (graphOfBool ω).Connected)
    (hW : ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p‖ < τ)
    (hloo : ∀ m₀ : V, |incNoiseVec p m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p m₀ (fun e ↦ ω e.1)| <
      τ * looScale p m₀ (fun e ↦ ω e.1)) :
    IsDelocalized (graphOfBool ω) K := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n_r := by
    have : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
    linarith
  have hsqrt_pos : 0 < Real.sqrt n_r := Real.sqrt_pos.mpr hn_pos
  set G := graphOfBool ω
  have hτ_pos : 0 < τ := (norm_nonneg _).trans_lt hW
  set v₁ := perronVec G
  let hĀ := isHermitian_popAdjMatrix p
  let hAG := isHermitian_adjMatrixReal G
  have hv_star : uniformUnitVec V ⬝ᵥ uniformUnitVec V = 1 := uniformUnitVec_dotProduct_self
  have hv₁_unit : v₁ ⬝ᵥ v₁ = 1 := perronVec_dotProduct_self hconn
  have hv₁_eig : adjMatrixReal G *ᵥ v₁ = hAG.maxEigenvalue • v₁ := by
    rw [← adjSpectralRadius_eq_hermitian_maxEigenvalue G]
    exact adjMatrixReal_mulVec_perronVec hconn
  have hv₁_sign : 0 ≤ uniformUnitVec V ⬝ᵥ v₁ := Finset.sum_nonneg fun i _ ↦ by
    rw [uniformUnitVec_apply]; exact mul_nonneg (by positivity) (perronVec_pos hconn i).le
  have hlam₁_pos : 0 < lam₁ := by linarith
  set c_hi : ℝ := (4 / 3) * (n_r * p_hi / lam₁)
  have hc_hi_nn : 0 ≤ c_hi := by dsimp [c_hi]; positivity
  set v_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |v₁ i|
  have hv_max_ge : 1 / Real.sqrt n_r ≤ v_max := by
    have hsum : 1 ≤ n_r * v_max ^ 2 := by
      calc (1 : ℝ) = ∑ i : V, |v₁ i| ^ 2 := by rw [← hv₁_unit]; simp [dotProduct, sq]
        _ ≤ ∑ _i : V, v_max ^ 2 := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _)
            (Finset.le_sup' (fun j ↦ |v₁ j|) (Finset.mem_univ i)) 2
        _ = n_r * v_max ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsq : (1 / Real.sqrt n_r) ^ 2 ≤ v_max ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, div_le_iff₀' hn_pos]; exact hsum
    exact (sq_le_sq₀ (by positivity) ((abs_nonneg _).trans
      (Finset.le_sup' (fun j ↦ |v₁ j|) (Finset.mem_univ (Classical.arbitrary V))))).mp hsq
  have hstep : ∀ m₀ : V, |looVec p m₀ (fun e ↦ ω e.1) m₀| ≤ c_hi / Real.sqrt n_r ∧
      ‖WithLp.toLp 2 (v₁ - looVec p m₀ (fun e ↦ ω e.1))‖ ≤
        (1 / 7) * v_max + (1 / 7) * (c_hi / Real.sqrt n_r) := fun m₀ ↦ by
    set ω_out : OutIdx V m₀ → Bool := fun e ↦ ω e.1
    set ω_in : InIdx V m₀ → Bool := fun e ↦ ω e.1
    set u := looVec p m₀ ω_out
    set s := looScale p m₀ ω_out
    let hAloo := isHermitian_looMatrix p m₀ ω_out
    obtain ⟨hu_unit, hu_eig, hu_sign⟩ := looVec_spec p m₀ ω_out
    have hW_out : ‖looMatrix p m₀ ω_out - popAdjMatrix p‖ < τ := by
      rw [show looMatrix p m₀ ω_out - popAdjMatrix p = outNoiseMatrix p m₀ ω_out by
        simp [looMatrix]]
      exact (opNorm_outNoiseMatrix_le p m₀ ω).trans_lt hW
    have hdk_pop : ‖adjMatrixReal G - popAdjMatrix p‖ < (hĀ.maxEigenvalue - lam₂) / 2 := by
      rw [hlam₁_max]; linarith
    have hdk_pop_loo : ‖looMatrix p m₀ ω_out - popAdjMatrix p‖ <
        (hĀ.maxEigenvalue - lam₂) / 2 := by rw [hlam₁_max]; linarith
    have hv1_pop : ‖WithLp.toLp 2 (v₁ - uniformUnitVec V)‖ ≤ 1 / 4 := by
      have hd := davis_kahan_top_eigenvector_norm_le hĀ hAG hv_star
        (hlam₁_max.symm ▸ hlam₁_eig) hlam₂ hdk_pop hv₁_unit hv₁_eig hv₁_sign
      have hnum : ‖WithLp.toLp 2 ((adjMatrixReal G - popAdjMatrix p) *ᵥ uniformUnitVec V)‖ ≤ τ := by
        calc ‖WithLp.toLp 2 ((adjMatrixReal G - popAdjMatrix p) *ᵥ uniformUnitVec V)‖
            ≤ ‖adjMatrixReal G - popAdjMatrix p‖ * ‖WithLp.toLp 2 (uniformUnitVec V)‖ :=
              norm_toLp_mulVec_le_opNorm _ _
          _ ≤ τ := by rw [norm_toLp_eq_sqrt_dot, hv_star, Real.sqrt_one, mul_one]; exact hW.le
      have hden : 4 * τ ≤ (hĀ.maxEigenvalue - lam₂) - 2 * ‖adjMatrixReal G - popAdjMatrix p‖ := by
        rw [hlam₁_max]; linarith
      exact hd.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    have hu_pop : ‖WithLp.toLp 2 (u - uniformUnitVec V)‖ ≤ 1 / 4 := by
      have hd := davis_kahan_top_eigenvector_norm_le hĀ hAloo hv_star
        (hlam₁_max.symm ▸ hlam₁_eig) hlam₂ hdk_pop_loo hu_unit hu_eig hu_sign
      have hnum : ‖WithLp.toLp 2 ((looMatrix p m₀ ω_out - popAdjMatrix p) *ᵥ
          uniformUnitVec V)‖ ≤ τ := by
        calc ‖WithLp.toLp 2 ((looMatrix p m₀ ω_out - popAdjMatrix p) *ᵥ uniformUnitVec V)‖
            ≤ ‖looMatrix p m₀ ω_out - popAdjMatrix p‖ * ‖WithLp.toLp 2 (uniformUnitVec V)‖ :=
              norm_toLp_mulVec_le_opNorm _ _
          _ ≤ τ := by rw [norm_toLp_eq_sqrt_dot, hv_star, Real.sqrt_one, mul_one]; exact hW_out.le
      have hden : 4 * τ ≤ (hĀ.maxEigenvalue - lam₂) -
          2 * ‖looMatrix p m₀ ω_out - popAdjMatrix p‖ := by rw [hlam₁_max]; linarith
      exact hd.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    have huv_align : 0 ≤ u ⬝ᵥ v₁ := by
      have hdist : ‖WithLp.toLp 2 (v₁ - u)‖ ≤ 1 / 2 := by
        have htri : WithLp.toLp 2 (v₁ - u) =
            WithLp.toLp 2 (v₁ - uniformUnitVec V) - WithLp.toLp 2 (u - uniformUnitVec V) := by
          ext i; simp
        rw [htri]; linarith [norm_sub_le (WithLp.toLp 2 (v₁ - uniformUnitVec V))
          (WithLp.toLp 2 (u - uniformUnitVec V))]
      have hsq : (v₁ - u) ⬝ᵥ (v₁ - u) ≤ 1 / 4 := by
        have h1 : ‖WithLp.toLp 2 (v₁ - u)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        rw [EuclideanSpace.norm_sq_eq] at h1
        have hsum : (∑ i : V, ‖(v₁ - u) i‖ ^ 2) = (v₁ - u) ⬝ᵥ (v₁ - u) := by
          simp [dotProduct, Real.norm_eq_abs, sq]
        rw [hsum] at h1
        norm_num at h1 ⊢
        exact h1
      have hexp : (v₁ - u) ⬝ᵥ (v₁ - u) = 2 - 2 * (u ⬝ᵥ v₁) := by
        simp only [sub_dotProduct, dotProduct_sub, hv₁_unit, dotProduct_comm v₁ u]
        rw [hu_unit]; ring
      linarith
    have hmax_loo : (3 / 4) * lam₁ ≤ hAloo.maxEigenvalue := by
      have hw := hAloo.abs_maxEigenvalue_sub_le_l2_opNorm hĀ
      rw [hlam₁_max] at hw; linarith [(abs_le.mp hw).1]
    have hc_m0 : |u m₀| ≤ c_hi / Real.sqrt n_r := by
      have h1 := abs_looVec_self_le p hp_nn hp_hi m₀ ω_out (by positivity) hmax_loo
      have h2 : Real.sqrt n_r * p_hi / ((3 / 4) * lam₁) = c_hi / Real.sqrt n_r := by
        dsimp [c_hi]
        have hsq : Real.sqrt n_r * Real.sqrt n_r = n_r := Real.mul_self_sqrt hn_pos.le
        rw [div_eq_div_iff (by positivity) hsqrt_pos.ne']
        calc Real.sqrt n_r * p_hi * Real.sqrt n_r = (Real.sqrt n_r * Real.sqrt n_r) * p_hi := by
              ring
          _ = n_r * p_hi := by rw [hsq]
          _ = 4 / 3 * (n_r * p_hi / lam₁) * (3 / 4 * lam₁) := by
              field_simp [hlam₁_pos.ne']
      exact h1.trans_eq h2
    have hlam2_loo : ∀ z : V → ℝ, u ⬝ᵥ z = 0 →
        z ⬝ᵥ (looMatrix p m₀ ω_out *ᵥ z) ≤ (lam₂ + τ) * (z ⬝ᵥ z) := fun z hz ↦ by
      have h1 := dotProduct_mulVec_le_eigenvalues₀_one_of_orthog hAloo hcard hu_unit hu_eig hz
      have h2 := eigenvalues₀_one_le_add_opNorm hAloo hcard hlam₂
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (by linarith))
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
    have hgap_loo_max : lam₁ - τ ≤ hAloo.maxEigenvalue := by
      have hw := hAloo.abs_maxEigenvalue_sub_le_l2_opNorm hĀ
      rw [hlam₁_max] at hw; linarith [(abs_le.mp hw).1]
    have hdiff_loo : ‖adjMatrixReal G - looMatrix p m₀ ω_out‖ ≤ τ := by
      rw [adjMatrixReal_sub_looMatrix, opNorm_symmRowColMatrix (incNoiseVec_self p m₀ ω_in)]
      exact (norm_incNoiseVec_le p m₀ ω).trans hW.le
    have hdk_cond : ‖adjMatrixReal G - looMatrix p m₀ ω_out‖ <
        (hAloo.maxEigenvalue - (lam₂ + τ)) / 2 := by linarith
    have hdk := davis_kahan_top_eigenvector_norm_le hAloo hAG hu_unit hu_eig hlam2_loo hdk_cond
      hv₁_unit hv₁_eig huv_align
    have hnum : ‖WithLp.toLp 2 ((adjMatrixReal G - looMatrix p m₀ ω_out) *ᵥ u)‖ ≤
        τ * (s + c_hi / Real.sqrt n_r) := by
      rw [adjMatrixReal_sub_looMatrix, symmRowColMatrix_mulVec]
      have htri : ‖WithLp.toLp 2 ((incNoiseVec p m₀ ω_in ⬝ᵥ u) • (Pi.single m₀ 1 : V → ℝ) +
          u m₀ • incNoiseVec p m₀ ω_in)‖ ≤
          |incNoiseVec p m₀ ω_in ⬝ᵥ u| * ‖WithLp.toLp 2 (Pi.single m₀ 1 : V → ℝ)‖ +
            |u m₀| * ‖WithLp.toLp 2 (incNoiseVec p m₀ ω_in)‖ := by
        rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
        exact (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
      have he1 : ‖(WithLp.toLp 2 (Pi.single m₀ 1 : V → ℝ) : EuclideanSpace ℝ V)‖ = 1 := by
        rw [norm_toLp_eq_sqrt_dot]; simp
      rw [he1, mul_one] at htri
      have hw_le : ‖(WithLp.toLp 2 (incNoiseVec p m₀ ω_in) : EuclideanSpace ℝ V)‖ ≤ τ :=
        (norm_incNoiseVec_le p m₀ ω).trans hW.le
      have hdot_le : |incNoiseVec p m₀ ω_in ⬝ᵥ u| ≤ τ * s := (hloo m₀).le
      have hmul_le : |u m₀| * ‖WithLp.toLp 2 (incNoiseVec p m₀ ω_in)‖ ≤
          (c_hi / Real.sqrt n_r) * τ :=
        mul_le_mul hc_m0 hw_le (norm_nonneg _) (div_nonneg hc_hi_nn hsqrt_pos.le)
      linarith
    have hden : 8 * τ ≤ (hAloo.maxEigenvalue - (lam₂ + τ)) -
        2 * ‖adjMatrixReal G - looMatrix p m₀ ω_out‖ := by linarith
    set δ := ‖WithLp.toLp 2 (v₁ - u)‖
    have hδ_le1 : δ ≤ (1 / 8) * (s + c_hi / Real.sqrt n_r) := by
      refine hdk.trans ((div_le_iff₀ (by linarith)).mpr ?_)
      have hs_nn : 0 ≤ s + c_hi / Real.sqrt n_r :=
        add_nonneg ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt n_r).trans (le_max_left _ _))
          (div_nonneg hc_hi_nn hsqrt_pos.le)
      nlinarith [mul_le_mul_of_nonneg_left hden hs_nn]
    have hs_le : s ≤ v_max + δ := by
      refine max_le (by linarith [norm_nonneg (WithLp.toLp 2 (v₁ - u))])
        (Finset.sup'_le _ _ fun j _ ↦ ?_)
      have h1 : |u j| ≤ |v₁ j| + |(v₁ - u) j| := by
        have : u j = v₁ j - (v₁ - u) j := by simp
        rw [this]; exact abs_sub _ _
      exact h1.trans (add_le_add (Finset.le_sup' (fun k ↦ |v₁ k|) (Finset.mem_univ j))
        (abs_apply_le_norm_toLp (v₁ - u) j))
    exact ⟨hc_m0, by linarith⟩
  obtain ⟨m_star, _, hm_star⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : V ↦ |v₁ i|
  have hm_eq : |v₁ m_star| = v_max := hm_star.symm
  obtain ⟨hc_star, hδ_star⟩ := hstep m_star
  have hv_star_le : v_max ≤ c_hi / Real.sqrt n_r +
      ‖WithLp.toLp 2 (v₁ - looVec p m_star (fun e ↦ ω e.1))‖ := by
    rw [← hm_eq]
    have h1 : |v₁ m_star| ≤ |looVec p m_star (fun e ↦ ω e.1) m_star| +
        |(v₁ - looVec p m_star (fun e ↦ ω e.1)) m_star| := by
      have : v₁ m_star = looVec p m_star (fun e ↦ ω e.1) m_star +
          (v₁ - looVec p m_star (fun e ↦ ω e.1)) m_star := by simp
      rw [this]; exact abs_add_le _ _
    exact h1.trans (add_le_add hc_star (abs_apply_le_norm_toLp _ m_star))
  have hv_max_bound : v_max ≤ K / Real.sqrt n_r := by
    have h43 : v_max ≤ (4 / 3) * (c_hi / Real.sqrt n_r) := by linarith
    have hc_eq : (4 / 3) * (c_hi / Real.sqrt n_r) =
        ((16 / 9) * (n_r * p_hi / lam₁)) / Real.sqrt n_r := by dsimp [c_hi]; ring
    exact h43.trans (hc_eq.trans_le (div_le_div_of_nonneg_right hK hsqrt_pos.le))
  rw [isDelocalized_def]; intro v
  exact (Finset.le_sup' (fun i ↦ |v₁ i|) (Finset.mem_univ v)).trans hv_max_bound

private lemma measureReal_compl_bad_union3 {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n_r : ℝ}
    {A B C : Set Ω} (hA : μ.real Aᶜ ≤ 2 / n_r)
    (hB : μ.real Bᶜ ≤ 2 / n_r) (hC : μ.real Cᶜ ≤ 2 / n_r) :
    1 - 6 / n_r ≤ μ.real (A ∩ B ∩ C) := by
  have hcompl : (A ∩ B ∩ C)ᶜ = (Aᶜ ∪ Bᶜ) ∪ Cᶜ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
  have hbad : μ.real (A ∩ B ∩ C)ᶜ ≤ 6 / n_r := by
    rw [hcompl]
    calc μ.real ((Aᶜ ∪ Bᶜ) ∪ Cᶜ)
        ≤ μ.real (Aᶜ ∪ Bᶜ) + μ.real Cᶜ := measureReal_union_le _ _
      _ ≤ (μ.real Aᶜ + μ.real Bᶜ) + μ.real Cᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (2 / n_r + 2 / n_r) + 2 / n_r := add_le_add (add_le_add hA hB) hC
      _ = 6 / n_r := by ring
  have hcompl_eq : μ.real (A ∩ B ∩ C) + μ.real (A ∩ B ∩ C)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  linarith

/-- **Finite-`n` Erdős–Rényi spectral concentration and Perron delocalization**:
for `2 ≤ |V|` and edge density `p` satisfying `2500 * log |V| ≤ |V| * p`, with probability at least
`1 - 6 / |V|` under `SimpleGraph.binomialRandom V p`, the drawn graph `G` is connected, satisfies
`|deg(v) - (|V| - 1) p| < 4 √(|V| p log |V|)` for every `v`,
`maxDegreeNat G ≤ (|V| - 1) p + 4 √(|V| p log |V|)`,
`|G.adjSpectralRadius - (|V| - 1) p| < 4 √(|V| p log |V|)`,
`(|V| p) - 8 √(|V| p log |V|) < adjSpectralGap G`, and `IsDelocalized G 4`. -/
theorem er_spectral_and_delocalized_probReal_ge {V : Type*} [Fintype V]
    (p : unitInterval) (hcard : 2 ≤ Fintype.card V)
    (hregime : 2500 * Real.log (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * (p : ℝ)) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
    1 - 6 / n_r ≤ (SimpleGraph.binomialRandom V p).real {G : SimpleGraph V |
      G.Connected ∧
      (∀ v : V, |(degreeNat G v : ℝ) - (n_r - 1) * (p : ℝ)| < τ) ∧
      (maxDegreeNat G : ℝ) ≤ (n_r - 1) * (p : ℝ) + τ ∧
      (let _ := Classical.decRel G.Adj; |G.adjSpectralRadius - (n_r - 1) * (p : ℝ)| < τ) ∧
      n_r * (p : ℝ) - 2 * τ < adjSpectralGap G ∧
      IsDelocalized G 4} := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
  have hn_pos : 0 < n_r := by linarith
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hnp_pos : 0 < n_r * (p : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
  have hreg4 : 4 * Real.log n_r ≤ n_r * (p : ℝ) := by linarith
  have h50τ : 12.5 * τ ≤ n_r * (p : ℝ) := by
    have hsq : (12.5 * τ) ^ 2 ≤ (n_r * (p : ℝ)) ^ 2 := by
      dsimp [τ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hregime hnp_pos.le]
    exact (sq_le_sq₀ (by positivity) hnp_pos.le).mp hsq
  have hlam1_ge : 12 * τ ≤ (n_r - 1) * (p : ℝ) + (p : ℝ) := by linarith
  have hhalf_np : n_r * (p : ℝ) / 2 ≤ (n_r - 1) * (p : ℝ) := by
    have hp1 : (n_r / 2) * (p : ℝ) ≤ (n_r - 1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hp_pos.le
    linarith
  have h12τ_gap : 12 * τ ≤ ((n_r - 1) * (p : ℝ)) - (-(p : ℝ)) := by linarith
  have h4τ_lam1 : 4 * τ ≤ (n_r - 1) * (p : ℝ) := by linarith
  have h2τ_deg : τ < (n_r - 1) * (p : ℝ) - τ := by linarith
  have hp_const : balancedSBMEdgeProb (fun _ : V ↦ ()) p p = fun _ ↦ p :=
    balancedSBMEdgeProb_unit V p p
  have hpop_deg : ∀ v : V, popDegree (fun _ : Sym2 V ↦ p) v = (n_r - 1) * (p : ℝ) := fun v ↦ by
    have h1 := sbm_popDegree_eq (isBalancedPartition_unit V) Fintype.card_pos p p v
    rw [hp_const, sbmPopLambda1_def, Fintype.card_unit] at h1
    simpa [n_r] using h1
  have hlam1_eig : popAdjMatrix (fun _ : Sym2 V ↦ p) *ᵥ uniformUnitVec V =
      ((n_r - 1) * (p : ℝ)) • uniformUnitVec V := by
    have h1 := popAdjMatrix_sbm_mulVec_uniformUnitVec (isBalancedPartition_unit V)
      Fintype.card_pos p p
    rw [hp_const, sbmPopLambda1_def, Fintype.card_unit] at h1
    simpa [n_r] using h1
  have hlam1_max : (isHermitian_popAdjMatrix (fun _ : Sym2 V ↦ p)).maxEigenvalue =
      (n_r - 1) * (p : ℝ) := by
    have h1 := maxEigenvalue_popAdjMatrix_sbm (isBalancedPartition_unit V) Fintype.card_pos p p
    rw [hp_const, sbmPopLambda1_def, Fintype.card_unit] at h1
    simpa [n_r] using h1
  have hlam2 : ∀ w : V → ℝ, uniformUnitVec V ⬝ᵥ w = 0 →
      w ⬝ᵥ (popAdjMatrix (fun _ : Sym2 V ↦ p) *ᵥ w) ≤ (-(p : ℝ)) * (w ⬝ᵥ w) :=
    fun w hw ↦ by
      have h1 := dotProduct_popAdjMatrix_sbm_orth_le (isBalancedPartition_unit V) p p hw
      rw [hp_const, sbmPopLambda2_def] at h1
      simpa using h1
  let p_ker : Sym2 V → unitInterval := fun _ ↦ p
  set A_bad : Set (EdgeIdx V → Bool) :=
    {ω | τ ≤ ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p_ker‖}
  set B_bad : Set (EdgeIdx V → Bool) :=
    {ω | ∃ v : V, τ ≤ |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p_ker v|}
  set C_bad : Set (EdgeIdx V → Bool) :=
    {ω | ∃ m₀ : V, τ * looScale p_ker m₀ (fun e ↦ ω e.1) ≤
      |incNoiseVec p_ker m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p_ker m₀ (fun e ↦ ω e.1)|}
  have hA : (edgeBoolMeasure p_ker).real A_bad ≤ 2 / n_r :=
    edgeBool_opNorm_probReal_le p_ker hcard (fun _ _ ↦ le_rfl) hreg4
  have hB : (edgeBoolMeasure p_ker).real B_bad ≤ 2 / n_r :=
    edgeBool_degree_probReal_le p_ker hcard (fun _ _ ↦ le_rfl) hreg4
  have hC : (edgeBoolMeasure p_ker).real C_bad ≤ 2 / n_r :=
    edgeBool_loo_dotProduct_probReal_le p_ker hcard (fun _ _ ↦ le_rfl) hreg4
  have hgood_meas : 1 - 6 / n_r ≤
      (edgeBoolMeasure p_ker).real (A_badᶜ ∩ B_badᶜ ∩ C_badᶜ) := by
    refine measureReal_compl_bad_union3 ?_ ?_ ?_ <;> simpa only [compl_compl]
  rw [← SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom V p]
  change _ ≤ (SimpleGraph.inhomogeneousRandomMeasure V p_ker).real _
  rw [inhomogeneousRandomMeasure_real_eq_edgeBoolMeasure p_ker]
  refine hgood_meas.trans (measureReal_mono fun ω ⟨⟨hAω, hBω⟩, hCω⟩ ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, not_exists, A_bad, B_bad, C_bad]
    at hAω hBω hCω
  have hdeg_v : ∀ v : V, |(degreeNat (graphOfBool ω) v : ℝ) - (n_r - 1) * (p : ℝ)| < τ :=
    fun v ↦ by have hv := hBω v; rwa [hpop_deg v] at hv
  have hdeg_lo : ∀ v : V, (n_r - 1) * (p : ℝ) - τ ≤ (degreeNat (graphOfBool ω) v : ℝ) := fun v ↦ by
    linarith [(abs_lt.mp (hdeg_v v)).1]
  have hdeg_hi : ∀ v : V, (degreeNat (graphOfBool ω) v : ℝ) ≤ (n_r - 1) * (p : ℝ) + τ := fun v ↦ by
    linarith [(abs_lt.mp (hdeg_v v)).2]
  have hmaxdeg : (maxDegreeNat (graphOfBool ω) : ℝ) ≤ (n_r - 1) * (p : ℝ) + τ := by
    let _ := Classical.decRel (graphOfBool ω).Adj
    obtain ⟨v, hv⟩ := (graphOfBool ω).exists_maximal_degree_vertex
    rw [maxDegreeNat_eq, hv, ← degreeNat_eq]
    exact hdeg_hi v
  have hconn : (graphOfBool ω).Connected :=
    connected_of_min_degree_gt_opNorm hdeg_lo (hAω.trans h2τ_deg)
  have hspec := adjSpectralRadius_and_gap_of_pop_bounds hcard (G := graphOfBool ω)
    (isHermitian_popAdjMatrix p_ker) hlam1_max hlam2
  have hrad_lt : |(graphOfBool ω).adjSpectralRadius - (n_r - 1) * (p : ℝ)| < τ :=
    hspec.1.trans_lt hAω
  have hgap_gt : n_r * (p : ℝ) - 2 * τ < adjSpectralGap (graphOfBool ω) := by
    have hdiff : ((n_r - 1) * (p : ℝ) - -(p : ℝ)) = n_r * (p : ℝ) := by ring
    linarith [hspec.2]
  have hK : (16 / 9) * (n_r * (p : ℝ) / ((n_r - 1) * (p : ℝ))) ≤ 4 := by
    have h1 : n_r * (p : ℝ) / ((n_r - 1) * (p : ℝ)) = n_r / (n_r - 1) := by
      field_simp [hp_pos.ne']
    have h2 : n_r / (n_r - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc (16 / 9) * (n_r * (p : ℝ) / ((n_r - 1) * (p : ℝ)))
        ≤ (16 / 9) * 2 := by rw [h1]; linarith
      _ ≤ 4 := by norm_num
  have hdeloc : IsDelocalized (graphOfBool ω) 4 :=
    isDelocalized_graphOfBool_of_loo p_ker hcard (p.2.1) (fun _ _ ↦ le_rfl)
      hlam1_eig hlam1_max hlam2 h12τ_gap h4τ_lam1 hK hconn hAω hCω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨hconn, hdeg_v, hmaxdeg, hrad_lt, hgap_gt, hdeloc⟩

/-- **Finite-`n` balanced SBM spectral concentration and Perron delocalization**:
for a balanced `k`-community partition `comm : V → κ` of block size `m ≥ 1` with `k ≥ 1`,
`2 ≤ |V|`, intra-community density `p`, inter-community density `r ≤ p`, and
`4 * log n ≤ m * p`, `12 * τ ≤ δ_pop` where `τ = 4 √(n p log n)` and
`δ_pop = sbmPopLambda1 k m p r - sbmPopLambda2 m p r`, with probability at least `1 - 8 / n`
under `balancedSBMMeasure V comm p r`:
- `G` is connected;
- every vertex degree is within `τ` of `sbmPopLambda1 k m p r`;
- `|G.adjSpectralRadius - sbmPopLambda1 k m p r| < τ`;
- `δ_pop - 2 * τ < adjSpectralGap G`;
- `IsDelocalized G ((16 / 9) * (n * p / sbmPopLambda1 k m p r))`. -/
theorem sbm_spectral_and_delocalized_probReal_ge {V κ : Type*} [Fintype V] [Fintype κ]
    {comm : V → κ} {m : ℕ} (hbal : IsBalancedPartition comm m) (hm : 1 ≤ m)
    (p r : unitInterval) (hrp : (r : ℝ) ≤ (p : ℝ)) (hcard : 2 ≤ Fintype.card V)
    (hregime_intra : 4 * Real.log (Fintype.card V : ℝ) ≤ (m : ℝ) * (p : ℝ))
    (hgap_regime : 12 * (4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) *
        Real.log (Fintype.card V : ℝ))) ≤
      sbmPopLambda1 (Fintype.card κ) m p r - sbmPopLambda2 m p r)
    (hlam1_regime : 4 * (4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) *
        Real.log (Fintype.card V : ℝ))) ≤
      sbmPopLambda1 (Fintype.card κ) m p r)
    (hconn_intra :
      4 * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)) +
        4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)) <
        ((m : ℝ) - 1) * (p : ℝ))
    (hconn_inter : Subsingleton κ ∨
      4 * Real.sqrt ((Fintype.card V : ℝ) * (p : ℝ) * Real.log (Fintype.card V : ℝ)) <
        (m : ℝ) * (r : ℝ)) :
    let n_r : ℝ := (Fintype.card V : ℝ)
    let τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
    let lam₁ : ℝ := sbmPopLambda1 (Fintype.card κ) m p r
    let lam₂ : ℝ := sbmPopLambda2 m p r
    1 - 8 / n_r ≤ (balancedSBMMeasure V comm p r).real {G : SimpleGraph V |
      G.Connected ∧
      (∀ v : V, |(degreeNat G v : ℝ) - lam₁| < τ) ∧
      (maxDegreeNat G : ℝ) ≤ lam₁ + τ ∧
      (let _ := Classical.decRel G.Adj; |G.adjSpectralRadius - lam₁| < τ) ∧
      (lam₁ - lam₂) - 2 * τ < adjSpectralGap G ∧
      IsDelocalized G ((16 / 9) * (n_r * (p : ℝ) / lam₁))} := by
  classical
  set n_r : ℝ := (Fintype.card V : ℝ)
  set τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
  set τ_in : ℝ := 4 * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log n_r)
  set lam₁ : ℝ := sbmPopLambda1 (Fintype.card κ) m p r
  set lam₂ : ℝ := sbmPopLambda2 m p r
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty κ := ⟨comm (Classical.arbitrary V)⟩
  have hn2 : 2 ≤ n_r := by dsimp [n_r]; exact_mod_cast hcard
  have hn_pos : 0 < n_r := by linarith
  have hlog_pos : 0 < Real.log n_r := Real.log_pos (by linarith)
  have hk_pos : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hm_le_n : (m : ℝ) ≤ n_r := by
    have hmul := card_eq_mul_of_isBalancedPartition hbal
    have hle : m ≤ Fintype.card V := by rw [hmul]; exact Nat.le_mul_of_pos_left m hk_pos
    change (m : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hle
  have hreg_n : 4 * Real.log n_r ≤ n_r * (p : ℝ) :=
    hregime_intra.trans (mul_le_mul_of_nonneg_right hm_le_n p.2.1)
  have hmp_pos : 0 < (m : ℝ) * (p : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hmp_pos (Nat.cast_nonneg m)
  let p_ker : Sym2 V → unitInterval := balancedSBMEdgeProb comm p r
  have hp_hi : ∀ e : Sym2 V, ¬ e.IsDiag → (p_ker e : ℝ) ≤ (p : ℝ) := fun e _ ↦ by
    induction e using Sym2.ind with | _ u v =>
      dsimp [p_ker]; by_cases hc : comm u = comm v
      · rw [balancedSBMEdgeProb_apply_of_eq p r hc]
      · rw [balancedSBMEdgeProb_apply_of_ne p r hc]; exact hrp
  have hpop_deg : ∀ v : V, popDegree p_ker v = lam₁ := fun v ↦
    sbm_popDegree_eq hbal hm p r v
  have hlam1_eig : popAdjMatrix p_ker *ᵥ uniformUnitVec V = lam₁ • uniformUnitVec V :=
    popAdjMatrix_sbm_mulVec_uniformUnitVec hbal hm p r
  have hlam1_max : (isHermitian_popAdjMatrix p_ker).maxEigenvalue = lam₁ :=
    maxEigenvalue_popAdjMatrix_sbm hbal hm p r
  have hlam2 : ∀ w : V → ℝ, uniformUnitVec V ⬝ᵥ w = 0 →
      w ⬝ᵥ (popAdjMatrix p_ker *ᵥ w) ≤ lam₂ * (w ⬝ᵥ w) := fun w hw ↦
    dotProduct_popAdjMatrix_sbm_orth_le hbal p r hw
  set A_bad : Set (EdgeIdx V → Bool) :=
    {ω | τ ≤ ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p_ker‖}
  set B_bad : Set (EdgeIdx V → Bool) :=
    {ω | ∃ v : V, τ ≤ |(degreeNat (graphOfBool ω) v : ℝ) - popDegree p_ker v|}
  set C_bad : Set (EdgeIdx V → Bool) :=
    {ω | ∃ m₀ : V, τ * looScale p_ker m₀ (fun e ↦ ω e.1) ≤
      |incNoiseVec p_ker m₀ (fun e ↦ ω e.1) ⬝ᵥ looVec p_ker m₀ (fun e ↦ ω e.1)|}
  set D_bad : Set (EdgeIdx V → Bool) :=
    {ω | ∃ v : V, τ_in ≤ |(intraDegreeNat comm (graphOfBool ω) v : ℝ) - ((m : ℝ) - 1) * (p : ℝ)|}
  have hA : (edgeBoolMeasure p_ker).real A_bad ≤ 2 / n_r :=
    edgeBool_opNorm_probReal_le p_ker hcard hp_hi hreg_n
  have hB : (edgeBoolMeasure p_ker).real B_bad ≤ 2 / n_r :=
    edgeBool_degree_probReal_le p_ker hcard hp_hi hreg_n
  have hC : (edgeBoolMeasure p_ker).real C_bad ≤ 2 / n_r :=
    edgeBool_loo_dotProduct_probReal_le p_ker hcard hp_hi hreg_n
  have hD : (edgeBoolMeasure p_ker).real D_bad ≤ 2 / n_r :=
    edgeBool_intraDegree_probReal_le hbal p r hcard hregime_intra
  have hbad_union : (edgeBoolMeasure p_ker).real (A_bad ∪ B_bad ∪ C_bad ∪ D_bad) ≤ 8 / n_r := by
    calc (edgeBoolMeasure p_ker).real (A_bad ∪ B_bad ∪ C_bad ∪ D_bad)
        ≤ (edgeBoolMeasure p_ker).real (A_bad ∪ B_bad ∪ C_bad) +
            (edgeBoolMeasure p_ker).real D_bad := measureReal_union_le _ _
      _ ≤ ((edgeBoolMeasure p_ker).real (A_bad ∪ B_bad) +
            (edgeBoolMeasure p_ker).real C_bad) + (edgeBoolMeasure p_ker).real D_bad :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (((edgeBoolMeasure p_ker).real A_bad + (edgeBoolMeasure p_ker).real B_bad) +
            (edgeBoolMeasure p_ker).real C_bad) + (edgeBoolMeasure p_ker).real D_bad :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ ≤ ((2 / n_r + 2 / n_r) + 2 / n_r) + 2 / n_r :=
          add_le_add (add_le_add (add_le_add hA hB) hC) hD
      _ = 8 / n_r := by ring
  have hgood_meas : 1 - 8 / n_r ≤
      (edgeBoolMeasure p_ker).real (A_bad ∪ B_bad ∪ C_bad ∪ D_bad)ᶜ := by
    have hsum : (edgeBoolMeasure p_ker).real (A_bad ∪ B_bad ∪ C_bad ∪ D_bad) +
        (edgeBoolMeasure p_ker).real (A_bad ∪ B_bad ∪ C_bad ∪ D_bad)ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
    linarith
  rw [balancedSBMMeasure_def]
  change _ ≤ (SimpleGraph.inhomogeneousRandomMeasure V p_ker).real _
  rw [inhomogeneousRandomMeasure_real_eq_edgeBoolMeasure p_ker]
  refine hgood_meas.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_exists,
    A_bad, B_bad, C_bad, D_bad] at hω
  obtain ⟨⟨⟨hAω, hBω⟩, hCω⟩, hDω⟩ := hω
  have hdeg_v : ∀ v : V, |(degreeNat (graphOfBool ω) v : ℝ) - lam₁| < τ := fun v ↦ by
    have hv := hBω v; rwa [hpop_deg v] at hv
  have hdeg_hi : ∀ v : V, (degreeNat (graphOfBool ω) v : ℝ) ≤ lam₁ + τ := fun v ↦ by
    linarith [(abs_lt.mp (hdeg_v v)).2]
  have hmaxdeg : (maxDegreeNat (graphOfBool ω) : ℝ) ≤ lam₁ + τ := by
    let _ := Classical.decRel (graphOfBool ω).Adj
    obtain ⟨v, hv⟩ := (graphOfBool ω).exists_maximal_degree_vertex
    rw [maxDegreeNat_eq, hv, ← degreeNat_eq]
    exact hdeg_hi v
  have hintra : ∀ v : V, ((m : ℝ) - 1) * (p : ℝ) - τ_in ≤
      (intraDegreeNat comm (graphOfBool ω) v : ℝ) := fun v ↦ by
    linarith [(abs_lt.mp (hDω v)).1]
  have hnorm_d0 : ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p_ker‖ <
      ((m : ℝ) - 1) * (p : ℝ) - τ_in := by
    have hlt : τ < ((m : ℝ) - 1) * (p : ℝ) - τ_in := by linarith
    exact hAω.trans hlt
  have hinter : Subsingleton κ ∨
      ‖adjMatrixReal (graphOfBool ω) - popAdjMatrix p_ker‖ < (m : ℝ) * (r : ℝ) := by
    rcases hconn_inter with hsub | hlt
    · exact Or.inl hsub
    · exact Or.inr (hAω.trans hlt)
  have hconn : (graphOfBool ω).Connected :=
    balanced_sbm_connected_of_intra_and_opNorm hbal hm hintra hnorm_d0 hinter
  have hspec := adjSpectralRadius_and_gap_of_pop_bounds hcard (G := graphOfBool ω)
    (isHermitian_popAdjMatrix p_ker) hlam1_max hlam2
  have hrad_lt : |(graphOfBool ω).adjSpectralRadius - lam₁| < τ := hspec.1.trans_lt hAω
  have hgap_gt : (lam₁ - lam₂) - 2 * τ < adjSpectralGap (graphOfBool ω) := by
    linarith [hspec.2]
  have hdeloc : IsDelocalized (graphOfBool ω) ((16 / 9) * (n_r * (p : ℝ) / lam₁)) :=
    isDelocalized_graphOfBool_of_loo p_ker hcard p.2.1 hp_hi hlam1_eig hlam1_max hlam2
      hgap_regime hlam1_regime le_rfl hconn hAω hCω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨hconn, hdeg_v, hmaxdeg, hrad_lt, hgap_gt, hdeloc⟩

/-- Specialization of `sbm_spectral_and_delocalized_probReal_ge` to `balancedSBMFin k m p r`. -/
theorem sbmFin_spectral_and_delocalized_probReal_ge (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkm : 2 ≤ k * m) (p r : unitInterval) (hrp : (r : ℝ) ≤ (p : ℝ))
    (hregime_intra : 4 * Real.log ((k * m : ℕ) : ℝ) ≤ (m : ℝ) * (p : ℝ))
    (hgap_regime : 12 * (4 * Real.sqrt (((k * m : ℕ) : ℝ) * (p : ℝ) *
        Real.log ((k * m : ℕ) : ℝ))) ≤
      sbmPopLambda1 k m p r - sbmPopLambda2 m p r)
    (hlam1_regime : 4 * (4 * Real.sqrt (((k * m : ℕ) : ℝ) * (p : ℝ) *
        Real.log ((k * m : ℕ) : ℝ))) ≤
      sbmPopLambda1 k m p r)
    (hconn_intra :
      4 * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log ((k * m : ℕ) : ℝ)) +
        4 * Real.sqrt (((k * m : ℕ) : ℝ) * (p : ℝ) * Real.log ((k * m : ℕ) : ℝ)) <
        ((m : ℝ) - 1) * (p : ℝ))
    (hconn_inter : k = 1 ∨
      4 * Real.sqrt (((k * m : ℕ) : ℝ) * (p : ℝ) * Real.log ((k * m : ℕ) : ℝ)) <
        (m : ℝ) * (r : ℝ)) :
    let n_r : ℝ := ((k * m : ℕ) : ℝ)
    let τ : ℝ := 4 * Real.sqrt (n_r * (p : ℝ) * Real.log n_r)
    let lam₁ : ℝ := sbmPopLambda1 k m p r
    let lam₂ : ℝ := sbmPopLambda2 m p r
    1 - 8 / n_r ≤ (balancedSBMFin k m p r).real {G : SimpleGraph (Fin k × Fin m) |
      G.Connected ∧
      (∀ v : Fin k × Fin m, |(degreeNat G v : ℝ) - lam₁| < τ) ∧
      (maxDegreeNat G : ℝ) ≤ lam₁ + τ ∧
      (let _ := Classical.decRel G.Adj; |G.adjSpectralRadius - lam₁| < τ) ∧
      (lam₁ - lam₂) - 2 * τ < adjSpectralGap G ∧
      IsDelocalized G ((16 / 9) * (n_r * (p : ℝ) / lam₁))} := by
  have hcard : 2 ≤ Fintype.card (Fin k × Fin m) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hkm
  have hk_fin : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hcard_eq : Fintype.card (Fin k × Fin m) = k * m := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hinter : Subsingleton (Fin k) ∨
      4 * Real.sqrt ((Fintype.card (Fin k × Fin m) : ℝ) * (p : ℝ) *
        Real.log (Fintype.card (Fin k × Fin m) : ℝ)) < (m : ℝ) * (r : ℝ) := by
    rcases hconn_inter with rfl | hgt
    · exact Or.inl inferInstance
    · exact Or.inr (by simpa only [hcard_eq] using hgt)
  simpa only [balancedSBMFin_def, hcard_eq, hk_fin] using
    sbm_spectral_and_delocalized_probReal_ge (isBalancedPartition_prod_fst k m) hm p r hrp
      hcard (by simpa only [hcard_eq] using hregime_intra)
      (by simpa only [hcard_eq, hk_fin] using hgap_regime)
      (by simpa only [hcard_eq, hk_fin] using hlam1_regime)
      (by simpa only [hcard_eq] using hconn_intra) hinter

end LeaveOneOutDelocalization

end Papers.arxiv_2606_07459

