module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Parastoo Sadeghi, Guodong Shi,
   "How Entanglement Reshapes the Geometry of Quantum Differential Privacy", arXiv:2601.19126
   (v2), https://arxiv.org/abs/2601.19126. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19126.Defs

/-!
# Compactness of Pure States and Continuity of Extremal Privacy Energies

Topological compactness of the unit pure-state sphere and continuity of the induced local
privacy observables and extremal privacy energies `J_max(K_φ, s)`, `J_min(K_φ, s)` with
respect to local probe states `(φ_A, φ_B)`.

## Main declarations

- `isCompact_isUnitVec`: compactness of `{ v : Fin N → ℂ | IsUnitVec v }`.
- `continuous_inducedObsA`, `continuous_inducedObsB`: continuity of the induced local
  observables `φ_A ↦ ℰ_A†(|φ_A⟩⟨φ_A|)` and `φ_B ↦ ℰ_B†(|φ_B⟩⟨φ_B|)`.
- `abs_privacyEnergy_sub_le`: entrywise `ℓ¹` Lipschitz bound for `K ↦ ⟨ψ| K |ψ⟩` on unit
  vectors `ψ`.
- `continuous_jMax_inducedObsAB`, `continuous_jMin_inducedObsAB`: continuity of
  `(φ_A, φ_B) ↦ J_max(K_φ, s)` and `(φ_A, φ_B) ↦ J_min(K_φ, s)` for `s ≤ log N`.
- `exists_max_privacyRatio_of_pos`: attainment of `optimalPrivacyRatio` and `optimalPrivacyBudget`
  on pure-state probes when `J_min(K_φ, s) > 0`.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 3.1 (`\label{sec:main}`, `main.tex:315-360`) and Appendix C (`main.tex:831-913`):
  compactness of the unit pure-state domain, continuity of the extremal privacy energy functions
  `J_max(K_φ, s)` and `J_min(K_φ, s)` in `(φ_A, φ_B)`, and attainment on pure-state probes.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder Topology

namespace Papers.arxiv_2601_19126

private lemma norm_entry_le_one_of_isUnitVec {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (hψ : IsUnitVec ψ) (i : ι) : ‖ψ i‖ ≤ 1 := by
  have hsq : ‖ψ i‖ ^ 2 ≤ 1 := by
    calc ‖ψ i‖ ^ 2 = Complex.normSq (ψ i) := (Complex.normSq_eq_norm_sq (ψ i)).symm
      _ ≤ ∑ j : ι, Complex.normSq (ψ j) :=
        Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (ψ j)) (Finset.mem_univ i)
      _ = 1 := hψ
  nlinarith [norm_nonneg (ψ i)]

/-- The unit sphere `{ v : Fin N → ℂ | IsUnitVec v }` of pure-state amplitude vectors is
compact. -/
theorem isCompact_isUnitVec (N : ℕ) : IsCompact { v : Fin N → ℂ | IsUnitVec v } := by
  have hclosed : IsClosed { v : Fin N → ℂ | IsUnitVec v } := by
    have hsum : ∀ s : Finset (Fin N),
        Continuous (fun v : Fin N → ℂ ↦ ∑ i ∈ s, Complex.normSq (v i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (Complex.continuous_normSq.comp (continuous_apply a)).add ih
    exact isClosed_singleton.preimage (hsum Finset.univ)
  have hsub : { v : Fin N → ℂ | IsUnitVec v } ⊆ Metric.closedBall (0 : Fin N → ℂ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact norm_entry_le_one_of_isUnitVec hv
  exact (ProperSpace.isCompact_closedBall (0 : Fin N → ℂ) 1).of_isClosed_subset hclosed hsub

private def dualMatrixMap {N : ℕ} (ℰ : QuantumInformation.QuantumChannel (Fin N) (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun X := CStarMatrix.ofMatrix.symm (ℰ.toCP.dual (CStarMatrix.ofMatrix X))
  map_add' X Y := by
    change
      CStarMatrix.ofMatrix.symm
          (ℰ.toCP.dual (CStarMatrix.ofMatrix X + CStarMatrix.ofMatrix Y)) =
        CStarMatrix.ofMatrix.symm (ℰ.toCP.dual (CStarMatrix.ofMatrix X)) +
          CStarMatrix.ofMatrix.symm (ℰ.toCP.dual (CStarMatrix.ofMatrix Y))
    rw [map_add]
    rfl
  map_smul' c X := by
    change CStarMatrix.ofMatrix.symm (ℰ.toCP.dual (c • CStarMatrix.ofMatrix X)) =
      c • CStarMatrix.ofMatrix.symm (ℰ.toCP.dual (CStarMatrix.ofMatrix X))
    rw [map_smul]
    rfl

private lemma continuous_dual_pureState {N : ℕ}
    (ℰ : QuantumInformation.QuantumChannel (Fin N) (Fin N)) :
    Continuous (fun φ : Fin N → ℂ ↦
      CStarMatrix.ofMatrix.symm (ℰ.toCP.dual (CStarMatrix.pureState φ))) := by
  have hpure : Continuous (fun φ : Fin N → ℂ ↦
      CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [CStarMatrix.pureState_def, CStarMatrix.ofMatrix.symm_apply_apply, Matrix.of_apply]
    exact (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
  have hcomp :
      (fun φ : Fin N → ℂ ↦ CStarMatrix.ofMatrix.symm (ℰ.toCP.dual (CStarMatrix.pureState φ))) =
        (dualMatrixMap ℰ) ∘ (fun φ : Fin N → ℂ ↦
          CStarMatrix.ofMatrix.symm (CStarMatrix.pureState φ)) := by
    ext φ i j
    simp [dualMatrixMap]
  rw [hcomp]
  exact (dualMatrixMap ℰ).continuous_of_finiteDimensional.comp hpure

/-- Continuity of the induced local observable `φ_A ↦ ℰ_A†(|φ_A⟩⟨φ_A|)` on subsystem `A`. -/
theorem continuous_inducedObsA {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N)) :
    Continuous (fun φA : Fin N → ℂ ↦ CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)) :=
  continuous_dual_pureState ℰA

/-- Continuity of the induced local observable `φ_B ↦ ℰ_B†(|φ_B⟩⟨φ_B|)` on subsystem `B`. -/
theorem continuous_inducedObsB {N : ℕ}
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N)) :
    Continuous (fun φB : Fin N → ℂ ↦ CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)) :=
  continuous_dual_pureState ℰB

private lemma privacyEnergy_eq_re_sum {ι : Type*} [Fintype ι]
    (K : CStarMatrix ι ι ℂ) (ψ : ι → ℂ) :
    privacyEnergy K ψ =
      (∑ i : ι, ∑ j : ι, ψ i * star (ψ j) * CStarMatrix.ofMatrix.symm K j i).re := by
  rw [privacyEnergy_def, CStarMatrix.trace_def]
  congr 1

private lemma abs_privacyEnergy_sub_le_aux {ι : Type*} [Fintype ι]
    (K₁ K₂ : CStarMatrix ι ι ℂ) {ψ : ι → ℂ} (hψ : IsUnitVec ψ) :
    |privacyEnergy K₁ ψ - privacyEnergy K₂ ψ| ≤
      ∑ i : ι, ∑ j : ι,
        ‖CStarMatrix.ofMatrix.symm K₁ i j - CStarMatrix.ofMatrix.symm K₂ i j‖ := by
  have hdiff :
      privacyEnergy K₁ ψ - privacyEnergy K₂ ψ =
        (∑ i : ι, ∑ j : ι,
          ψ i * star (ψ j) *
            (CStarMatrix.ofMatrix.symm K₁ j i - CStarMatrix.ofMatrix.symm K₂ j i)).re := by
    rw [privacyEnergy_eq_re_sum K₁ ψ, privacyEnergy_eq_re_sum K₂ ψ, ← Complex.sub_re]
    congr 1
    simp only [← Finset.sum_sub_distrib, mul_sub]
  rw [hdiff]
  calc
    |(∑ i : ι, ∑ j : ι,
        ψ i * star (ψ j) *
          (CStarMatrix.ofMatrix.symm K₁ j i - CStarMatrix.ofMatrix.symm K₂ j i)).re|
      ≤ ‖∑ i : ι, ∑ j : ι,
          ψ i * star (ψ j) *
            (CStarMatrix.ofMatrix.symm K₁ j i - CStarMatrix.ofMatrix.symm K₂ j i)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ i : ι, ∑ j : ι,
          ‖ψ i * star (ψ j) *
            (CStarMatrix.ofMatrix.symm K₁ j i - CStarMatrix.ofMatrix.symm K₂ j i)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : ι, ∑ j : ι,
          ‖CStarMatrix.ofMatrix.symm K₁ j i - CStarMatrix.ofMatrix.symm K₂ j i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star]
        have hmul_le : ‖ψ i‖ * ‖ψ j‖ ≤ 1 := by
          calc ‖ψ i‖ * ‖ψ j‖ ≤ 1 * 1 :=
                mul_le_mul (norm_entry_le_one_of_isUnitVec hψ i)
                  (norm_entry_le_one_of_isUnitVec hψ j) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        simpa using mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
    _ = ∑ i : ι, ∑ j : ι,
          ‖CStarMatrix.ofMatrix.symm K₁ i j - CStarMatrix.ofMatrix.symm K₂ i j‖ :=
        Finset.sum_comm

/-- Entrywise `ℓ¹` Lipschitz bound for `K ↦ ⟨ψ| K |ψ⟩` on unit pure states `ψ : Fin N → ℂ`. -/
theorem abs_privacyEnergy_sub_le {N : ℕ} (K₁ K₂ : CStarMatrix (Fin N) (Fin N) ℂ)
    {ψ : Fin N → ℂ} (hψ : IsUnitVec ψ) :
    |privacyEnergy K₁ ψ - privacyEnergy K₂ ψ| ≤
      ∑ i : Fin N, ∑ j : Fin N,
        ‖CStarMatrix.ofMatrix.symm K₁ i j - CStarMatrix.ofMatrix.symm K₂ i j‖ :=
  abs_privacyEnergy_sub_le_aux K₁ K₂ hψ

private def entryL1Dist {ι : Type*} [Fintype ι] (K₁ K₂ : CStarMatrix ι ι ℂ) : ℝ :=
  ∑ p : ι, ∑ q : ι, ‖CStarMatrix.ofMatrix.symm K₁ p q - CStarMatrix.ofMatrix.symm K₂ p q‖

private lemma entryL1Dist_symm {ι : Type*} [Fintype ι] (K₁ K₂ : CStarMatrix ι ι ℂ) :
    entryL1Dist K₁ K₂ = entryL1Dist K₂ K₁ := by
  simp only [entryL1Dist, norm_sub_rev]

private lemma privacyEnergy_zero {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    privacyEnergy (0 : CStarMatrix ι ι ℂ) ψ = 0 := by
  rw [privacyEnergy_def]
  simp

private lemma bddAbove_privacyEnergy_image {N : ℕ}
    (K : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (s : ℝ) :
    BddAbove (privacyEnergy K '' entangledPureSet (Fin N) (Fin N) s) := by
  refine ⟨entryL1Dist K 0, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have h0 : |privacyEnergy K ψ| ≤ entryL1Dist K 0 := by
    simpa [privacyEnergy_zero, entryL1Dist] using abs_privacyEnergy_sub_le_aux K 0 hψ.1
  exact (abs_le.mp h0).2

private lemma bddBelow_privacyEnergy_image {N : ℕ}
    (K : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (s : ℝ) :
    BddBelow (privacyEnergy K '' entangledPureSet (Fin N) (Fin N) s) := by
  refine ⟨-entryL1Dist K 0, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have h0 : |privacyEnergy K ψ| ≤ entryL1Dist K 0 := by
    simpa [privacyEnergy_zero, entryL1Dist] using abs_privacyEnergy_sub_le_aux K 0 hψ.1
  exact (abs_le.mp h0).1

private lemma abs_jMax_sub_le {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : s ≤ Real.log N)
    (K₁ K₂ : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    |jMax K₁ s - jMax K₂ s| ≤ entryL1Dist K₁ K₂ := by
  have hle (A B : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
      jMax A s - jMax B s ≤ entryL1Dist A B := by
    have hneA : (privacyEnergy A '' entangledPureSet (Fin N) (Fin N) s).Nonempty :=
      (nonempty_entangledPureSet_fin hN hs).image _
    have hub : jMax A s ≤ jMax B s + entryL1Dist A B := by
      refine csSup_le hneA ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      have h1 : privacyEnergy A ψ - privacyEnergy B ψ ≤ entryL1Dist A B :=
        (abs_le.mp (abs_privacyEnergy_sub_le_aux A B hψ.1)).2
      have h2 : privacyEnergy B ψ ≤ jMax B s :=
        le_csSup (bddAbove_privacyEnergy_image B s) ⟨ψ, hψ, rfl⟩
      linarith
    linarith
  exact abs_le.mpr ⟨by have := hle K₂ K₁; rw [entryL1Dist_symm] at this; linarith, hle K₁ K₂⟩

private lemma abs_jMin_sub_le {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : s ≤ Real.log N)
    (K₁ K₂ : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    |jMin K₁ s - jMin K₂ s| ≤ entryL1Dist K₁ K₂ := by
  have hle (A B : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
      jMin B s - jMin A s ≤ entryL1Dist A B := by
    have hneA : (privacyEnergy A '' entangledPureSet (Fin N) (Fin N) s).Nonempty :=
      (nonempty_entangledPureSet_fin hN hs).image _
    have hlb : jMin B s - entryL1Dist A B ≤ jMin A s := by
      refine le_csInf hneA ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      have h1 : -entryL1Dist A B ≤ privacyEnergy A ψ - privacyEnergy B ψ :=
        (abs_le.mp (abs_privacyEnergy_sub_le_aux A B hψ.1)).1
      have h2 : jMin B s ≤ privacyEnergy B ψ :=
        csInf_le (bddBelow_privacyEnergy_image B s) ⟨ψ, hψ, rfl⟩
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith [hle K₁ K₂], by
    have := hle K₂ K₁; rw [entryL1Dist_symm] at this; linarith⟩

private lemma continuous_inducedObsAB_entry {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (p q : Fin N × Fin N) :
    Continuous (fun x : (Fin N → ℂ) × (Fin N → ℂ) ↦
      CStarMatrix.ofMatrix.symm (inducedObsAB ℰA ℰB x.1 x.2) p q) := by
  have hA : Continuous (fun x : (Fin N → ℂ) × (Fin N → ℂ) ↦
      CStarMatrix.ofMatrix.symm (inducedObsA ℰA x.1) p.1 q.1) :=
    ((continuous_apply q.1).comp ((continuous_apply p.1).comp (continuous_inducedObsA ℰA))).comp
      continuous_fst
  have hB : Continuous (fun x : (Fin N → ℂ) × (Fin N → ℂ) ↦
      CStarMatrix.ofMatrix.symm (inducedObsB ℰB x.2) p.2 q.2) :=
    ((continuous_apply q.2).comp ((continuous_apply p.2).comp (continuous_inducedObsB ℰB))).comp
      continuous_snd
  convert hA.mul hB using 1
  ext x
  simp [inducedObsAB_def, Matrix.kroneckerMap_apply]

private lemma tendsto_sum_zero {α : Type*} {l : Filter α} {ι : Type*}
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i, Filter.Tendsto (g i) l (𝓝 0)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hg a).add ih

private lemma continuous_of_abs_sub_le_entryL1Dist {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (f : CStarMatrix (Fin N × Fin N) (Fin N × Fin N) ℂ → ℝ)
    (hf : ∀ K₁ K₂, |f K₁ - f K₂| ≤ entryL1Dist K₁ K₂) :
    Continuous (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ f (inducedObsAB ℰA ℰB p.1 p.2)) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun p ↦ by simpa [Real.norm_eq_abs] using hf _ _) ?_
  refine tendsto_sum_zero Finset.univ _ fun a ↦ tendsto_sum_zero Finset.univ _ fun b ↦ ?_
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    ((continuous_inducedObsAB_entry ℰA ℰB a b).tendsto p₀)

/-- Continuity of `(φ_A, φ_B) ↦ J_max(K_φ, s)` for `0 < N` and `s ≤ log N`. -/
theorem continuous_jMax_inducedObsAB {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) :
    Continuous (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      jMax (inducedObsAB ℰA ℰB p.1 p.2) s) :=
  continuous_of_abs_sub_le_entryL1Dist ℰA ℰB (fun K ↦ jMax K s) (abs_jMax_sub_le hN hs)

/-- Continuity of `(φ_A, φ_B) ↦ J_min(K_φ, s)` for `0 < N` and `s ≤ log N`. -/
theorem continuous_jMin_inducedObsAB {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N) :
    Continuous (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      jMin (inducedObsAB ℰA ℰB p.1 p.2) s) :=
  continuous_of_abs_sub_le_entryL1Dist ℰA ℰB (fun K ↦ jMin K s) (abs_jMin_sub_le hN hs)

/-- Attainment of `optimalPrivacyRatio` and `optimalPrivacyBudget` on pure-state probes
`(φ_A, φ_B)` when `J_min(K_φ, s) > 0` across all unit probes. -/
theorem exists_max_privacyRatio_of_pos {N : ℕ} (hN : 0 < N)
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    {s : ℝ} (hs : s ≤ Real.log N)
    (hpos : ∀ (φA φB : Fin N → ℂ), IsUnitVec φA → IsUnitVec φB →
      0 < jMin (inducedObsAB ℰA ℰB φA φB) s) :
    ∃ (φA φB : Fin N → ℂ), IsUnitVec φA ∧ IsUnitVec φB ∧
      optimalPrivacyRatio ℰA ℰB s = privacyRatio ℰA ℰB s φA φB ∧
      optimalPrivacyBudget ℰA ℰB s =
        (Real.log (jMax (inducedObsAB ℰA ℰB φA φB) s /
          jMin (inducedObsAB ℰA ℰB φA φB) s) : EReal) := by
  let S : Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
    { v : Fin N → ℂ | IsUnitVec v } ×ˢ { v : Fin N → ℂ | IsUnitVec v }
  have hS_comp : IsCompact S := (isCompact_isUnitVec N).prod (isCompact_isUnitVec N)
  let e₀ : Fin N → ℂ := Pi.single (⟨0, hN⟩ : Fin N) 1
  have he₀ : IsUnitVec e₀ := isUnitVec_single (⟨0, hN⟩ : Fin N)
  have hS_ne : S.Nonempty := ⟨(e₀, e₀), ⟨he₀, he₀⟩⟩
  let f : (Fin N → ℂ) × (Fin N → ℂ) → ℝ := fun p ↦
    jMax (inducedObsAB ℰA ℰB p.1 p.2) s / jMin (inducedObsAB ℰA ℰB p.1 p.2) s
  have hf_cont : ContinuousOn f S :=
    (continuous_jMax_inducedObsAB hN ℰA ℰB hs).continuousOn.div
      (continuous_jMin_inducedObsAB hN ℰA ℰB hs).continuousOn
      (fun p hp ↦ (hpos p.1 p.2 hp.1 hp.2).ne')
  obtain ⟨⟨φA, φB⟩, ⟨hφA, hφB⟩, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont
  obtain ⟨ψ₀, hψ₀⟩ := nonempty_entangledPureSet_fin hN hs
  have hjmax0 (u w : Fin N → ℂ) : 0 ≤ jMax (inducedObsAB ℰA ℰB u w) s :=
    (privacyEnergy_nonneg (inducedObsAB_nonneg ℰA ℰB u w) ψ₀).trans
      (le_csSup (bddAbove_privacyEnergy_image _ s) ⟨ψ₀, hψ₀, rfl⟩)
  have hpr {u w : Fin N → ℂ} (hu : IsUnitVec u) (hw : IsUnitVec w) :
      privacyRatio ℰA ℰB s u w = ENNReal.ofReal (f (u, w)) := by
    rw [privacyRatio_def, ← ENNReal.ofReal_div_of_pos (hpos u w hu hw)]
  have hle : optimalPrivacyRatio ℰA ℰB s ≤ privacyRatio ℰA ℰB s φA φB := by
    rw [optimalPrivacyRatio_def]
    refine iSup₂_le fun u w ↦ ?_
    rw [hpr u.2 w.2, hpr hφA hφB]
    exact ENNReal.ofReal_le_ofReal (hmax ⟨u.2, w.2⟩)
  have hge : privacyRatio ℰA ℰB s φA φB ≤ optimalPrivacyRatio ℰA ℰB s := by
    rw [optimalPrivacyRatio_def]
    exact le_iSup₂ (f := fun (u : {v : Fin N → ℂ // IsUnitVec v})
      (w : {v : Fin N → ℂ // IsUnitVec v}) ↦ privacyRatio ℰA ℰB s u.1 w.1)
      ⟨φA, hφA⟩ ⟨φB, hφB⟩
  have hopt_eq : optimalPrivacyRatio ℰA ℰB s = privacyRatio ℰA ℰB s φA φB :=
    le_antisymm hle hge
  have hpr_star : privacyRatio ℰA ℰB s φA φB = ENNReal.ofReal (f (φA, φB)) := hpr hφA hφB
  have hf_nonneg : 0 ≤ f (φA, φB) :=
    div_nonneg (hjmax0 φA φB) (hpos φA φB hφA hφB).le
  refine ⟨φA, φB, hφA, hφB, hopt_eq, ?_⟩
  simp [optimalPrivacyBudget_def, hopt_eq, hpr_star, ENNReal.toReal_ofReal hf_nonneg, f]

end Papers.arxiv_2601_19126
