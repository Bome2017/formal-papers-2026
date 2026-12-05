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

public import Papers.arxiv_2601_19126.VariationalBounds
public import Papers.arxiv_2601_19126.SpectralContinuity

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weyl Eigenvalue Continuity and General Certified Privacy Budget

Spectral perturbation bounds, continuity of the relaxed minimal privacy energy
`jMinRelaxed (muTildeVec α β) s`, and general properties of the certified privacy budget
$\overline{\varepsilon}(s)$ for product quantum channels $\mathcal{E}_A \otimes \mathcal{E}_B$.

## Main declarations

- `abs_sortedEigvals_sub_le`: entrywise `ℓ¹` Weyl perturbation inequality for Hermitian
  `sortedEigvals`.
- `continuous_sortedEigvals_inducedObsA`, `continuous_sortedEigvals_inducedObsB`: continuity of
  the ordered local spectra of `ℰ_A†(|φ_A⟩⟨φ_A|)` and `ℰ_B†(|φ_B⟩⟨φ_B|)`.
- `abs_jMinRelaxed_sub_le`, `continuous_jMinRelaxed_inducedObsAB`: `ℓ¹` Lipschitz stability and
  probe continuity of `jMinRelaxed (muTildeVec α β) s` for `s ≤ Real.log (M + 1)`.
- `certifiedPrivacyRatio`, `optimalCertifiedPrivacyRatio`, `certifiedPrivacyBudget`: general
  certified privacy ratio and upper bound $\overline{\varepsilon}(s)$ in `EReal`.
- `optimalPrivacyRatio_le_optimalCertifiedPrivacyRatio`, `one_le_optimalCertifiedPrivacyRatio`,
  `optimalPrivacyBudget_le_certifiedPrivacyBudget`, `certifiedPrivacyBudget_lt_top_imp`,
  `certifiedPrivacyBudget_antiOn`, `exists_max_certifiedPrivacyRatio_of_pos`: upper bound
  $\varepsilon^*(s) \le \overline{\varepsilon}(s)$, finiteness transfer, antitonicity in `s`,
  and pure-probe attainment when `jMinRelaxed > 0`.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Section 1 (`Theorem 1(ii)`, `main.tex:206-221`) and Section 3.3
  (`main.tex:570-620`): definition and monotonicity, upper-bound, finiteness, and attainment
  properties of $\overline{\varepsilon}(s)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace Papers.arxiv_2601_19126

/-! ### Weyl's Perturbation Inequality for `sortedEigvals` -/

section WeylAndSpectralContinuity

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    nlinarith [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma norm_toEuclideanLin_le_sum_norm {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    ‖C.toEuclideanLin x‖ ≤ (∑ p : Fin N, ∑ q : Fin N, ‖C p q‖) * ‖x‖ := by
  let y : EuclideanSpace ℂ (Fin N) := C.toEuclideanLin x
  have hy_norm : ‖y‖ ≤ ∑ p : Fin N, ‖y p‖ := by
    have hsq : ‖y‖ ^ 2 ≤ (∑ p : Fin N, ‖y p‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun p _ ↦ norm_nonneg _
    exact (abs_le_of_sq_le_sq' hsq (Finset.sum_nonneg fun p _ ↦ norm_nonneg _)).2
  have hrow (p : Fin N) : ‖y p‖ ≤ (∑ q : Fin N, ‖C p q‖) * ‖x‖ := by
    have hyp : y p = ∑ q : Fin N, C p q * x q := by
      have h := congrArg (fun z : EuclideanSpace ℂ (Fin N) ↦ z p) (Matrix.toLpLin_apply 2 2 C x)
      simp only [Matrix.mulVec_apply_eq_sum] at h
      exact h
    rw [hyp]
    calc ‖∑ q : Fin N, C p q * x q‖
        ≤ ∑ q : Fin N, ‖C p q * x q‖ := norm_sum_le _ _
      _ = ∑ q : Fin N, ‖C p q‖ * ‖x q‖ := by simp only [norm_mul]
      _ ≤ ∑ q : Fin N, ‖C p q‖ * ‖x‖ :=
          Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x q) (norm_nonneg _)
      _ = (∑ q : Fin N, ‖C p q‖) * ‖x‖ := by rw [Finset.sum_mul]
  calc ‖y‖ ≤ ∑ p : Fin N, ‖y p‖ := hy_norm
    _ ≤ ∑ p : Fin N, (∑ q : Fin N, ‖C p q‖) * ‖x‖ :=
        Finset.sum_le_sum fun p _ ↦ hrow p
    _ = (∑ p : Fin N, ∑ q : Fin N, ‖C p q‖) * ‖x‖ := by rw [Finset.sum_mul]

/-- **Weyl's perturbation inequality for `sortedEigvals`**: for Hermitian matrices
`A, B : Matrix (Fin N) (Fin N) ℂ`, each sorted eigenvalue differs by at most the entrywise `ℓ¹`
norm `∑ p, ∑ q, ‖A p q - B p q‖`. -/
theorem abs_sortedEigvals_sub_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin N) :
    |sortedEigvals A hA j - sortedEigvals B hB j| ≤ ∑ p : Fin N, ∑ q : Fin N, ‖A p q - B p q‖ := by
  let hTA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hTB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let k : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm j
  have hbound : ∀ x : EuclideanSpace ℂ (Fin N),
      ‖(A.toEuclideanLin - B.toEuclideanLin) x‖ ≤
        (∑ p : Fin N, ∑ q : Fin N, ‖A p q - B p q‖) * ‖x‖ := by
    intro x
    simpa only [map_sub, Matrix.sub_apply] using norm_toEuclideanLin_le_sum_norm (A - B) x
  simpa only [sortedEigvals_def, Matrix.IsHermitian.eigenvalues₀] using
    LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le hTA hTB finrank_euclideanSpace hbound k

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

private lemma continuous_sortedEigvals_of_continuous {X : Type*} [TopologicalSpace X] {N : ℕ}
    (f : X → Matrix (Fin N) (Fin N) ℂ) (hf_cont : Continuous f)
    (hf_herm : ∀ x, (f x).IsHermitian) :
    Continuous (fun x ↦ sortedEigvals (f x) (hf_herm x)) := by
  refine continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun x ↦ by simpa [Real.norm_eq_abs] using
      abs_sortedEigvals_sub_le (hf_herm x) (hf_herm x₀) j) ?_
  refine tendsto_sum_zero Finset.univ _ fun p ↦ tendsto_sum_zero Finset.univ _ fun q ↦ ?_
  have hentry : Continuous (fun x ↦ f x p q) :=
    (continuous_apply q).comp ((continuous_apply p).comp hf_cont)
  exact tendsto_iff_norm_sub_tendsto_zero.mp (hentry.tendsto x₀)

/-- Continuity of the ordered eigenvalues `φ_A ↦ sortedEigvals (ℰ_A†(|φ_A⟩⟨φ_A|))` on
subsystem `A`. -/
theorem continuous_sortedEigvals_inducedObsA {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N)) :
    Continuous (fun φA : Fin N → ℂ ↦
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA))
        (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1) :=
  continuous_sortedEigvals_of_continuous
    (fun φA ↦ CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA))
    (continuous_inducedObsA ℰA)
    (fun φA ↦ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)

/-- Continuity of the ordered eigenvalues `φ_B ↦ sortedEigvals (ℰ_B†(|φ_B⟩⟨φ_B|))` on
subsystem `B`. -/
theorem continuous_sortedEigvals_inducedObsB {N : ℕ}
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N)) :
    Continuous (fun φB : Fin N → ℂ ↦
      sortedEigvals (CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB))
        (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1) :=
  continuous_sortedEigvals_of_continuous
    (fun φB ↦ CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB))
    (continuous_inducedObsB ℰB)
    (fun φB ↦ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)

end WeylAndSpectralContinuity

/-! ### Continuity and Stability of `jMinRelaxed` -/

section RelaxedContinuity

private lemma nonempty_jMinRelaxed_set {M : ℕ} (μ : Fin (M + 1) → ℝ) {s : ℝ}
    (hs : s ≤ Real.log (M + 1)) :
    { x : ℝ | ∃ l : Fin (M + 1) → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧
      s ≤ shannonEntropyVec l ∧ x = ∑ j, μ j * l j }.Nonempty := by
  let u : Fin (M + 1) → ℝ := fun _ ↦ ((M + 1 : ℕ) : ℝ)⁻¹
  have hu0 : ∀ j, 0 ≤ u j := fun _ ↦ by positivity
  have hu1 : ∑ j : Fin (M + 1), u j = 1 := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))
  have hent : s ≤ shannonEntropyVec u := by
    rw [shannonEntropyVec_uniform (Nat.succ_pos M)]
    simpa [Nat.cast_succ] using hs
  exact ⟨∑ j : Fin (M + 1), μ j * u j, u, hu0, hu1, hent, rfl⟩

private lemma bddBelow_jMinRelaxed_set {M : ℕ} (μ : Fin (M + 1) → ℝ) (s : ℝ) :
    BddBelow { x : ℝ | ∃ l : Fin (M + 1) → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧
      s ≤ shannonEntropyVec l ∧ x = ∑ j, μ j * l j } := by
  refine ⟨∑ j : Fin (M + 1), (-|μ j|), ?_⟩
  rintro _ ⟨l, hl0, hl1, _, rfl⟩
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlj : l j ≤ 1 := by
    have h := Finset.single_le_sum (fun i _ ↦ hl0 i) (Finset.mem_univ j)
    linarith
  have habs : -|μ j| ≤ μ j := neg_abs_le _
  nlinarith [abs_nonneg (μ j), hl0 j]

/-- Entrywise `ℓ¹` Lipschitz bound for `μ ↦ jMinRelaxed μ s` when `s ≤ Real.log (M + 1)`. -/
theorem abs_jMinRelaxed_sub_le {M : ℕ} {s : ℝ} (hs : s ≤ Real.log (M + 1))
    (μ₁ μ₂ : Fin (M + 1) → ℝ) :
    |jMinRelaxed μ₁ s - jMinRelaxed μ₂ s| ≤ ∑ j : Fin (M + 1), |μ₁ j - μ₂ j| := by
  have hle (A B : Fin (M + 1) → ℝ) :
      jMinRelaxed B s - jMinRelaxed A s ≤ ∑ j : Fin (M + 1), |A j - B j| := by
    have hlb : jMinRelaxed B s - ∑ j : Fin (M + 1), |A j - B j| ≤ jMinRelaxed A s := by
      rw [jMinRelaxed_def A s]
      refine le_csInf (nonempty_jMinRelaxed_set A hs) ?_
      rintro _ ⟨l, hl0, hl1, hlent, rfl⟩
      have hjB : jMinRelaxed B s ≤ ∑ j : Fin (M + 1), B j * l j := by
        rw [jMinRelaxed_def B s]
        exact csInf_le (bddBelow_jMinRelaxed_set B s) ⟨l, hl0, hl1, hlent, rfl⟩
      have hdiff :
          ∑ j : Fin (M + 1), B j * l j - ∑ j : Fin (M + 1), A j * l j ≤
            ∑ j : Fin (M + 1), |A j - B j| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hlj : l j ≤ 1 := by
          have h := Finset.single_le_sum (fun i _ ↦ hl0 i) (Finset.mem_univ j)
          linarith
        calc B j * l j - A j * l j
            = (B j - A j) * l j := by ring
          _ ≤ |(B j - A j) * l j| := le_abs_self _
          _ = |A j - B j| * l j := by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg (hl0 j)]
          _ ≤ |A j - B j| := mul_le_of_le_one_right (abs_nonneg _) hlj
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith [hle μ₁ μ₂], by
    have h := hle μ₂ μ₁
    simp_rw [abs_sub_comm (μ₂ _) (μ₁ _)] at h
    linarith⟩

private lemma continuous_jMinRelaxed {M : ℕ} {s : ℝ} (hs : s ≤ Real.log (M + 1)) :
    Continuous (fun μ : Fin (M + 1) → ℝ ↦ jMinRelaxed μ s) := by
  refine continuous_iff_continuousAt.mpr fun μ₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun μ ↦ by simpa [Real.norm_eq_abs] using abs_jMinRelaxed_sub_le hs μ μ₀) ?_
  refine tendsto_sum_zero Finset.univ _ fun j ↦ ?_
  exact tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_apply j).tendsto μ₀)

/-- Continuity of `(φ_A, φ_B) ↦ jMinRelaxed (muTildeVec α β) s` for `s ≤ Real.log (M + 1)`. -/
theorem continuous_jMinRelaxed_inducedObsAB {M : ℕ}
    (ℰA ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs : s ≤ Real.log (M + 1)) :
    Continuous fun p : (Fin (M + 1) → ℂ) × (Fin (M + 1) → ℂ) ↦
      jMinRelaxed (muTildeVec
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA p.1)).1)
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB p.2)).1))
        s := by
  have hmu :
      Continuous fun p : (Fin (M + 1) → ℂ) × (Fin (M + 1) → ℂ) ↦
        muTildeVec
          (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA p.1)).1)
          (sortedEigvals _
            (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB p.2)).1) := by
    refine continuous_pi fun i ↦ ?_
    simp only [muTildeVec_def]
    have hA : Continuous fun p : (Fin (M + 1) → ℂ) × (Fin (M + 1) → ℂ) ↦
        sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA p.1)).1 i :=
      ((continuous_apply i).comp (continuous_sortedEigvals_inducedObsA ℰA)).comp continuous_fst
    have hB : Continuous fun p : (Fin (M + 1) → ℂ) × (Fin (M + 1) → ℂ) ↦
        sortedEigvals _
          (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB p.2)).1 (Fin.last M) :=
      ((continuous_apply (Fin.last M)).comp
        (continuous_sortedEigvals_inducedObsB ℰB)).comp continuous_snd
    exact hA.mul hB
  exact (continuous_jMinRelaxed hs).comp hmu

end RelaxedContinuity

/-! ### General Certified Privacy Budget `overline{ε}(s)` -/

section CertifiedPrivacyBudget

/-- Extended-real certified privacy ratio `J_max(K_φ, s) / J̃_min(μ̃_φ, s)` in `ℝ≥0∞` for
rank-one probe `(φ_A, φ_B)`. -/
@[expose] def certifiedPrivacyRatio {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (s : ℝ) (φA φB : Fin (M + 1) → ℂ) : ENNReal :=
  ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φA φB) s) /
    ENNReal.ofReal (jMinRelaxed (muTildeVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)) s)

theorem certifiedPrivacyRatio_def {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (s : ℝ) (φA φB : Fin (M + 1) → ℂ) :
    certifiedPrivacyRatio ℰA ℰB s φA φB =
      ENNReal.ofReal (jMax (inducedObsAB ℰA ℰB φA φB) s) /
        ENNReal.ofReal (jMinRelaxed (muTildeVec
          (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
          (sortedEigvals _
            (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1)) s) := rfl

/-- Optimal certified privacy ratio
`sup_{‖φ_A‖=1, ‖φ_B‖=1} J_max(K_φ, s) / J̃_min(μ̃_φ, s)` in `ℝ≥0∞`. -/
@[expose] def optimalCertifiedPrivacyRatio {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (s : ℝ) : ENNReal :=
  ⨆ (φA : {v : Fin (M + 1) → ℂ // IsUnitVec v})
    (φB : {v : Fin (M + 1) → ℂ // IsUnitVec v}),
    certifiedPrivacyRatio ℰA ℰB s φA.1 φB.1

theorem optimalCertifiedPrivacyRatio_def {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (s : ℝ) :
    optimalCertifiedPrivacyRatio ℰA ℰB s =
      ⨆ (φA : {v : Fin (M + 1) → ℂ // IsUnitVec v})
        (φB : {v : Fin (M + 1) → ℂ // IsUnitVec v}),
        certifiedPrivacyRatio ℰA ℰB s φA.1 φB.1 := rfl

/-- Certified privacy budget upper bound
`overline{ε}(s) = log (optimalCertifiedPrivacyRatio ℰA ℰB s)` in `EReal`, taking value `⊤`
(`+∞`) when the certified ratio diverges. -/
@[expose] def certifiedPrivacyBudget {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (s : ℝ) : EReal :=
  if optimalCertifiedPrivacyRatio ℰA ℰB s = ⊤ then ⊤
  else (Real.log (optimalCertifiedPrivacyRatio ℰA ℰB s).toReal : EReal)

theorem certifiedPrivacyBudget_def {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (s : ℝ) :
    certifiedPrivacyBudget ℰA ℰB s =
      if optimalCertifiedPrivacyRatio ℰA ℰB s = ⊤ then ⊤
      else (Real.log (optimalCertifiedPrivacyRatio ℰA ℰB s).toReal : EReal) := rfl

/-- Comparison between the exact optimal privacy ratio and the certified privacy ratio for
`s ≤ Real.log (M + 1)`. -/
theorem optimalPrivacyRatio_le_optimalCertifiedPrivacyRatio {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs : s ≤ Real.log (M + 1)) :
    optimalPrivacyRatio ℰA ℰB s ≤ optimalCertifiedPrivacyRatio ℰA ℰB s := by
  rw [optimalPrivacyRatio_def, optimalCertifiedPrivacyRatio_def]
  refine iSup₂_mono fun φA φB ↦ ?_
  rw [privacyRatio_def, certifiedPrivacyRatio_def]
  exact ENNReal.div_le_div le_rfl
    (ENNReal.ofReal_le_ofReal (jMin_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA.1 φB.1 hs))

/-- For `s ≤ Real.log (M + 1)`, the certified privacy ratio satisfies
`1 ≤ optimalCertifiedPrivacyRatio`. -/
theorem one_le_optimalCertifiedPrivacyRatio {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs : s ≤ Real.log (M + 1)) :
    1 ≤ optimalCertifiedPrivacyRatio ℰA ℰB s :=
  (one_le_optimalPrivacyRatio (Nat.succ_pos M) ℰA ℰB (by simpa [Nat.cast_succ] using hs)).trans
    (optimalPrivacyRatio_le_optimalCertifiedPrivacyRatio ℰA ℰB hs)

/-- **Certified upper bound (`main.tex:211-213, 597-602`)**: for `s ≤ Real.log (M + 1)`,
`optimalPrivacyBudget ℰA ℰB s ≤ certifiedPrivacyBudget ℰA ℰB s`. -/
theorem optimalPrivacyBudget_le_certifiedPrivacyBudget {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs : s ≤ Real.log (M + 1)) :
    optimalPrivacyBudget ℰA ℰB s ≤ certifiedPrivacyBudget ℰA ℰB s := by
  rw [optimalPrivacyBudget_def, certifiedPrivacyBudget_def]
  by_cases htop : optimalCertifiedPrivacyRatio ℰA ℰB s = ⊤
  · simp [htop]
  · have hratio := optimalPrivacyRatio_le_optimalCertifiedPrivacyRatio ℰA ℰB hs
    have htop_opt : optimalPrivacyRatio ℰA ℰB s ≠ ⊤ := ne_top_of_le_ne_top htop hratio
    simp only [htop, htop_opt, ↓reduceIte, EReal.coe_le_coe_iff]
    have hone : (1 : ENNReal) ≤ optimalPrivacyRatio ℰA ℰB s :=
      one_le_optimalPrivacyRatio (Nat.succ_pos M) ℰA ℰB (by simpa [Nat.cast_succ] using hs)
    have hpos : 0 < (optimalPrivacyRatio ℰA ℰB s).toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le hone).ne' htop_opt
    exact Real.log_le_log hpos (ENNReal.toReal_mono htop hratio)

/-- **Finiteness transfer (`main.tex:216-218, 613-618`)**: for `s ≤ Real.log (M + 1)`,
`certifiedPrivacyBudget ℰA ℰB s < ⊤` implies `optimalPrivacyBudget ℰA ℰB s < ⊤`. -/
theorem certifiedPrivacyBudget_lt_top_imp {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs : s ≤ Real.log (M + 1))
    (hlt : certifiedPrivacyBudget ℰA ℰB s < ⊤) :
    optimalPrivacyBudget ℰA ℰB s < ⊤ :=
  (optimalPrivacyBudget_le_certifiedPrivacyBudget ℰA ℰB hs).trans_lt hlt

/-- **Antitonicity of `certifiedPrivacyBudget` (`main.tex:209, 605`)**:
for `s₁ ≤ s₂ ≤ Real.log (M + 1)`, `certifiedPrivacyBudget ℰA ℰB s₂ ≤
  certifiedPrivacyBudget ℰA ℰB s₁`. -/
theorem certifiedPrivacyBudget_antiOn {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s₁ s₂ : ℝ} (hs12 : s₁ ≤ s₂) (hs2_hi : s₂ ≤ Real.log (M + 1)) :
    certifiedPrivacyBudget ℰA ℰB s₂ ≤ certifiedPrivacyBudget ℰA ℰB s₁ := by
  have hsub : entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂ ⊆
      entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₁ :=
    entangledPureSet_anti (Fin (M + 1)) (Fin (M + 1)) hs12
  have hne2 : (entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s₂).Nonempty :=
    nonempty_entangledPureSet_fin (Nat.succ_pos M) (by simpa [Nat.cast_succ] using hs2_hi)
  have hratio_le :
      optimalCertifiedPrivacyRatio ℰA ℰB s₂ ≤ optimalCertifiedPrivacyRatio ℰA ℰB s₁ := by
    rw [optimalCertifiedPrivacyRatio_def, optimalCertifiedPrivacyRatio_def]
    refine iSup₂_mono fun φA φB ↦ ?_
    have hjmax_le : jMax (inducedObsAB ℰA ℰB φA.1 φB.1) s₂ ≤
        jMax (inducedObsAB ℰA ℰB φA.1 φB.1) s₁ := by
      rw [jMax_def, jMax_def]
      exact csSup_le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB φA.2 φB.2 s₁)
        (hne2.image _) (Set.image_mono hsub)
    let μt : Fin (M + 1) → ℝ := muTildeVec
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA.1)).1)
      (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB.1)).1)
    have hjmin_ge : jMinRelaxed μt s₁ ≤ jMinRelaxed μt s₂ := by
      rw [jMinRelaxed_def, jMinRelaxed_def]
      refine csInf_le_csInf (bddBelow_jMinRelaxed_set μt s₁)
        (nonempty_jMinRelaxed_set μt hs2_hi) ?_
      rintro x ⟨l, hl0, hl1, hlent, rfl⟩
      exact ⟨l, hl0, hl1, hs12.trans hlent, rfl⟩
    rw [certifiedPrivacyRatio_def, certifiedPrivacyRatio_def]
    exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hjmax_le) (ENNReal.ofReal_le_ofReal hjmin_ge)
  rw [certifiedPrivacyBudget_def, certifiedPrivacyBudget_def]
  by_cases htop1 : optimalCertifiedPrivacyRatio ℰA ℰB s₁ = ⊤
  · simp [htop1]
  · have htop2 : optimalCertifiedPrivacyRatio ℰA ℰB s₂ ≠ ⊤ :=
      ne_top_of_le_ne_top htop1 hratio_le
    simp only [htop1, htop2, ↓reduceIte, EReal.coe_le_coe_iff]
    have hpos2 : 0 < (optimalCertifiedPrivacyRatio ℰA ℰB s₂).toReal :=
      ENNReal.toReal_pos
        (zero_lt_one.trans_le (one_le_optimalCertifiedPrivacyRatio ℰA ℰB hs2_hi)).ne' htop2
    exact Real.log_le_log hpos2 (ENNReal.toReal_mono htop1 hratio_le)

/-- Attainment of `optimalCertifiedPrivacyRatio` and `certifiedPrivacyBudget` on pure-state
probes `(φ_A, φ_B)` when `jMinRelaxed (muTildeVec α β) s > 0` across all unit probes. -/
theorem exists_max_certifiedPrivacyRatio_of_pos {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    {s : ℝ} (hs : s ≤ Real.log (M + 1))
    (hpos : ∀ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA → IsUnitVec φB →
      0 < jMinRelaxed (muTildeVec
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1))
        s) :
    ∃ (φA φB : Fin (M + 1) → ℂ), IsUnitVec φA ∧ IsUnitVec φB ∧
      optimalCertifiedPrivacyRatio ℰA ℰB s = certifiedPrivacyRatio ℰA ℰB s φA φB ∧
      certifiedPrivacyBudget ℰA ℰB s =
        (Real.log (jMax (inducedObsAB ℰA ℰB φA φB) s /
          jMinRelaxed (muTildeVec
            (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)).1)
            (sortedEigvals _
              (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)).1))
            s) : EReal) := by
  let S : Set ((Fin (M + 1) → ℂ) × (Fin (M + 1) → ℂ)) :=
    { v : Fin (M + 1) → ℂ | IsUnitVec v } ×ˢ { v : Fin (M + 1) → ℂ | IsUnitVec v }
  have hS_comp : IsCompact S := (isCompact_isUnitVec (M + 1)).prod (isCompact_isUnitVec (M + 1))
  let e₀ : Fin (M + 1) → ℂ := Pi.single 0 1
  have he₀ : IsUnitVec e₀ := isUnitVec_single 0
  have hS_ne : S.Nonempty := ⟨(e₀, e₀), ⟨he₀, he₀⟩⟩
  let f : (Fin (M + 1) → ℂ) × (Fin (M + 1) → ℂ) → ℝ := fun p ↦
    jMax (inducedObsAB ℰA ℰB p.1 p.2) s /
      jMinRelaxed (muTildeVec
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA p.1)).1)
        (sortedEigvals _ (CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB p.2)).1))
        s
  have hs' : s ≤ Real.log ((M + 1 : ℕ) : ℝ) := by simpa [Nat.cast_succ] using hs
  have hf_cont : ContinuousOn f S :=
    (continuous_jMax_inducedObsAB (Nat.succ_pos M) ℰA ℰB hs').continuousOn.div
      (continuous_jMinRelaxed_inducedObsAB ℰA ℰB hs).continuousOn
      (fun p hp ↦ (hpos p.1 p.2 hp.1 hp.2).ne')
  obtain ⟨⟨φA, φB⟩, ⟨hφA, hφB⟩, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont
  obtain ⟨ψ₀, hψ₀⟩ := nonempty_entangledPureSet_fin (Nat.succ_pos M) hs'
  have hjmax0 : 0 ≤ jMax (inducedObsAB ℰA ℰB φA φB) s :=
    (privacyEnergy_nonneg (inducedObsAB_nonneg ℰA ℰB φA φB) ψ₀).trans
      (le_csSup (jMax_inducedObsAB_bddAbove ℰA ℰB hφA hφB s) ⟨ψ₀, hψ₀, rfl⟩)
  have hpr {u w : Fin (M + 1) → ℂ} (hu : IsUnitVec u) (hw : IsUnitVec w) :
      certifiedPrivacyRatio ℰA ℰB s u w = ENNReal.ofReal (f (u, w)) := by
    rw [certifiedPrivacyRatio_def, ← ENNReal.ofReal_div_of_pos (hpos u w hu hw)]
  have hle : optimalCertifiedPrivacyRatio ℰA ℰB s ≤ certifiedPrivacyRatio ℰA ℰB s φA φB := by
    rw [optimalCertifiedPrivacyRatio_def]
    refine iSup₂_le fun u w ↦ ?_
    rw [hpr u.2 w.2, hpr hφA hφB]
    exact ENNReal.ofReal_le_ofReal (hmax ⟨u.2, w.2⟩)
  have hge : certifiedPrivacyRatio ℰA ℰB s φA φB ≤ optimalCertifiedPrivacyRatio ℰA ℰB s := by
    rw [optimalCertifiedPrivacyRatio_def]
    exact le_iSup₂ (f := fun (u : {v : Fin (M + 1) → ℂ // IsUnitVec v})
      (w : {v : Fin (M + 1) → ℂ // IsUnitVec v}) ↦ certifiedPrivacyRatio ℰA ℰB s u.1 w.1)
      ⟨φA, hφA⟩ ⟨φB, hφB⟩
  have hopt_eq : optimalCertifiedPrivacyRatio ℰA ℰB s = certifiedPrivacyRatio ℰA ℰB s φA φB :=
    le_antisymm hle hge
  have hpr_star : certifiedPrivacyRatio ℰA ℰB s φA φB = ENNReal.ofReal (f (φA, φB)) := hpr hφA hφB
  have hf_nonneg : 0 ≤ f (φA, φB) :=
    div_nonneg hjmax0 (hpos φA φB hφA hφB).le
  refine ⟨φA, φB, hφA, hφB, hopt_eq, ?_⟩
  simp [certifiedPrivacyBudget_def, hopt_eq, hpr_star, ENNReal.toReal_ofReal hf_nonneg, f]

end CertifiedPrivacyBudget

end Papers.arxiv_2601_19126
