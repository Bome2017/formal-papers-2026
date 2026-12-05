module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.Defs

import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Matrix.HermitianSignature.Basic
import TauCeti.Analysis.Matrix.HermitianSignature.Continuity
import TauCeti.Topology.Instances.Matrix

/-!
# Stratification of `W_I` and Möbius Homeomorphism `ψ_A : U_A ≃ₜ U_{-A}`

Formalization of the eigenvalue stratification `W_I = ⋃ k ≤ n, Z_k` and `U_I = Z_0` and the
bijectivity and continuity parts of Proposition `\ref{predmain}` (`ψ_A(X) = (X A + I)⁻¹ X`
mapping `W_A` onto `W_{-A}` and `U_A` homeomorphically onto `U_{-A}`) in Peter Šemrl's paper,
proved under standard Lean axioms.

## Main declarations

* `mem_eigCountBelowNegOne_iff`, `isOpen_eigCountBelowNegOne`,
  `eigCountBelowNegOne_zero_eq_openUpperMatrixRay`, `isConnected_eigCountBelowNegOne_zero`,
  `domainU_one_eq_eigCountBelowNegOne_zero`: openness of each `Z_k`, identification
  `Z_0 = (-I, ∞)`, connectedness of `Z_0`, and `U_I = Z_0`.
* `psiSymm_zero`, `psiSymm_mem_domainW_neg`, `psiSymm_neg_psiSymm`, `psiSymm_bijOn_domainW`,
  `continuous_psiSymm`, `psiSymm_mem_domainU_neg`, `psiSymmDomainU`, `coe_psiSymmDomainU`,
  `psiSymm_bijOn_domainU`, `psiSymmHomeomorphDomainU`, `psiSymmHomeomorphDomainU_apply`:
  bijectivity, continuity, and homeomorphism parts of Proposition `\ref{predmain}` for all
  `n : ℕ`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 1 (lines 107–111): `isOpen_eigCountBelowNegOne`,
  `eigCountBelowNegOne_zero_eq_openUpperMatrixRay`, `isConnected_eigCountBelowNegOne_zero`,
  `domainU_one_eq_eigCountBelowNegOne_zero`.
* Section 1 & Section 3, Proposition `\ref{predmain}` (lines 113–124, proof lines 848–876):
  `psiSymm_mem_domainW_neg`, `psiSymm_neg_psiSymm`, `psiSymm_bijOn_domainW`, `continuous_psiSymm`,
  `psiSymm_mem_domainU_neg`, `psiSymm_bijOn_domainU`, `psiSymmHomeomorphDomainU`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section Stratification

/-- Membership characterization for `eigCountBelowNegOne n k`. -/
@[simp, grind =]
theorem mem_eigCountBelowNegOne_iff {n k : ℕ} {X : SymmetricMatrix n} :
    X ∈ eigCountBelowNegOne n k ↔
      (∀ i : Fin n, (symm_isHermitian X).eigenvalues i ≠ -1) ∧
        Nat.card {i : Fin n // (symm_isHermitian X).eigenvalues i < -1} = k :=
  Iff.rfl

private lemma add_one_eq_conj_diagonal {n : ℕ} (X : SymmetricMatrix n) :
    (star (symm_isHermitian X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        ((X : Matrix (Fin n) (Fin n) ℝ) + 1) *
        ((star (symm_isHermitian X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ) =
      Matrix.diagonal (fun i : Fin n ↦ (symm_isHermitian X).eigenvalues i + 1) := by
  let hX := symm_isHermitian X
  let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
  have hspec := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal hX.eigenvalues := by
    ext i j; simp
  rw [hdiag] at hspec
  have hUtU : (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * U = 1 :=
    Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hUUt : U * (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hstar_conj : ((star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ) = U := by
    rw [← Matrix.star_eq_conjTranspose, star_star]
  change (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      ((X : Matrix (Fin n) (Fin n) ℝ) + 1) *
      ((star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ) =
    Matrix.diagonal (fun i : Fin n ↦ hX.eigenvalues i + 1)
  rw [hstar_conj]
  calc (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        ((X : Matrix (Fin n) (Fin n) ℝ) + 1) * U
    _ = (star hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (U * Matrix.diagonal hX.eigenvalues * (star hX.eigenvectorUnitary : Matrix _ _ ℝ) +
            U * (star hX.eigenvectorUnitary : Matrix _ _ ℝ)) * U := by
        rw [← hspec, hUUt]
    _ = ((star hX.eigenvectorUnitary : Matrix _ _ ℝ) * U) *
          (Matrix.diagonal hX.eigenvalues + 1) *
          ((star hX.eigenvectorUnitary : Matrix _ _ ℝ) * U) := by
        noncomm_ring
    _ = Matrix.diagonal hX.eigenvalues + 1 := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.diagonal (fun i : Fin n ↦ hX.eigenvalues i + 1) := by
        ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> ring

private lemma isUnit_det_star_eigenvectorUnitary {n : ℕ} (X : SymmetricMatrix n) :
    IsUnit (star (symm_isHermitian X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).det := by
  let U := (symm_isHermitian X).eigenvectorUnitary
  have hPP : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hPU : (U : Matrix (Fin n) (Fin n) ℝ) * (star U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    ⟨⟨(star U : Matrix (Fin n) (Fin n) ℝ), (U : Matrix (Fin n) (Fin n) ℝ), hPP, hPU⟩, rfl⟩

private lemma signature_add_one_of_mem_domainW_one {n : ℕ} {X : SymmetricMatrix n}
    (hX : X ∈ domainW (1 : SymmetricMatrix n)) :
    ((symm_isHermitian X).add Matrix.isHermitian_one).signature =
      (n : ℤ) - 2 * (Nat.card {i : Fin n // (symm_isHermitian X).eigenvalues i < -1} : ℤ) := by
  classical
  have hne := (mem_domainW_one_iff_eigenvalues_ne_neg_one X).mp hX
  let hM := symm_isHermitian X
  let P : Matrix (Fin n) (Fin n) ℝ := (star hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hP_unit : IsUnit P.det := isUnit_det_star_eigenvectorUnitary X
  have hcongr : P * ((X : Matrix (Fin n) (Fin n) ℝ) + 1) * Pᴴ =
      (Matrix.diagonal fun i : Fin n ↦ hM.eigenvalues i + 1).map ((↑) : ℝ → ℝ) := by
    simpa [P, hM] using add_one_eq_conj_diagonal X
  have hsig := Matrix.IsHermitian.signature_eq_of_congr_diagonal hP_unit
    ((symm_isHermitian X).add Matrix.isHermitian_one) hcongr
  rw [hsig]
  have hterm : ∀ i : Fin n,
      (if 0 < hM.eigenvalues i + 1 then (1 : ℤ)
        else if hM.eigenvalues i + 1 < 0 then -1 else 0) =
        1 - 2 * (if hM.eigenvalues i < -1 then (1 : ℤ) else 0) := fun i ↦ by
    rcases lt_trichotomy (hM.eigenvalues i) (-1) with hlt | heq | hgt
    · have h1 : ¬ 0 < hM.eigenvalues i + 1 := by linarith
      have h2 : hM.eigenvalues i + 1 < 0 := by linarith
      simp [hlt, h1, h2]
    · exact absurd heq (hne i)
    · have h1 : 0 < hM.eigenvalues i + 1 := by linarith
      have h2 : ¬ hM.eigenvalues i < -1 := by linarith
      simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Each stratum `Z_k = eigCountBelowNegOne n k` (`0 ≤ k ≤ n`) is open in `S_n`. -/
theorem isOpen_eigCountBelowNegOne (n k : ℕ) : IsOpen (eigCountBelowNegOne n k) := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  rw [mem_eigCountBelowNegOne_iff] at hX
  have hXW : X ∈ domainW (1 : SymmetricMatrix n) :=
    (mem_domainW_one_iff_eigenvalues_ne_neg_one X).mpr hX.1
  let B : SymmetricMatrix n → Matrix (Fin n) (Fin n) ℝ := fun Y ↦ (Y : Matrix _ _ ℝ) + 1
  have hB_herm : ∀ Y : SymmetricMatrix n, (B Y).IsHermitian := fun Y ↦
    (symm_isHermitian Y).add Matrix.isHermitian_one
  have hB_cont : Continuous B := continuous_subtype_val.add continuous_const
  have hB_det : IsUnit (B X).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    simpa [B, mem_domainW_iff] using hXW
  have hev_sig := Matrix.IsHermitian.eventually_signature_eq_of_continuousAt hB_herm
    hB_cont.continuousAt hB_det
  have hev_W : ∀ᶠ Y in nhds X, Y ∈ domainW (1 : SymmetricMatrix n) :=
    (isOpen_domainW 1).mem_nhds hXW
  filter_upwards [hev_sig, hev_W] with Y hsigY hYW
  rw [mem_eigCountBelowNegOne_iff]
  refine ⟨(mem_domainW_one_iff_eigenvalues_ne_neg_one Y).mp hYW, ?_⟩
  have hsigX_eq := signature_add_one_of_mem_domainW_one hXW
  have hsigY_eq := signature_add_one_of_mem_domainW_one hYW
  have heq : (n : ℤ) - 2 * (Nat.card {i : Fin n // (symm_isHermitian Y).eigenvalues i < -1} : ℤ) =
      (n : ℤ) - 2 * (Nat.card {i : Fin n // (symm_isHermitian X).eigenvalues i < -1} : ℤ) := by
    rw [← hsigY_eq, ← hsigX_eq]
    exact hsigY
  omega

/-- The top stratum `Z_0` coincides with the open upper matrix ray `(-I, ∞)`. -/
theorem eigCountBelowNegOne_zero_eq_openUpperMatrixRay (n : ℕ) :
    eigCountBelowNegOne n 0 = OpenUpperMatrixRay (-1 : SymmetricMatrix n) := by
  ext X
  rw [mem_eigCountBelowNegOne_iff, mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff,
    coe_neg_symm, coe_one_symm, sub_neg_eq_add]
  have hev_pos : ((X : Matrix (Fin n) (Fin n) ℝ) + 1).PosDef ↔
      ∀ i : Fin n, 0 < (symm_isHermitian X).eigenvalues i + 1 := by
    let U : Matrix (Fin n) (Fin n) ℝ := (symm_isHermitian X).eigenvectorUnitary
    let P : Matrix (Fin n) (Fin n) ℝ :=
      (star (symm_isHermitian X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hP_unit : IsUnit P.det := isUnit_det_star_eigenvectorUnitary X
    have hPU : P * U = 1 := Unitary.coe_star_mul_self (symm_isHermitian X).eigenvectorUnitary
    have hP_inj : Function.Injective (fun v : Fin n → ℝ ↦ v ᵥ* P) := by
      intro u v huv
      have h' := congr_arg (fun w : Fin n → ℝ ↦ w ᵥ* U) huv
      simpa [Matrix.vecMul_vecMul, hPU, Matrix.vecMul_one] using h'
    have hPinv_inj : Function.Injective (fun v : Fin n → ℝ ↦ v ᵥ* P⁻¹) := by
      intro u v huv
      have h' := congr_arg (fun w : Fin n → ℝ ↦ w ᵥ* P) huv
      simpa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hP_unit, Matrix.vecMul_one] using h'
    have hcongr := add_one_eq_conj_diagonal X
    constructor
    · intro hpd
      have hdiag_pd : (Matrix.diagonal fun i : Fin n ↦
          (symm_isHermitian X).eigenvalues i + 1).PosDef := by
        rw [← hcongr]
        exact hpd.mul_mul_conjTranspose_same hP_inj
      exact (Matrix.posDef_diagonal_iff).mp hdiag_pd
    · intro hall
      have hdiag_pd : (Matrix.diagonal fun i : Fin n ↦
          (symm_isHermitian X).eigenvalues i + 1).PosDef :=
        (Matrix.posDef_diagonal_iff).mpr hall
      have hU_pd : (P⁻¹ * (Matrix.diagonal fun i : Fin n ↦
          (symm_isHermitian X).eigenvalues i + 1) * (P⁻¹)ᴴ).PosDef :=
        hdiag_pd.mul_mul_conjTranspose_same hPinv_inj
      have hmat : P⁻¹ * (Matrix.diagonal fun i : Fin n ↦
          (symm_isHermitian X).eigenvalues i + 1) * (P⁻¹)ᴴ =
          (X : Matrix (Fin n) (Fin n) ℝ) + 1 := by
        rw [← hcongr]
        have h1 : P⁻¹ * (P * ((X : Matrix (Fin n) (Fin n) ℝ) + 1) * Pᴴ) * (P⁻¹)ᴴ =
            (P⁻¹ * P) * ((X : Matrix (Fin n) (Fin n) ℝ) + 1) * (Pᴴ * (P⁻¹)ᴴ) := by
          noncomm_ring
        rw [h1, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mul, ← Matrix.conjTranspose_mul,
          Matrix.nonsing_inv_mul _ hP_unit, Matrix.conjTranspose_one, Matrix.mul_one]
      rwa [← hmat]
  rw [hev_pos, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨hne, hnone⟩ i ↦ ?_, fun hall ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · have hnotlt : ¬ (symm_isHermitian X).eigenvalues i < -1 := fun hlt ↦ hnone.false ⟨i, hlt⟩
    have hgt : -1 < (symm_isHermitian X).eigenvalues i :=
      lt_of_le_of_ne (not_lt.mp hnotlt) (hne i).symm
    linarith
  · linarith [hall i]
  · exact ⟨fun ⟨i, hi⟩ ↦ by linarith [hall i]⟩

/-- The stratum `Z_0 = eigCountBelowNegOne n 0` is connected (and nonempty, containing `0`). -/
theorem isConnected_eigCountBelowNegOne_zero (n : ℕ) :
    IsConnected (eigCountBelowNegOne n 0) := by
  rw [eigCountBelowNegOne_zero_eq_openUpperMatrixRay]
  have h0 : (0 : SymmetricMatrix n) ∈ OpenUpperMatrixRay (-1 : SymmetricMatrix n) := by
    rw [mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff, coe_zero_symm, coe_neg_symm,
      coe_one_symm, zero_sub, neg_neg]
    exact Matrix.PosDef.one
  have hpath : IsPathConnected (OpenUpperMatrixRay (-1 : SymmetricMatrix n)) := by
    refine ⟨0, h0, fun {Y} hY ↦ ?_⟩
    refine ⟨⟨⟨fun t : unitInterval ↦ (t : ℝ) • Y,
        continuous_subtype_val.smul continuous_const⟩, by simp, one_smul ℝ Y⟩, fun t ↦ ?_⟩
    change ((t : ℝ) • Y) ∈ OpenUpperMatrixRay (-1 : SymmetricMatrix n)
    rw [mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff, coe_smul_symm, coe_neg_symm,
      coe_one_symm, sub_neg_eq_add]
    have hmat : (t : ℝ) • (Y : Matrix (Fin n) (Fin n) ℝ) + 1 =
        (1 - (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (t : ℝ) • ((Y : Matrix (Fin n) (Fin n) ℝ) + 1) := by
      ext i j; simp; ring
    rw [hmat]
    have hYpd : ((Y : Matrix (Fin n) (Fin n) ℝ) + 1).PosDef := by
      simpa [mem_openUpperMatrixRay_iff, strictlyLoewnerLT_iff, sub_neg_eq_add] using hY
    exact Matrix.PosDef.one_sub_smul_add_smul Matrix.PosDef.one hYpd t.2
  exact hpath.isConnected

/-- The Möbius domain `U_I = domainU 1` equals the top stratum `Z_0 = (-I, ∞)`. -/
theorem domainU_one_eq_eigCountBelowNegOne_zero (n : ℕ) :
    domainU (1 : SymmetricMatrix n) = eigCountBelowNegOne n 0 := by
  have h0_mem : (0 : SymmetricMatrix n) ∈ eigCountBelowNegOne n 0 := by
    rw [eigCountBelowNegOne_zero_eq_openUpperMatrixRay, mem_openUpperMatrixRay_iff,
      strictlyLoewnerLT_iff, coe_zero_symm, coe_neg_symm, coe_one_symm, zero_sub, neg_neg]
    exact Matrix.PosDef.one
  have hZ0_sub_W : eigCountBelowNegOne n 0 ⊆ domainW (1 : SymmetricMatrix n) := by
    rw [domainW_one_eq_iUnion]
    exact Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.succ_pos n))
  have hZ0_sub_U : eigCountBelowNegOne n 0 ⊆ domainU (1 : SymmetricMatrix n) := by
    rw [domainU_def]
    exact (isConnected_eigCountBelowNegOne_zero n).isPreconnected.subset_connectedComponentIn
      h0_mem hZ0_sub_W
  have hU_sub_Z0 : domainU (1 : SymmetricMatrix n) ⊆ eigCountBelowNegOne n 0 := by
    let rest : Set (SymmetricMatrix n) :=
      ⋃ k ∈ (Finset.range (n + 1)).erase 0, eigCountBelowNegOne n k
    have hrest_open : IsOpen rest :=
      isOpen_biUnion fun k _ ↦ isOpen_eigCountBelowNegOne n k
    have hU_sub_union : domainU (1 : SymmetricMatrix n) ⊆ eigCountBelowNegOne n 0 ∪ rest := by
      refine (domainU_subset_domainW (1 : SymmetricMatrix n)).trans ?_
      rw [domainW_one_eq_iUnion]
      intro X hX
      simp only [Set.mem_iUnion, Finset.mem_range] at hX
      obtain ⟨k, hk_lt, hkX⟩ := hX
      by_cases hk0 : k = 0
      · exact Or.inl (hk0 ▸ hkX)
      · refine Or.inr ?_
        simp only [rest, Set.mem_iUnion, Finset.mem_erase]
        exact ⟨k, ⟨hk0, Finset.mem_range.mpr hk_lt⟩, hkX⟩
    have hdisj : Disjoint (eigCountBelowNegOne n 0) rest := by
      rw [Set.disjoint_iff]
      rintro X ⟨hX0, hXr⟩
      simp only [rest, Set.mem_iUnion, Finset.mem_erase] at hXr
      obtain ⟨k, ⟨hk0, _⟩, hXk⟩ := hXr
      rw [mem_eigCountBelowNegOne_iff] at hX0 hXk
      exact hk0 (hXk.2.symm.trans hX0.2)
    have hpre := (isMatrixDomain_domainU (1 : SymmetricMatrix n)).isConnected.isPreconnected
    rcases hpre.subset_or_subset (isOpen_eigCountBelowNegOne n 0) hrest_open hdisj
        hU_sub_union with hsub | hsub
    · exact hsub
    · exfalso
      have h0_in_rest : (0 : SymmetricMatrix n) ∈ rest := hsub (zero_mem_domainU 1)
      exact hdisj.notMem_of_mem_left h0_mem h0_in_rest
  exact le_antisymm hU_sub_Z0 hZ0_sub_U

end Stratification

section PropositionPredmain

/-- `ψ_A(0) = 0`. -/
@[simp]
theorem psiSymm_zero {n : ℕ} (A : SymmetricMatrix n) :
    psiSymm A ⟨0, zero_mem_domainW A⟩ = 0 := by
  apply ext_symm
  simp [psiMat_def]

private lemma neg_mul_psiMat_add_one {n : ℕ} {A X : SymmetricMatrix n} (hX : X ∈ domainW A) :
    (-(A : Matrix (Fin n) (Fin n) ℝ)) * psiMat A X + 1 =
      ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
  let _ : Invertible ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1) :=
    (isUnit_mul_add_one_comm hX).invertible
  rw [psiMat_eq_mul_inv hX]
  calc (-(A : Matrix (Fin n) (Fin n) ℝ)) *
        ((X : Matrix (Fin n) (Fin n) ℝ) * ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹) + 1
    _ = (-((A : Matrix (Fin n) (Fin n) ℝ) * X)) * ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ +
          ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1) *
            ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
        rw [Matrix.mul_inv_of_invertible, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
    _ = (-((A : Matrix (Fin n) (Fin n) ℝ) * X) + ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)) *
          ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
        rw [← Matrix.add_mul]
    _ = ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
        rw [neg_add_cancel_left, Matrix.one_mul]

/-- Proposition `\ref{predmain}` (Item 1, range): `ψ_A(X) ∈ W_{-A}` for every `X ∈ W_A`. -/
theorem psiSymm_mem_domainW_neg {n : ℕ} (A : SymmetricMatrix n) {X : SymmetricMatrix n}
    (hX : X ∈ domainW A) :
    psiSymm A ⟨X, hX⟩ ∈ domainW (-A) := by
  rw [mem_domainW_iff, coe_psiSymm, coe_neg_symm]
  apply isUnit_mul_add_one_comm
  rw [neg_mul_psiMat_add_one hX]
  exact Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_mul_add_one_comm hX)

/-- Proposition `\ref{predmain}` (Item 1, inverse): `ψ_{-A}(ψ_A(X)) = X` for `X ∈ W_A`. -/
theorem psiSymm_neg_psiSymm {n : ℕ} (A : SymmetricMatrix n) {X : SymmetricMatrix n}
    (hX : X ∈ domainW A) :
    psiSymm (-A) ⟨psiSymm A ⟨X, hX⟩, psiSymm_mem_domainW_neg A hX⟩ = X := by
  apply ext_symm
  rw [coe_psiSymm, psiMat_eq_mul_inv (psiSymm_mem_domainW_neg A hX), coe_psiSymm, coe_neg_symm,
    neg_mul_psiMat_add_one hX]
  let _ : Invertible ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1) :=
    (isUnit_mul_add_one_comm hX).invertible
  rw [Matrix.inv_inv_of_invertible, psiMat_eq_mul_inv hX, Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.mul_one]

/-- Proposition `\ref{predmain}` (Item 1, bijection): `ψ_A` is a bijection from `W_A` onto
`W_{-A}`. -/
theorem psiSymm_bijOn_domainW {n : ℕ} (A : SymmetricMatrix n) :
    Set.BijOn (psiSymm A) Set.univ (domainW (-A)) := by
  refine ⟨fun X _ ↦ psiSymm_mem_domainW_neg A X.2, fun X _ Y _ hXY ↦ ?_, fun Y hY ↦ ?_⟩
  · apply Subtype.ext
    have h1 : (⟨psiSymm A X, psiSymm_mem_domainW_neg A X.2⟩ : domainW (-A)) =
        ⟨psiSymm A Y, psiSymm_mem_domainW_neg A Y.2⟩ := Subtype.ext hXY
    have h2 := congr_arg (psiSymm (-A)) h1
    simpa only [psiSymm_neg_psiSymm A X.2, psiSymm_neg_psiSymm A Y.2] using h2
  · have hmem : psiSymm (-A) ⟨Y, hY⟩ ∈ domainW A := by
      simpa only [neg_neg] using psiSymm_mem_domainW_neg (-A) hY
    refine ⟨⟨psiSymm (-A) ⟨Y, hY⟩, hmem⟩, Set.mem_univ _, ?_⟩
    apply ext_symm
    have hinv := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ))
      (psiSymm_neg_psiSymm (-A) hY)
    simp only [coe_psiSymm, psiMat_def, coe_neg_symm, neg_neg] at hinv ⊢
    exact hinv

/-- Proposition `\ref{predmain}` (Item 2): `ψ_A : W_A → S_n` is continuous. -/
theorem continuous_psiSymm {n : ℕ} (A : SymmetricMatrix n) : Continuous (psiSymm A) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  intro X
  have hcont_mul : ContinuousAt
      (fun Y : domainW A ↦ (Y.1 : Matrix (Fin n) (Fin n) ℝ) * A + 1) X :=
    (((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const).add
      continuous_const).continuousAt
  have hdet : ((X.1 : Matrix (Fin n) (Fin n) ℝ) * A + 1).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp ((mem_domainW_iff).mp X.2)).ne_zero
  have hinv := ContinuousAt.matrix_inv hcont_mul hdet
  have hcont_val : ContinuousAt (fun Y : domainW A ↦ (Y.1 : Matrix (Fin n) (Fin n) ℝ)) X :=
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hprod : ContinuousAt
      (fun Y : domainW A ↦ ((Y.1 : Matrix (Fin n) (Fin n) ℝ) * A + 1)⁻¹ * Y.1) X :=
    hinv.mul hcont_val
  simpa only [coe_psiSymm, psiMat_def] using hprod

/-- Proposition `\ref{predmain}` (Item 3, domain): `ψ_A(X) ∈ U_{-A}` for every `X ∈ U_A`. -/
theorem psiSymm_mem_domainU_neg {n : ℕ} (A : SymmetricMatrix n) {X : SymmetricMatrix n}
    (hX : X ∈ domainU A) :
    psiSymm A ⟨X, domainU_subset_domainW A hX⟩ ∈ domainU (-A) := by
  obtain ⟨γ, hγ⟩ := (isMatrixDomain_domainU A).isPathConnected.joinedIn 0 (zero_mem_domainU A) X hX
  let γW : unitInterval → domainW A := fun t ↦ ⟨γ t, domainU_subset_domainW A (hγ t)⟩
  have hγW_cont : Continuous γW := Continuous.subtype_mk γ.continuous _
  let η : unitInterval → SymmetricMatrix n := fun t ↦ psiSymm A (γW t)
  have hη_cont : Continuous η := (continuous_psiSymm A).comp hγW_cont
  have hη_sub : η '' Set.univ ⊆ domainW (-A) := by
    rintro _ ⟨t, -, rfl⟩
    exact psiSymm_mem_domainW_neg A (γW t).2
  have h0_mem : (0 : SymmetricMatrix n) ∈ η '' Set.univ := by
    refine ⟨0, Set.mem_univ _, ?_⟩
    have hγ0 : γW 0 = ⟨0, zero_mem_domainW A⟩ := Subtype.ext γ.source
    simp [η, hγ0]
  have hcomp : η '' Set.univ ⊆ connectedComponentIn (domainW (-A)) 0 :=
    (isPreconnected_univ.image η hη_cont.continuousOn).subset_connectedComponentIn h0_mem hη_sub
  rw [domainU_def]
  exact hcomp ⟨1, Set.mem_univ _, by
    have hγ1 : γW 1 = ⟨X, domainU_subset_domainW A hX⟩ := Subtype.ext γ.target
    simp [η, hγ1]⟩

/-- The Möbius map `ψ_A` restricted as a map `U_A → U_{-A}`. -/
@[expose] noncomputable def psiSymmDomainU {n : ℕ} (A : SymmetricMatrix n) (X : domainU A) :
    domainU (-A) :=
  ⟨psiSymm A ⟨X.1, domainU_subset_domainW A X.2⟩, psiSymm_mem_domainU_neg A X.2⟩

@[simp]
theorem coe_psiSymmDomainU {n : ℕ} (A : SymmetricMatrix n) (X : domainU A) :
    ((psiSymmDomainU A X : domainU (-A)) : SymmetricMatrix n) =
      psiSymm A ⟨X.1, domainU_subset_domainW A X.2⟩ :=
  rfl

/-- Proposition `\ref{predmain}` (Item 3, bijection on `U_A`): `ψ_A` is a bijection of `U_A`
onto `U_{-A}`. -/
theorem psiSymm_bijOn_domainU {n : ℕ} (A : SymmetricMatrix n) :
    Set.BijOn (psiSymm A) (Subtype.val ⁻¹' domainU A) (domainU (-A)) := by
  refine ⟨fun X hX ↦ psiSymm_mem_domainU_neg A hX, fun X _ Y _ hXY ↦ ?_, fun Y hY ↦ ?_⟩
  · exact (psiSymm_bijOn_domainW A).injOn (Set.mem_univ _) (Set.mem_univ _) hXY
  · have hmemU : psiSymm (-A) ⟨Y, domainU_subset_domainW (-A) hY⟩ ∈ domainU A := by
      simpa only [neg_neg] using psiSymm_mem_domainU_neg (-A) hY
    refine ⟨⟨psiSymm (-A) ⟨Y, domainU_subset_domainW (-A) hY⟩,
        domainU_subset_domainW A hmemU⟩, hmemU, ?_⟩
    apply ext_symm
    have hinv := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ))
      (psiSymm_neg_psiSymm (-A) (domainU_subset_domainW (-A) hY))
    simp only [coe_psiSymm, psiMat_def, coe_neg_symm, neg_neg] at hinv ⊢
    exact hinv

/-- Proposition `\ref{predmain}` (Item 3, homeomorphism): `ψ_A` is a homeomorphism `U_A ≃ₜ U_{-A}`
with inverse `ψ_{-A}`. -/
@[expose] noncomputable def psiSymmHomeomorphDomainU {n : ℕ} (A : SymmetricMatrix n) :
    domainU A ≃ₜ domainU (-A) where
  toFun := psiSymmDomainU A
  invFun Y :=
    ⟨psiSymm (-A) ⟨Y.1, domainU_subset_domainW (-A) Y.2⟩,
      by simpa only [neg_neg] using psiSymm_mem_domainU_neg (-A) Y.2⟩
  left_inv X := by
    apply Subtype.ext
    have h1 := psiSymm_neg_psiSymm A (domainU_subset_domainW A X.2)
    simpa only [coe_psiSymmDomainU] using h1
  right_inv Y := by
    apply Subtype.ext; apply ext_symm
    have hinv := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ))
      (psiSymm_neg_psiSymm (-A) (domainU_subset_domainW (-A) Y.2))
    simp only [coe_psiSymmDomainU, coe_psiSymm, psiMat_def, coe_neg_symm, neg_neg] at hinv ⊢
    exact hinv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_psiSymm A).comp (Continuous.subtype_mk continuous_subtype_val _)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_psiSymm (-A)).comp (Continuous.subtype_mk continuous_subtype_val _)

@[simp]
theorem psiSymmHomeomorphDomainU_apply {n : ℕ} (A : SymmetricMatrix n) (X : domainU A) :
    psiSymmHomeomorphDomainU A X = psiSymmDomainU A X :=
  rfl

end PropositionPredmain

end Papers.arxiv_2606_20126
