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

public import Papers.arxiv_2601_19126.RiemannianKKT

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Unitary Spectral Diagonalization and Gibbs Variational Bounds (Appendices D & E)

Formalization of the variational foundations for Theorems 4 and 5 in Appendices D and E of
`arXiv:2601.19126v2`:

1. **Unitary diagonalization and variational bounds**:
   `exists_unitary_diagonalize_sortedEigvals`, `sortedEigvals_mul_mul_conjTranspose`,
   `sortedEigvals_transpose`, `privacyEnergy_inducedObsAB_le_sum_mu`,
   `exists_entangledPureSet_privacyEnergy_eq_sum_mu`,
   `privacyEnergy_inducedObsAB_ge_jMinRelaxed`, and `jMin_inducedObsAB_ge_jMinRelaxed`.
2. **KL divergence and Gibbs phase-transition analysis**:
   `klDiv_nonneg`, `klDiv_pos_of_ne`, `gibbsEnergy_strictMono_of_ne`,
   `gibbsEntropy_strictAnti_of_ne`, `tendsto_gibbsEntropy_atTop`, and `exists_unique_gibbs_param`.

## Source correspondence

From `main.tex` (`arXiv:2601.19126v2`):
- Appendix D Step 2 (`\label{thm:max-product}` / `\label{app:thm:max-product}`,
  `main.tex:993-1125`):
  `privacyEnergy_inducedObsAB_le_sum_mu`, `exists_entangledPureSet_privacyEnergy_eq_sum_mu`,
  `gibbsEnergy_strictMono_of_ne`, `gibbsEntropy_strictAnti_of_ne`, `exists_unique_gibbs_param`.
- Appendix E (`\label{thm:min-product}` / `\label{app:thm:min-product}`, `main.tex:1127-1210`):
  `privacyEnergy_inducedObsAB_ge_jMinRelaxed`, `jMin_inducedObsAB_ge_jMinRelaxed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2601_19126

/-! ### Unitary Diagonalization and Variational Privacy Bounds -/

section SpectralVariational

lemma isHermitian_mul_mul_conjTranspose {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) :
    (U * K * Uᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]

lemma isHermitian_transpose {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) :
    Kᵀ.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact congr_fun (congr_fun hK.eq j) i

private lemma posSemidef_mul_mul_conjTranspose {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosSemidef) :
    (U * K * Uᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using hK.conjTranspose_mul_mul_same Uᴴ

lemma posSemidef_transpose {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosSemidef) :
    Kᵀ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_transpose hK.1) fun x ↦ ?_
  have h := hK.dotProduct_mulVec_nonneg (fun i ↦ star (x i))
  have heq : star x ⬝ᵥ Kᵀ.mulVec x =
      (star fun i ↦ star (x i)) ⬝ᵥ K.mulVec (fun i ↦ star (x i)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact h

lemma sortedEigvals_nonneg_of_posSemidef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ}
    (hK : K.PosSemidef) (j : Fin N) : 0 ≤ sortedEigvals K hK.1 j :=
  hK.eigenvalues₀_nonneg _

/-- Spectral theorem in sorted coordinates: every Hermitian `K : Matrix (Fin N) (Fin N) ℂ`
is unitarily diagonalizable to `Matrix.diagonal (sortedEigvals K hK)`. -/
theorem exists_unitary_diagonalize_sortedEigvals {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      U.1 * K * U.1ᴴ = Matrix.diagonal fun j : Fin N ↦ (sortedEigvals K hK j : ℂ) := by
  let U_mat : Matrix (Fin N) (Fin N) ℂ := fun j a ↦ star (hermEigvec hK j a)
  have hU_unit : U_mat ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    refine Matrix.mem_unitaryGroup_iff.mpr ?_
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_hermEigvec hK j k]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change U_mat j a * star (U_mat k a) = star (hermEigvec hK j a) * hermEigvec hK k a
    dsimp only [U_mat]
    rw [star_star]
  refine ⟨⟨U_mat, hU_unit⟩, ?_⟩
  ext j k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow (a : Fin N) :
      (U_mat * K) j a = (sortedEigvals K hK j : ℂ) * star (hermEigvec hK j a) := by
    have ha := congr_fun (mulVec_hermEigvec hK j) a
    have hmul : ∑ r : Fin N, K a r * hermEigvec hK j r =
        (sortedEigvals K hK j : ℂ) * hermEigvec hK j a := by
      simpa [Matrix.mulVec, dotProduct] using ha
    have hconj := congr_arg star hmul
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal] at hconj
    calc (U_mat * K) j a
        = ∑ r : Fin N, U_mat j r * K r a := by rw [Matrix.mul_apply]
      _ = ∑ r : Fin N, star (hermEigvec hK j r) * K r a := rfl
      _ = ∑ r : Fin N, star (hermEigvec hK j r) * star (K a r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hKentry : star (K a r) = K r a := congr_fun (congr_fun hK.eq r) a
            rw [hKentry]
      _ = (sortedEigvals K hK j : ℂ) * star (hermEigvec hK j a) := by
            simpa [mul_comm, Complex.star_def] using hconj
  calc ∑ a : Fin N, (U_mat * K) j a * U_matᴴ a k
      = (sortedEigvals K hK j : ℂ) *
          ∑ a : Fin N, star (hermEigvec hK j a) * hermEigvec hK k a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hrow a]
          change (sortedEigvals K hK j : ℂ) * star (hermEigvec hK j a) *
            star (star (hermEigvec hK k a)) = _
          rw [star_star, mul_assoc]
    _ = if j = k then (sortedEigvals K hK j : ℂ) else 0 := by
          rw [orthonormal_hermEigvec hK j k, mul_ite, mul_one, mul_zero]

/-- Unitary conjugation preserves `sortedEigvals`. -/
theorem sortedEigvals_mul_mul_conjTranspose {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    sortedEigvals (U.1 * K * U.1ᴴ) (isHermitian_mul_mul_conjTranspose U.1 hK) =
      sortedEigvals K hK := by
  have hu : U.1ᴴ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
  have hchar : (U.1 * K * U.1ᴴ).charpoly = K.charpoly := by
    have h1 := Matrix.charpoly_mul_comm (U.1 * K) U.1ᴴ
    rw [← Matrix.mul_assoc U.1ᴴ U.1 K, hu, Matrix.one_mul] at h1
    exact h1
  have heq1 := (isHermitian_mul_mul_conjTranspose U.1 hK).sort_roots_charpoly_eq_eigenvalues₀
  have heq2 := hK.sort_roots_charpoly_eq_eigenvalues₀
  rw [hchar] at heq1
  have hlist : List.ofFn (isHermitian_mul_mul_conjTranspose U.1 hK).eigenvalues₀ =
      List.ofFn hK.eigenvalues₀ := heq1.symm.trans heq2
  ext j
  have hj := congrArg (fun l : List ℝ ↦ l.getD j.1 0) hlist
  simp only [sortedEigvals_def]
  simpa using hj

/-- Matrix transpose preserves `sortedEigvals`. -/
theorem sortedEigvals_transpose {N : ℕ}
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.IsHermitian) :
    sortedEigvals Kᵀ (isHermitian_transpose hK) = sortedEigvals K hK := by
  have heq1 := (isHermitian_transpose hK).sort_roots_charpoly_eq_eigenvalues₀
  have heq2 := hK.sort_roots_charpoly_eq_eigenvalues₀
  rw [Matrix.charpoly_transpose] at heq1
  have hlist : List.ofFn (isHermitian_transpose hK).eigenvalues₀ =
      List.ofFn hK.eigenvalues₀ := heq1.symm.trans heq2
  ext j
  have hj := congrArg (fun l : List ℝ ↦ l.getD j.1 0) hlist
  simp only [sortedEigvals_def]
  simpa using hj

/-- **Appendix D Step 2 upper bound (`main.tex:1032-1036`)**: for any state
`ψ ∈ entangledPureSet (Fin N) (Fin N) s`, there exist nonincreasing Schmidt weights `lam`
with `s ≤ shannonEntropyVec lam` such that `privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψ ≤
∑ j, muVec α β j * lam j`. -/
theorem privacyEnergy_inducedObsAB_le_sum_mu {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (φA φB : Fin N → ℂ) {s : ℝ} {ψ : Fin N × Fin N → ℂ}
    (hψ : ψ ∈ entangledPureSet (Fin N) (Fin N) s) :
    let KA : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
    let KB : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
    have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
    have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
    ∃ lam : Fin N → ℝ, (∀ j, 0 ≤ lam j) ∧ Antitone lam ∧ ∑ j, lam j = 1 ∧
      s ≤ shannonEntropyVec lam ∧
      privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψ ≤
        ∑ j : Fin N, muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) j * lam j := by
  intro KA KB hKA hKB
  obtain ⟨lam, UA, UB, hlam0, hlam_anti, hlam1, hent, hψ_eq⟩ :=
    exists_schmidt_parametrization hψ.1
  refine ⟨lam, hlam0, hlam_anti, hlam1, ?_, ?_⟩
  · rw [hent]; exact hψ.2
  · rw [hψ_eq, privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA φB UA UB]
    let S : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun j ↦ (Real.sqrt (lam j) : ℂ)
    let KA' : Matrix (Fin N) (Fin N) ℂ := UA.1 * KA * UA.1ᴴ
    let KB' : Matrix (Fin N) (Fin N) ℂ := (UB.1 * KB * UB.1ᴴ)ᵀ
    have hKA' : KA'.PosSemidef := posSemidef_mul_mul_conjTranspose UA.1 hKA
    have hKB' : KB'.PosSemidef :=
      posSemidef_transpose (posSemidef_mul_mul_conjTranspose UB.1 hKB)
    have hSh : Sᴴ = S := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [S, Complex.conj_ofReal]
      · simp [S, hij, Ne.symm hij]
    have hX : (S * KA' * S).PosSemidef := by
      simpa only [hSh] using hKA'.conjTranspose_mul_mul_same S
    have hvn := re_trace_mul_le_sum_sortedEigvals hX hKB'
    have heigA : sortedEigvals KA' hKA'.1 = sortedEigvals KA hKA.1 :=
      sortedEigvals_mul_mul_conjTranspose hKA.1 UA
    have heigB : sortedEigvals KB' hKB'.1 = sortedEigvals KB hKB.1 :=
      (sortedEigvals_transpose (isHermitian_mul_mul_conjTranspose UB.1 hKB.1)).trans
        (sortedEigvals_mul_mul_conjTranspose hKB.1 UB)
    have hmaj :
        ∑ j : Fin N, sortedEigvals (S * KA' * S) hX.1 j * sortedEigvals KB' hKB'.1 j ≤
          ∑ j : Fin N, muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) j * lam j := by
      have hβ_anti : Antitone (sortedEigvals KB' hKB'.1) := sortedEigvals_antitone hKB'.1
      have hβ_nonneg : ∀ j : Fin N, 0 ≤ sortedEigvals KB' hKB'.1 j :=
        sortedEigvals_nonneg_of_posSemidef hKB'
      have hpart : ∀ m : Fin N,
          ∑ j ∈ Finset.univ.filter (· ≤ m), sortedEigvals (S * KA' * S) hX.1 j ≤
            ∑ j ∈ Finset.univ.filter (· ≤ m), sortedEigvals KA' hKA'.1 j * lam j := by
        intro m
        have hm : m.1 + 1 ≤ N := m.2
        have hsm := sum_sortedEigvals_sandwich_le hKA' hlam0 hlam_anti hm
        let proj : Fin N → Fin (m.1 + 1) :=
          fun j ↦ ⟨j.1 % (m.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
        have hrew : ∀ f : Fin N → ℝ,
            ∑ j ∈ Finset.univ.filter (· ≤ m), f j =
              ∑ i : Fin (m.1 + 1), f (Fin.castLE hm i) := by
          intro f
          refine Finset.sum_nbij (s := Finset.univ.filter (· ≤ m)) (t := Finset.univ) proj
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro a ha b hb hab
            have ha' : a.1 < m.1 + 1 := Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2
            have hb' : b.1 < m.1 + 1 := Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2
            have hmod := congrArg Fin.val hab
            dsimp only [proj] at hmod
            rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
            exact Fin.ext hmod
          · intro i _
            refine ⟨Fin.castLE hm i,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ i.2⟩, ?_⟩
            apply Fin.ext
            dsimp only [proj, Fin.castLE]
            exact Nat.mod_eq_of_lt i.2
          · intro a ha
            congr 1
            apply Fin.ext
            dsimp only [Fin.castLE, proj]
            exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)).symm
        rw [hrew (sortedEigvals (S * KA' * S) hX.1),
          hrew (fun j ↦ sortedEigvals KA' hKA'.1 j * lam j)]
        exact hsm
      have hle := sum_mul_le_of_partial_sum_le hβ_anti hβ_nonneg hpart
      simp_rw [mul_comm (sortedEigvals KB' hKB'.1 _)] at hle
      refine hle.trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heigA, heigB, muVec_def]
      ring
    exact hvn.trans hmaj

/-- **Attainment of simplex upper bound (`main.tex:1037-1047`)**: for any nonincreasing probability
vector `lam` with `s ≤ shannonEntropyVec lam`, choosing unitaries diagonalizing `K_A` and `K_B`
produces `ψ ∈ entangledPureSet (Fin N) (Fin N) s` achieving `∑ j, muVec α β j * lam j`. -/
theorem exists_entangledPureSet_privacyEnergy_eq_sum_mu {N : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (ℰB : QuantumInformation.QuantumChannel (Fin N) (Fin N))
    (φA φB : Fin N → ℂ) {s : ℝ} {lam : Fin N → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1)
    (hent : s ≤ shannonEntropyVec lam) :
    let KA : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
    let KB : Matrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
    have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
    have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
    ∃ ψ ∈ entangledPureSet (Fin N) (Fin N) s,
      privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψ =
        ∑ j : Fin N, muVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) j * lam j := by
  intro KA KB hKA hKB
  obtain ⟨UA, hUA⟩ := exists_unitary_diagonalize_sortedEigvals hKA.1
  obtain ⟨UB, hUB⟩ := exists_unitary_diagonalize_sortedEigvals hKB.1
  refine ⟨schmidtVec lam UA UB, ⟨isUnitVec_schmidtVec hlam0 hlam1 UA UB, ?_⟩, ?_⟩
  · rw [entanglementEntropy_schmidtVec hlam0 UA UB]; exact hent
  · rw [privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA φB UA UB,
      hUA, hUB, Matrix.diagonal_transpose]
    simpa [schmidtEnergyObj_def, rotatedObs_def, sqrtDiag_def, muVec_def] using
      schmidtEnergyObj_diagonal_eye (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1) lam hlam0

/-- **Appendix E relaxed lower bound (`main.tex:1145-1173`)**: for every
`ψ ∈ entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s`,
`jMinRelaxed (muTildeVec α β) s ≤ privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψ`. -/
theorem privacyEnergy_inducedObsAB_ge_jMinRelaxed {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (φA φB : Fin (M + 1) → ℂ) {s : ℝ} {ψ : Fin (M + 1) × Fin (M + 1) → ℂ}
    (hψ : ψ ∈ entangledPureSet (Fin (M + 1)) (Fin (M + 1)) s) :
    let KA : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
      CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
    let KB : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
      CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
    have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
    have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
    jMinRelaxed (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) s ≤
      privacyEnergy (inducedObsAB ℰA ℰB φA φB) ψ := by
  intro KA KB hKA hKB
  obtain ⟨lam, UA, UB, hlam0, hlam_anti, hlam1, hent, hψ_eq⟩ :=
    exists_schmidt_parametrization hψ.1
  let α : Fin (M + 1) → ℝ := sortedEigvals KA hKA.1
  let β : Fin (M + 1) → ℝ := sortedEigvals KB hKB.1
  let lamRev : Fin (M + 1) → ℝ := fun j ↦ lam (Fin.rev j)
  have hlamRev0 : ∀ j, 0 ≤ lamRev j := fun j ↦ hlam0 _
  have hlamRev1 : ∑ j : Fin (M + 1), lamRev j = 1 :=
    (Equiv.sum_comp Fin.revPerm lam).trans hlam1
  have hlamRev_ent : s ≤ shannonEntropyVec lamRev := by
    have heq : shannonEntropyVec lamRev = shannonEntropyVec lam := by
      simp only [shannonEntropyVec_def, lamRev]
      exact Equiv.sum_comp Fin.revPerm (fun j ↦ Real.negMulLog (lam j))
    rw [heq, hent]; exact hψ.2
  have hmem :
      ∑ j : Fin (M + 1), muTildeVec α β j * lamRev j ∈
        { x : ℝ | ∃ l : Fin (M + 1) → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧
          s ≤ shannonEntropyVec l ∧ x = ∑ j, muTildeVec α β j * l j } :=
    ⟨lamRev, hlamRev0, hlamRev1, hlamRev_ent, rfl⟩
  have hbdd :
      BddBelow { x : ℝ | ∃ l : Fin (M + 1) → ℝ, (∀ j, 0 ≤ l j) ∧ ∑ j, l j = 1 ∧
        s ≤ shannonEntropyVec l ∧ x = ∑ j, muTildeVec α β j * l j } := by
    refine ⟨∑ j : Fin (M + 1), (-|muTildeVec α β j|), ?_⟩
    rintro _ ⟨l, hl0, hl1, _, rfl⟩
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlj : l j ≤ 1 := by
      have h := Finset.single_le_sum (fun i _ ↦ hl0 i) (Finset.mem_univ j)
      linarith
    have habs : -|muTildeVec α β j| ≤ muTildeVec α β j := neg_abs_le _
    nlinarith [abs_nonneg (muTildeVec α β j), hl0 j]
  have hcsInf : jMinRelaxed (muTildeVec α β) s ≤ ∑ j : Fin (M + 1), muTildeVec α β j * lamRev j :=
    csInf_le hbdd hmem
  refine hcsInf.trans ?_
  rw [hψ_eq, privacyEnergy_inducedObsAB_schmidtVec ℰA ℰB φA φB UA UB]
  let S : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    Matrix.diagonal fun j ↦ (Real.sqrt (lam j) : ℂ)
  let KA' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := UA.1 * KA * UA.1ᴴ
  let KB' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := (UB.1 * KB * UB.1ᴴ)ᵀ
  have hKA' : KA'.PosSemidef := posSemidef_mul_mul_conjTranspose UA.1 hKA
  have hKB' : KB'.PosSemidef :=
    posSemidef_transpose (posSemidef_mul_mul_conjTranspose UB.1 hKB)
  have hSh : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S, Complex.conj_ofReal]
    · simp [S, hij, Ne.symm hij]
  have hX : (S * KA' * S).PosSemidef := by
    simpa only [hSh] using hKA'.conjTranspose_mul_mul_same S
  have heigB : sortedEigvals KB' hKB'.1 = β :=
    (sortedEigvals_transpose (isHermitian_mul_mul_conjTranspose UB.1 hKB.1)).trans
      (sortedEigvals_mul_mul_conjTranspose hKB.1 UB)
  have hvn := sum_sortedEigvals_rev_le_re_trace_mul hX hKB'
  rw [heigB] at hvn
  have hβ_last_nonneg : 0 ≤ β (Fin.last M) := sortedEigvals_nonneg_of_posSemidef hKB _
  have hβ_min :
      β (Fin.last M) * ∑ j : Fin (M + 1), sortedEigvals (S * KA' * S) hX.1 j ≤
        ∑ j : Fin (M + 1), sortedEigvals (S * KA' * S) hX.1 j * β (Fin.rev j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sortedEigvals_antitone hKB.1 (Fin.le_last _))
      (sortedEigvals_nonneg_of_posSemidef hX _)
  let Lam : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ := Matrix.diagonal fun j ↦ (lam j : ℂ)
  have hLam_psd : Lam.PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ Complex.zero_le_real.mpr (hlam0 j)
  have hS_sq : S * S = Lam := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S, Lam, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 i)]
    · simp [S, Lam, hij]
  have htrX :
      ∑ j : Fin (M + 1), sortedEigvals (S * KA' * S) hX.1 j = (KA' * Lam).trace.re := by
    have htr1 : (S * KA' * S).trace.re = (KA' * Lam).trace.re := by
      have hc : (S * KA' * S).trace = (KA' * Lam).trace := by
        calc (S * KA' * S).trace
            = ((S * KA') * S).trace := by simp only [Matrix.mul_assoc]
          _ = (S * (S * KA')).trace := Matrix.trace_mul_comm (S * KA') S
          _ = ((S * S) * KA').trace := by simp only [Matrix.mul_assoc]
          _ = (Lam * KA').trace := by rw [hS_sq]
          _ = (KA' * Lam).trace := Matrix.trace_mul_comm Lam KA'
      rw [hc]
    rw [← htr1, hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    have hlist :
        List.ofFn (sortedEigvals (S * KA' * S) hX.1) = List.ofFn hX.1.eigenvalues₀ := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp [sortedEigvals_def]
    have hsum1 :
        ∑ j : Fin (M + 1), sortedEigvals (S * KA' * S) hX.1 j =
          ∑ i : Fin (Fintype.card (Fin (M + 1))), hX.1.eigenvalues₀ i := by
      rw [← List.sum_ofFn, hlist, List.sum_ofFn]
    have hsum2 :
        ∑ i : Fin (Fintype.card (Fin (M + 1))), hX.1.eigenvalues₀ i =
          ∑ i : Fin (M + 1), ((hX.1.eigenvalues i : ℝ) : ℂ).re := by
      simp only [Matrix.IsHermitian.eigenvalues, Complex.ofReal_re]
      exact (Equiv.sum_comp _ hX.1.eigenvalues₀).symm
    exact hsum1.trans hsum2
  have hvn2 := sum_sortedEigvals_rev_le_re_trace_mul hKA' hLam_psd
  rw [sortedEigvals_mul_mul_conjTranspose hKA.1 UA,
    sortedEigvals_diagonal_of_antitone hlam_anti] at hvn2
  have hsum_mu :
      ∑ j : Fin (M + 1), muTildeVec α β j * lamRev j =
        β (Fin.last M) * ∑ j : Fin (M + 1), α j * lam (Fin.rev j) := by
    simp only [muTildeVec_def, lamRev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_mu]
  calc β (Fin.last M) * ∑ j : Fin (M + 1), α j * lam (Fin.rev j)
      ≤ β (Fin.last M) * (KA' * Lam).trace.re :=
        mul_le_mul_of_nonneg_left hvn2 hβ_last_nonneg
    _ = β (Fin.last M) * ∑ j : Fin (M + 1), sortedEigvals (S * KA' * S) hX.1 j := by
        rw [htrX]
    _ ≤ ∑ j : Fin (M + 1), sortedEigvals (S * KA' * S) hX.1 j * β (Fin.rev j) := hβ_min
    _ ≤ (S * KA' * S * KB').trace.re := hvn

/-- **Appendix E lower bound on `jMin`**: for `s ≤ Real.log (M + 1)`,
`jMinRelaxed (muTildeVec α β) s ≤ jMin (inducedObsAB ℰA ℰB φA φB) s`. -/
theorem jMin_inducedObsAB_ge_jMinRelaxed {M : ℕ}
    (ℰA : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (ℰB : QuantumInformation.QuantumChannel (Fin (M + 1)) (Fin (M + 1)))
    (φA φB : Fin (M + 1) → ℂ) {s : ℝ} (hs : s ≤ Real.log (M + 1)) :
    let KA : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
      CStarMatrix.ofMatrix.symm (inducedObsA ℰA φA)
    let KB : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
      CStarMatrix.ofMatrix.symm (inducedObsB ℰB φB)
    have hKA : KA.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsA_nonneg ℰA φA)
    have hKB : KB.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (inducedObsB_nonneg ℰB φB)
    jMinRelaxed (muTildeVec (sortedEigvals KA hKA.1) (sortedEigvals KB hKB.1)) s ≤
      jMin (inducedObsAB ℰA ℰB φA φB) s := by
  intro KA KB hKA hKB
  have hs' : s ≤ Real.log ((M + 1 : ℕ) : ℝ) := by simpa using hs
  rw [jMin_def]
  refine le_csInf ((nonempty_entangledPureSet_fin (Nat.succ_pos M) hs').image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact privacyEnergy_inducedObsAB_ge_jMinRelaxed ℰA ℰB φA φB hψ

end SpectralVariational

/-! ### KL Divergence and Gibbs Variational Phase Transitions -/

section GibbsVariational

private lemma klTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ (if x = 0 then 0 else x * Real.log (x / y)) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · simp only [hxpos.ne', ite_false]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    rw [Real.log_div hy.ne' hxpos.ne'] at hlog
    have hmul : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) :=
      mul_le_mul_of_nonneg_left hlog hxpos.le
    have hdiv : x * (y / x - 1) = y - x := by field_simp [hxpos.ne']
    rw [hdiv] at hmul
    rw [Real.log_div hxpos.ne' hy.ne']
    linarith

private lemma klTerm_pos_of_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < (if x = 0 then 0 else x * Real.log (x / y)) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp only [zero_sub, ↓reduceIte, Left.neg_neg_iff]
    exact hy
  · simp only [hxpos.ne', ite_false]
    have hdiv_ne : y / x ≠ 1 := by
      intro h1; exact hne ((div_eq_one_iff_eq hxpos.ne').mp h1).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hy hxpos) hdiv_ne
    rw [Real.log_div hy.ne' hxpos.ne'] at hlog
    have hmul : x * (Real.log y - Real.log x) < x * (y / x - 1) :=
      mul_lt_mul_of_pos_left hlog hxpos
    have hdiv : x * (y / x - 1) = y - x := by field_simp [hxpos.ne']
    rw [hdiv] at hmul
    rw [Real.log_div hxpos.ne' hy.ne']
    linarith

/-- Nonnegativity of Kullback-Leibler divergence `D_KL(p ‖ q) ≥ 0`. -/
theorem klDiv_nonneg {M : ℕ} {p q : Fin (M + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hq0 : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1) :
    0 ≤ ∑ j : Fin (M + 1), (if p j = 0 then 0 else p j * Real.log (p j / q j)) := by
  have hsum0 : ∑ j : Fin (M + 1), (p j - q j) = 0 := by
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
  calc (0 : ℝ) = ∑ j : Fin (M + 1), (p j - q j) := hsum0.symm
    _ ≤ ∑ j : Fin (M + 1), (if p j = 0 then 0 else p j * Real.log (p j / q j)) :=
        Finset.sum_le_sum fun j _ ↦ klTerm_nonneg (hp0 j) (hq0 j)

/-- Strict positivity of Kullback-Leibler divergence `D_KL(p ‖ q) > 0` when `p ≠ q`. -/
theorem klDiv_pos_of_ne {M : ℕ} {p q : Fin (M + 1) → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hq0 : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1) (hne : p ≠ q) :
    0 < ∑ j : Fin (M + 1), (if p j = 0 then 0 else p j * Real.log (p j / q j)) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, p j₀ ≠ q j₀ := Function.ne_iff.mp hne
  have hsum0 : ∑ j : Fin (M + 1), (p j - q j) = 0 := by
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
  calc (0 : ℝ) = ∑ j : Fin (M + 1), (p j - q j) := hsum0.symm
    _ < ∑ j : Fin (M + 1), (if p j = 0 then 0 else p j * Real.log (p j / q j)) :=
        Finset.sum_lt_sum (fun j _ ↦ klTerm_nonneg (hp0 j) (hq0 j))
          ⟨j₀, Finset.mem_univ j₀, klTerm_pos_of_ne (hp0 j₀) (hq0 j₀) hj₀⟩

private lemma klDiv_gibbs_eq {M : ℕ} (μ : Fin (M + 1) → ℝ) (γ₁ γ₂ : ℝ) :
    ∑ j : Fin (M + 1),
      (if gibbsWeight μ γ₁ j = 0 then 0 else
        gibbsWeight μ γ₁ j * Real.log (gibbsWeight μ γ₁ j / gibbsWeight μ γ₂ j)) =
      (gibbsEntropy μ γ₂ - gibbsEntropy μ γ₁) +
        γ₂ * (gibbsEnergy μ γ₂ - gibbsEnergy μ γ₁) := by
  have hterm (j : Fin (M + 1)) :
      (if gibbsWeight μ γ₁ j = 0 then 0 else
        gibbsWeight μ γ₁ j * Real.log (gibbsWeight μ γ₁ j / gibbsWeight μ γ₂ j)) =
      gibbsWeight μ γ₁ j * ((γ₁ - γ₂) * μ j -
        (Real.log (gibbsZ μ γ₁) - Real.log (gibbsZ μ γ₂))) := by
    simp only [(gibbsWeight_pos μ γ₁ j).ne', ite_false]
    rw [Real.log_div (gibbsWeight_pos μ γ₁ j).ne' (gibbsWeight_pos μ γ₂ j).ne']
    have hl1 : Real.log (gibbsWeight μ γ₁ j) = γ₁ * μ j - Real.log (gibbsZ μ γ₁) := by
      rw [gibbsWeight_def, Real.log_div (Real.exp_pos _).ne' (gibbsZ_pos μ γ₁).ne', Real.log_exp]
    have hl2 : Real.log (gibbsWeight μ γ₂ j) = γ₂ * μ j - Real.log (gibbsZ μ γ₂) := by
      rw [gibbsWeight_def, Real.log_div (Real.exp_pos _).ne' (gibbsZ_pos μ γ₂).ne', Real.log_exp]
    rw [hl1, hl2]
    ring
  simp_rw [hterm]
  have hsum :
      ∑ j : Fin (M + 1), gibbsWeight μ γ₁ j *
        ((γ₁ - γ₂) * μ j - (Real.log (gibbsZ μ γ₁) - Real.log (gibbsZ μ γ₂))) =
      (γ₁ - γ₂) * gibbsEnergy μ γ₁ - (Real.log (gibbsZ μ γ₁) - Real.log (gibbsZ μ γ₂)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gibbsWeight, one_mul,
      gibbsEnergy_def]
    refine congrArg (· - _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, gibbsEntropy_eq_log_sub_mul μ γ₁, gibbsEntropy_eq_log_sub_mul μ γ₂]
  ring

private lemma gibbsWeight_ne_of_ne {M : ℕ} {μ : Fin (M + 1) → ℝ}
    (hμ : ∃ j k : Fin (M + 1), μ j ≠ μ k) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≠ γ₂) :
    gibbsWeight μ γ₁ ≠ gibbsWeight μ γ₂ := by
  intro heq
  obtain ⟨j, k, hjk⟩ := hμ
  have hj := congr_fun heq j
  have hk := congr_fun heq k
  simp only [gibbsWeight_def, div_eq_div_iff (gibbsZ_pos μ γ₁).ne' (gibbsZ_pos μ γ₂).ne'] at hj hk
  have h1 : (Real.exp (γ₁ * μ j) * Real.exp (γ₂ * μ k)) * (gibbsZ μ γ₁ * gibbsZ μ γ₂) =
      (Real.exp (γ₂ * μ j) * Real.exp (γ₁ * μ k)) * (gibbsZ μ γ₁ * gibbsZ μ γ₂) := by
    calc (Real.exp (γ₁ * μ j) * Real.exp (γ₂ * μ k)) * (gibbsZ μ γ₁ * gibbsZ μ γ₂)
        = (Real.exp (γ₁ * μ j) * gibbsZ μ γ₂) * (Real.exp (γ₂ * μ k) * gibbsZ μ γ₁) := by ring
      _ = (Real.exp (γ₂ * μ j) * gibbsZ μ γ₁) * (Real.exp (γ₁ * μ k) * gibbsZ μ γ₂) := by
          rw [hj, ← hk]
      _ = (Real.exp (γ₂ * μ j) * Real.exp (γ₁ * μ k)) * (gibbsZ μ γ₁ * gibbsZ μ γ₂) := by ring
  have hcross : Real.exp (γ₁ * μ j) * Real.exp (γ₂ * μ k) =
      Real.exp (γ₂ * μ j) * Real.exp (γ₁ * μ k) :=
    mul_right_cancel₀ (mul_pos (gibbsZ_pos μ γ₁) (gibbsZ_pos μ γ₂)).ne' h1
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp] at hcross
  have hfac : (γ₁ - γ₂) * (μ j - μ k) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hγ (sub_eq_zero.mp h1)
  · exact hjk (sub_eq_zero.mp h2)

/-- **Appendix D (`main.tex:1122`)**: when `μ` is non-constant, the Gibbs mean energy
`γ ↦ gibbsEnergy μ γ` is strictly increasing on `ℝ`. -/
theorem gibbsEnergy_strictMono_of_ne {M : ℕ} {μ : Fin (M + 1) → ℝ}
    (hμ : ∃ j k : Fin (M + 1), μ j ≠ μ k) {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) :
    gibbsEnergy μ γ₁ < gibbsEnergy μ γ₂ := by
  have hne := gibbsWeight_ne_of_ne hμ hγ.ne
  have hkl1 := klDiv_pos_of_ne (gibbsWeight_nonneg μ γ₁) (sum_gibbsWeight μ γ₁)
    (gibbsWeight_pos μ γ₂) (sum_gibbsWeight μ γ₂) hne
  have hkl2 := klDiv_pos_of_ne (gibbsWeight_nonneg μ γ₂) (sum_gibbsWeight μ γ₂)
    (gibbsWeight_pos μ γ₁) (sum_gibbsWeight μ γ₁) hne.symm
  rw [klDiv_gibbs_eq] at hkl1 hkl2
  have hpos : 0 < (γ₂ - γ₁) * (gibbsEnergy μ γ₂ - gibbsEnergy μ γ₁) := by linarith
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hγ)).mp hpos)

/-- **Appendix D (`main.tex:1123`)**: when `μ` is non-constant, the Gibbs Shannon entropy
`γ ↦ gibbsEntropy μ γ` is strictly decreasing on `[0, ∞)`. -/
theorem gibbsEntropy_strictAnti_of_ne {M : ℕ} {μ : Fin (M + 1) → ℝ}
    (hμ : ∃ j k : Fin (M + 1), μ j ≠ μ k) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) :
    gibbsEntropy μ γ₂ < gibbsEntropy μ γ₁ := by
  have hE := gibbsEnergy_strictMono_of_ne hμ hγ
  have hne := gibbsWeight_ne_of_ne hμ hγ.ne
  have hkl2 := klDiv_pos_of_ne (gibbsWeight_nonneg μ γ₂) (sum_gibbsWeight μ γ₂)
    (gibbsWeight_pos μ γ₁) (sum_gibbsWeight μ γ₁) hne.symm
  rw [klDiv_gibbs_eq] at hkl2
  nlinarith

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Zero-temperature (`γ → +∞`) limit of Gibbs entropy equals `Real.log (dMax μ)`. -/
theorem tendsto_gibbsEntropy_atTop {M : ℕ} {μ : Fin (M + 1) → ℝ} (hμ : Antitone μ) :
    Filter.Tendsto (gibbsEntropy μ) Filter.atTop (nhds (Real.log (dMax μ))) := by
  have hshift (γ : ℝ) (j : Fin (M + 1)) :
      gibbsWeight μ γ j =
        Real.exp (γ * (μ j - μ 0)) / ∑ k : Fin (M + 1), Real.exp (γ * (μ k - μ 0)) := by
    simp only [gibbsWeight_def, gibbsZ_def, mul_sub, Real.exp_sub, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ (Real.exp_pos _).ne']
  have hterm_lim (j : Fin (M + 1)) :
      Filter.Tendsto (fun γ : ℝ ↦ Real.exp (γ * (μ j - μ 0))) Filter.atTop
        (nhds (if μ j = μ 0 then 1 else 0)) := by
    by_cases hj : μ j = μ 0
    · simp [hj]
    · simp only [hj, ite_false]
      have hneg : μ j - μ 0 < 0 := sub_lt_zero.mpr (lt_of_le_of_ne (hμ (Fin.zero_le j)) hj)
      have hbot : Filter.Tendsto (fun γ : ℝ ↦ γ * (μ j - μ 0)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.atTop_mul_const_of_neg hneg Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp hbot
  have hden_lim :
      Filter.Tendsto (fun γ : ℝ ↦ ∑ k : Fin (M + 1), Real.exp (γ * (μ k - μ 0)))
        Filter.atTop (nhds (dMax μ : ℝ)) := by
    have hsum := tendsto_finset_sum_real Finset.univ (fun k _ ↦ hterm_lim k)
    have hcard : (∑ k : Fin (M + 1), (if μ k = μ 0 then (1 : ℝ) else 0)) = (dMax μ : ℝ) := by
      simp [dMax_def, Finset.sum_boole]
    rwa [hcard] at hsum
  have hd_pos : (0 : ℝ) < (dMax μ : ℝ) := Nat.cast_pos.mpr (one_le_dMax μ)
  have hw_lim (j : Fin (M + 1)) :
      Filter.Tendsto (fun γ : ℝ ↦ gibbsWeight μ γ j) Filter.atTop
        (nhds (if μ j = μ 0 then (1 : ℝ) / (dMax μ : ℝ) else 0)) := by
    have hdiv := (hterm_lim j).div hden_lim hd_pos.ne'
    have hfn : (fun γ : ℝ ↦ gibbsWeight μ γ j) =
        fun γ : ℝ ↦ Real.exp (γ * (μ j - μ 0)) /
          ∑ k : Fin (M + 1), Real.exp (γ * (μ k - μ 0)) := funext (fun γ ↦ hshift γ j)
    have hval : (if μ j = μ 0 then (1 : ℝ) else 0) / (dMax μ : ℝ) =
        if μ j = μ 0 then (1 : ℝ) / (dMax μ : ℝ) else 0 := by
      by_cases hj : μ j = μ 0 <;> simp [hj]
    rw [hfn, ← hval]
    exact hdiv
  have hent_lim := tendsto_finset_sum_real Finset.univ
    (fun j _ ↦ Real.continuous_negMulLog.continuousAt.tendsto.comp (hw_lim j))
  have hlim_val :
      (∑ j : Fin (M + 1),
        Real.negMulLog (if μ j = μ 0 then (1 : ℝ) / (dMax μ : ℝ) else 0)) =
        Real.log (dMax μ : ℝ) := by
    have hterm_eq (j : Fin (M + 1)) :
        Real.negMulLog (if μ j = μ 0 then (1 : ℝ) / (dMax μ : ℝ) else 0) =
          if μ j = μ 0 then Real.log (dMax μ : ℝ) / (dMax μ : ℝ) else 0 := by
      by_cases hj : μ j = μ 0
      · simp only [hj, ite_true, Real.negMulLog_def, one_div, Real.log_inv]
        ring
      · simp [hj]
    simp_rw [hterm_eq, ← Finset.sum_filter, dMax_def, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hd_pos.ne'
  rwa [hlim_val] at hent_lim

/-- Existence and uniqueness of inverse-temperature parameter `γ > 0` solving
`gibbsEntropy μ γ = s` for `Real.log (dMax μ) < s < Real.log (M + 1)`. -/
theorem exists_unique_gibbs_param {M : ℕ} {μ : Fin (M + 1) → ℝ} (hμ : Antitone μ)
    {s : ℝ} (hs_lo : Real.log (dMax μ) < s) (hs_hi : s < Real.log (M + 1)) :
    ∃! γ : ℝ, 0 < γ ∧ gibbsEntropy μ γ = s := by
  have hd_lt : dMax μ < M + 1 := by
    by_contra hge
    push Not at hge
    have hle : Real.log (M + 1 : ℝ) ≤ Real.log (dMax μ : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hge)
    linarith
  have hμ_ne : ∃ j k : Fin (M + 1), μ j ≠ μ k := by
    by_contra hconst
    push Not at hconst
    have hd_eq : dMax μ = M + 1 := by
      rw [dMax_def, Finset.filter_true_of_mem (fun j _ ↦ hconst j 0), Finset.card_univ,
        Fintype.card_fin]
    omega
  have h0 : gibbsEntropy μ 0 = Real.log (M + 1 : ℝ) := by
    have hw0 : gibbsWeight μ 0 = fun _ ↦ (1 : ℝ) / (M + 1 : ℝ) := by
      ext j; simp [gibbsWeight_def, gibbsZ_def]
    simpa [gibbsEntropy_def, hw0] using shannonEntropyVec_uniform (Nat.succ_pos M)
  have hcont : Continuous (gibbsEntropy μ) := by
    change Continuous fun γ ↦ ∑ j : Fin (M + 1), Real.negMulLog (gibbsWeight μ γ j)
    refine continuous_finset_sum_real Finset.univ fun j _ ↦ Real.continuous_negMulLog.comp ?_
    change Continuous fun γ ↦ Real.exp (γ * μ j) / gibbsZ μ γ
    refine Continuous.div ?_ ?_ (fun γ ↦ (gibbsZ_pos μ γ).ne')
    · exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
    · exact continuous_finset_sum_real Finset.univ fun k _ ↦
        Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hlim := tendsto_gibbsEntropy_atTop hμ
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hlim).2 s hs_lo)
  let b : ℝ := max 1 B
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hb_lt : gibbsEntropy μ b < s := hB b (le_max_right 1 B)
  obtain ⟨γ, ⟨hγ0, _⟩, hγ_eq⟩ := intermediate_value_Icc' hb_pos.le hcont.continuousOn
    ⟨hb_lt.le, h0 ▸ hs_hi.le⟩
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ0 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨γ, ⟨hγ_pos, hγ_eq⟩, ?_⟩
  rintro γ' ⟨hγ'pos, hγ'eq⟩
  rcases lt_trichotomy γ' γ with hlt | rfl | hgt
  · have := gibbsEntropy_strictAnti_of_ne hμ_ne hγ'pos.le hlt; linarith
  · rfl
  · have := gibbsEntropy_strictAnti_of_ne hμ_ne hγ_pos.le hgt; linarith

lemma gibbsEnergy_ge_of_entropy_le {M : ℕ} (μ : Fin (M + 1) → ℝ)
    {γ : ℝ} (hγ : 0 < γ) {lam : Fin (M + 1) → ℝ}
    (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∑ j, lam j = 1)
    (hent : gibbsEntropy μ γ ≤ shannonEntropyVec lam) :
    ∑ j : Fin (M + 1), μ j * lam j ≤ gibbsEnergy μ γ := by
  have hkl := klDiv_nonneg hlam0 hlam1 (gibbsWeight_pos μ γ) (sum_gibbsWeight μ γ)
  have hterm (j : Fin (M + 1)) :
      (if lam j = 0 then 0 else lam j * Real.log (lam j / gibbsWeight μ γ j)) =
        -Real.negMulLog (lam j) + lam j * Real.log (gibbsZ μ γ) -
          γ * (μ j * lam j) := by
    rcases eq_or_lt_of_le (hlam0 j) with h0 | hpos
    · simp [← h0]
    · simp only [hpos.ne', ite_false, Real.log_div hpos.ne' (gibbsWeight_pos μ γ j).ne',
        Real.negMulLog_def]
      have hl : Real.log (gibbsWeight μ γ j) = γ * μ j - Real.log (gibbsZ μ γ) := by
        rw [gibbsWeight_def, Real.log_div (Real.exp_pos _).ne' (gibbsZ_pos μ γ).ne', Real.log_exp]
      rw [hl]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hlam1, one_mul] at hkl
  rw [← shannonEntropyVec_def, gibbsEntropy_eq_log_sub_mul] at *
  nlinarith

end GibbsVariational

end Papers.arxiv_2601_19126
