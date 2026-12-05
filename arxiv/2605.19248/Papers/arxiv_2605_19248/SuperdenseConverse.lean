module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumChannel.Tensor

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.LinearAlgebra.Matrix.Rank


/-!
# Superdense Coding Converse and Holevo Rank Bound

Unconditional finite-dimensional C⋆-matrix and matrix-rank proofs of the zero-error
entanglement-assisted superdense coding bound (`|ι| ≤ |A_out| ^ 2`) and the unentangled /
Holevo-rank bound (`|ι| ≤ |A_out| * rank ρ_R ≤ |A_out| * |R|`), together with a Bell-state
saturation witness on `Fin 2 × Fin 2` achieving `4 = 2 ^ 2`.

## Main declarations

- `Papers.arxiv_2605_19248.mul_eq_zero_of_nonneg_of_trace_mul_eq_zero`: positive matrices with
  vanishing Hilbert–Schmidt inner product have zero product.
- `Papers.arxiv_2605_19248.mul_eq_zero_of_distinguishable`: zero-error distinguishability by
  any POVM implies matrix orthogonality `ρ₁ * ρ₂ = 0`.
- `Papers.arxiv_2605_19248.partialTraceLeftCP_apply_channel_kronecker_id`: invariance of the
  ancilla marginal `ρ_R` under local encoding `(enc ⊗ id) ρ_AR`.
- `Papers.arxiv_2605_19248.mem_range_mulVecLin_slice_of_mem_range`: column-space containment
  inside the ancilla block range of the reduced state.
- `Papers.arxiv_2605_19248.sum_rank_le_card_mul_rank_partialTraceLeft`,
  `Papers.arxiv_2605_19248.rank_partialTraceLeft_le_card_mul_rank`,
  `Papers.arxiv_2605_19248.card_le_card_mul_rank_partialTraceLeft`,
  `Papers.arxiv_2605_19248.card_le_sq_of_orthogonal_partialTraceLeft`: rank-sum and partial-trace
  rank inequalities yielding both capacity bounds.
- `Papers.arxiv_2605_19248.superdense_coding_card_le_of_pairwise`,
  `Papers.arxiv_2605_19248.superdense_coding_card_le`,
  `Papers.arxiv_2605_19248.superdense_coding_card_le_unentangled`: unconditional superdense
  coding (`M ≤ D ^ 2`) and Holevo-rank (`M ≤ D * |R|`, and `M ≤ D` when `R` is trivial) bounds.
- `Papers.arxiv_2605_19248.exists_superdense_coding_saturation_fin_two`: Bell-state qubit
  protocol saturating `4 = 2 ^ 2`.

## Source correspondence

- `main.tex` (`arXiv:2605.19248v2`), Theorem 4 Step 2 (Superdense coding bound, Section 6) and
  Theorem 5 (General converse, Section 7): `superdense_coding_card_le_of_pairwise`,
  `superdense_coding_card_le`.
-/

public section

namespace Papers.arxiv_2605_19248

noncomputable section

open Matrix
open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

section MatrixOrthogonality

private lemma eq_zero_of_trace_star_mul_self_eq_zero {n : Type*} [Fintype n]
    {A : CStarMatrix n n ℂ} (hA : CStarMatrix.trace (star A * A) = 0) : A = 0 := by
  have hre : (CStarMatrix.trace (star A * A)).re = 0 := by rw [hA]; rfl
  have hsum : ∑ j : n, ∑ i : n, Complex.normSq (A i j) = 0 := by
    have hrew : (CStarMatrix.trace (star A * A)).re =
        ∑ j : n, ∑ i : n, Complex.normSq (A i j) := by
      rw [CStarMatrix.trace_def]
      simp only [Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_mul,
        Matrix.mul_apply, CStarMatrix.ofMatrix_symm_star, Matrix.conjTranspose_apply,
        CStarMatrix.ofMatrix_symm_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact hrew.symm.trans hre
  have hall : ∀ j ∈ (Finset.univ : Finset n), ∀ i ∈ (Finset.univ : Finset n),
      Complex.normSq (A i j) = 0 := by
    intro j hj i hi
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ Complex.normSq_nonneg (A l k)).mp hsum j hj
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      Complex.normSq_nonneg (A l j)).mp houter i hi
  ext i j
  exact Complex.normSq_eq_zero.mp (hall j (Finset.mem_univ j) i (Finset.mem_univ i))

private lemma eq_zero_of_mem_of_sum_eq_zero_of_nonneg {α : Type*} {s : Finset α}
    {f : α → ℂ} (hf : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x = 0) {x : α} (hx : x ∈ s) :
    f x = 0 := by
  have hle : f x ≤ ∑ y ∈ s, f y := Finset.single_le_sum hf hx
  rw [hsum] at hle
  exact le_antisymm hle (hf x hx)

/-- If two positive matrices `A B : CStarMatrix n n ℂ` satisfy `trace (A * B) = 0`, then
`A * B = 0`. -/
theorem mul_eq_zero_of_nonneg_of_trace_mul_eq_zero {n : Type*} [Fintype n]
    {A B : CStarMatrix n n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (htr : CStarMatrix.trace (A * B) = 0) : A * B = 0 := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have htr' : CStarMatrix.trace (star (T * star S) * (T * star S)) = 0 := by
    calc CStarMatrix.trace (star (T * star S) * (T * star S))
        = CStarMatrix.trace (S * (star T * T) * star S) := by
          rw [star_mul, star_star]
          congr 1
          noncomm_ring
      _ = CStarMatrix.trace (star S * (S * (star T * T))) :=
          CStarMatrix.trace_mul_comm _ _
      _ = CStarMatrix.trace ((star S * S) * (star T * T)) := by
          rw [mul_assoc]
      _ = 0 := htr
  have hTS : T * star S = 0 := eq_zero_of_trace_star_mul_self_eq_zero htr'
  have hST : S * star T = 0 := by
    calc S * star T = star (star S) * star T := by rw [star_star]
      _ = star (T * star S) := (star_mul T (star S)).symm
      _ = 0 := by rw [hTS, star_zero]
  calc (star S * S) * (star T * T) = star S * ((S * star T) * T) := by
        rw [mul_assoc, mul_assoc]
    _ = 0 := by rw [hST, zero_mul, mul_zero]

/-- Two density matrices `ρ₁ ρ₂` that are perfectly distinguished by some POVM `E` at distinct
outcomes `o₁ ≠ o₂` have zero product `ρ₁ * ρ₂ = 0`. -/
theorem mul_eq_zero_of_distinguishable {n Ω : Type*} [Fintype n] [Fintype Ω] [DecidableEq n]
    {ρ₁ ρ₂ : CStarMatrix n n ℂ} (hρ₁ : CStarMatrix.IsDensityMatrix ρ₁)
    (hρ₂ : CStarMatrix.IsDensityMatrix ρ₂) (E : QuantumInformation.QuantumObservable n Ω)
    {o₁ o₂ : Ω} (hne : o₁ ≠ o₂) (hp₁ : E.prob ρ₁ o₁ = 1) (hp₂ : E.prob ρ₂ o₂ = 1) :
    ρ₁ * ρ₂ = 0 := by
  classical
  have hsum₁ : ∑ o ∈ Finset.univ.erase o₁, E.prob ρ₁ o = 0 := by
    have hsplit : E.prob ρ₁ o₁ + ∑ o ∈ Finset.univ.erase o₁, E.prob ρ₁ o = 1 := by
      rw [Finset.add_sum_erase Finset.univ (E.prob ρ₁) (Finset.mem_univ o₁)]
      exact E.sum_prob_eq_one hρ₁
    rw [hp₁] at hsplit
    exact add_left_cancel (hsplit.trans (add_zero (1 : ℂ)).symm)
  have hp₁_o₂ : E.prob ρ₁ o₂ = 0 := eq_zero_of_mem_of_sum_eq_zero_of_nonneg
    (fun o _ ↦ E.prob_nonneg hρ₁ o) hsum₁ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ o₂⟩)
  rw [QuantumInformation.QuantumObservable.prob_apply] at hp₁_o₂
  have hρ₁E : ρ₁ * E o₂ = 0 :=
    mul_eq_zero_of_nonneg_of_trace_mul_eq_zero hρ₁.nonneg (E.nonneg o₂) hp₁_o₂
  have hsum₂ : ∑ o ∈ Finset.univ.erase o₂, E.prob ρ₂ o = 0 := by
    have hsplit : E.prob ρ₂ o₂ + ∑ o ∈ Finset.univ.erase o₂, E.prob ρ₂ o = 1 := by
      rw [Finset.add_sum_erase Finset.univ (E.prob ρ₂) (Finset.mem_univ o₂)]
      exact E.sum_prob_eq_one hρ₂
    rw [hp₂] at hsplit
    exact add_left_cancel (hsplit.trans (add_zero (1 : ℂ)).symm)
  have hmul_zero (o : Ω) (ho : o ≠ o₂) : ρ₂ * E o = 0 := by
    have hp₂_o : E.prob ρ₂ o = 0 := eq_zero_of_mem_of_sum_eq_zero_of_nonneg
      (fun o' _ ↦ E.prob_nonneg hρ₂ o') hsum₂ (Finset.mem_erase.mpr ⟨ho, Finset.mem_univ o⟩)
    rw [QuantumInformation.QuantumObservable.prob_apply] at hp₂_o
    exact mul_eq_zero_of_nonneg_of_trace_mul_eq_zero hρ₂.nonneg (E.nonneg o) hp₂_o
  have hρ₂_mul : ρ₂ * E o₂ = ρ₂ := by
    have hzero : ∑ o ∈ Finset.univ.erase o₂, ρ₂ * E o = 0 :=
      Finset.sum_eq_zero fun o ho ↦ hmul_zero o (Finset.mem_erase.mp ho).1
    calc ρ₂ * E o₂ = ρ₂ * E o₂ + ∑ o ∈ Finset.univ.erase o₂, ρ₂ * E o := by
          rw [hzero, add_zero]
      _ = ∑ o : Ω, ρ₂ * E o :=
          Finset.add_sum_erase Finset.univ (fun o ↦ ρ₂ * E o) (Finset.mem_univ o₂)
      _ = ρ₂ * ∑ o : Ω, E o := (Finset.mul_sum _ _ _).symm
      _ = ρ₂ := by rw [E.sum_eq_one, mul_one]
  have hE_sa : star (E o₂) = E o₂ := (IsSelfAdjoint.of_nonneg (E.nonneg o₂)).star_eq
  have hρ₂_sa : star ρ₂ = ρ₂ := (IsSelfAdjoint.of_nonneg hρ₂.nonneg).star_eq
  have hmul_left : E o₂ * ρ₂ = ρ₂ := by
    calc E o₂ * ρ₂ = star (E o₂) * star ρ₂ := by rw [hE_sa, hρ₂_sa]
      _ = star (ρ₂ * E o₂) := (star_mul ρ₂ (E o₂)).symm
      _ = star ρ₂ := by rw [hρ₂_mul]
      _ = ρ₂ := hρ₂_sa
  calc ρ₁ * ρ₂ = ρ₁ * (E o₂ * ρ₂) := by rw [hmul_left]
    _ = (ρ₁ * E o₂) * ρ₂ := (mul_assoc _ _ _).symm
    _ = 0 := by rw [hρ₁E, zero_mul]

end MatrixOrthogonality

section MarginalAndRange

/-- Applying a local encoding channel `enc ⊗ id_R` leaves the reduced state on the reference
system `R` invariant. -/
theorem partialTraceLeftCP_apply_channel_kronecker_id {A_in R A_out : Type*}
    [Fintype A_in] [Fintype R] [Fintype A_out]
    (enc : QuantumInformation.QuantumChannel A_in A_out)
    (ρ_AR : CStarMatrix (A_in × R) (A_in × R) ℂ) :
    CStarMatrix.partialTraceLeftCP A_out R
        ((enc.kronecker (QuantumInformation.QuantumChannel.id R)) ρ_AR) =
      CStarMatrix.partialTraceLeftCP A_in R ρ_AR := by
  have hcomp := congrArg
    (fun Γ : QuantumInformation.QuantumChannel (A_in × R) R ↦ Γ ρ_AR)
    (QuantumInformation.QuantumChannel.partialTraceLeft_comp_kronecker
      enc (QuantumInformation.QuantumChannel.id R))
  simpa only [QuantumInformation.QuantumChannel.comp_apply,
    QuantumInformation.QuantumChannel.partialTraceLeft_apply,
    QuantumInformation.QuantumChannel.id_apply] using hcomp

/-- Every `a`-slice of a vector in the column space of a positive matrix `σ` on `A_out × R` lies
in the column space of its left partial trace `partialTraceLeftCP A_out R σ`. -/
theorem mem_range_mulVecLin_slice_of_mem_range {A_out R : Type*} [Fintype A_out] [Fintype R]
    {σ : CStarMatrix (A_out × R) (A_out × R) ℂ} (hσ : 0 ≤ σ) {w : A_out × R → ℂ}
    (hw : w ∈ LinearMap.range (CStarMatrix.ofMatrix.symm σ).mulVecLin) (a : A_out) :
    (fun r ↦ w (a, r)) ∈
      LinearMap.range
        (CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceLeftCP A_out R σ)).mulVecLin := by
  classical
  let M : Matrix (A_out × R) (A_out × R) ℂ := CStarMatrix.ofMatrix.symm σ
  let M_R : Matrix R R ℂ := CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceLeftCP A_out R σ)
  have hM_R_def : M_R = Matrix.partialTraceLeft M := by
    change CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceLeftCP A_out R σ) =
      Matrix.partialTraceLeft M
    rw [CStarMatrix.partialTraceLeftCP_def]
    rfl
  have hM_R_nonneg : 0 ≤ CStarMatrix.partialTraceLeftCP A_out R σ :=
    _root_.map_nonneg (CStarMatrix.partialTraceLeftCP A_out R) hσ
  have hM_R_herm : M_R.IsHermitian :=
    (CStarMatrix.nonneg_iff_posSemidef.mp hM_R_nonneg).isHermitian
  let slice : R → ℂ := fun r ↦ w (a, r)
  have hortho (v : R → ℂ) (hv : v ∈ LinearMap.ker M_R.mulVecLin) : star v ⬝ᵥ slice = 0 := by
    have hv_mul : M_R *ᵥ v = 0 := by simpa [LinearMap.mem_ker] using hv
    let P_v : CStarMatrix R R ℂ := CStarMatrix.pureState v
    let Q : CStarMatrix (A_out × R) (A_out × R) ℂ :=
      CStarMatrix.ofMatrix ((1 : Matrix A_out A_out ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm P_v)
    have hQ_nonneg : 0 ≤ Q := by
      refine CStarMatrix.nonneg_iff_posSemidef.mpr ?_
      exact Matrix.PosSemidef.one.kronecker
        (CStarMatrix.nonneg_iff_posSemidef.mp (CStarMatrix.pureState_nonneg v))
    have hpt_zero : CStarMatrix.partialTraceLeftCP A_out R (Q * σ) = 0 := by
      apply CStarMatrix.ofMatrix.symm.injective
      have hpm : CStarMatrix.ofMatrix.symm P_v * M_R = 0 := by
        ext i j
        simp only [Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply, P_v,
          CStarMatrix.pureState_apply, Matrix.zero_apply]
        have hsum_zero : ∑ k : R, star (v k) * M_R k j = 0 := by
          have hj : (M_R *ᵥ v) j = 0 := congrFun hv_mul j
          calc ∑ k : R, star (v k) * M_R k j
              = ∑ k : R, star (v k) * star (M_R j k) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hM_R_herm.apply k j]
            _ = star (∑ k : R, M_R j k * v k) := by
                rw [star_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [star_mul, mul_comm]
            _ = star ((M_R *ᵥ v) j) := rfl
            _ = 0 := by rw [hj, star_zero]
        calc ∑ k : R, v i * star (v k) * M_R k j
            = v i * ∑ k : R, star (v k) * M_R k j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := by rw [hsum_zero, mul_zero]
      rw [CStarMatrix.partialTraceLeftCP_def, CStarMatrix.ofMatrix_symm_mul]
      change Matrix.partialTraceLeft
          (((1 : Matrix A_out A_out ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm P_v) * M) = 0
      rw [Matrix.partialTraceLeft_one_kronecker_mul, ← hM_R_def, hpm]
    have htr_zero : CStarMatrix.trace (Q * σ) = 0 := by
      rw [← CStarMatrix.trace_partialTraceLeftCP A_out R (Q * σ), hpt_zero, CStarMatrix.trace_zero]
    have hQσ : Q * σ = 0 := mul_eq_zero_of_nonneg_of_trace_mul_eq_zero hQ_nonneg hσ htr_zero
    have hQM : CStarMatrix.ofMatrix.symm Q * M = 0 := by
      change CStarMatrix.ofMatrix.symm Q * CStarMatrix.ofMatrix.symm σ = 0
      rw [← CStarMatrix.ofMatrix_symm_mul, hQσ]
      rfl
    obtain ⟨u, hu⟩ := hw
    have hQw : CStarMatrix.ofMatrix.symm Q *ᵥ w = 0 := by
      calc CStarMatrix.ofMatrix.symm Q *ᵥ w = CStarMatrix.ofMatrix.symm Q *ᵥ (M *ᵥ u) := by
            rw [← hu, Matrix.mulVecLin_apply]
        _ = (CStarMatrix.ofMatrix.symm Q * M) *ᵥ u := Matrix.mulVec_mulVec _ _ _
        _ = 0 := by rw [hQM, Matrix.zero_mulVec]
    have hdiag (r : R) : v r * (star v ⬝ᵥ slice) = 0 := by
      have hcomp : (CStarMatrix.ofMatrix.symm Q *ᵥ w) (a, r) = 0 := congrFun hQw (a, r)
      have hcalc : (CStarMatrix.ofMatrix.symm Q *ᵥ w) (a, r) = v r * (star v ⬝ᵥ slice) := by
        change ((((1 : Matrix A_out A_out ℂ) ⊗ₖ CStarMatrix.ofMatrix.symm P_v) *ᵥ w) (a, r)) =
          v r * (star v ⬝ᵥ slice)
        simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
          CStarMatrix.ofMatrix_symm_apply, P_v, CStarMatrix.pureState_apply, Fintype.sum_prod_type]
        calc ∑ b : A_out, ∑ s : R,
                (1 : Matrix A_out A_out ℂ) a b * (v r * star (v s)) * w (b, s)
            = ∑ s : R, (1 : Matrix A_out A_out ℂ) a a * (v r * star (v s)) * w (a, s) := by
              refine Finset.sum_eq_single a (fun b _ hb ↦ ?_)
                (fun ha ↦ absurd (Finset.mem_univ a) ha)
              rw [Matrix.one_apply_ne' hb]
              simp
          _ = v r * ∑ s : R, star (v s) * w (a, s) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp only [Matrix.one_apply_eq, one_mul]
              ring
          _ = v r * (star v ⬝ᵥ slice) := rfl
      exact hcalc ▸ hcomp
    by_cases hv0 : v = 0
    · simp [hv0]
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp hv0
      exact (mul_eq_zero.mp (hdiag r)).resolve_left hr
  have hcompl := Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose M_R
  rw [hM_R_herm.eq] at hcompl
  have hmem : slice ∈ LinearMap.ker M_R.mulVecLin ⊔ LinearMap.range M_R.mulVecLin :=
    hcompl.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨yk, hyk, yr, hyr, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨z, hz⟩ := hyr
  have hyk_mul : M_R *ᵥ yk = 0 := by simpa [LinearMap.mem_ker] using hyk
  have hyk_dot : star yk ⬝ᵥ yk = 0 := by
    have hyk_eq : yk = slice - M_R *ᵥ z := by
      have hz' : M_R *ᵥ z = yr := by simpa [Matrix.mulVecLin_apply] using hz
      rw [hz', ← hsum]
      abel
    have hcross : star yk ⬝ᵥ (M_R *ᵥ z) = 0 := by
      have hvec : star yk ᵥ* M_R = 0 := by
        calc star yk ᵥ* M_R = star yk ᵥ* M_Rᴴ := by rw [hM_R_herm.eq]
          _ = star (M_R *ᵥ yk) := (Matrix.star_mulVec M_R yk).symm
          _ = 0 := by rw [hyk_mul, star_zero]
      rw [dotProduct_mulVec, hvec, zero_dotProduct]
    calc star yk ⬝ᵥ yk = star yk ⬝ᵥ (slice - M_R *ᵥ z) := by rw [← hyk_eq]
      _ = star yk ⬝ᵥ slice - star yk ⬝ᵥ (M_R *ᵥ z) := dotProduct_sub _ _ _
      _ = 0 := by rw [hortho yk hyk, hcross, sub_zero]
  have hyk0 : yk = 0 := dotProduct_star_self_eq_zero.mp hyk_dot
  rw [hyk0, zero_add] at hsum
  change slice ∈ LinearMap.range M_R.mulVecLin
  rw [← hsum]
  exact ⟨z, hz⟩

end MarginalAndRange

section RankBounds

private lemma finrank_sup_eq_sum_of_iSupIndep {V ι : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {W : ι → Submodule ℂ V} (hW : iSupIndep W) (s : Finset ι) :
    Module.finrank ℂ ↥(s.sup W) = ∑ x ∈ s, Module.finrank ℂ ↥(W x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      have hdisj : Disjoint (W a) (s.sup W) := by
        rw [Finset.sup_eq_iSup]
        exact hW.disjoint_biSup ha
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W a) (s.sup W)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
      omega

private lemma rank_sum_le {ι m n : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) [Fintype n] :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma rank_pos_of_isDensityMatrix {n : Type*} [Fintype n]
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    0 < (CStarMatrix.ofMatrix.symm ρ).rank := by
  classical
  by_contra h
  rw [Nat.not_lt, Nat.le_zero, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have hzero : CStarMatrix.ofMatrix.symm ρ = 0 := by
    ext i j
    have hcol : (CStarMatrix.ofMatrix.symm ρ).mulVecLin (Pi.single j 1) = 0 := by
      rw [h, LinearMap.zero_apply]
    simpa [Matrix.mulVec_single] using congrFun hcol i
  have htr : CStarMatrix.trace ρ = 0 := by
    rw [CStarMatrix.trace_def, hzero, Matrix.trace_zero]
  exact one_ne_zero (hρ.trace_eq_one.symm.trans htr)

/-- Sum-of-ranks upper bound for pairwise orthogonal positive matrices on `A_out × R` with common
left partial trace `ρ_R`: `∑ x, rank (σ x) ≤ |A_out| * rank ρ_R`. -/
theorem sum_rank_le_card_mul_rank_partialTraceLeft {A_out R ι : Type*}
    [Fintype A_out] [Fintype R] [Fintype ι]
    {σ : ι → CStarMatrix (A_out × R) (A_out × R) ℂ} {ρ_R : CStarMatrix R R ℂ}
    (hnonneg : ∀ x, 0 ≤ σ x) (hpt : ∀ x, CStarMatrix.partialTraceLeftCP A_out R (σ x) = ρ_R)
    (horth : ∀ x y, x ≠ y → σ x * σ y = 0) :
    ∑ x : ι, (CStarMatrix.ofMatrix.symm (σ x)).rank ≤
      Fintype.card A_out * (CStarMatrix.ofMatrix.symm ρ_R).rank := by
  let M : ι → Matrix (A_out × R) (A_out × R) ℂ := fun x ↦ CStarMatrix.ofMatrix.symm (σ x)
  let M_R : Matrix R R ℂ := CStarMatrix.ofMatrix.symm ρ_R
  let W : ι → Submodule ℂ (A_out × R → ℂ) := fun x ↦ LinearMap.range (M x).mulVecLin
  have hM_herm (x : ι) : (M x).IsHermitian :=
    (CStarMatrix.nonneg_iff_posSemidef.mp (hnonneg x)).isHermitian
  have hM_mul {x y : ι} (hxy : x ≠ y) : M x * M y = 0 := by
    change CStarMatrix.ofMatrix.symm (σ x) * CStarMatrix.ofMatrix.symm (σ y) = 0
    rw [← CStarMatrix.ofMatrix_symm_mul, horth x y hxy]
    rfl
  have hInd : iSupIndep W := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum x hx
    obtain ⟨u, hu⟩ := hv x hx
    have hMx_sum : ∑ y ∈ s, M x *ᵥ v y = 0 := by
      rw [← Matrix.mulVec_sum, hsum, Matrix.mulVec_zero]
    have hMx_vx : M x *ᵥ v x = 0 := by
      have hsingle : ∑ y ∈ s, M x *ᵥ v y = M x *ᵥ v x :=
        Finset.sum_eq_single x (fun y hy hyx ↦ by
          obtain ⟨uy, huy⟩ := hv y hy
          calc M x *ᵥ v y = M x *ᵥ (M y *ᵥ uy) := by rw [← huy, Matrix.mulVecLin_apply]
            _ = (M x * M y) *ᵥ uy := Matrix.mulVec_mulVec _ _ _
            _ = 0 := by rw [hM_mul hyx.symm, Matrix.zero_mulVec])
          (fun hx' ↦ absurd hx hx')
      exact hsingle.symm.trans hMx_sum
    have hdot : star (v x) ⬝ᵥ v x = 0 := by
      have hvx : v x = M x *ᵥ u := hu.symm
      calc star (v x) ⬝ᵥ v x = star (M x *ᵥ u) ⬝ᵥ v x := by rw [hvx]
        _ = (star u ᵥ* (M x)ᴴ) ⬝ᵥ v x := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ ((M x)ᴴ *ᵥ v x) := (dotProduct_mulVec (star u) (M x)ᴴ (v x)).symm
        _ = star u ⬝ᵥ (M x *ᵥ v x) := by rw [(hM_herm x).eq]
        _ = 0 := by rw [hMx_vx, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp hdot
  have hsum_eq : ∑ x : ι, (M x).rank = Module.finrank ℂ ↥(⨆ x : ι, W x) := by
    have hbi := finrank_sup_eq_sum_of_iSupIndep hInd Finset.univ
    rw [Finset.sup_univ_eq_iSup] at hbi
    exact hbi.symm
  let blockRange : Submodule ℂ (A_out × R → ℂ) :=
    { carrier := { w | ∀ a : A_out, (fun r ↦ w (a, r)) ∈ LinearMap.range M_R.mulVecLin }
      add_mem' := fun ha hb a ↦ (LinearMap.range M_R.mulVecLin).add_mem (ha a) (hb a)
      zero_mem' := fun a ↦ (LinearMap.range M_R.mulVecLin).zero_mem
      smul_mem' := fun c _ hx a ↦ (LinearMap.range M_R.mulVecLin).smul_mem c (hx a) }
  have hle : (⨆ x : ι, W x) ≤ blockRange := by
    refine iSup_le fun x w hw a ↦ ?_
    have hslice := mem_range_mulVecLin_slice_of_mem_range (hnonneg x) hw a
    simpa [M_R, hpt x] using hslice
  let e : blockRange ≃ₗ[ℂ] (A_out → LinearMap.range M_R.mulVecLin) :=
    { toFun := fun ⟨w, hw⟩ a ↦ ⟨fun r ↦ w (a, r), hw a⟩
      invFun := fun g ↦ ⟨fun p ↦ (g p.1).1 p.2, fun a ↦ (g a).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin_block : Module.finrank ℂ blockRange = Fintype.card A_out * M_R.rank := by
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    simp [M_R, Matrix.rank]
  calc ∑ x : ι, (M x).rank = Module.finrank ℂ ↥(⨆ x : ι, W x) := hsum_eq
    _ ≤ Module.finrank ℂ blockRange := Submodule.finrank_mono hle
    _ = Fintype.card A_out * M_R.rank := hfin_block

/-- Partial trace over `A_out` multiplies rank by at most `|A_out|`:
`rank (partialTraceLeftCP A_out R σ) ≤ |A_out| * rank σ`. -/
theorem rank_partialTraceLeft_le_card_mul_rank {A_out R : Type*} [Fintype A_out] [Fintype R]
    (σ : CStarMatrix (A_out × R) (A_out × R) ℂ) :
    (CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceLeftCP A_out R σ)).rank ≤
      Fintype.card A_out * (CStarMatrix.ofMatrix.symm σ).rank := by
  let M : Matrix (A_out × R) (A_out × R) ℂ := CStarMatrix.ofMatrix.symm σ
  have hpt : CStarMatrix.ofMatrix.symm (CStarMatrix.partialTraceLeftCP A_out R σ) =
      ∑ a : A_out, M.submatrix (a, ·) (a, ·) := by
    rw [CStarMatrix.partialTraceLeftCP_def]
    ext i j
    simp [M, Matrix.sum_apply]
  rw [hpt]
  refine (rank_sum_le Finset.univ fun a : A_out ↦ M.submatrix (a, ·) (a, ·)).trans ?_
  calc ∑ a : A_out, (M.submatrix (a, ·) (a, ·)).rank
      ≤ ∑ _ : A_out, M.rank := Finset.sum_le_sum fun a _ ↦ M.rank_submatrix_le (a, ·) (a, ·)
    _ = Fintype.card A_out * M.rank := by simp

/-- Holevo-rank bound for pairwise orthogonal density matrices on `A_out × R` with common
reference marginal `ρ_R`: `|ι| ≤ |A_out| * rank ρ_R`. -/
theorem card_le_card_mul_rank_partialTraceLeft {A_out R ι : Type*}
    [Fintype A_out] [Fintype R] [Fintype ι]
    {σ : ι → CStarMatrix (A_out × R) (A_out × R) ℂ} {ρ_R : CStarMatrix R R ℂ}
    (hdens : ∀ x, CStarMatrix.IsDensityMatrix (σ x))
    (hpt : ∀ x, CStarMatrix.partialTraceLeftCP A_out R (σ x) = ρ_R)
    (horth : ∀ x y, x ≠ y → σ x * σ y = 0) :
    Fintype.card ι ≤ Fintype.card A_out * (CStarMatrix.ofMatrix.symm ρ_R).rank := by
  have h1 (x : ι) : 1 ≤ (CStarMatrix.ofMatrix.symm (σ x)).rank :=
    rank_pos_of_isDensityMatrix (hdens x)
  calc Fintype.card ι = ∑ _ : ι, 1 := by simp
    _ ≤ ∑ x : ι, (CStarMatrix.ofMatrix.symm (σ x)).rank :=
        Finset.sum_le_sum fun x _ ↦ h1 x
    _ ≤ Fintype.card A_out * (CStarMatrix.ofMatrix.symm ρ_R).rank :=
        sum_rank_le_card_mul_rank_partialTraceLeft (fun x ↦ (hdens x).nonneg) hpt horth

/-- Superdense coding rank bound for pairwise orthogonal positive matrices sharing a density-matrix
reference marginal `ρ_R`: `|ι| ≤ |A_out| ^ 2`. -/
theorem card_le_sq_of_orthogonal_partialTraceLeft {A_out R ι : Type*}
    [Fintype A_out] [Fintype R] [Fintype ι]
    {σ : ι → CStarMatrix (A_out × R) (A_out × R) ℂ} {ρ_R : CStarMatrix R R ℂ}
    (hρR : CStarMatrix.IsDensityMatrix ρ_R) (hnonneg : ∀ x, 0 ≤ σ x)
    (hpt : ∀ x, CStarMatrix.partialTraceLeftCP A_out R (σ x) = ρ_R)
    (horth : ∀ x y, x ≠ y → σ x * σ y = 0) :
    Fintype.card ι ≤ (Fintype.card A_out) ^ 2 := by
  let M_R : Matrix R R ℂ := CStarMatrix.ofMatrix.symm ρ_R
  have hpos : 0 < M_R.rank := rank_pos_of_isDensityMatrix hρR
  have hmul : Fintype.card ι * M_R.rank ≤ (Fintype.card A_out) ^ 2 * M_R.rank := by
    calc Fintype.card ι * M_R.rank = ∑ _ : ι, M_R.rank := by simp
      _ ≤ ∑ x : ι, Fintype.card A_out * (CStarMatrix.ofMatrix.symm (σ x)).rank := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          change (CStarMatrix.ofMatrix.symm ρ_R).rank ≤ _
          rw [← hpt x]
          exact rank_partialTraceLeft_le_card_mul_rank (σ x)
      _ = Fintype.card A_out * ∑ x : ι, (CStarMatrix.ofMatrix.symm (σ x)).rank :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Fintype.card A_out * (Fintype.card A_out * M_R.rank) :=
          Nat.mul_le_mul_left _ (sum_rank_le_card_mul_rank_partialTraceLeft hnonneg hpt horth)
      _ = (Fintype.card A_out) ^ 2 * M_R.rank := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

end RankBounds

section SuperdenseCodingBounds

/-- **Zero-error superdense coding and Holevo-rank bounds (pairwise distinguishability)**:
if an encoder `enc : ι → QuantumChannel A_in A_out` acts on one part of a bipartite state `ρ_AR`
so that every pair of distinct messages `x ≠ y` is zero-error distinguishable by some joint POVM
on `A_out × R`, then `|ι| ≤ |A_out| ^ 2` and `|ι| ≤ |A_out| * |R|`. -/
theorem superdense_coding_card_le_of_pairwise.{w} {A_in R A_out ι : Type*}
    [Fintype A_in] [Fintype R] [Fintype A_out] [Fintype ι] [DecidableEq A_out] [DecidableEq R]
    (ρ_AR : CStarMatrix (A_in × R) (A_in × R) ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ_AR)
    (enc : ι → QuantumInformation.QuantumChannel A_in A_out)
    (hdist : ∀ x y : ι, x ≠ y →
      ∃ (Ω : Type w) (_ : Fintype Ω) (E : QuantumInformation.QuantumObservable (A_out × R) Ω)
        (o₁ o₂ : Ω), o₁ ≠ o₂ ∧
        E.prob (((enc x).kronecker (QuantumInformation.QuantumChannel.id R)) ρ_AR) o₁ = 1 ∧
        E.prob (((enc y).kronecker (QuantumInformation.QuantumChannel.id R)) ρ_AR) o₂ = 1) :
    Fintype.card ι ≤ (Fintype.card A_out) ^ 2 ∧
      Fintype.card ι ≤ Fintype.card A_out * Fintype.card R := by
  let σ : ι → CStarMatrix (A_out × R) (A_out × R) ℂ :=
    fun x ↦ ((enc x).kronecker (QuantumInformation.QuantumChannel.id R)) ρ_AR
  let ρ_R : CStarMatrix R R ℂ := CStarMatrix.partialTraceLeftCP A_in R ρ_AR
  have hdens (x : ι) : CStarMatrix.IsDensityMatrix (σ x) :=
    ((enc x).kronecker (QuantumInformation.QuantumChannel.id R)).map_isDensityMatrix hρ
  have hρR : CStarMatrix.IsDensityMatrix ρ_R :=
    (QuantumInformation.QuantumChannel.partialTraceLeft A_in R).map_isDensityMatrix hρ
  have hpt (x : ι) : CStarMatrix.partialTraceLeftCP A_out R (σ x) = ρ_R :=
    partialTraceLeftCP_apply_channel_kronecker_id (enc x) ρ_AR
  have horth (x y : ι) (hxy : x ≠ y) : σ x * σ y = 0 := by
    obtain ⟨Ω, _, E, o₁, o₂, ho, hp₁, hp₂⟩ := hdist x y hxy
    exact mul_eq_zero_of_distinguishable (hdens x) (hdens y) E ho hp₁ hp₂
  refine ⟨card_le_sq_of_orthogonal_partialTraceLeft hρR (fun x ↦ (hdens x).nonneg) hpt horth, ?_⟩
  exact (card_le_card_mul_rank_partialTraceLeft hdens hpt horth).trans
    (Nat.mul_le_mul_left _ (Matrix.rank_le_card_width (CStarMatrix.ofMatrix.symm ρ_R)))

/-- **Zero-error superdense coding and Holevo-rank bounds (single joint POVM)**:
if a single joint observable `E` on `A_out × R` decodes every encoded message `x : ι` with
probability `1`, then `|ι| ≤ |A_out| ^ 2` and `|ι| ≤ |A_out| * |R|`. -/
theorem superdense_coding_card_le {A_in R A_out ι : Type*}
    [Fintype A_in] [Fintype R] [Fintype A_out] [Fintype ι] [DecidableEq A_out] [DecidableEq R]
    (ρ_AR : CStarMatrix (A_in × R) (A_in × R) ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ_AR)
    (enc : ι → QuantumInformation.QuantumChannel A_in A_out)
    (E : QuantumInformation.QuantumObservable (A_out × R) ι)
    (hsucc : ∀ x : ι,
      E.prob (((enc x).kronecker (QuantumInformation.QuantumChannel.id R)) ρ_AR) x = 1) :
    Fintype.card ι ≤ (Fintype.card A_out) ^ 2 ∧
      Fintype.card ι ≤ Fintype.card A_out * Fintype.card R := by
  let σ : ι → CStarMatrix (A_out × R) (A_out × R) ℂ :=
    fun x ↦ ((enc x).kronecker (QuantumInformation.QuantumChannel.id R)) ρ_AR
  let ρ_R : CStarMatrix R R ℂ := CStarMatrix.partialTraceLeftCP A_in R ρ_AR
  have hdens (x : ι) : CStarMatrix.IsDensityMatrix (σ x) :=
    ((enc x).kronecker (QuantumInformation.QuantumChannel.id R)).map_isDensityMatrix hρ
  have hρR : CStarMatrix.IsDensityMatrix ρ_R :=
    (QuantumInformation.QuantumChannel.partialTraceLeft A_in R).map_isDensityMatrix hρ
  have hpt (x : ι) : CStarMatrix.partialTraceLeftCP A_out R (σ x) = ρ_R :=
    partialTraceLeftCP_apply_channel_kronecker_id (enc x) ρ_AR
  have horth (x y : ι) (hxy : x ≠ y) : σ x * σ y = 0 :=
    mul_eq_zero_of_distinguishable (hdens x) (hdens y) E hxy (hsucc x) (hsucc y)
  refine ⟨card_le_sq_of_orthogonal_partialTraceLeft hρR (fun x ↦ (hdens x).nonneg) hpt horth, ?_⟩
  exact (card_le_card_mul_rank_partialTraceLeft hdens hpt horth).trans
    (Nat.mul_le_mul_left _ (Matrix.rank_le_card_width (CStarMatrix.ofMatrix.symm ρ_R)))

/-- **Unentangled / trivial-reference Holevo specialization**: when the reference system `R` is a
subsingleton (`|R| = 1`), zero-error signaling supports at most `|A_out|` messages. -/
theorem superdense_coding_card_le_unentangled {A_in R A_out ι : Type*}
    [Fintype A_in] [Fintype R] [Fintype A_out] [Fintype ι]
    [DecidableEq A_out] [DecidableEq R] [Subsingleton R]
    (ρ_AR : CStarMatrix (A_in × R) (A_in × R) ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ_AR)
    (enc : ι → QuantumInformation.QuantumChannel A_in A_out)
    (E : QuantumInformation.QuantumObservable (A_out × R) ι)
    (hsucc : ∀ x : ι,
      E.prob (((enc x).kronecker (QuantumInformation.QuantumChannel.id R)) ρ_AR) x = 1) :
    Fintype.card ι ≤ Fintype.card A_out := by
  have hneR : Nonempty R := ⟨hρ.nonempty.some.2⟩
  have hcard : Fintype.card R = 1 := Fintype.card_eq_one_iff.mpr
    ⟨hneR.some, fun r ↦ Subsingleton.elim r hneR.some⟩
  have hle := (superdense_coding_card_le ρ_AR hρ enc E hsucc).2
  simpa [hcard] using hle

end SuperdenseCodingBounds

section SaturationWitness

private def bellVec : (Fin 2 × Fin 2) → ℂ :=
  fun p ↦ if p.1 = p.2 then (Real.sqrt 2 : ℂ)⁻¹ else 0

private def bellUnitary (x : Fin 2 × Fin 2) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    if i = j + x.1 then (if x.2 = 1 ∧ j = 1 then (-1 : ℂ) else 1) else 0)

private def bellMsgVec (x : Fin 2 × Fin 2) : (Fin 2 × Fin 2) → ℂ :=
  fun p ↦ if p.1 = p.2 + x.1 then
    (if x.2 = 1 ∧ p.2 = 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹) else 0

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hsq]

private lemma star_inv_sqrt_two :
    star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

private lemma bellUnitary_isometry (x : Fin 2 × Fin 2) :
    (bellUnitary x).conjTranspose * bellUnitary x = 1 := by
  ext i j
  rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> simp [bellUnitary]

private def bellEnc (x : Fin 2 × Fin 2) : QuantumInformation.QuantumChannel (Fin 2) (Fin 2) :=
  QuantumInformation.QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ bellUnitary x)
    (by rw [Fintype.sum_unique]; exact bellUnitary_isometry x)

private lemma bellState_isDensityMatrix :
    CStarMatrix.IsDensityMatrix (CStarMatrix.pureState bellVec) := by
  refine CStarMatrix.isDensityMatrix_pureState ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [bellVec, inv_sqrt_two_mul_self]
  norm_num

private lemma bellEnc_apply_bellState (x : Fin 2 × Fin 2) :
    ((bellEnc x).kronecker (QuantumInformation.QuantumChannel.id (Fin 2)))
        (CStarMatrix.pureState bellVec) =
      CStarMatrix.pureState (bellMsgVec x) := by
  have hρ : CStarMatrix.pureState bellVec =
      (2 : ℂ)⁻¹ • (CStarMatrix.stdBasis ((0 : Fin 2), (0 : Fin 2)) (0, 0) +
        CStarMatrix.stdBasis ((0 : Fin 2), (0 : Fin 2)) (1, 1) +
        CStarMatrix.stdBasis ((1 : Fin 2), (1 : Fin 2)) (0, 0) +
        CStarMatrix.stdBasis ((1 : Fin 2), (1 : Fin 2)) (1, 1)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [bellVec, inv_sqrt_two_mul_self]
  have hchan (i j : Fin 2) :
      bellEnc x (CStarMatrix.stdBasis i j) =
        bellUnitary x * CStarMatrix.stdBasis i j * (bellUnitary x).conjTranspose := by
    simp [bellEnc]
  rw [hρ, map_smul, map_add, map_add, map_add]
  simp only [← QuantumInformation.QuantumChannel.toCP_apply,
    QuantumInformation.QuantumChannel.toCP_kronecker,
    CompletelyPositiveMap.kronecker_stdBasis, QuantumInformation.QuantumChannel.toCP_id,
    CompletelyPositiveMap.id_apply]
  simp only [QuantumInformation.QuantumChannel.toCP_apply, hchan]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases x <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bellUnitary, bellMsgVec, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self]

private def bellObservable :
    QuantumInformation.QuantumObservable (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  QuantumInformation.QuantumObservable.mk
    (fun x ↦ CStarMatrix.pureState (bellMsgVec x))
    (fun x ↦ CStarMatrix.pureState_nonneg (bellMsgVec x))
    (by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      rw [CStarMatrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        simp [bellMsgVec, inv_sqrt_two_mul_self] <;> norm_num)

/-- **Non-vacuity and saturation witness on `Fin 2`**: a maximally entangled two-qubit Bell state
with local Pauli encodings and Bell-basis measurement achieves exact saturation `4 = 2 ^ 2` of
`superdense_coding_card_le`. -/
theorem exists_superdense_coding_saturation_fin_two :
    ∃ (ρ_AR : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (_ : CStarMatrix.IsDensityMatrix ρ_AR)
      (enc : (Fin 2 × Fin 2) → QuantumInformation.QuantumChannel (Fin 2) (Fin 2))
      (E : QuantumInformation.QuantumObservable (Fin 2 × Fin 2) (Fin 2 × Fin 2)),
      (∀ x, E.prob (((enc x).kronecker (QuantumInformation.QuantumChannel.id (Fin 2))) ρ_AR) x = 1)
        ∧ Fintype.card (Fin 2 × Fin 2) = (Fintype.card (Fin 2)) ^ 2 := by
  refine ⟨CStarMatrix.pureState bellVec, bellState_isDensityMatrix, bellEnc, bellObservable,
    fun x ↦ ?_, by decide⟩
  rw [bellEnc_apply_bellState, QuantumInformation.QuantumObservable.prob_apply]
  change CStarMatrix.trace (CStarMatrix.pureState (bellMsgVec x) *
    CStarMatrix.pureState (bellMsgVec x)) = 1
  rw [CStarMatrix.trace_def]
  simp only [Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.pureState_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  fin_cases x <;> simp [bellMsgVec, inv_sqrt_two_mul_self] <;> norm_num

end SaturationWitness

end

end Papers.arxiv_2605_19248
