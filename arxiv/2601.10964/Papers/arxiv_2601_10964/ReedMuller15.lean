module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, Ramin
   Ayanzadeh, "Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation",
   arXiv:2601.10964, https://arxiv.org/abs/2601.10964. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10964.GenericGates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `[[15, 1, 3]]` Punctured Quantum Reed–Muller Code and Transversal Logical `T` Gate

This module constructs the canonical `[[15, 1, 3]]` punctured quantum Reed–Muller triorthogonal
CSS code (`RM(1, 4)^*` / `RM(2, 4)^*`, cited in Papadopoulos and Ayanzadeh, `arXiv:2601.10964`,
`main.tex:86, 246`) as an explicit `EncodedQubit (Fin 15)`, proves its exact parameters `k = 1`
and `d = 3`, and proves that physical transversal `(T†)^{⊗ 15}` implements the exact logical `T`
gate `phaseTUnitary` (matching `Cslib.Quantum.Gate.phaseT`) on all encoded states.

## Main definitions

* `Papers.arxiv_2601_10964.rm15HX`, `Papers.arxiv_2601_10964.rm15HZ`,
  `Papers.arxiv_2601_10964.reedMuller15CSS`, `Papers.arxiv_2601_10964.reedMuller15Code`:
  CSS parity-check matrices and stabilizer code for `[[15, 1, 3]]`.
* `Papers.arxiv_2601_10964.rm15LogX`, `Papers.arxiv_2601_10964.rm15LogZ`,
  `Papers.arxiv_2601_10964.rm15Ket0`, `Papers.arxiv_2601_10964.reedMuller15Encoded`:
  weight-7 `X̄`, weight-3 `Z̄`, explicit `|0_L⟩` codeword, and `EncodedQubit (Fin 15)`.
* `Papers.arxiv_2601_10964.transversalTDagger15`: physical transversal `(T†)^{⊗ 15}` unitary
  on `QubitHilbert (Fin 15)`.

## Main results

* `Papers.arxiv_2601_10964.numLogicalQubits_reedMuller15Code`: `reedMuller15Code` encodes
  `1` logical qubit.
* `Papers.arxiv_2601_10964.minDist_reedMuller15Code`: `reedMuller15Code.minDist = 3`.
* `Papers.arxiv_2601_10964.transversalTDagger15_encode`: physical transversal `(T†)^{⊗ 15}`
  implements the exact logical `T` gate `phaseTUnitary` on `reedMuller15Encoded`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10964

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open Cslib.Quantum
open scoped BigOperators

private lemma zmod2_cases_rm (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_add_self_rm (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma pauliX_mul_pauliZ_of_dot_one_rm {ι : Type*} [Fintype ι]
    {u v : ι → ZMod 2} (hdot : (∑ q : ι, v q * u q) = 1) :
    PauliOp.pauliX u * PauliOp.pauliZ v =
      PauliOp.negOne * (PauliOp.pauliZ v * PauliOp.pauliX u) := by
  apply PauliOp.ext
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, PauliOp.phase_pauliX,
      PauliOp.phase_pauliZ, PauliOp.zVec_pauliX, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      PauliOp.xVec_pauliX, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
      Nat.cast_zero, zero_add, add_zero, hdot]
    decide
  · ext q; simp [add_comm]
  · ext q; simp [add_comm]

/-- Centralizer characterization for a CSS stabilizer code. -/
theorem mem_centralizer_css_iff {rowX rowZ ι : Type*}
    [Fintype rowX] [Fintype rowZ] [Fintype ι] [DecidableEq ι]
    (C : InformationTheory.Coding.CSSCode rowX rowZ ι) (P : PauliOp ι) :
    P ∈ C.toStabilizerCode.centralizer ↔ C.hZ *ᵥ P.xVec = 0 ∧ C.hX *ᵥ P.zVec = 0 := by
  classical
  rw [StabilizerCode.mem_centralizer_iff_symplecticInner]
  constructor
  · intro h
    constructor
    · ext j
      have hj := h (fun q ↦ (0, C.hZ j q))
        (CSSCode.mem_symplecticSubspace_toStabilizerCode_iff.mpr
          ⟨C.hX.generatedBy.zero_mem,
            Matrix.mem_generatedBy_iff.mpr ⟨Pi.single j 1, by
              ext q
              simp only [Matrix.vecMul, dotProduct]
              rw [Finset.sum_eq_single j]
              · simp
              · intro r _ hr; simp [Pi.single_eq_of_ne hr]
              · intro hmem; exact (hmem (mem_univ _)).elim⟩⟩)
      rw [PauliOp.symplecticInner_def] at hj
      simpa [PauliOp.symplecticVec_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
    · ext i
      have hi := h (fun q ↦ (C.hX i q, 0))
        (CSSCode.mem_symplecticSubspace_toStabilizerCode_iff.mpr
          ⟨Matrix.mem_generatedBy_iff.mpr ⟨Pi.single i 1, by
              ext q
              simp only [Matrix.vecMul, dotProduct]
              rw [Finset.sum_eq_single i]
              · simp
              · intro r _ hr; simp [Pi.single_eq_of_ne hr]
              · intro hmem; exact (hmem (mem_univ _)).elim⟩,
            C.hZ.generatedBy.zero_mem⟩)
      rw [PauliOp.symplecticInner_def] at hi
      simpa [PauliOp.symplecticVec_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
  · rintro ⟨hx, hz⟩ u hu
    rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hu
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hu.1
    obtain ⟨b, hb⟩ := Matrix.mem_generatedBy_iff.mp hu.2
    rw [PauliOp.symplecticInner_def]
    have h1 : (∑ q : ι, (u q).1 * P.zVec q) = 0 := by
      have hsub : (∑ q : ι, (u q).1 * P.zVec q) =
          ∑ i : rowX, a i * (C.hX *ᵥ P.zVec) i := by
        simp_rw [← congrFun ha]
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsub, hz]; simp
    have h2 : (∑ q : ι, (u q).2 * P.xVec q) = 0 := by
      have hsub : (∑ q : ι, (u q).2 * P.xVec q) =
          ∑ j : rowZ, b j * (C.hZ *ᵥ P.xVec) j := by
        simp_rw [← congrFun hb]
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsub, hx]; simp
    simp only [PauliOp.symplecticVec_apply, Finset.sum_add_distrib, h1, h2, add_zero]

private lemma mulVec_eq_sum_col_rm {m n : Type*} [Fintype n]
    (A : Matrix m n (ZMod 2)) (v : n → ZMod 2) :
    A *ᵥ v = ∑ j : n, v j • A.col j := by
  ext r
  simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]

/-- Any parity-check matrix over `ZMod 2` with distinct nonzero columns has kernel
distance `≥ 3`. -/
theorem min_weight_three_of_distinct_nonzero_cols {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hcol0 : ∀ j : Fin n, H.col j ≠ 0)
    (hcolInj : Function.Injective H.col)
    {v : Fin n → ZMod 2} (hv0 : v ≠ 0) (hmul : H *ᵥ v = 0) :
    3 ≤ hammingNorm v := by
  by_contra hlt
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hScard : S.card = hammingNorm v := rfl
  have hSpos : 1 ≤ S.card := by
    rw [hScard]
    exact hammingNorm_pos_iff.mpr hv0
  have hsum : H *ᵥ v = ∑ j ∈ S, H.col j := by
    rw [mulVec_eq_sum_col_rm]
    have hsub : ∑ j : Fin n, v j • H.col j = ∑ j ∈ S, v j • H.col j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).symm
      have hvj : v j = 0 := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hjS
      simp [hvj]
    rw [hsub]
    refine Finset.sum_congr rfl fun j hjS ↦ ?_
    have hvj : v j ≠ 0 := (Finset.mem_filter.mp hjS).2
    rcases zmod2_cases_rm (v j) with h0 | h1
    · exact absurd h0 hvj
    · simp [h1]
  rw [hmul] at hsum
  rcases Nat.lt_or_eq_of_le (show S.card ≤ 2 by omega) with h1 | h2
  · have hS1 : S.card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS1
    rw [hj, Finset.sum_singleton] at hsum
    exact hcol0 j hsum.symm
  · obtain ⟨j₁, j₂, hjne, hj⟩ := Finset.card_eq_two.mp h2
    rw [hj, Finset.sum_pair hjne] at hsum
    have heq : H.col j₁ = H.col j₂ := by
      have hadd := congrArg (· + H.col j₂) hsum
      have h2col : H.col j₂ + H.col j₂ = 0 := by ext r; exact zmod2_add_self_rm _
      simpa only [zero_add, add_assoc, h2col, add_zero] using hadd.symm
    exact hjne (hcolInj heq)

private lemma vecMul_dot_vecMul_eq_zero {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n (ZMod 2)) (B : Matrix m₂ n (ZMod 2)) (hAB : A * Bᵀ = 0)
    (a : m₁ → ZMod 2) (b : m₂ → ZMod 2) :
    (∑ q : n, (a ᵥ* A) q * (b ᵥ* B) q) = 0 := by
  have hsum : (∑ q : n, (a ᵥ* A) q * (b ᵥ* B) q) =
      ∑ i : m₁, ∑ j : m₂, a i * b j * (A * Bᵀ) i j := by
    calc (∑ q : n, (a ᵥ* A) q * (b ᵥ* B) q)
        = ∑ q : n, ∑ i : m₁, ∑ j : m₂, a i * A i q * (b j * B j q) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ i : m₁, ∑ q : n, ∑ j : m₂, a i * A i q * (b j * B j q) := Finset.sum_comm
      _ = ∑ i : m₁, ∑ j : m₂, ∑ q : n, a i * A i q * (b j * B j q) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : m₁, ∑ j : m₂, a i * b j * (A * Bᵀ) i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum, hAB]; simp

/-- `X`-stabilizer parity-check matrix of the `[[15, 1, 3]]` punctured quantum Reed–Muller CSS code
(`RM(1, 4)^*`): 4 linear evaluation functions on `Fin 15 ≃ (Fin 4 → ZMod 2) \ {0}`. -/
def rm15HX : Matrix (Fin 4) (Fin 15) (ZMod 2) :=
  Matrix.of fun i q ↦ if (q.val + 1).testBit i.val then 1 else 0

/-- `Z`-stabilizer parity-check matrix of the `[[15, 1, 3]]` punctured quantum Reed–Muller CSS code
(`RM(2, 4)^*`): the 4 linear evaluation functions plus all 6 pairwise quadratic products. -/
def rm15HZ : Matrix (Fin 10) (Fin 15) (ZMod 2) :=
  Matrix.of fun r q ↦
    let v := q.val + 1
    match r.val with
    | 0 => if v.testBit 0 then 1 else 0
    | 1 => if v.testBit 1 then 1 else 0
    | 2 => if v.testBit 2 then 1 else 0
    | 3 => if v.testBit 3 then 1 else 0
    | 4 => if v.testBit 0 && v.testBit 1 then 1 else 0
    | 5 => if v.testBit 0 && v.testBit 2 then 1 else 0
    | 6 => if v.testBit 0 && v.testBit 3 then 1 else 0
    | 7 => if v.testBit 1 && v.testBit 2 then 1 else 0
    | 8 => if v.testBit 1 && v.testBit 3 then 1 else 0
    | _ => if v.testBit 2 && v.testBit 3 then 1 else 0

/-- The `[[15, 1, 3]]` punctured quantum Reed–Muller triorthogonal CSS code (`main.tex:86, 246`). -/
def reedMuller15CSS : InformationTheory.Coding.CSSCode (Fin 4) (Fin 10) (Fin 15) where
  hX := rm15HX
  hZ := rm15HZ
  orth := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The `[[15, 1, 3]]` punctured quantum Reed–Muller stabilizer code. -/
def reedMuller15Code : StabilizerCode (Fin 15) := reedMuller15CSS.toStabilizerCode

private lemma rank_rm15HX : rm15HX.rank = 4 := by
  have hle : rm15HX.rank ≤ 4 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height rm15HX
  let e : Fin 4 ↪ Fin 15 := ⟨![0, 1, 3, 7], by decide⟩
  have hsub : rm15HX.submatrix id e = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hge : 4 ≤ rm15HX.rank := by
    have hr := Matrix.rank_submatrix_le rm15HX id e
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  omega

private lemma rank_rm15HZ : rm15HZ.rank = 10 := by
  have hle : rm15HZ.rank ≤ 10 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height rm15HZ
  let e : Fin 10 ↪ Fin 15 := ⟨![0, 1, 3, 7, 2, 4, 8, 5, 9, 11], by decide⟩
  let S : Matrix (Fin 10) (Fin 10) (ZMod 2) := rm15HZ.submatrix id e
  have hSsq : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hge : 10 ≤ rm15HZ.rank := by
    have h1 : (1 : Matrix (Fin 10) (Fin 10) (ZMod 2)).rank = 10 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    have h2 : (S * S).rank ≤ S.rank := Matrix.rank_mul_le_left S S
    have h3 : S.rank ≤ rm15HZ.rank := Matrix.rank_submatrix_le rm15HZ id e
    rw [hSsq, h1] at h2
    exact le_trans h2 h3
  omega

theorem numLogicalQubits_reedMuller15Code : reedMuller15Code.numLogicalQubits = 1 := by
  rw [reedMuller15Code, CSSCode.numLogicalQubits_toStabilizerCode]
  simp only [reedMuller15CSS, Fintype.card_fin, rank_rm15HX, rank_rm15HZ]

/-- Weight-7 logical `X̄` of the `[[15, 1, 3]]` punctured quantum Reed–Muller code (complement of
the linear codeword `L_0`: all `q` with bit 0 of `q + 1` equal to `0`). -/
def rm15LogX : PauliOp (Fin 15) :=
  PauliOp.pauliX (fun q : Fin 15 ↦ if (q.val + 1).testBit 0 then 0 else 1)

/-- Weight-3 logical `Z̄ = Z_0 Z_1 Z_2` (at nonzero labels `1, 2, 3`) of the `[[15, 1, 3]]`
punctured quantum Reed–Muller code. -/
def rm15LogZ : PauliOp (Fin 15) :=
  PauliOp.pauliZ (fun q : Fin 15 ↦ if q.val < 3 then 1 else 0)

theorem weight_rm15LogX : rm15LogX.weight = 7 := by
  have hs : rm15LogX.support = ({1, 3, 5, 7, 9, 11, 13} : Finset (Fin 15)) := by
    ext q
    simp only [PauliOp.mem_support_iff, rm15LogX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
      Pi.zero_apply]
    fin_cases q <;> decide
  rw [PauliOp.weight_def, hs]; decide

theorem weight_rm15LogZ : rm15LogZ.weight = 3 := by
  have hs : rm15LogZ.support = ({0, 1, 2} : Finset (Fin 15)) := by
    ext q
    simp only [PauliOp.mem_support_iff, rm15LogZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      Pi.zero_apply]
    fin_cases q <;> decide
  rw [PauliOp.weight_def, hs]; decide

theorem rm15LogX_mem_centralizer : rm15LogX ∈ reedMuller15Code.centralizer := by
  rw [reedMuller15Code, mem_centralizer_css_iff]
  refine ⟨?_, by simp [rm15LogX]⟩
  ext i
  simp only [reedMuller15CSS, rm15LogX, PauliOp.xVec_pauliX]
  fin_cases i <;> decide

theorem rm15LogZ_mem_centralizer : rm15LogZ ∈ reedMuller15Code.centralizer := by
  rw [reedMuller15Code, mem_centralizer_css_iff]
  refine ⟨by simp [rm15LogZ], ?_⟩
  ext i
  simp only [reedMuller15CSS, rm15LogZ, PauliOp.zVec_pauliZ]
  fin_cases i <;> decide

theorem rm15LogX_mul_logZ :
    rm15LogX * rm15LogZ = PauliOp.negOne * (rm15LogZ * rm15LogX) :=
  pauliX_mul_pauliZ_of_dot_one_rm (by decide)

private lemma rm15_coord_proj (c : Fin 4 → ZMod 2) (i : Fin 4) :
    (c ᵥ* rm15HX) (![0, 1, 3, 7] i) = c i := by
  have hdec : ∀ (a0 a1 a2 a3 : ZMod 2) (j : Fin 4),
      ((![a0, a1, a2, a3] : Fin 4 → ZMod 2) ᵥ* rm15HX) (![0, 1, 3, 7] j) =
        ![a0, a1, a2, a3] j := by
    decide
  have hc : c = ![c 0, c 1, c 2, c 3] := by ext k; fin_cases k <;> rfl
  have h := hdec (c 0) (c 1) (c 2) (c 3) i
  rw [← hc] at h
  exact h

private def rm15Coords (x : Fin 15 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![x 0, x 1, x 3, x 7]

private lemma rm15_mem_generatedBy_iff (x : Fin 15 → ZMod 2) :
    x ∈ rm15HX.generatedBy ↔ rm15Coords x ᵥ* rm15HX = x := by
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : rm15Coords (c ᵥ* rm15HX) = c := by
      ext i
      fin_cases i
      · exact rm15_coord_proj c 0
      · exact rm15_coord_proj c 1
      · exact rm15_coord_proj c 2
      · exact rm15_coord_proj c 3
    rw [hc]
  · intro hx
    exact ⟨rm15Coords x, hx⟩

private lemma rm15_vecMul_injective :
    Function.Injective (fun c : Fin 4 → ZMod 2 ↦ c ᵥ* rm15HX) := by
  intro c₁ c₂ h
  funext i
  have h1 := congrFun h (![0, 1, 3, 7] i)
  dsimp only at h1
  rw [rm15_coord_proj, rm15_coord_proj] at h1
  exact h1

/-- Explicit normalized `|0_L⟩` codeword of the `[[15, 1, 3]]` punctured quantum Reed–Muller code:
equal superposition `(1 / 4) ∑_{x ∈ row(rm15HX)} |x⟩` over the 16 `X`-stabilizer bit-strings. -/
def rm15Ket0 : QubitHilbert (Fin 15) :=
  WithLp.toLp 2 fun x : Fin 15 → ZMod 2 ↦
    if rm15Coords x ᵥ* rm15HX = x then (1 / 4 : ℂ) else 0

private lemma rm15_generatedBy_card :
    (Finset.univ.filter fun x : Fin 15 → ZMod 2 ↦ rm15Coords x ᵥ* rm15HX = x).card = 16 := by
  have heq : (Finset.univ.filter fun x : Fin 15 → ZMod 2 ↦ rm15Coords x ᵥ* rm15HX = x) =
      Finset.univ.image (fun c : Fin 4 → ZMod 2 ↦ c ᵥ* rm15HX) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      ← rm15_mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  rw [heq, Finset.card_image_of_injective _ rm15_vecMul_injective]
  simp

private lemma norm_rm15Ket0 : ‖rm15Ket0‖ = 1 := by
  have hsq : ‖rm15Ket0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [rm15Ket0, WithLp.ofLp_toLp, apply_ite norm, norm_zero,
      apply_ite (fun t : ℝ ↦ t ^ 2), zero_pow two_ne_zero]
    rw [← Finset.sum_filter, Finset.sum_const, rm15_generatedBy_card]
    norm_num
  nlinarith [norm_nonneg rm15Ket0]

private lemma rm15_row_dot_hz (c : Fin 4 → ZMod 2) (z : Fin 15 → ZMod 2)
    (hz : z ∈ rm15HZ.generatedBy) :
    (∑ q : Fin 15, z q * (c ᵥ* rm15HX) q) = 0 := by
  obtain ⟨d, rfl⟩ := Matrix.mem_generatedBy_iff.mp hz
  have horth : rm15HZ * rm15HXᵀ = 0 := by
    ext r i; fin_cases r <;> fin_cases i <;> decide
  exact vecMul_dot_vecMul_eq_zero rm15HZ rm15HX horth d c

private lemma prod_neg_one_zmod2 (s : Finset (Fin 15)) (f : Fin 15 → ZMod 2) :
    (∏ q ∈ s, (-1 : ℂ) ^ (f q).val) = (-1 : ℂ) ^ (∑ q ∈ s, f q).val := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih]
    rcases zmod2_cases_rm (f a) with h1 | h1 <;>
      rcases zmod2_cases_rm (∑ q ∈ t, f q) with h2 | h2 <;>
      simp [h1, h2, zmod2_add_self_rm, ZMod.val_one]

private lemma rm15Ket0_mem_codeSubspace : rm15Ket0 ∈ reedMuller15Code.codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff]
  intro P hP
  rw [reedMuller15Code, CSSCode.mem_stabilizer_toStabilizerCode_iff] at hP
  rcases hP with ⟨hph, hx, hz⟩
  simp only [reedMuller15CSS] at hx hz
  ext x
  rw [pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, hph, ZMod.val_zero, pow_zero,
    one_mul]
  let v₀ := x + P.xVec
  have hv₀ : x = v₀ + P.xVec := by ext q; simp [v₀, add_assoc, zmod2_add_self_rm]
  rw [Finset.sum_eq_single v₀]
  · rw [ite_eq_left hv₀]
    have hiff : v₀ ∈ rm15HX.generatedBy ↔ x ∈ rm15HX.generatedBy := by
      constructor
      · intro h; rw [hv₀]; exact rm15HX.generatedBy.add_mem h hx
      · intro h; exact rm15HX.generatedBy.add_mem h hx
    by_cases hmem : x ∈ rm15HX.generatedBy
    · have hmem' : v₀ ∈ rm15HX.generatedBy := hiff.mpr hmem
      have hmemc : rm15Coords x ᵥ* rm15HX = x := (rm15_mem_generatedBy_iff x).mp hmem
      have hmemc' : rm15Coords v₀ ᵥ* rm15HX = v₀ := (rm15_mem_generatedBy_iff v₀).mp hmem'
      obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hmem'
      have hdot : (∑ q : Fin 15, P.zVec q * v₀ q) = 0 := by
        rw [← hc]; exact rm15_row_dot_hz c P.zVec hz
      have hprod1 : (∏ q : Fin 15, (-1 : ℂ) ^ (P.zVec q * v₀ q).val) = 1 := by
        rw [prod_neg_one_zmod2, hdot]; simp
      simp only [rm15Ket0, WithLp.ofLp_toLp, hmemc, hmemc', ↓reduceIte, hprod1, one_mul]
    · have hmem' : v₀ ∉ rm15HX.generatedBy := fun h ↦ hmem (hiff.mp h)
      have hmemc : rm15Coords x ᵥ* rm15HX ≠ x := mt (rm15_mem_generatedBy_iff x).mpr hmem
      have hmemc' : rm15Coords v₀ ᵥ* rm15HX ≠ v₀ := mt (rm15_mem_generatedBy_iff v₀).mpr hmem'
      simp only [rm15Ket0, WithLp.ofLp_toLp, hmemc, hmemc', ↓reduceIte, mul_zero]
  · intro v _ hv
    have hne : x ≠ v + P.xVec := fun h ↦ hv (by
      ext q; have := congrFun h q; simp [v₀, this, add_assoc, zmod2_add_self_rm])
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

private lemma rm15LogZ_ket0 : rm15LogZ.toLin rm15Ket0 = rm15Ket0 := by
  ext x
  rw [pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, rm15LogZ, PauliOp.phase_pauliZ,
    PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, one_mul, add_zero]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, rm15Ket0, WithLp.ofLp_toLp]
    by_cases hmem : rm15Coords x ᵥ* rm15HX = x
    · rw [ite_eq_left hmem]
      obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp ((rm15_mem_generatedBy_iff x).mpr hmem)
      have hdot :
          (∑ q : Fin 15, (if q.val < 3 then (1 : ZMod 2) else 0) * (c ᵥ* rm15HX) q) = 0 := by
        have hdec : ∀ (a0 a1 a2 a3 : ZMod 2),
            (∑ q : Fin 15,
              (if q.val < 3 then (1 : ZMod 2) else 0) *
                ((![a0, a1, a2, a3] : Fin 4 → ZMod 2) ᵥ* rm15HX) q) = 0 := by
          decide
        have hceq : c = ![c 0, c 1, c 2, c 3] := by ext i; fin_cases i <;> rfl
        rw [hceq]; exact hdec (c 0) (c 1) (c 2) (c 3)
      rw [prod_neg_one_zmod2, hdot]; simp
    · rw [ite_eq_right hmem, mul_zero]
  · intro v _ hv; simp [Ne.symm hv]
  · intro h; exact (h (mem_univ _)).elim

/-- Canonical `EncodedQubit` realization of the `[[15, 1, 3]]` punctured quantum Reed–Muller CSS
code (`main.tex:86, 246`), with explicit `|0_L⟩ = rm15Ket0`. -/
def reedMuller15Encoded : EncodedQubit (Fin 15) where
  code := reedMuller15Code
  num_logical := numLogicalQubits_reedMuller15Code
  logX := rm15LogX
  logZ := rm15LogZ
  logX_mem_centralizer := rm15LogX_mem_centralizer
  logZ_mem_centralizer := rm15LogZ_mem_centralizer
  logX_mul_self := by ext q <;> simp [rm15LogX, zmod2_add_self_rm]
  logZ_mul_self := by ext q <;> simp [rm15LogZ, zmod2_add_self_rm]
  logX_mul_logZ := rm15LogX_mul_logZ
  ket0 := rm15Ket0
  ket0_mem := rm15Ket0_mem_codeSubspace
  norm_ket0 := norm_rm15Ket0
  logZ_ket0 := rm15LogZ_ket0

@[simp]
theorem code_reedMuller15Encoded : reedMuller15Encoded.code = reedMuller15Code := by rfl

@[simp]
theorem logX_reedMuller15Encoded : reedMuller15Encoded.logX = rm15LogX := by rfl

@[simp]
theorem logZ_reedMuller15Encoded : reedMuller15Encoded.logZ = rm15LogZ := by rfl

/-- The `[[15, 1, 3]]` punctured quantum Reed–Muller code has exact quantum minimum distance `3`. -/
theorem minDist_reedMuller15Code : reedMuller15Code.minDist = 3 := by
  have hcol0 : ∀ j : Fin 15, rm15HX.col j ≠ 0 := by intro j; fin_cases j <;> decide
  have hcolInj : Function.Injective rm15HX.col := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h (by decide)
  have hge : 3 ≤ reedMuller15Code.minDist := by
    rw [reedMuller15Code.le_minDist_iff (by rw [numLogicalQubits_reedMuller15Code]; omega)]
    intro E hE
    rw [StabilizerCode.isNontrivialLogical_def] at hE
    rcases hE with ⟨hcent, hnotSymp⟩
    rw [reedMuller15Code, mem_centralizer_css_iff] at hcent
    have hx_hx : rm15HX *ᵥ E.xVec = 0 := by
      ext i
      have hi := congrFun hcent.1 ⟨i.val, by omega⟩
      fin_cases i <;> simpa [reedMuller15CSS, Matrix.mulVec, dotProduct, rm15HX, rm15HZ] using hi
    by_cases hx0 : E.xVec = 0
    · have hz0 : E.zVec ≠ 0 := by
        intro hz
        apply hnotSymp
        have hs0 : E.symplecticVec = 0 := by ext q <;> simp [hx0, hz]
        exact hs0 ▸ reedMuller15Code.symplecticSubspace.zero_mem
      have h3 := min_weight_three_of_distinct_nonzero_cols rm15HX hcol0 hcolInj hz0 hcent.2
      calc 3 ≤ hammingNorm E.zVec := h3
        _ ≤ E.weight := by
            rw [PauliOp.weight_def]
            refine Finset.card_le_card fun q hq ↦ ?_
            rw [PauliOp.mem_support_iff]; exact .inr (Finset.mem_filter.mp hq).2
    · have h3 := min_weight_three_of_distinct_nonzero_cols rm15HX hcol0 hcolInj hx0 hx_hx
      calc 3 ≤ hammingNorm E.xVec := h3
        _ ≤ E.weight := by
            rw [PauliOp.weight_def]
            refine Finset.card_le_card fun q hq ↦ ?_
            rw [PauliOp.mem_support_iff]; exact .inl (Finset.mem_filter.mp hq).2
  have hle : reedMuller15Code.minDist ≤ 3 := by
    have hlog : reedMuller15Code.IsNontrivialLogical rm15LogZ :=
      isNontrivialLogical_of_anticomm rm15LogZ_mem_centralizer rm15LogX_mem_centralizer
        (by
          have h := congrArg (PauliOp.negOne * ·) rm15LogX_mul_logZ
          have hneg : PauliOp.negOne (ι := Fin 15) * PauliOp.negOne = 1 := by
            apply PauliOp.ext
            · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
                PauliOp.xVec_negOne, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
                ZMod.val_zero, Nat.cast_zero, PauliOp.phase_one]
              decide
            · ext q; simp
            · ext q; simp
          rw [← mul_assoc PauliOp.negOne PauliOp.negOne, hneg, one_mul] at h
          exact h.symm)
    exact weight_rm15LogZ ▸ reedMuller15Code.minDist_le_weight hlog
  omega

/-- Physical transversal `(T†)^{⊗ 15}` unitary on `QubitHilbert (Fin 15)`: multiplies each
computational-basis state `|x⟩` by `exp(-i (π / 4) · wt(x))`. -/
def transversalTDagger15 : Matrix.unitaryGroup (Fin 15 → ZMod 2) ℂ :=
  ⟨Matrix.diagonal fun x : Fin 15 → ZMod 2 ↦
      Complex.exp (-Complex.I * (Real.pi / 4) * ((∑ q : Fin 15, (x q).val : ℕ) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 :
            (starRingEnd ℂ) (-Complex.I * ((Real.pi : ℂ) / 4) *
                ((∑ q : Fin 15, (x q).val : ℕ) : ℂ)) +
              (-Complex.I * ((Real.pi : ℂ) / 4) *
                ((∑ q : Fin 15, (x q).val : ℕ) : ℂ)) = 0 := by
          simp only [map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast,
            map_ofNat]
          ring
        rw [h0, Complex.exp_zero]
      · simp [hxy]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (mem_univ _)).elim⟩

private lemma rm15_even_weight_mod_eight (c : Fin 4 → ZMod 2) :
    (∑ q : Fin 15, ((c ᵥ* rm15HX) q).val) % 8 = 0 := by
  have hdec : ∀ (a0 a1 a2 a3 : ZMod 2),
      (∑ q : Fin 15, (((![a0, a1, a2, a3] : Fin 4 → ZMod 2) ᵥ* rm15HX) q).val) % 8 = 0 := by
    decide
  have hceq : c = ![c 0, c 1, c 2, c 3] := by ext i; fin_cases i <;> rfl
  rw [hceq]; exact hdec (c 0) (c 1) (c 2) (c 3)

private lemma rm15_odd_weight_mod_eight (c : Fin 4 → ZMod 2) :
    (∑ q : Fin 15, ((c ᵥ* rm15HX + rm15LogX.xVec) q).val) % 8 = 7 := by
  simp only [rm15LogX, PauliOp.xVec_pauliX]
  have hdec : ∀ (a0 a1 a2 a3 : ZMod 2),
      (∑ q : Fin 15,
        ((((![a0, a1, a2, a3] : Fin 4 → ZMod 2) ᵥ* rm15HX) +
          fun q : Fin 15 ↦ if (q.val + 1).testBit 0 then (0 : ZMod 2) else 1) q).val) % 8 = 7 := by
    decide
  have hceq : c = ![c 0, c 1, c 2, c 3] := by ext i; fin_cases i <;> rfl
  rw [hceq]; exact hdec (c 0) (c 1) (c 2) (c 3)

private lemma exp_neg_I_pi_div_four_mul_mod8_zero {n : ℕ} (hn : n % 8 = 0) :
    Complex.exp (-Complex.I * (Real.pi / 4) * (n : ℂ)) = 1 := by
  let k : ℕ := n / 8
  have hdiv : n = 8 * k := by omega
  rw [hdiv]
  have harg : -Complex.I * ((Real.pi : ℂ) / 4) * ((8 * k : ℕ) : ℂ) =
      ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_neg_I_pi_div_four_mul_mod8_seven {n : ℕ} (hn : n % 8 = 7) :
    Complex.exp (-Complex.I * (Real.pi / 4) * (n : ℂ)) =
      Complex.exp (Complex.I * (Real.pi / 4)) := by
  let k : ℕ := (n + 1) / 8
  have hdiv : n + 1 = 8 * k := by omega
  have hn_eq : (n : ℂ) = 8 * (k : ℂ) - 1 := by
    have : (n : ℂ) + 1 = 8 * (k : ℂ) := by exact_mod_cast hdiv
    linear_combination this
  rw [hn_eq]
  have harg : -Complex.I * ((Real.pi : ℂ) / 4) * (8 * (k : ℂ) - 1) =
      Complex.I * ((Real.pi : ℂ) / 4) +
        ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Transversal Logical `T` Gate on the `[[15, 1, 3]]` Punctured Quantum Reed–Muller Code
(`main.tex:86, 246`)**: physical transversal `(T†)^{⊗ 15}` implements the exact logical `T` gate
`phaseTUnitary` (matching `Cslib.Quantum.Gate.phaseT`) on `reedMuller15Encoded`. -/
theorem transversalTDagger15_encode (ψ : EuclideanSpace ℂ Bool) :
    unitaryEquiv transversalTDagger15 (reedMuller15Encoded.encode ψ) =
      reedMuller15Encoded.encode (unitaryEquiv phaseTUnitary ψ) := by
  have h0 : unitaryEquiv transversalTDagger15 reedMuller15Encoded.ket0 =
      reedMuller15Encoded.ket0 := by
    ext x
    rw [unitaryEquiv_apply, transversalTDagger15, Matrix.mulVec_diagonal]
    change Complex.exp _ * rm15Ket0.ofLp x = rm15Ket0.ofLp x
    simp only [rm15Ket0, WithLp.ofLp_toLp]
    by_cases hmem : rm15Coords x ᵥ* rm15HX = x
    · rw [ite_eq_left hmem]
      obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp ((rm15_mem_generatedBy_iff x).mpr hmem)
      rw [exp_neg_I_pi_div_four_mul_mod8_zero (rm15_even_weight_mod_eight c), one_mul]
    · rw [ite_eq_right hmem, mul_zero]
  have h1 : unitaryEquiv transversalTDagger15 reedMuller15Encoded.ket1 =
      Complex.exp (Complex.I * (Real.pi / 4)) • reedMuller15Encoded.ket1 := by
    have hk1_ofLp : ∀ x : Fin 15 → ZMod 2,
        reedMuller15Encoded.ket1.ofLp x =
          if rm15Coords (x + rm15LogX.xVec) ᵥ* rm15HX = x + rm15LogX.xVec then (1 / 4 : ℂ) else 0 :=
      fun x ↦ by
        rw [← EncodedQubit.logX_ket0]
        change (rm15LogX.toLin rm15Ket0).ofLp x = _
        rw [pauliToLin_ofLp]
        have hph : rm15LogX.phase = 0 := PauliOp.phase_pauliX _
        have hz : rm15LogX.zVec = 0 := PauliOp.zVec_pauliX _
        simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, hph, hz,
          ZMod.val_zero, pow_zero, Pi.zero_apply, zero_mul, prod_const_one, mul_one]
        let v₀ := x + rm15LogX.xVec
        have hv₀ : x = v₀ + rm15LogX.xVec := by ext q; simp [v₀, add_assoc, zmod2_add_self_rm]
        rw [Finset.sum_eq_single v₀]
        · rw [ite_eq_left hv₀, one_mul]; rfl
        · intro v _ hv
          have hne : x ≠ v + rm15LogX.xVec := fun h ↦ hv (by
            ext q; have := congrFun h q; simp [v₀, this, add_assoc, zmod2_add_self_rm])
          rw [ite_eq_right hne, zero_mul]
        · intro h; exact (h (mem_univ _)).elim
    ext x
    rw [unitaryEquiv_apply, transversalTDagger15, Matrix.mulVec_diagonal, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, hk1_ofLp]
    by_cases hmem : rm15Coords (x + rm15LogX.xVec) ᵥ* rm15HX = x + rm15LogX.xVec
    · rw [ite_eq_left hmem]
      obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp
        ((rm15_mem_generatedBy_iff (x + rm15LogX.xVec)).mpr hmem)
      have hx : x = c ᵥ* rm15HX + rm15LogX.xVec := by
        ext q
        have hq := congrFun hc q
        simp only [Pi.add_apply] at hq ⊢
        rw [hq, add_assoc, zmod2_add_self_rm, add_zero]
      rw [hx, exp_neg_I_pi_div_four_mul_mod8_seven (rm15_odd_weight_mod_eight c)]
    · rw [ite_eq_right hmem, mul_zero, mul_zero]
  rw [EncodedQubit.encode_apply, EncodedQubit.encode_apply, map_add, map_smul, map_smul, h0, h1,
    unitaryEquiv_apply, phaseTUnitary_mulVec, phaseTUnitary_mulVec]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, smul_smul, mul_comm, Complex.ofReal_div,
    Complex.ofReal_ofNat]

end Papers.arxiv_2601_10964
