module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Cao, Bin Zhou, Guang-Ren Duan,
   "Determination of the output injection of invertible linear systems for guaranteeing a
   regular relative degree", arXiv:2609.20018, https://arxiv.org/abs/2609.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockHankelRref
public import PaperLib.Optimization.Control.MimoRelativeDegree
public import PaperLib.Optimization.Control.MimoInvertibility
public import PaperLib.Optimization.Control.MimoOutputTransform
public import Papers.arxiv_2609_20018.BlockSlice
public import Papers.arxiv_2609_20018.Operators

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Preparation: Partitions, Admissible Multipliers, Luenberger Equations, and Expansion

This module develops the preparatory machinery from Sections 3.3 and 5.1 of Cao, Zhou, and Duan
(*Determination of the output injection of invertible linear systems for guaranteeing a regular
relative degree*, `arXiv:2609.20018`):

1. **Block-row partition `ψ_i = ∇ φ_i^{[i]}`**: `psiOfInvertibility`, its sum `∑ ψ_i = m`
   when `invertibilityIndex A B C k = m`, and its identification with the RREF rank differences
   `blockRrefRank - prevBlockRrefRank` (`LAA-submission.tex:1010-1023`).
2. **Admissible `(F, RBlocks)` pairs**: `IsAdmissibleHankelBlocks`, existence via complementary
   subspaces (`exists_admissible_hankel_blocks`), identification of `stackBlocks` with
   `Matrix.vcatBlocks` (`stackBlocks_eq_reindex_vcatBlocks`), nonsingularity of stacked blocks
   (`isUnit_stackBlocks_of_isAdmissible`), `IsAdmissibleRMultiplier`, and existence of admissible
   multipliers with nonsingular trailing block `R_1` (`exists_admissibleRMultiplier`).
3. **Luenberger gain equations**: `LuenbergerCondition`, block-slice
   form (`luenbergerCondition_iff_blockSlice`), and row-wise
   splitting (`luenbergerCondition_row_iff`, `luenbergerCondition_single_iff`).
4. **Section 5.1.1 and 5.1.2 bridges**: specializations of Lemmas 8–12 and the output-injection
   inverse operator `piObs` (`Π_o^{[i]}(L)`) satisfying `Ω_o^{[i]}(L) Π_o^{[i]}(L) = I`.
5. **Section 5.1.5 core expansion**: `rFull_mul_invertibilityMatrix_eq_sMatFull`, the Markov
   expansion `extract_outputInjection_markov_relation`, and the
   `i = 0` base case `outputInjection_base_single`.

## Source correspondence

- `\label{eqn: define psii}` (`LAA-submission.tex:1019-1021`):
  `psiOfInvertibility`, `sum_psiOfInvertibility`, `psiOfInvertibility_eq_blockRrefRank_sub`.
- `\label{eqn: RQi=G1~n}`, `\label{eqn: partition R}` (`LAA-submission.tex:1024-1047`):
  `IsAdmissibleHankelBlocks`, `exists_admissible_hankel_blocks`,
  `stackBlocks_eq_reindex_vcatBlocks`, `isUnit_stackBlocks_of_isAdmissible`,
  `IsAdmissibleRMultiplier`, `isUnit_RBlocks_one_of_isAdmissible`,
  `exists_admissibleRMultiplier`.
- `\label{eqn: main result}`, `\label{eqn: rewrite main result}`
  (`LAA-submission.tex:1103-1107, 1859-1863`):
  `LuenbergerCondition`, `luenbergerCondition_iff_blockSlice`, `luenbergerCondition_row_iff`.
- `\label{thm:rrdrefresult}` (Lemma 8, `LAA-submission.tex:1519-1562`):
  `lemma8_hasRegularRelativeDegree_iff_rref`, `lemma8_solve_outputTransform_of_rref`,
  `lemma8_relativeDegree_card_filter_eq`.
- `\label{thm: solve Ty from an okay T}` (Lemma 9, `LAA-submission.tex:1569-1588`):
  `lemma9_exists_outputTransform_of_blockUpper`, `lemma9_outputTransform_iff_of_blockUpper`,
  `lemma9_outputTransform_iff_of_phiSingleExtract`.
- `\label{thm: image cap=0}` (Lemma 10, `LAA-submission.tex:1626-1643`):
  `lemma10_disjoint_span_range`, `lemma10_inf_span_range_eq_bot`.
- `\label{thm: CA^iB=?}` (Lemma 11, `LAA-submission.tex:1661-1666`):
  `lemma11_markov_expansion`.
- `\label{thm: Qi(A,B,C)=Pio(A,C,L)*Qi(A+LC,B,C)}` (Lemma 12, `LAA-submission.tex:1698-1704`):
  `invertibilityMatrix_eq_omegaObs_mul_add_mul_right`.
- Remark (`LAA-submission.tex:1779-1801`): `piObs`,
  `invertibilityMatrix_add_mul_right_eq_piObs_mul`, `omegaObs_mul_piObs`, `piObs_mul_omegaObs`.
- `\label{eqn: R*Qisharp=S*Qi(Ao,B,R1C)}` (`LAA-submission.tex:1959-1972`):
  `rFull_mul_invertibilityMatrix_eq_sMatFull`.
- `\label{eqn: important}` (`LAA-submission.tex:2019-2023`):
  `outputInjection_markov_single`, `extract_outputInjection_markov_relation`,
  `extract_outputInjection_markov_relation_lower_zero`.
- `\label{eqn: case i=1}` (`LAA-submission.tex:2038-2040`):
  `outputInjection_base_single`.

## Formalization notes

None.

All declarations live in `namespace Papers.arxiv_2609_20018` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2609_20018

open scoped Matrix BigOperators

public section

private theorem sum_fin_backwardDiff {f : ℕ → ℕ} (hf : Monotone f) (hf0 : f 0 = 0) (k : ℕ) :
    ∑ i : Fin k, backwardDiff f (i.1 + 1) = f k := by
  induction k with
  | zero => simpa using hf0.symm
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc]
    rw [ih, Fin.val_last, backwardDiff_succ]
    have hle : f k ≤ f (k + 1) := hf (Nat.le_succ k)
    omega

private theorem phiSingleExtract_mul_apply' {k m : ℕ} {α : Type*} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (p : Fin k)
    (X : Matrix (Fin m) α K) (a : Fin (ψ p)) (c : α) :
    (phiSingleExtract K ψ hψ p * X) a c =
      X ⟨psiPrefixSum ψ p.1 + a.1, psiSingleOffsetLt hψ p a⟩ c := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ⟨psiPrefixSum ψ p.1 + a.1, psiSingleOffsetLt hψ p a⟩]
  · simp
  · intro b _ hb
    have hne : psiPrefixSum ψ p.1 + a.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-! ### 1. Block-Row Partition `ψ_i = ∇ φ_i^{[i]}` -/

/-- The block-row partition sequence `ψ_i = ∇ φ_i^{[i]}` (`i = 0 .. k - 1`) obtained as the
first-order backward difference of `Matrix.invertibilityIndex A B C`. -/
noncomputable def psiOfInvertibility {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) : Fin k → ℕ :=
  fun i => backwardDiff (Matrix.invertibilityIndex A B C) (i.1 + 1)

/-- Definitional unfolding of `psiOfInvertibility`. -/
theorem psiOfInvertibility_def {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    psiOfInvertibility A B C k =
      fun i : Fin k => backwardDiff (Matrix.invertibilityIndex A B C) (i.1 + 1) := by
  unfold psiOfInvertibility; rfl

/-- Evaluation of `psiOfInvertibility` at index `i : Fin k`. -/
@[simp]
theorem psiOfInvertibility_apply {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) (i : Fin k) :
    psiOfInvertibility A B C k i =
      backwardDiff (Matrix.invertibilityIndex A B C) (i.1 + 1) := by
  simp [psiOfInvertibility_def]

/-- When the `k`-th invertibility index reaches `m`, the block sizes `psiOfInvertibility A B C k`
sum to `m`. -/
theorem sum_psiOfInvertibility {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ)
    (hidx : Matrix.invertibilityIndex A B C k = m) :
    ∑ i : Fin k, psiOfInvertibility A B C k i = m := by
  simp_rw [psiOfInvertibility_apply]
  rw [sum_fin_backwardDiff (Matrix.invertibilityIndex_mono A B C)
    (Matrix.invertibilityIndex_zero A B C) k, hidx]

/-- Each block-column RREF rank of `invertibilityMatrix A B C k` equals the corresponding
invertibility index `invertibilityIndex A B C (i + 1)`. -/
theorem blockRrefRank_invertibilityMatrix_eq {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : Fin k) :
    Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) i =
      Matrix.invertibilityIndex A B C (i.1 + 1) := by
  have hle : i.1 + 1 ≤ k := i.2
  rw [Matrix.invertibilityMatrix_def]
  have hpref := Matrix.blockRrefRank_skewLowerBlockHankel_eq
    (fun t => C * A ^ t * B) hle (Fin.last i.1)
  have hsub := Matrix.blockRrefRank_skewLowerBlockHankel_eq_sub (fun t => C * A ^ t * B) i.1
  have hcast : (⟨(Fin.last i.1).1, lt_of_lt_of_le (Fin.last i.1).2 hle⟩ : Fin k) = i :=
    Fin.ext rfl
  rw [hcast] at hpref
  rw [← hpref, hsub, Matrix.invertibilityIndex_succ, Matrix.invertibilityMatrix_def,
    Matrix.invertibilityMatrix_def]

/-- Each block-column RREF rank of `invertibilityMatrix A B C k` equals the backward rank
difference `∇ (j ↦ rank (invertibilityMatrix A B C j))` at `i + 1`. -/
theorem blockRrefRank_invertibilityMatrix_eq_backwardDiff {n m k : ℕ} {K : Type*} [Field K]
    [DecidableEq K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : Fin k) :
    Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) i =
      backwardDiff (fun j => (Matrix.invertibilityMatrix A B C j).rank) (i.1 + 1) := by
  rw [blockRrefRank_invertibilityMatrix_eq, Matrix.invertibilityIndex_succ, backwardDiff_succ]

/-- The previous block-column RREF rank of `invertibilityMatrix A B C k` at `i : Fin k` equals
`invertibilityIndex A B C i`. -/
theorem prevBlockRrefRank_invertibilityMatrix_eq {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : Fin k) :
    Matrix.prevBlockRrefRank (Matrix.invertibilityMatrix A B C k) i =
      Matrix.invertibilityIndex A B C i.1 := by
  rcases i with ⟨_ | i', hi⟩
  · rw [Matrix.prevBlockRrefRank_zero _ hi, Matrix.invertibilityIndex_zero]
  · rw [Matrix.prevBlockRrefRank_succ _ hi, blockRrefRank_invertibilityMatrix_eq]

/-- Exact identification of `psiOfInvertibility A B C k i` with the RREF rank difference
`blockRrefRank - prevBlockRrefRank` of `invertibilityMatrix A B C k`. -/
theorem psiOfInvertibility_eq_blockRrefRank_sub {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : Fin k) :
    psiOfInvertibility A B C k i =
      Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) i -
        Matrix.prevBlockRrefRank (Matrix.invertibilityMatrix A B C k) i := by
  rw [psiOfInvertibility_apply, backwardDiff_succ, blockRrefRank_invertibilityMatrix_eq,
    prevBlockRrefRank_invertibilityMatrix_eq]

/-! ### 2. Admissible `(F, RBlocks)` Multipliers and Stacked Nonsingularity -/

/-- A family of diagonal blocks `F j : Matrix (Fin (ψ j)) (Fin m) K` is admissible for the
block Hankel RREF of `invertibilityMatrix A B C k` if each `F j` has full row rank `ψ j`, its
row space is contained in `span (range E_j)`, and its row space is disjoint from
`prevBlockRrefSpan _ j`. -/
def IsAdmissibleHankelBlocks {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (ψ : Fin k → ℕ)
    (F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K) : Prop :=
  (∀ j : Fin k, (F j).rank = ψ j) ∧
    (∀ j : Fin k, Submodule.span K (Set.range (F j)) ≤
      Submodule.span K
        (Set.range (Matrix.blockRrefDiagBlock (Matrix.invertibilityMatrix A B C k) j))) ∧
    (∀ j : Fin k, Disjoint (Submodule.span K (Set.range (F j)))
      (Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) j))

/-- Definitional unfolding of `IsAdmissibleHankelBlocks`. -/
theorem isAdmissibleHankelBlocks_def {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (ψ : Fin k → ℕ)
    (F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K) :
    IsAdmissibleHankelBlocks A B C ψ F =
      ((∀ j : Fin k, (F j).rank = ψ j) ∧
        (∀ j : Fin k, Submodule.span K (Set.range (F j)) ≤
          Submodule.span K
            (Set.range (Matrix.blockRrefDiagBlock (Matrix.invertibilityMatrix A B C k) j))) ∧
        (∀ j : Fin k, Disjoint (Submodule.span K (Set.range (F j)))
          (Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) j))) := by
  unfold IsAdmissibleHankelBlocks; rfl

/-- Characterization of `IsAdmissibleHankelBlocks`. -/
@[simp]
theorem isAdmissibleHankelBlocks_iff {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (ψ : Fin k → ℕ)
    (F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K) :
    IsAdmissibleHankelBlocks A B C ψ F ↔
      (∀ j : Fin k, (F j).rank = ψ j) ∧
        (∀ j : Fin k, Submodule.span K (Set.range (F j)) ≤
          Submodule.span K
            (Set.range (Matrix.blockRrefDiagBlock (Matrix.invertibilityMatrix A B C k) j))) ∧
        (∀ j : Fin k, Disjoint (Submodule.span K (Set.range (F j)))
          (Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) j)) := by
  rw [isAdmissibleHankelBlocks_def]

/-- Existence of an admissible Hankel block family `F` for `ψ = psiOfInvertibility A B C k`,
constructed via complementary subspaces inside `span (range E_j)` over `prevBlockRrefSpan _ j`. -/
theorem exists_admissible_hankel_blocks {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    ∃ F : ∀ j : Fin k, Matrix (Fin (psiOfInvertibility A B C k j)) (Fin m) K,
      IsAdmissibleHankelBlocks A B C (psiOfInvertibility A B C k) F := by
  have hblock : ∀ j : Fin k,
      ∃ Fj : Matrix (Fin (psiOfInvertibility A B C k j)) (Fin m) K,
        Fj.rank = psiOfInvertibility A B C k j ∧
          Submodule.span K (Set.range Fj) ≤
            Submodule.span K (Set.range
              (Matrix.blockRrefDiagBlock (Matrix.invertibilityMatrix A B C k) j)) ∧
          Disjoint (Submodule.span K (Set.range Fj))
            (Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) j) := by
    intro j
    let U : Submodule K (Fin m → K) :=
      Submodule.span K (Set.range
        (Matrix.blockRrefDiagBlock (Matrix.invertibilityMatrix A B C k) j))
    let V : Submodule K (Fin m → K) :=
      Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) j
    have hVU : V ≤ U := by
      change Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) j ≤
        Submodule.span K (Set.range
          (Matrix.blockRrefDiagBlock (Matrix.invertibilityMatrix A B C k) j))
      rw [Matrix.invertibilityMatrix_def]
      exact Matrix.prevBlockRrefSpan_le_span_range (fun t => C * A ^ t * B) j
    obtain ⟨W_U, hcompl⟩ := Submodule.exists_isCompl (V.comap U.subtype)
    let W : Submodule K (Fin m → K) := W_U.map U.subtype
    have hWU : W ≤ U := by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    have hdisj : Disjoint W V := by
      rw [Submodule.disjoint_def]
      rintro x ⟨⟨y, hyU⟩, hyW, rfl⟩ hxV
      exact congrArg Subtype.val ((Submodule.disjoint_def.mp hcompl.disjoint) ⟨y, hyU⟩ hxV hyW)
    have hsup : V ⊔ W = U := by
      refine le_antisymm (sup_le hVU hWU) fun x hxU => ?_
      have hx_mem : (⟨x, hxU⟩ : ↥U) ∈ V.comap U.subtype ⊔ W_U := by
        rw [hcompl.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨⟨v, hvU⟩, hv, ⟨w, hwU⟩, hw, hvw⟩ := Submodule.mem_sup.mp hx_mem
      rw [show x = v + w from (congrArg Subtype.val hvw).symm]
      exact Submodule.add_mem_sup hv ⟨⟨w, hwU⟩, hw, rfl⟩
    have hfinW : Module.finrank K W = psiOfInvertibility A B C k j := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
      rw [hsup, hdisj.symm.eq_bot, finrank_bot, add_zero,
        Matrix.finrank_span_range_blockRrefDiagBlock, Matrix.finrank_prevBlockRrefSpan] at hdim
      have hle : Matrix.prevBlockRrefRank (Matrix.invertibilityMatrix A B C k) j ≤
          Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) j := by
        rw [Matrix.invertibilityMatrix_def]
        exact Matrix.prevBlockRrefRank_le (fun t => C * A ^ t * B) j
      rw [psiOfInvertibility_eq_blockRrefRank_sub]
      omega
    let b := Module.finBasisOfFinrankEq K W hfinW
    let Fj : Matrix (Fin (psiOfInvertibility A B C k j)) (Fin m) K :=
      Matrix.of fun s c => (b s : Fin m → K) c
    have hspan_Fj : Submodule.span K (Set.range Fj) = W := by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun x hxW => ?_
      · rintro _ ⟨s, rfl⟩; exact (b s).2
      · have hval := congrArg Subtype.val (b.sum_repr ⟨x, hxW⟩)
        rw [Submodule.coe_sum] at hval
        change (∑ s, b.repr ⟨x, hxW⟩ s • Fj s) = x at hval
        rw [← hval]
        exact Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    refine ⟨Fj, ?_, hspan_Fj ▸ hWU, hspan_Fj ▸ hdisj⟩
    rw [Matrix.rank_eq_finrank_span_row, Matrix.row_def, hspan_Fj, hfinW]
  choose F hF using hblock
  exact ⟨F, (isAdmissibleHankelBlocks_iff _ _ _ _ _).mpr
    ⟨fun j => (hF j).1, fun j => (hF j).2.1, fun j => (hF j).2.2⟩⟩

/-- Value of `finSigmaFinEquiv ⟨j, s⟩` equals `psiPrefixSum ψ j.1 + s.1`. -/
theorem finSigmaFinEquiv_val_eq_psiPrefixSum {k : ℕ} (ψ : Fin k → ℕ)
    (j : Fin k) (s : Fin (ψ j)) :
    (finSigmaFinEquiv ⟨j, s⟩ : ℕ) = psiPrefixSum ψ j.1 + s.1 := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  rw [psiPrefixSum_def]
  refine Finset.sum_nbij (fun i : Fin j.1 => Fin.castLE j.2.le i)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun r hr => ?_) (fun _ _ => rfl)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact ⟨⟨r.1, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- `finSigmaFinEquiv.trans (finCongr hψ)` sends `⟨j, s⟩` to the canonical block offset
`⟨psiPrefixSum ψ j.1 + s.1, psiSingleOffsetLt hψ j s⟩`. -/
theorem finSigmaFinEquiv_trans_finCongr_eq {k m : ℕ} {ψ : Fin k → ℕ}
    (hψ : ∑ r, ψ r = m) (j : Fin k) (s : Fin (ψ j)) :
    (finSigmaFinEquiv.trans (finCongr hψ)) ⟨j, s⟩ =
      ⟨psiPrefixSum ψ j.1 + s.1, psiSingleOffsetLt hψ j s⟩ :=
  Fin.ext (finSigmaFinEquiv_val_eq_psiPrefixSum ψ j s)

/-- Identification of `Operators.stackBlocks` with the reindexed vertical stacking
`Matrix.vcatBlocks`. -/
theorem stackBlocks_eq_reindex_vcatBlocks {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (B : ∀ r : Fin k, Matrix (Fin (ψ r)) (Fin m) K) :
    stackBlocks ψ hψ B =
      (Matrix.vcatBlocks B).reindex (finCongr hψ) (Equiv.refl (Fin m)) := by
  let e := finSigmaFinEquiv.trans (finCongr hψ)
  ext a c
  obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective a
  rw [finSigmaFinEquiv_trans_finCongr_eq hψ j s,
    ← phiSingleExtract_mul_apply' ψ hψ j (stackBlocks ψ hψ B) s c,
    phiSingleExtract_mul_stackBlocks, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, ← finSigmaFinEquiv_trans_finCongr_eq hψ j s]
  change B j s c = Matrix.vcatBlocks B ((finCongr hψ).symm (e ⟨j, s⟩)) c
  have hsymm : (finCongr hψ).symm (e ⟨j, s⟩) = finSigmaFinEquiv ⟨j, s⟩ := by
    simp [e]
  rw [hsymm, Matrix.vcatBlocks_finSigmaFinEquiv]

/-- For any admissible Hankel block family `F` whose row dimensions `ψ` sum to `m`, each
dimension `ψ j` necessarily equals `blockRrefRank - prevBlockRrefRank`. -/
theorem eq_blockRrefRank_sub_of_isAdmissible {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ j, ψ j = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F) (j : Fin k) :
    ψ j =
      Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) j -
        Matrix.prevBlockRrefRank (Matrix.invertibilityMatrix A B C k) j := by
  have hle_j : ∀ r : Fin k,
      ψ r ≤ Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) r -
        Matrix.prevBlockRrefRank (Matrix.invertibilityMatrix A B C k) r := by
    intro r
    have hprev_le :
        Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) r ≤
          Submodule.span K (Set.range
            (Matrix.blockRrefDiagBlock (Matrix.invertibilityMatrix A B C k) r)) := by
      rw [Matrix.invertibilityMatrix_def]
      exact Matrix.prevBlockRrefSpan_le_span_range (fun t => C * A ^ t * B) r
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K (Set.range (F r)))
      (Matrix.prevBlockRrefSpan (Matrix.invertibilityMatrix A B C k) r)
    rw [(hF.2.2 r).eq_bot, finrank_bot, add_zero] at hdim
    have hmono := Submodule.finrank_mono (sup_le (hF.2.1 r) hprev_le)
    have hrk : Module.finrank K (Submodule.span K (Set.range (F r))) = ψ r := by
      have h := Matrix.rank_eq_finrank_span_row (F r)
      rw [Matrix.row_def] at h
      exact h.symm.trans (hF.1 r)
    rw [hdim, Matrix.finrank_span_range_blockRrefDiagBlock,
      Matrix.finrank_prevBlockRrefSpan, hrk] at hmono
    omega
  have hsum_tel :
      (∑ r : Fin k,
        (Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) r -
          Matrix.prevBlockRrefRank (Matrix.invertibilityMatrix A B C k) r)) =
        Matrix.invertibilityIndex A B C k := by
    simp_rw [← psiOfInvertibility_eq_blockRrefRank_sub, psiOfInvertibility_apply]
    exact sum_fin_backwardDiff (Matrix.invertibilityIndex_mono A B C)
      (Matrix.invertibilityIndex_zero A B C) k
  have hidx_le : Matrix.invertibilityIndex A B C k ≤ m := by
    have h1 : (k - 1) + 1 = k := Nat.sub_add_cancel j.pos
    have hbr := blockRrefRank_invertibilityMatrix_eq A B C
      ⟨k - 1, Nat.sub_lt j.pos Nat.zero_lt_one⟩
    rw [h1] at hbr
    exact hbr ▸ Matrix.blockRrefRank_le _ _
  have hsum_eq :
      (∑ r : Fin k, ψ r) =
        ∑ r : Fin k,
          (Matrix.blockRrefRank (Matrix.invertibilityMatrix A B C k) r -
            Matrix.prevBlockRrefRank (Matrix.invertibilityMatrix A B C k) r) :=
    le_antisymm (Finset.sum_le_sum fun r _ => hle_j r) (by omega)
  exact (Finset.sum_eq_sum_iff_of_le (fun r _ => hle_j r)).mp hsum_eq j (Finset.mem_univ j)

/-- Any admissible Hankel block family `F` with `∑ ψ = m` has nonsingular stacked matrix
`stackBlocks ψ hψ F`. -/
theorem isUnit_stackBlocks_of_isAdmissible {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ j, ψ j = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F) :
    IsUnit (stackBlocks ψ hψ F).det := by
  rw [stackBlocks_eq_reindex_vcatBlocks]
  refine Matrix.isUnit_vcatBlocks_of_eq_sub_of_eq (fun t => C * A ^ t * B) (i := k) le_rfl
    F hF.1 ?_ ?_ ?_ hψ
  · intro j; have h := hF.2.1 j; rwa [Matrix.invertibilityMatrix_def] at h
  · intro j; have h := hF.2.2 j; rwa [Matrix.invertibilityMatrix_def] at h
  · intro j
    have h := eq_blockRrefRank_sub_of_isAdmissible hψ hF j
    rwa [Matrix.invertibilityMatrix_def] at h

/-- `RBlocks` is an admissible left multiplier for `(A, B, C, ψ, F)` if
`rFull RBlocks k * invertibilityMatrix A B C k` is block upper-triangular with diagonal blocks
`F j` and zero blocks strictly below the block diagonal. -/
def IsAdmissibleRMultiplier {n m k : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (ψ : Fin k → ℕ) (hψ : ∑ j, ψ j = m)
    (F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) : Prop :=
  (∀ (j j' : Fin k), j' < j → ∀ (s : Fin (ψ j)) (c : Fin m),
    (phiSingleExtract K ψ hψ j *
      (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j', c) = 0) ∧
  (∀ (j : Fin k) (s : Fin (ψ j)) (c : Fin m),
    (phiSingleExtract K ψ hψ j *
      (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j, c) = F j s c)

/-- Definitional unfolding of `IsAdmissibleRMultiplier`. -/
theorem isAdmissibleRMultiplier_def {n m k : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (ψ : Fin k → ℕ) (hψ : ∑ j, ψ j = m)
    (F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) :
    IsAdmissibleRMultiplier A B C ψ hψ F RBlocks =
      ((∀ (j j' : Fin k), j' < j → ∀ (s : Fin (ψ j)) (c : Fin m),
        (phiSingleExtract K ψ hψ j *
          (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j', c) = 0) ∧
      (∀ (j : Fin k) (s : Fin (ψ j)) (c : Fin m),
        (phiSingleExtract K ψ hψ j *
          (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j, c) = F j s c)) := by
  unfold IsAdmissibleRMultiplier; rfl

/-- Characterization of `IsAdmissibleRMultiplier`. -/
@[simp]
theorem isAdmissibleRMultiplier_iff {n m k : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (ψ : Fin k → ℕ) (hψ : ∑ j, ψ j = m)
    (F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) :
    IsAdmissibleRMultiplier A B C ψ hψ F RBlocks ↔
      (∀ (j j' : Fin k), j' < j → ∀ (s : Fin (ψ j)) (c : Fin m),
        (phiSingleExtract K ψ hψ j *
          (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j', c) = 0) ∧
      (∀ (j : Fin k) (s : Fin (ψ j)) (c : Fin m),
        (phiSingleExtract K ψ hψ j *
          (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j, c) = F j s c) := by
  rw [isAdmissibleRMultiplier_def]

/-- For any admissible `(F, RBlocks)` pair, the leading multiplier block `R_1 = RBlocks 1` is
nonsingular (`IsUnit (RBlocks 1).det`). -/
theorem isUnit_RBlocks_one_of_isAdmissible {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ j, ψ j = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F)
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K}
    (hR : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks) :
    IsUnit (RBlocks 1).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm : m = 0 := by simpa using hψ.symm
    subst hm; rw [Matrix.det_isEmpty]; exact isUnit_one
  · let Q : Matrix (Fin (∑ j, ψ j)) (Fin k × Fin m) K :=
      (rFull RBlocks k).reindex (finCongr hψ).symm (Equiv.refl (Fin k × Fin m))
    have hmul_entry : ∀ (j j' : Fin k) (s : Fin (ψ j)) (c : Fin m),
        (Q * Matrix.skewLowerBlockHankel (fun t => C * A ^ t * B) k)
          (finSigmaFinEquiv ⟨j, s⟩) (j', c) =
          (phiSingleExtract K ψ hψ j *
            (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j', c) := by
      intro j j' s c
      have heq : (⟨psiPrefixSum ψ j.1 + s.1, psiSingleOffsetLt hψ j s⟩ : Fin m) =
          (finCongr hψ) (finSigmaFinEquiv ⟨j, s⟩) :=
        (finSigmaFinEquiv_trans_finCongr_eq hψ j s).symm
      rw [phiSingleExtract_mul_apply', ← Matrix.invertibilityMatrix_def, heq,
        Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Q]
    have htrail_unit := Matrix.isUnit_trailingBlockCol_of_sum_eq (fun t => C * A ^ t * B)
      (i := k) le_rfl F hF.1
      (fun j => by have h := hF.2.1 j; rwa [Matrix.invertibilityMatrix_def] at h)
      (fun j => by have h := hF.2.2 j; rwa [Matrix.invertibilityMatrix_def] at h)
      (fun j s c => (hmul_entry j j s c).trans (hR.2 j s c))
      (fun j j' hlt s c => (hmul_entry j j' s c).trans (hR.1 j j' hlt s c))
      hψ
    have htrail_eq :
        (Matrix.trailingBlockCol Q).reindex (finCongr hψ) (Equiv.refl (Fin m)) = RBlocks 1 := by
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.trailingBlockCol_def, hk,
        ↓reduceDIte, Matrix.of_apply, Q, rFull_apply, Equiv.refl_symm, Equiv.refl_apply]
      have hsub : k - (k - 1) = 1 := by omega
      change RBlocks (k - (k - 1)) r c = RBlocks 1 r c
      rw [hsub]
    rwa [htrail_eq] at htrail_unit

/-- Existence of an admissible left multiplier `RBlocks` with nonsingular trailing block
`RBlocks 1` for any admissible Hankel block family `F` whose dimensions sum to `m`. -/
theorem exists_admissibleRMultiplier {n m k : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ j, ψ j = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    (hF : IsAdmissibleHankelBlocks A B C ψ F) :
    ∃ RBlocks : ℕ → Matrix (Fin m) (Fin m) K,
      IsAdmissibleRMultiplier A B C ψ hψ F RBlocks ∧ IsUnit (RBlocks 1).det := by
  obtain ⟨Q, hdiag, hbelow⟩ := Matrix.exists_mul_skewLowerBlockHankel_blockUpper
    (fun t => C * A ^ t * B) (i := k) le_rfl F
    (fun j => by have h := hF.2.1 j; rwa [Matrix.invertibilityMatrix_def] at h)
  let Q' : Matrix (Fin m) (Fin k × Fin m) K :=
    Q.reindex (finCongr hψ) (Equiv.refl (Fin k × Fin m))
  let RBlocks : ℕ → Matrix (Fin m) (Fin m) K := fun t =>
    if ht : 1 ≤ t ∧ t ≤ k then Matrix.of fun r c => Q' r (⟨k - t, by omega⟩, c) else 0
  have hrFull : rFull RBlocks k = Q' := by
    ext r ⟨p, c⟩
    rw [rFull_apply]
    have hp : 1 ≤ k - p.1 ∧ k - p.1 ≤ k := ⟨by omega, by omega⟩
    dsimp only [RBlocks]
    split_ifs
    rw [Matrix.of_apply]
    congr 2
    exact Fin.ext (by dsimp; omega)
  have hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks := by
    rw [isAdmissibleRMultiplier_iff]
    have hmul_entry : ∀ (j j' : Fin k) (s : Fin (ψ j)) (c : Fin m),
        (phiSingleExtract K ψ hψ j *
          (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (j', c) =
          (Q * Matrix.skewLowerBlockHankel (fun t => C * A ^ t * B) k)
            (finSigmaFinEquiv ⟨j, s⟩) (j', c) := by
      intro j j' s c
      have heq : (⟨psiPrefixSum ψ j.1 + s.1, psiSingleOffsetLt hψ j s⟩ : Fin m) =
          (finCongr hψ) (finSigmaFinEquiv ⟨j, s⟩) :=
        (finSigmaFinEquiv_trans_finCongr_eq hψ j s).symm
      rw [phiSingleExtract_mul_apply', hrFull, heq, Matrix.mul_apply, Matrix.mul_apply,
        ← Matrix.invertibilityMatrix_def]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Q']
    exact ⟨fun j j' hlt s c => (hmul_entry j j' s c).trans (hbelow j j' hlt s c),
      fun j s c => (hmul_entry j j s c).trans (hdiag j s c)⟩
  exact ⟨RBlocks, hmult, isUnit_RBlocks_one_of_isAdmissible hψ hF hmult⟩

/-! ### 3. Luenberger Equations Predicate -/

/-- The linear matrix equations `\Phi_{(i+j) \sim k} S_i(L) \Psi_j = 0`
(`2 ≤ i ≤ k - 1`, `1 ≤ j ≤ k - i`) characterizing admissible Luenberger gains `L`. -/
def LuenbergerCondition {n m k : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) : Prop :=
  ∀ (i : ℕ) (_hi2 : 2 ≤ i) (_hik : i ≤ k - 1) (j : ℕ) (_hj1 : 1 ≤ j) (_hjk : j ≤ k - i),
    phiExtract K ψ hψ ⟨i + j - 1, by omega⟩ ⟨k - 1, by omega⟩ *
      sMatBlock RBlocks R₁ A C L i * psiExtract K ψ hψ ⟨j - 1, by omega⟩ = 0

/-- Definitional unfolding of `LuenbergerCondition`. -/
theorem luenbergerCondition_def {n m k : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) :
    LuenbergerCondition ψ hψ RBlocks R₁ A C L =
      ∀ (i : ℕ) (_hi2 : 2 ≤ i) (_hik : i ≤ k - 1) (j : ℕ) (_hj1 : 1 ≤ j) (_hjk : j ≤ k - i),
        phiExtract K ψ hψ ⟨i + j - 1, by omega⟩ ⟨k - 1, by omega⟩ *
          sMatBlock RBlocks R₁ A C L i * psiExtract K ψ hψ ⟨j - 1, by omega⟩ = 0 := by
  unfold LuenbergerCondition; rfl

/-- Characterization of `LuenbergerCondition`. -/
@[simp]
theorem luenbergerCondition_iff {n m k : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) :
    LuenbergerCondition ψ hψ RBlocks R₁ A C L ↔
      ∀ (i : ℕ) (_hi2 : 2 ≤ i) (_hik : i ≤ k - 1) (j : ℕ) (_hj1 : 1 ≤ j) (_hjk : j ≤ k - i),
        phiExtract K ψ hψ ⟨i + j - 1, by omega⟩ ⟨k - 1, by omega⟩ *
          sMatBlock RBlocks R₁ A C L i * psiExtract K ψ hψ ⟨j - 1, by omega⟩ = 0 := by
  rw [luenbergerCondition_def]

/-- Block-slice formulation `S_i|_{i+j \sim k}^j = 0` of `LuenbergerCondition`. -/
theorem luenbergerCondition_iff_blockSlice {n m k : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) :
    LuenbergerCondition ψ hψ RBlocks R₁ A C L ↔
      ∀ (i : ℕ) (hi2 : 2 ≤ i) (_hik : i ≤ k - 1) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k - i),
        blockSlice ψ hψ (sMatBlock RBlocks R₁ A C L i)
          ⟨i + j - 1, by omega⟩ ⟨k - 1, by omega⟩
          ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ = 0 := by
  rw [luenbergerCondition_iff]
  refine forall₂_congr fun i hi2 => forall₂_congr fun hik j => forall₂_congr fun hj1 hjk => ?_
  constructor
  · intro h; ext a c
    have hc : c.1 < ψ ⟨j - 1, by omega⟩ := by simpa using c.2
    have h' := congr_fun (congr_fun h a) ⟨c.1, hc⟩
    rw [blockSlice_single_col] at h'
    simpa [Matrix.zero_apply] using h'
  · intro h; ext a c
    rw [blockSlice_single_col, h, Matrix.zero_apply, Matrix.zero_apply]

/-- Splitting a multi-row `blockSlice` vanishing condition into single block rows
`p ∈ [p₁, p₂]`. -/
theorem blockSlice_eq_zero_iff_forall_row {k m : ℕ} {K : Type*} [Semiring K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m) (X : Matrix (Fin m) (Fin m) K)
    {p₁ p₂ q₁ q₂ : Fin k} (hp : p₁ ≤ p₂) :
    blockSlice ψ hψ X p₁ p₂ q₁ q₂ = 0 ↔
      ∀ p : Fin k, p₁ ≤ p → p ≤ p₂ → blockSlice ψ hψ X p p q₁ q₂ = 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hp)
  induction d generalizing p₁ with
  | zero =>
    have hp_eq : p₁ = p₂ := Fin.ext (by omega)
    subst hp_eq
    exact ⟨fun h p hp1 hp2 => (le_antisymm hp2 hp1) ▸ h, fun h => h p₁ le_rfl le_rfl⟩
  | succ d ih =>
    have hr : p₁.1 + 1 < k := by have := p₂.2; omega
    let p₁' : Fin k := ⟨p₁.1 + 1, hr⟩
    have hp₁' : p₁' ≤ p₂ := by change p₁.1 + 1 ≤ p₂.1; omega
    rw [blockSlice_split_rows_eq_zero_iff ψ hψ X le_rfl hr hp₁',
      ih (p₁ := p₁') hp₁' (by dsimp [p₁']; omega)]
    constructor
    · rintro ⟨hhead, htail⟩ p hp1 hp2
      rcases eq_or_lt_of_le hp1 with rfl | hlt
      · exact hhead
      · exact htail p (by change p₁.1 + 1 ≤ p.1; exact hlt) hp2
    · intro h
      exact ⟨h p₁ le_rfl hp, fun p hp1 hp2 =>
        h p (le_trans (Fin.le_def.mpr (Nat.le_succ p₁.1)) hp1) hp2⟩

/-- Row-wise block-slice equivalence for `LuenbergerCondition`: `S_i|_p^j = 0` for every
`p : Fin k` and `2 ≤ i`, `1 ≤ j` with `i + j ≤ p + 1`. -/
theorem luenbergerCondition_row_iff {n m k : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) :
    LuenbergerCondition ψ hψ RBlocks R₁ A C L ↔
      ∀ (p : Fin k) (i j : ℕ) (_hi2 : 2 ≤ i) (_hj1 : 1 ≤ j) (_hijp : i + j ≤ p.1 + 1),
        blockSlice ψ hψ (sMatBlock RBlocks R₁ A C L i)
          p p ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ = 0 := by
  rw [luenbergerCondition_iff_blockSlice]
  constructor
  · intro h p i j hi2 hj1 hijp
    have hp_lt := p.2
    have hslice := h i hi2 (by omega) j hj1 (by omega)
    have hp_le : (⟨i + j - 1, by omega⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ := by
      change i + j - 1 ≤ k - 1; omega
    rw [blockSlice_eq_zero_iff_forall_row ψ hψ _ hp_le] at hslice
    exact hslice p (by change i + j - 1 ≤ p.1; omega) (by change p.1 ≤ k - 1; omega)
  · intro h i hi2 hik j hj1 hjk
    have hp_le : (⟨i + j - 1, by omega⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ := by
      change i + j - 1 ≤ k - 1; omega
    rw [blockSlice_eq_zero_iff_forall_row ψ hψ _ hp_le]
    intro p hp1 _
    exact h p i j hi2 hj1 (by change i + j - 1 ≤ p.1 at hp1; omega)

/-- Single-block matrix product form of `LuenbergerCondition`:
`Φ_p S_i(L) Ψ_j = 0` for all `p : Fin k` and `2 ≤ i`, `1 ≤ j` with `i + j ≤ p + 1`. -/
theorem luenbergerCondition_single_iff {n m k : ℕ} {K : Type*} [CommRing K]
    (ψ : Fin k → ℕ) (hψ : ∑ r, ψ r = m)
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) (R₁ : Matrix (Fin m) (Fin m) K)
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) :
    LuenbergerCondition ψ hψ RBlocks R₁ A C L ↔
      ∀ (p : Fin k) (i j : ℕ) (_hi2 : 2 ≤ i) (_hj1 : 1 ≤ j) (_hijp : i + j ≤ p.1 + 1),
        phiSingleExtract K ψ hψ p * sMatBlock RBlocks R₁ A C L i *
          psiExtract K ψ hψ ⟨j - 1, by omega⟩ = 0 := by
  rw [luenbergerCondition_row_iff]
  refine forall₂_congr fun p i => forall₂_congr fun j hi2 => forall₂_congr fun hj1 hijp => ?_
  constructor
  · intro h; ext a c
    rw [blockSlice_single, h, Matrix.zero_apply, Matrix.zero_apply]
  · intro h; ext a c
    have ha : a.1 < ψ p := by simpa using a.2
    have hc : c.1 < ψ ⟨j - 1, by omega⟩ := by simpa using c.2
    have h' := congr_fun (congr_fun h ⟨a.1, ha⟩) ⟨c.1, hc⟩
    rw [blockSlice_single] at h'
    simpa [Matrix.zero_apply] using h'

/-! ### 4. Section 5.1.1 and 5.1.2 Bridges (Lemmas 8–12 and Remark) -/

/-- Existence of a nonsingular output transformation yielding regular relative degree in terms of
the block-column RREF of `outputControllabilityMatrix A B C n`. -/
theorem lemma8_hasRegularRelativeDegree_iff_rref {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    (∃ Ty : Matrix (Fin m) (Fin m) K,
        IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree A B (Ty * C)) ↔
      ∃ hsum : ∑ j : Fin n,
          Matrix.blockRrefRank (Matrix.outputControllabilityMatrix A B C n) j = m,
        IsUnit ((Matrix.vcatBlocks
          (Matrix.blockRrefDiagBlock (Matrix.outputControllabilityMatrix A B C n))).reindex
          (finCongr hsum) (Equiv.refl (Fin m))).det :=
  Matrix.hasRegularRelativeDegree_mul_left_iff_rref A B C

/-- Under the RREF rank-sum and determinant condition, existence of `T_rref` parameterizing all
valid output transformations `Ty = P * U * T_rref`. -/
theorem lemma8_solve_outputTransform_of_rref {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    (hsum : ∑ j : Fin n,
      Matrix.blockRrefRank (Matrix.outputControllabilityMatrix A B C n) j = m)
    (hdet : IsUnit ((Matrix.vcatBlocks
      (Matrix.blockRrefDiagBlock (Matrix.outputControllabilityMatrix A B C n))).reindex
      (finCongr hsum) (Equiv.refl (Fin m))).det) :
    ∃ T_rref : Matrix (Fin m) (Fin m) K, IsUnit T_rref.det ∧
      ∀ {Ty : Matrix (Fin m) (Fin m) K}, IsUnit Ty.det →
        (Matrix.HasRegularRelativeDegree A B (Ty * C) ↔
          ∃ (σ : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin m) K),
            Matrix.IsInvertibleBlockUpperTriangular hsum U ∧
              Ty = ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * U * T_rref) := by
  obtain ⟨T_rref, hT, hbelow, hdiag⟩ :=
    Matrix.exists_mul_outputControllabilityMatrix_blockUpper_of_rref A B C hsum
  exact ⟨T_rref, hT, fun {Ty} hTy =>
    Matrix.hasRegularRelativeDegree_mul_left_iff_of_blockUpper le_rfl hT hsum
      (Matrix.blockRrefDiagBlock (Matrix.outputControllabilityMatrix A B C n))
      hdet hbelow hdiag hTy⟩

/-- Uniqueness of the relative-degree multiset given by
`blockRrefRank (outputControllabilityMatrix A B C n)`. -/
theorem lemma8_relativeDegree_card_filter_eq {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det)
    {r : Fin m → ℕ} (hr : Matrix.HasRegularRelativeDegreeWith A B (Ty * C) r) (j : Fin n) :
    (Finset.univ.filter fun k : Fin m => r k = j.1 + 1).card =
      Matrix.blockRrefRank (Matrix.outputControllabilityMatrix A B C n) j :=
  Matrix.card_filter_eq_blockRrefRank_of_hasRegularRelativeDegreeWith hTy hr j

/-- Any invertible block upper-triangularization `T_tilde` of
`outputControllabilityMatrix A B C i` with nonsingular stacked diagonal blocks `G_tilde`
guarantees the existence of an admissible `Ty`. -/
theorem lemma9_exists_outputTransform_of_blockUpper {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hin : i ≤ n) {T_tilde : Matrix (Fin m) (Fin m) K}
    (hT : IsUnit T_tilde.det) {g : Fin i → ℕ} (hg : ∑ j, g j = m)
    (G_tilde : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hG : IsUnit ((Matrix.vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))).det)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T_tilde * Matrix.outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T_tilde * Matrix.outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G_tilde j s c) :
    ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree A B (Ty * C) :=
  Matrix.exists_hasRegularRelativeDegree_mul_left_of_blockUpper hin hT hg G_tilde hG hbelow hdiag

/-- General parameterization `Ty = P * U * T_tilde` of all valid output transformations from a
block upper-triangularizing `T_tilde`. -/
theorem lemma9_outputTransform_iff_of_blockUpper {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hin : i ≤ n) {T_tilde : Matrix (Fin m) (Fin m) K}
    (hT : IsUnit T_tilde.det) {g : Fin i → ℕ} (hg : ∑ j, g j = m)
    (G_tilde : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hG : IsUnit ((Matrix.vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))).det)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T_tilde * Matrix.outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T_tilde * Matrix.outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G_tilde j s c)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) :
    Matrix.HasRegularRelativeDegree A B (Ty * C) ↔
      ∃ (σ : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin m) K),
        Matrix.IsInvertibleBlockUpperTriangular hg U ∧
          Ty = ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * U * T_tilde :=
  Matrix.hasRegularRelativeDegree_mul_left_iff_of_blockUpper hin hT hg G_tilde hG hbelow hdiag hTy

/-- Translates a block upper-triangularization of `T_tilde * outputControllabilityMatrix A B C k`
expressed via `phiSingleExtract` and `stackBlocks` into existence, `P * U * T_tilde`
parameterization, and exact relative-degree multiplicities `ψ j`. -/
theorem lemma9_outputTransform_iff_of_phiSingleExtract {n m k : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hk : k ≤ n) {T_tilde : Matrix (Fin m) (Fin m) K}
    (hT : IsUnit T_tilde.det) {ψ : Fin k → ℕ} (hψ : ∑ j, ψ j = m)
    (G_tilde : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K)
    (hG : IsUnit (stackBlocks ψ hψ G_tilde).det)
    (hbelow : ∀ (j j' : Fin k), j' < j → ∀ (s : Fin (ψ j)) (c : Fin m),
      (phiSingleExtract K ψ hψ j * (T_tilde * Matrix.outputControllabilityMatrix A B C k))
        s (j', c) = 0)
    (hdiag : ∀ (j : Fin k) (s : Fin (ψ j)) (c : Fin m),
      (phiSingleExtract K ψ hψ j * (T_tilde * Matrix.outputControllabilityMatrix A B C k))
        s (j, c) = G_tilde j s c) :
    (∃ Ty : Matrix (Fin m) (Fin m) K,
        IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree A B (Ty * C)) ∧
      (∀ {Ty : Matrix (Fin m) (Fin m) K}, IsUnit Ty.det →
        (Matrix.HasRegularRelativeDegree A B (Ty * C) ↔
          ∃ (σ : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin m) K),
            Matrix.IsInvertibleBlockUpperTriangular hψ U ∧
              Ty = ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * U * T_tilde)) ∧
      (∀ {Ty : Matrix (Fin m) (Fin m) K} {r : Fin m → ℕ}, IsUnit Ty.det →
        Matrix.HasRegularRelativeDegreeWith A B (Ty * C) r →
        (∀ a : Fin m, 1 ≤ r a ∧ r a ≤ k) ∧
          (∀ j : Fin k, (Finset.univ.filter fun a : Fin m => r a = j.1 + 1).card = ψ j)) := by
  have hG' :
      IsUnit ((Matrix.vcatBlocks G_tilde).reindex (finCongr hψ) (Equiv.refl (Fin m))).det := by
    rwa [← stackBlocks_eq_reindex_vcatBlocks]
  have hbelow' : ∀ (j j' : Fin k), j' < j → ∀ (s : Fin (ψ j)) (c : Fin m),
      (T_tilde * Matrix.outputControllabilityMatrix A B C k)
        ((finSigmaFinEquiv.trans (finCongr hψ)) ⟨j, s⟩) (j', c) = 0 := by
    intro j j' hlt s c
    rw [finSigmaFinEquiv_trans_finCongr_eq]
    exact (phiSingleExtract_mul_apply' ψ hψ j
      (T_tilde * Matrix.outputControllabilityMatrix A B C k) s (j', c)).symm.trans
      (hbelow j j' hlt s c)
  have hdiag' : ∀ (j : Fin k) (s : Fin (ψ j)) (c : Fin m),
      (T_tilde * Matrix.outputControllabilityMatrix A B C k)
        ((finSigmaFinEquiv.trans (finCongr hψ)) ⟨j, s⟩) (j, c) = G_tilde j s c := by
    intro j s c
    rw [finSigmaFinEquiv_trans_finCongr_eq]
    exact (phiSingleExtract_mul_apply' ψ hψ j
      (T_tilde * Matrix.outputControllabilityMatrix A B C k) s (j, c)).symm.trans
      (hdiag j s c)
  refine ⟨lemma9_exists_outputTransform_of_blockUpper hk hT hψ G_tilde hG' hbelow' hdiag',
    fun {Ty} hTy =>
      lemma9_outputTransform_iff_of_blockUpper hk hT hψ G_tilde hG' hbelow' hdiag' hTy,
    fun {Ty} {r} hTy hr =>
      ⟨Matrix.hasMimoRelativeDegree_le_of_blockUpper hT hψ G_tilde hG' hbelow' hdiag' hTy
          ((Matrix.hasRegularRelativeDegreeWith_iff _ _ _ _).mp hr).1,
        Matrix.card_filter_eq_of_hasRegularRelativeDegreeWith_of_blockUpper
          hT hψ G_tilde hG' hbelow' hdiag' hTy hr⟩⟩

/-- Disjointness of the trailing diagonal-block row space from the sum of strictly preceding
diagonal-block row spaces when `(A, B, C)` admits an output transformation yielding regular
relative degree. -/
theorem lemma10_disjoint_span_range {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    (hreg : ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree A B (Ty * C))
    (hi : 0 < i) (hin : i ≤ n) {T : Matrix (Fin m) (Fin m) K} (hT : IsUnit T.det)
    {g : Fin i → ℕ} (hg : ∑ j, g j ≤ m) (Ghat : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T * Matrix.outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T * Matrix.outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j, c) = Ghat j s c) :
    Disjoint
      (Submodule.span K (Set.range (Ghat ⟨i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩)))
      (⨆ (j : Fin i) (_ : j.1 < i - 1), Submodule.span K (Set.range (Ghat j))) :=
  Matrix.disjoint_span_range_of_blockUpper_outputControllability
    hreg hi hin hT hg Ghat hbelow hdiag

/-- Lattice-infimum formulation of the disjointness between the trailing and preceding
diagonal-block row spaces. -/
theorem lemma10_inf_span_range_eq_bot {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    (hreg : ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree A B (Ty * C))
    (hi : 0 < i) (hin : i ≤ n) {T : Matrix (Fin m) (Fin m) K} (hT : IsUnit T.det)
    {g : Fin i → ℕ} (hg : ∑ j, g j ≤ m) (Ghat : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T * Matrix.outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T * Matrix.outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j, c) = Ghat j s c) :
    Submodule.span K (Set.range (Ghat ⟨i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩)) ⊓
      (⨆ (j : Fin i) (_ : j.1 < i - 1), Submodule.span K (Set.range (Ghat j))) = ⊥ :=
  Matrix.inf_span_range_eq_bot_of_blockUpper_outputControllability
    hreg hi hin hT hg Ghat hbelow hdiag

/-- Output-injection Markov parameter expansion. -/
theorem lemma11_markov_expansion {n m p : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin p) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    C * A ^ i * B =
      C * (A + L * C) ^ i * B +
        ∑ j ∈ Finset.range i, (-C * A ^ (i - 1 - j) * L) * C * (A + L * C) ^ j * B :=
  mul_pow_mul_eq_add_mul_pow A B C L i

/-- Invertibility-matrix factorization
`Q_i^{[i]}(A, B, C) = Ω_o^{[i]}(L) Q_i^{[i]}(A + L C, B, C)`. -/
theorem invertibilityMatrix_eq_omegaObs_mul_add_mul_right {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    Matrix.invertibilityMatrix A B C i =
      omegaObs A C L i * Matrix.invertibilityMatrix (A + L * C) B C i := by
  rw [Matrix.invertibilityMatrix_def, Matrix.invertibilityMatrix_def]
  exact skewLowerBlockHankel_markov_eq A B C L i

/-- Inverse output-injection transformation matrix `Π_o^{[i]}(L) ∈ K^{mi × mi}`: block `(p, q)`
is `I_m` if `p = q`, `C (A + L C)^{p - q - 1} L` if `q < p`, and `0` if `p < q`. -/
def piObs {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    Matrix (Fin i × Fin m) (Fin i × Fin m) K :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (1 : Matrix (Fin m) (Fin m) K) p.2 q.2
    else if q.1 < p.1 then (C * (A + L * C) ^ (p.1.1 - q.1.1 - 1) * L) p.2 q.2
    else 0

/-- Definitional unfolding of `piObs`. -/
theorem piObs_def {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    piObs A C L i =
      Matrix.of fun p q =>
        if p.1 = q.1 then (1 : Matrix (Fin m) (Fin m) K) p.2 q.2
        else if q.1 < p.1 then (C * (A + L * C) ^ (p.1.1 - q.1.1 - 1) * L) p.2 q.2
        else 0 := by
  unfold piObs; rfl

/-- Entrywise evaluation of `piObs`. -/
@[simp]
theorem piObs_apply {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) (p q : Fin i × Fin m) :
    piObs A C L i p q =
      if p.1 = q.1 then (1 : Matrix (Fin m) (Fin m) K) p.2 q.2
      else if q.1 < p.1 then (C * (A + L * C) ^ (p.1.1 - q.1.1 - 1) * L) p.2 q.2
      else 0 := by
  simp [piObs_def]

/-- Identification `Π_o^{[i]}(L) = Ω_o^{[i]}(-L)` evaluated at `A + L C`. -/
theorem piObs_eq_omegaObs {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    piObs A C L i = omegaObs (A + L * C) C (-L) i := by
  ext p q
  simp only [piObs_apply, omegaObs_apply, Matrix.mul_neg, Matrix.neg_apply, neg_neg]

/-- Output-injected invertibility matrix factorization
`Q_i^{[i]}(A + L C, B, C) = Π_o^{[i]}(L) Q_i^{[i]}(A, B, C)`. -/
theorem invertibilityMatrix_add_mul_right_eq_piObs_mul {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    Matrix.invertibilityMatrix (A + L * C) B C i =
      piObs A C L i * Matrix.invertibilityMatrix A B C i := by
  have h := invertibilityMatrix_eq_omegaObs_mul_add_mul_right (A + L * C) B C (-L) i
  have hA : (A + L * C) + (-L) * C = A := by
    rw [Matrix.neg_mul, add_assoc, add_neg_cancel, add_zero]
  rwa [hA, ← piObs_eq_omegaObs] at h

private theorem sum_fin_split_Ioo {i : ℕ} {M : Type*} [AddCommMonoid M]
    {p q : Fin i} (hqp : q < p) (f : Fin i → M)
    (hlt : ∀ r, r < q → f r = 0) (hgt : ∀ r, p < r → f r = 0) :
    ∑ r : Fin i, f r =
      f p + f q + ∑ r ∈ Finset.univ.filter (fun r : Fin i => q < r ∧ r < p), f r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hqp.ne, Finset.mem_univ q⟩),
    ← add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ.erase p).erase q)
    (fun r => q < r ∧ r < p)]
  have hzero : ∑ r ∈ ((Finset.univ.erase p).erase q).filter (fun r => ¬ (q < r ∧ r < p)),
      f r = 0 := Finset.sum_eq_zero fun r hr => by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
    rcases lt_or_gt_of_ne hr.1.1 with hrq | hqr
    · exact hlt r hrq
    · exact hgt r (lt_of_le_of_ne (not_lt.mp fun h => hr.2 ⟨hqr, h⟩) hr.1.2.symm)
  rw [hzero, add_zero]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.ne', h.2.ne⟩, h⟩⟩

/-- Exact right-inverse identity `Ω_o^{[i]}(L) Π_o^{[i]}(L) = I_{mi}`. -/
theorem omegaObs_mul_piObs {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    omegaObs A C L i * piObs A C L i = 1 := by
  ext ⟨p, a⟩ ⟨q, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hne : (p, a) ≠ (q, b) := fun h => hpq.ne (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hpr : p < r
    · rw [omegaObs_apply_of_lt A C L i (p := (p, a)) (q := (r, c)) hpr, zero_mul]
    · have hrq : r < q := lt_of_le_of_lt (not_lt.mp hpr) hpq
      simp [hrq.ne, not_lt.mpr hrq.le]
  · have hdiag : (∑ r : Fin i, ∑ c : Fin m,
        omegaObs A C L i (p, a) (r, c) * piObs A C L i (r, c) (p, b)) =
        ∑ c : Fin m, omegaObs A C L i (p, a) (p, c) * piObs A C L i (p, c) (p, b) := by
      rw [Finset.sum_eq_single p]
      · intro r _ hrp
        refine Finset.sum_eq_zero fun c _ => ?_
        rcases lt_or_gt_of_ne hrp with hrp' | hpr'
        · simp [hrp'.ne, not_lt.mpr hrp'.le]
        · rw [omegaObs_apply_of_lt A C L i (p := (p, a)) (q := (r, c)) hpr', zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ p))
    rw [hdiag, Finset.sum_eq_single a]
    · simp [Matrix.one_apply, Prod.ext_iff]
    · intro c _ hca; simp [Matrix.one_apply, hca.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ a))
  · have hne : (p, a) ≠ (q, b) := fun h => hqp.ne' (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, sum_fin_split_Ioo hqp
      (fun r => ∑ c : Fin m, omegaObs A C L i (p, a) (r, c) * piObs A C L i (r, c) (q, b))
      (fun r hrq => Finset.sum_eq_zero fun c _ => by simp [hrq.ne, not_lt.mpr hrq.le])
      (fun r hpr => Finset.sum_eq_zero fun c _ => by
        rw [omegaObs_apply_of_lt A C L i (p := (p, a)) (q := (r, c)) hpr, zero_mul])]
    have hp_term : (∑ c : Fin m,
        omegaObs A C L i (p, a) (p, c) * piObs A C L i (p, c) (q, b)) =
        (C * (A + L * C) ^ (p.1 - q.1 - 1) * L) a b := by
      rw [Finset.sum_eq_single a]
      · simp [hqp.ne', hqp]
      · intro c _ hca; simp [hca.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ a))
    have hq_term : (∑ c : Fin m,
        omegaObs A C L i (p, a) (q, c) * piObs A C L i (q, c) (q, b)) =
        -(C * A ^ (p.1 - q.1 - 1) * L) a b := by
      rw [Finset.sum_eq_single b]
      · simp [hqp.ne', hqp]
      · intro c _ hcb; simp [hcb]
      · intro hm; exact False.elim (hm (Finset.mem_univ b))
    have hmid_term :
        (∑ r ∈ Finset.univ.filter (fun r : Fin i => q < r ∧ r < p), ∑ c : Fin m,
          omegaObs A C L i (p, a) (r, c) * piObs A C L i (r, c) (q, b)) =
        ∑ j ∈ Finset.range (p.1 - q.1 - 1),
          ((-C * A ^ (p.1 - q.1 - 1 - 1 - j) * L) * C * (A + L * C) ^ j * L) a b := by
      refine Finset.sum_bij (fun (r : Fin i) _ => r.1 - q.1 - 1)
        (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ heq => ?_) (fun j hj => ?_) (fun r hr => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr₁ hr₂
        exact Fin.ext (by omega)
      · rw [Finset.mem_range] at hj
        have hp_lt : p.1 < i := p.2
        refine ⟨⟨q.1 + 1 + j, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        have hidx1 : p.1 - r.1 - 1 = p.1 - q.1 - 1 - 1 - (r.1 - q.1 - 1) := by omega
        have hqr : q < r := hr.1
        have hrp : r < p := hr.2
        rw [show ((-C * A ^ (p.1 - q.1 - 1 - 1 - (r.1 - q.1 - 1)) * L) *
            C * (A + L * C) ^ (r.1 - q.1 - 1) * L) =
            (-C * A ^ (p.1 - q.1 - 1 - 1 - (r.1 - q.1 - 1)) * L) *
              (C * (A + L * C) ^ (r.1 - q.1 - 1) * L) by simp only [Matrix.mul_assoc],
          Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [omegaObs_apply_of_gt A C L i (p := (p, a)) (q := (r, c)) hrp, hidx1]
        have hpi : piObs A C L i (r, c) (q, b) =
            (C * (A + L * C) ^ (r.1 - q.1 - 1) * L) c b := by simp [hqr.ne', hqr]
        rw [hpi, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, neg_mul]
    rw [hp_term, hq_term, hmid_term]
    have hlem := congr_fun (congr_fun
      (mul_pow_mul_eq_add_mul_pow A L C L (p.1 - q.1 - 1)) a) b
    rw [Matrix.add_apply, Matrix.sum_apply] at hlem
    have hsum_eq : (C * (A + L * C) ^ (p.1 - q.1 - 1) * L) a b +
        -(C * A ^ (p.1 - q.1 - 1) * L) a b +
        ∑ x ∈ Finset.range (p.1 - q.1 - 1),
          (-C * A ^ (p.1 - q.1 - 1 - 1 - x) * L * C * (A + L * C) ^ x * L) a b =
        (C * A ^ (p.1 - q.1 - 1) * L) a b - (C * A ^ (p.1 - q.1 - 1) * L) a b := by
      rw [hlem]; abel
    rw [hsum_eq, sub_self]

/-- Exact left-inverse identity `Π_o^{[i]}(L) Ω_o^{[i]}(L) = I_{mi}`. -/
theorem piObs_mul_omegaObs {n m : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    piObs A C L i * omegaObs A C L i = 1 := by
  have h := omegaObs_mul_piObs (A + L * C) C (-L) i
  have hA : (A + L * C) + (-L) * C = A := by
    rw [Matrix.neg_mul, add_assoc, add_neg_cancel, add_zero]
  have hpi : piObs (A + L * C) C (-L) i = omegaObs A C L i := by
    ext p q
    simp only [piObs_apply, omegaObs_apply, hA, Matrix.mul_neg, Matrix.neg_apply]
  rwa [← piObs_eq_omegaObs, hpi] at h

/-! ### 5. Section 5.1.5 Core Expansion (`\label{eqn: important}` and `\label{eqn: case i=1}`) -/

private theorem kronecker_one_mul_kronecker_one {k m : ℕ} {K : Type*} [CommRing K]
    {R₁ : Matrix (Fin m) (Fin m) K} (hinv : IsUnit R₁.det) :
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) K) R₁⁻¹ *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) K) R₁ = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hpq : p₁ = q₁
  · subst hpq
    rw [Finset.sum_eq_single p₁]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
        ← Matrix.mul_apply, Matrix.nonsing_inv_mul R₁ hinv, Matrix.one_apply, Prod.mk.injEq,
        true_and]
    · intro r _ hr
      exact Finset.sum_eq_zero fun c _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ p₁))
  · have hne : (p₁, p₂) ≠ (q₁, q₂) := fun h => hpq (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hpq
    · simp
    · simp
    · simp

private theorem invertibilityMatrix_mul_left {n m k : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin m) (Fin m) K) :
    Matrix.invertibilityMatrix A B (T * C) k =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) K) T *
        Matrix.invertibilityMatrix A B C k := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p₁]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      Matrix.invertibilityMatrix_apply]
    split_ifs with hlt
    · simp
    · rw [show (T * C) * A ^ (p₁.1 + q₁.1 + 1 - k) * B =
          T * (C * A ^ (p₁.1 + q₁.1 + 1 - k) * B) by simp only [Matrix.mul_assoc],
        Matrix.mul_apply]
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ p₁))

/-- Core factorization `R Q_i^{[k]}(A, B, C) = S(L) Q_i^{[k]}(A + L C, B, R_1 C)`. -/
theorem rFull_mul_invertibilityMatrix_eq_sMatFull {n m k : ℕ} {K : Type*} [CommRing K]
    (RBlocks : ℕ → Matrix (Fin m) (Fin m) K) {R₁ : Matrix (Fin m) (Fin m) K}
    (hR₁ : IsUnit R₁.det) (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) (C : Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin n) (Fin m) K) :
    rFull RBlocks k * Matrix.invertibilityMatrix A B C k =
      sMatFull RBlocks R₁ A C L k *
        Matrix.invertibilityMatrix (A + L * C) B (R₁ * C) k := by
  rw [invertibilityMatrix_eq_omegaObs_mul_add_mul_right, sMatFull_def,
    invertibilityMatrix_mul_left]
  calc
    rFull RBlocks k * (omegaObs A C L k * Matrix.invertibilityMatrix (A + L * C) B C k)
        = rFull RBlocks k * omegaObs A C L k *
            ((1 : Matrix (Fin k × Fin m) (Fin k × Fin m) K) *
              Matrix.invertibilityMatrix (A + L * C) B C k) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = rFull RBlocks k * omegaObs A C L k *
          ((Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) K) R₁⁻¹ *
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) K) R₁) *
            Matrix.invertibilityMatrix (A + L * C) B C k) := by
          rw [kronecker_one_mul_kronecker_one hR₁]
    _ = rFull RBlocks k * omegaObs A C L k *
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) K) R₁⁻¹ *
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) K) R₁ *
            Matrix.invertibilityMatrix (A + L * C) B C k) := by
          simp only [Matrix.mul_assoc]

private theorem sMatFull_mul_invertibilityMatrix_col {n m k : ℕ} {K : Type*} [CommRing K]
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K)
    (i : Fin k) (a c : Fin m) :
    (sMatFull RBlocks R₁ A C L k *
        Matrix.invertibilityMatrix (A + L * C) B (R₁ * C) k) a (i, c) =
      (R₁ * C * (A + L * C) ^ i.1 * B +
        ∑ j ∈ Finset.Icc 2 (i.1 + 1),
          sMatBlock RBlocks R₁ A C L j *
            (R₁ * C * (A + L * C) ^ (i.1 + 1 - j) * B)) a c := by
  rcases k with _ | k'
  · exact Fin.elim0 i
  · let A₀ := A + L * C
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlast :
        (∑ b : Fin m,
          sMatFull RBlocks R₁ A C L (k' + 1) a (Fin.last k', b) *
            Matrix.invertibilityMatrix A₀ B (R₁ * C) (k' + 1) (Fin.last k', b) (i, c)) =
          (R₁ * C * A₀ ^ i.1 * B) a c := by
      have hnot_lt : ¬ (Fin.last k').1 + i.1 < (k' + 1) - 1 := by simp
      have hexp : (Fin.last k').1 + i.1 + 1 - (k' + 1) = i.1 := by simp
      have hlast_blk : ∀ b : Fin m,
          sMatFull RBlocks R₁ A C L (k' + 1) a (Fin.last k', b) =
            (1 : Matrix (Fin m) (Fin m) K) a b := fun b => by
        rw [sMatFull_block, Fin.val_last, show k' + 1 - k' = 1 by omega, sMatBlock_one hR₁ hinv]
      simp_rw [hlast_blk, Matrix.invertibilityMatrix_apply,
        ite_eq_right_iff.mpr fun h => absurd h hnot_lt, hexp]
      rw [Finset.sum_eq_single a]
      · simp [Matrix.mul_assoc]
      · intro b _ hba; simp [Matrix.one_apply_ne hba.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ a))
    have hfilt :
        (∑ p : Fin k', ∑ b : Fin m,
          sMatFull RBlocks R₁ A C L (k' + 1) a (p.castSucc, b) *
            Matrix.invertibilityMatrix A₀ B (R₁ * C) (k' + 1) (p.castSucc, b) (i, c)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin k' => k' - i.1 ≤ p.1), ∑ b : Fin m,
            sMatFull RBlocks R₁ A C L (k' + 1) a (p.castSucc, b) *
              Matrix.invertibilityMatrix A₀ B (R₁ * C) (k' + 1) (p.castSucc, b) (i, c) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rfl
      · apply Finset.sum_eq_zero
        intro b _
        have hlt : p.castSucc.1 + i.1 < (k' + 1) - 1 := by
          simp only [Fin.val_castSucc]; omega
        simp only [Matrix.invertibilityMatrix_apply, hlt, ↓reduceIte, mul_zero]
    have hsum_term :
        (∑ p ∈ Finset.univ.filter (fun p : Fin k' => k' - i.1 ≤ p.1), ∑ b : Fin m,
          sMatFull RBlocks R₁ A C L (k' + 1) a (p.castSucc, b) *
            Matrix.invertibilityMatrix A₀ B (R₁ * C) (k' + 1) (p.castSucc, b) (i, c)) =
          (∑ j ∈ Finset.Icc 2 (i.1 + 1),
            sMatBlock RBlocks R₁ A C L j * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)) a c := by
      rw [Matrix.sum_apply]
      refine Finset.sum_bij (fun (p : Fin k') _ => k' + 1 - p.1)
        (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun j hj => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_Icc.mpr ⟨by have := p.2; omega, by omega⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Fin.ext (by have := p₁.2; have := p₂.2; omega)
      · rw [Finset.mem_Icc] at hj
        refine ⟨⟨k' + 1 - j, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hnot_lt : ¬ p.castSucc.1 + i.1 < (k' + 1) - 1 := by
          simp only [Fin.val_castSucc]; omega
        have hexp : p.castSucc.1 + i.1 + 1 - (k' + 1) =
            i.1 + 1 - (k' + 1 - p.1) := by simp only [Fin.val_castSucc]; omega
        simp_rw [sMatFull_block, Fin.val_castSucc, Matrix.invertibilityMatrix_apply,
          ite_eq_right_iff.mpr fun h => absurd h hnot_lt, hexp, ← Matrix.mul_apply]
    rw [hfilt, hsum_term, hlast, add_comm, Matrix.add_apply]

/-- Single-block Markov expansion: for each `i : Fin k`, `Φ_i W_i = F_i` and `Φ_r W_i = 0` for
all `i < r`, where
`W_i = R_1 C (A + L C)^i B + ∑_{j=2}^{i+1} S_j(L) R_1 C (A + L C)^{i+1-j} B`. -/
theorem outputInjection_markov_single {n m k : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    (L : Matrix (Fin n) (Fin m) K) (i : Fin k) :
    (phiSingleExtract K ψ hψ i *
      (R₁ * C * (A + L * C) ^ i.1 * B +
        ∑ j ∈ Finset.Icc 2 (i.1 + 1),
          sMatBlock RBlocks R₁ A C L j *
            (R₁ * C * (A + L * C) ^ (i.1 + 1 - j) * B)) = F i) ∧
    (∀ r : Fin k, i < r →
      phiSingleExtract K ψ hψ r *
        (R₁ * C * (A + L * C) ^ i.1 * B +
          ∑ j ∈ Finset.Icc 2 (i.1 + 1),
            sMatBlock RBlocks R₁ A C L j *
              (R₁ * C * (A + L * C) ^ (i.1 + 1 - j) * B)) = 0) := by
  have hcol_eq : ∀ (r : Fin k) (s : Fin (ψ r)) (c : Fin m),
      (phiSingleExtract K ψ hψ r *
        (R₁ * C * (A + L * C) ^ i.1 * B +
          ∑ j ∈ Finset.Icc 2 (i.1 + 1),
            sMatBlock RBlocks R₁ A C L j *
              (R₁ * C * (A + L * C) ^ (i.1 + 1 - j) * B))) s c =
      (phiSingleExtract K ψ hψ r *
        (rFull RBlocks k * Matrix.invertibilityMatrix A B C k)) s (i, c) := by
    intro r s c
    rw [phiSingleExtract_mul_apply', phiSingleExtract_mul_apply',
      ← sMatFull_mul_invertibilityMatrix_col hR₁ hinv A B C L i,
      ← rFull_mul_invertibilityMatrix_eq_sMatFull RBlocks hinv A B C L]
  exact ⟨funext fun s => funext fun c => (hcol_eq i s c).trans (hmult.2 i s c),
    fun r hir => funext fun s => funext fun c => (hcol_eq r s c).trans (hmult.1 r i hir s c)⟩

/-- Fundamental block-row Markov relation: under `IsAdmissibleRMultiplier`, `RBlocks 1 = R₁`,
and `IsUnit R₁.det`, the `i`-th to `k`-th block-row extraction of
`R₁ C A₀^i B + ∑_{j=2}^{i+1} S_j(L) R₁ C A₀^{i+1-j} B` has top block `F i` and vanishes on
all lower row blocks `r > i`. -/
theorem extract_outputInjection_markov_relation {n m k : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    (L : Matrix (Fin n) (Fin m) K) (hk : 0 < k) (i : Fin k) :
    let A₀ := A + L * C
    let kLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    let lhs :=
      phiExtract K ψ hψ i kLast * (R₁ * C * A₀ ^ i.1 * B) +
        ∑ j ∈ Finset.Icc 2 (i.1 + 1),
          (phiExtract K ψ hψ i kLast * sMatBlock RBlocks R₁ A C L j) *
            (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)
    (∀ (s : Fin (ψ i)) (c : Fin m),
        lhs ⟨s.1, lt_of_lt_of_le s.2 (by
          rw [psiRangeSum_def]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2)⟩))⟩ c =
          F i s c) ∧
    (∀ (r : Fin k) (hir : i < r) (s : Fin (ψ r)) (c : Fin m),
        lhs ⟨psiPrefixSum ψ r.1 - psiPrefixSum ψ i.1 + s.1, by
          have h1 := psiPrefixSum_add_psiRangeSum_eq_succ ψ
            (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2) : i ≤ kLast)
          have h2 := psiPrefixSum_mono ψ
            (Nat.succ_le_succ (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2) : r ≤ kLast))
          have h3 := psiPrefixSum_mono ψ (Fin.le_def.mp (le_of_lt hir))
          rw [psiPrefixSum_succ, Nat.succ_eq_add_one] at h2
          have hs := s.2
          omega⟩ c = 0) := by
  intro A₀ kLast lhs
  let W := R₁ * C * A₀ ^ i.1 * B +
    ∑ j ∈ Finset.Icc 2 (i.1 + 1),
      sMatBlock RBlocks R₁ A C L j * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)
  have hlhs_eq : lhs = phiExtract K ψ hψ i kLast * W := by
    simp only [lhs, W, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_assoc]
  have hsingle := outputInjection_markov_single hψ hmult hR₁ hinv L i
  constructor
  · intro s c
    have hi0 : phiSingleExtract K ψ hψ i * W = F i := hsingle.1
    rw [hlhs_eq, phiExtract_mul_apply,
      ← phiSingleExtract_mul_apply ψ hψ i W s c, hi0]
  · intro r hir s c
    rw [hlhs_eq, phiExtract_mul_apply]
    have hsum : psiPrefixSum ψ i.1 + (psiPrefixSum ψ r.1 - psiPrefixSum ψ i.1 + s.1) =
        psiPrefixSum ψ r.1 + s.1 := by
      have hmono := psiPrefixSum_mono ψ (Fin.le_def.mp (le_of_lt hir))
      omega
    have hlt : psiPrefixSum ψ r.1 - psiPrefixSum ψ i.1 + s.1 < psiRangeSum ψ i kLast := by
      have h1 := psiPrefixSum_add_psiRangeSum_eq_succ ψ
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2) : i ≤ kLast)
      have h2 := psiPrefixSum_mono ψ
        (Nat.succ_le_succ (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2) : r ≤ kLast))
      have h3 := psiPrefixSum_mono ψ (Fin.le_def.mp (le_of_lt hir))
      rw [psiPrefixSum_succ, Nat.succ_eq_add_one] at h2
      have hs := s.2
      omega
    have hidx : (⟨psiPrefixSum ψ i.1 + (psiPrefixSum ψ r.1 - psiPrefixSum ψ i.1 + s.1),
        psiOffsetLt hψ i kLast ⟨psiPrefixSum ψ r.1 - psiPrefixSum ψ i.1 + s.1, hlt⟩⟩ : Fin m) =
        ⟨psiPrefixSum ψ r.1 + s.1, psiSingleOffsetLt hψ r s⟩ := Fin.ext hsum
    have hr0 : phiSingleExtract K ψ hψ r * W = 0 := hsingle.2 r hir
    rw [hidx, ← phiSingleExtract_mul_apply ψ hψ r W s c, hr0, Matrix.zero_apply]

/-- Lower-block matrix vanishing form of the block-row Markov relation: for `i.1 + 1 < k`, the
rows from `i + 1` to `k - 1` of the Markov expansion vanish identically. -/
theorem extract_outputInjection_markov_relation_lower_zero {n m k : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    (L : Matrix (Fin n) (Fin m) K) {i : Fin k} (hi : i.1 + 1 < k) :
    let A₀ := A + L * C
    let iNext : Fin k := ⟨i.1 + 1, hi⟩
    let kLast : Fin k := ⟨k - 1, Nat.sub_lt i.pos Nat.zero_lt_one⟩
    phiExtract K ψ hψ iNext kLast * (R₁ * C * A₀ ^ i.1 * B) +
      ∑ j ∈ Finset.Icc 2 (i.1 + 1),
        (phiExtract K ψ hψ iNext kLast * sMatBlock RBlocks R₁ A C L j) *
          (R₁ * C * A₀ ^ (i.1 + 1 - j) * B) = 0 := by
  intro A₀ iNext kLast
  let W := R₁ * C * A₀ ^ i.1 * B +
    ∑ j ∈ Finset.Icc 2 (i.1 + 1),
      sMatBlock RBlocks R₁ A C L j * (R₁ * C * A₀ ^ (i.1 + 1 - j) * B)
  have hlhs :
      phiExtract K ψ hψ iNext kLast * (R₁ * C * A₀ ^ i.1 * B) +
        ∑ j ∈ Finset.Icc 2 (i.1 + 1),
          (phiExtract K ψ hψ iNext kLast * sMatBlock RBlocks R₁ A C L j) *
            (R₁ * C * A₀ ^ (i.1 + 1 - j) * B) =
        phiExtract K ψ hψ iNext kLast * W := by
    simp only [W, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_assoc]
  rw [hlhs]
  have hsingle := (outputInjection_markov_single hψ hmult hR₁ hinv L i).2
  ext a c
  rw [phiExtract_mul_apply, Matrix.zero_apply]
  let idx : Fin m := ⟨psiPrefixSum ψ iNext.1 + a.1, psiOffsetLt hψ iNext kLast a⟩
  change W idx c = 0
  rw [← Matrix.one_mul W, ← sum_psiExtract_mul_phiSingleExtract K ψ hψ, Matrix.sum_mul,
    Matrix.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hir : i < r
  · have hr0 : phiSingleExtract K ψ hψ r * W = 0 := hsingle r hir
    rw [hr0, Matrix.zero_apply, mul_zero]
  · have h1 : psiPrefixSum ψ r.1 + b.1 < psiPrefixSum ψ (r.1 + 1) := by
      rw [psiPrefixSum_succ]; exact Nat.add_lt_add_left b.2 _
    have h2 : psiPrefixSum ψ (r.1 + 1) ≤ psiPrefixSum ψ iNext.1 :=
      psiPrefixSum_mono ψ (Nat.succ_le_succ (Fin.le_def.mp (not_lt.mp hir)))
    have hne : idx.1 ≠ psiPrefixSum ψ r.1 + b.1 := by dsimp [idx]; omega
    simp [psiExtract_apply, hne]

/-- Base identity at `i = 0`: `Φ_0 R_1 C B = H_0` and `Φ_r R_1 C B = 0` for all `0 < r`. -/
theorem outputInjection_base_single {n m k : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {ψ : Fin k → ℕ} (hψ : ∑ r, ψ r = m)
    {F : ∀ j : Fin k, Matrix (Fin (ψ j)) (Fin m) K}
    {RBlocks : ℕ → Matrix (Fin m) (Fin m) K} {R₁ : Matrix (Fin m) (Fin m) K}
    (hmult : IsAdmissibleRMultiplier A B C ψ hψ F RBlocks)
    (hR₁ : RBlocks 1 = R₁) (hinv : IsUnit R₁.det)
    (L : Matrix (Fin n) (Fin m) K) (hk : 0 < k) :
    (phiSingleExtract K ψ hψ ⟨0, hk⟩ * (R₁ * C * B) =
      hBlock ψ hψ (fun j => sMatBlock RBlocks R₁ A C L j) F ⟨0, hk⟩) ∧
    (∀ r : Fin k, ⟨0, hk⟩ < r → phiSingleExtract K ψ hψ r * (R₁ * C * B) = 0) := by
  have hsingle := outputInjection_markov_single hψ hmult hR₁ hinv L ⟨0, hk⟩
  have hIcc : Finset.Icc 2 ((⟨0, hk⟩ : Fin k).1 + 1) = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp only [pow_zero, Matrix.mul_one, hIcc, Finset.sum_empty, add_zero] at hsingle
  rw [hBlock_zero]
  exact hsingle

end

end Papers.arxiv_2609_20018
