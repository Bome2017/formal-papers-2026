module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08568.Preliminaries
public import Papers.arxiv_2601_08568.SignedCSS
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Systematic.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import TauCeti.InformationTheory.Coding.Equivalence

import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Reindex
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Step 1 of the CSS Construction from Classical Divisible Codes (`arXiv:2601.08568v2`)

Formalizes Step 1 of Section 3.1 and Appendix A of Reddy–Kashyap (`arXiv:2601.08568v2`):

1. **Systematic form `[I_k | A]` (Eq. (6))**: `systematicGenMatrix`, `systematicCode`,
   parity-check matrix `[Aᵀ | I_{n-k}]`, `exists_isPermutationEquivalent_systematic`, and
   `step1DefaultT`.
2. **Appendix A Proposition 21**: $2^{m-p+1}$-divisibility of $p$-wise Schur products of rows of
   $A$, weight congruence $w_H(r) \equiv -1 \pmod{2^m}$ (Eq. (19)), and full row rank of $A$.
3. **Step 1 punctured/shortened CSS pair (Eq. (7))**: `step1Code₁` (`step1Code₁_def`),
   `step1Code₂` (`step1Code₂_def`), `step1BlockA₁` (`step1BlockA₁_def`), `step1BlockA₂`
   (`step1BlockA₂_def`), `step1Code₂GenMatrix` (`step1Code₂GenMatrix_def`), `step1CosetBasis`,
   inclusion $C_2 \le C_1$, and reindexing identifications with `TauCeti.puncture` and
   `TauCeti.shorten`.
4. **Appendix A Proposition 22**: $2^m$-divisibility of $C_2$, $2^{m-1}$-divisibility of
   $x * y$ for $x \in C_2, y \in C_1$, and coset-representative weight congruence
   $w_H(y_a) \equiv -w_H(a) \pmod{2^m}$.
5. **Lemma 1, Remark 2, Lemma 3**: coset basis, dimensions, minimum-distance bounds, self-duality
   ($C_2 = C_1^\perp$ when $C$ is self-dual), stabilizer weight bound, and $[[n - t, t, \ge t]]_2$
   parameters of $\mathrm{CSS}(C_1, C_2)$.
-/

public section

namespace Papers.arxiv_2601_08568

open TauCeti Matrix

section CoordinateHelpers

private def splitFinEquiv {a b n : ℕ} (hab : a + b = n) : Fin n ≃ Fin a ⊕ Fin b :=
  (finSumFinEquiv.trans (finCongr hab)).symm

private lemma splitFinEquiv_symm_inl {a b n : ℕ} (hab : a + b = n) (i : Fin a) :
    (splitFinEquiv hab).symm (Sum.inl i) = ⟨i.1, by omega⟩ := by
  ext; simp [splitFinEquiv]

private lemma splitFinEquiv_symm_inr {a b n : ℕ} (hab : a + b = n) (j : Fin b) :
    (splitFinEquiv hab).symm (Sum.inr j) = ⟨a + j.1, by omega⟩ := by
  ext; simp [splitFinEquiv]

private lemma splitFinEquiv_apply_lt {a b n : ℕ} (hab : a + b = n) {j : Fin n} (hj : j.1 < a) :
    splitFinEquiv hab j = Sum.inl ⟨j.1, hj⟩ := by
  rw [← (splitFinEquiv hab).eq_symm_apply, splitFinEquiv_symm_inl]

private lemma splitFinEquiv_apply_le {a b n : ℕ} (hab : a + b = n) {j : Fin n} (hj : a ≤ j.1) :
    splitFinEquiv hab j = Sum.inr ⟨j.1 - a, by omega⟩ := by
  rw [← (splitFinEquiv hab).eq_symm_apply, splitFinEquiv_symm_inr]
  ext; exact (Nat.add_sub_cancel' hj).symm

private lemma hammingNorm_comp_splitFinEquiv {a b n : ℕ} (hab : a + b = n)
    (x : Fin a → ZMod 2) (y : Fin b → ZMod 2) :
    hammingNorm (Sum.elim x y ∘ splitFinEquiv hab) = hammingNorm x + hammingNorm y := by
  rw [Equiv.hammingNorm_comp, hammingNorm_sumElim]

end CoordinateHelpers

section SystematicForm

/-- Systematic generator matrix `[I_k | A]` on `Fin k × Fin n` for `k ≤ n`. -/
def systematicGenMatrix {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : Matrix (Fin k) (Fin n) (ZMod 2) :=
  (fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) A).submatrix id
    (splitFinEquiv (Nat.add_sub_of_le hkn))

lemma systematicGenMatrix_def {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    systematicGenMatrix hkn A =
      (fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) A).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))).symm := by
  rfl

@[simp] lemma systematicGenMatrix_apply_lt {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (r : Fin k) {j : Fin n} (hj : j.1 < k) :
    systematicGenMatrix hkn A r j = (1 : Matrix (Fin k) (Fin k) (ZMod 2)) r ⟨j.1, hj⟩ := by
  rw [systematicGenMatrix, Matrix.submatrix_apply, id_eq, splitFinEquiv_apply_lt _ hj,
    Matrix.fromCols_apply_inl]

@[simp] lemma systematicGenMatrix_apply_le {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (r : Fin k) {j : Fin n} (hj : k ≤ j.1) :
    systematicGenMatrix hkn A r j = A r ⟨j.1 - k, by omega⟩ := by
  rw [systematicGenMatrix, Matrix.submatrix_apply, id_eq, splitFinEquiv_apply_le _ hj,
    Matrix.fromCols_apply_inr]

/-- Binary `[n, k]` linear code generated by the systematic generator matrix `[I_k | A]`. -/
def systematicCode {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : LinearCode (ZMod 2) (Fin n) :=
  (systematicGenMatrix hkn A).generatedBy

lemma systematicCode_def {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    systematicCode hkn A = (systematicGenMatrix hkn A).generatedBy := by
  rfl

/-- Systematic parity-check matrix `[Aᵀ | I_{n - k}]` on `Fin (n - k) × Fin n`. -/
def systematicParityCheckMatrix {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : Matrix (Fin (n - k)) (Fin n) (ZMod 2) :=
  (fromCols Aᵀ (1 : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod 2))).submatrix id
    (splitFinEquiv (Nat.add_sub_of_le hkn))

lemma systematicParityCheckMatrix_def {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    systematicParityCheckMatrix hkn A =
      (fromCols Aᵀ (1 : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod 2))).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))).symm := by
  rfl

theorem linearIndependent_systematicGenMatrix {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    LinearIndependent (ZMod 2) (systematicGenMatrix hkn A).row := by
  let e := splitFinEquiv (Nat.add_sub_of_le hkn)
  have hrow : (systematicGenMatrix hkn A).row =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap ∘
        (fromCols (1 : Matrix (Fin k) (Fin k) (ZMod 2)) A).row := by
    ext r j; rfl
  rw [hrow]
  exact (Matrix.linearIndependent_row_one_fromCols A).map' _
    (LinearEquiv.ker (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e))

@[simp] theorem finrank_systematicCode {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    Module.finrank (ZMod 2) (systematicCode hkn A) = k :=
  (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (systematicGenMatrix hkn A))
    (linearIndependent_systematicGenMatrix hkn A)).symm.trans (Fintype.card_fin k)

theorem linearIndependent_systematicParityCheckMatrix {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    LinearIndependent (ZMod 2) (systematicParityCheckMatrix hkn A).row := by
  let e := splitFinEquiv (Nat.add_sub_of_le hkn)
  have hrow : (systematicParityCheckMatrix hkn A).row =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap ∘
        (fromCols Aᵀ (1 : Matrix (Fin (n - k)) (Fin (n - k)) (ZMod 2))).row := by
    ext r j; rfl
  rw [hrow]
  exact (Matrix.linearIndependent_row_fromCols_one Aᵀ).map' _
    (LinearEquiv.ker (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e))

/-- `[Aᵀ | I_{n - k}]` is a parity-check matrix for `systematicCode hkn A` and generates its
Euclidean dual. -/
theorem systematicCode_parityCheckMatrix {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    (systematicCode hkn A).IsParityCheckMatrix (systematicParityCheckMatrix hkn A) ∧
      LinearCode.IsGeneratorMatrix (systematicCode hkn A).euclideanDual
        (systematicParityCheckMatrix hkn A) ∧
      (systematicCode hkn A).euclideanDual = (systematicParityCheckMatrix hkn A).generatedBy := by
  have hneg : -Aᵀ = Aᵀ := by ext r i; exact CharTwo.neg_eq _
  have hchk : systematicCode hkn A = (systematicParityCheckMatrix hkn A).checkedBy := by
    rw [systematicCode_def, systematicGenMatrix_def,
      Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one_submatrix,
      hneg, systematicParityCheckMatrix_def]
  have hdual : (systematicCode hkn A).euclideanDual =
      (systematicParityCheckMatrix hkn A).generatedBy := by
    rw [hchk, Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  refine ⟨?_, ?_, hdual⟩
  · rw [LinearCode.isParityCheckMatrix_def, hchk]
  · rw [LinearCode.isGeneratorMatrix_def, hdual]

@[simp] theorem finrank_systematicCode_euclideanDual {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    Module.finrank (ZMod 2) (systematicCode hkn A).euclideanDual = n - k := by
  rw [(systematicCode_parityCheckMatrix hkn A).2.2]
  exact (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (systematicParityCheckMatrix hkn A))
    (linearIndependent_systematicParityCheckMatrix hkn A)).symm.trans (Fintype.card_fin (n - k))

/-- Any binary linear code is permutation-equivalent to a systematic code `[I_k | A]`,
preserving divisibility, self-duality, minimum distance, and dual minimum distance. -/
theorem exists_isPermutationEquivalent_systematic {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) :
    ∃ (hkn : Module.finrank (ZMod 2) C ≤ n) (e : Fin n ≃ Fin n)
      (A : Matrix (Fin (Module.finrank (ZMod 2) C))
        (Fin (n - Module.finrank (ZMod 2) C)) (ZMod 2)),
      reindex C e = systematicCode hkn A ∧
      (∀ Δ : ℕ, C.IsDivisible Δ ↔ (systematicCode hkn A).IsDivisible Δ) ∧
      (C.IsSelfDual ↔ (systematicCode hkn A).IsSelfDual) ∧
      (systematicCode hkn A : Set (Fin n → ZMod 2)).hammingMinDist =
        (C : Set (Fin n → ZMod 2)).hammingMinDist ∧
      ((systematicCode hkn A).euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist =
        (C.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist := by
  classical
  have hkn : Module.finrank (ZMod 2) C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet C
  have hs_card : Fintype.card s = Module.finrank (ZMod 2) C := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hs.ncard_eq_finrank]
  have hsc_card : Fintype.card ↥(sᶜ) = n - Module.finrank (ZMod 2) C := by
    rw [Fintype.card_compl_set, Fintype.card_fin, hs_card]
  let e₁ : Fin (Module.finrank (ZMod 2) C) ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  let e₂ : Fin (n - Module.finrank (ZMod 2) C) ≃ ↥(sᶜ) := (Fintype.equivFinOfCardEq hsc_card).symm
  let e : Fin n ≃ Fin n :=
    (splitFinEquiv (Nat.add_sub_of_le hkn)).trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl s))
  let A : Matrix (Fin (Module.finrank (ZMod 2) C))
      (Fin (n - Module.finrank (ZMod 2) C)) (ZMod 2) :=
    (hs.generatorMatrix.submatrix id (Subtype.val : ↥(sᶜ) → Fin n)).submatrix e₁ e₂
  have hmat : hs.generatorMatrix.submatrix e₁ e = systematicGenMatrix hkn A := by
    ext r j
    have hsplit : hs.generatorMatrix (e₁ r) (e j) =
        (hs.generatorMatrix.submatrix id (Equiv.Set.sumCompl s)) (e₁ r)
          (Equiv.sumCongr e₁ e₂ (splitFinEquiv (Nat.add_sub_of_le hkn) j)) := rfl
    rw [Matrix.submatrix_apply, hsplit, hs.generatorMatrix_submatrix_sumCompl]
    rcases hsp : splitFinEquiv (Nat.add_sub_of_le hkn) j with i | i
    · have hj_eq : j = ⟨i.1, by omega⟩ :=
        ((Equiv.eq_symm_apply _).mpr hsp).trans (splitFinEquiv_symm_inl _ i)
      have hj_val : j.1 = i.1 := congrArg Fin.val hj_eq
      have hj : j.1 < Module.finrank (ZMod 2) C := by rw [hj_val]; exact i.isLt
      have hj' : (⟨j.1, hj⟩ : Fin (Module.finrank (ZMod 2) C)) = i := Fin.ext hj_val
      rw [systematicGenMatrix_apply_lt hkn A r hj, hj']
      simp [Matrix.one_apply, e₁.injective.eq_iff]
    · have hj_eq : j = ⟨Module.finrank (ZMod 2) C + i.1, by omega⟩ :=
        ((Equiv.eq_symm_apply _).mpr hsp).trans (splitFinEquiv_symm_inr _ i)
      have hj_val : j.1 = Module.finrank (ZMod 2) C + i.1 := congrArg Fin.val hj_eq
      have hj : Module.finrank (ZMod 2) C ≤ j.1 := by rw [hj_val]; exact Nat.le_add_right _ _
      have hj' : (⟨j.1 - Module.finrank (ZMod 2) C, by omega⟩ :
          Fin (n - Module.finrank (ZMod 2) C)) = i := Fin.ext (by dsimp only; omega)
      rw [systematicGenMatrix_apply_le hkn A r hj, hj']
      rfl
  have hrow_gen : (hs.generatorMatrix.submatrix e₁ id).generatedBy = C := by
    rw [Matrix.generatedBy_eq_span_rows]
    conv_rhs => rw [← hs.generatedBy_generatorMatrix, Matrix.generatedBy_eq_span_rows]
    congr 1; ext v; simp only [Set.mem_range]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨e₁ r, hr⟩, fun ⟨s₀, hs₀⟩ ↦ ⟨e₁.symm s₀, ?_⟩⟩
    ext j; rw [Matrix.row_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, ← hs₀]
    rfl
  have hreidx : reindex C e = systematicCode hkn A := by
    rw [reindex_def]
    conv_lhs => rw [← hrow_gen, ← Matrix.generatedBy_submatrix_equiv]
    rw [systematicCode_def, ← hmat]
    rfl
  have hperm : IsPermutationEquivalent (systematicCode hkn A) C :=
    hreidx ▸ isPermutationEquivalent_reindex C e
  refine ⟨hkn, e, A, hreidx, fun Δ ↦ ?_, hperm.isSelfDual_iff.symm, hperm.hammingMinDist_eq,
    hperm.euclideanDual.hammingMinDist_eq⟩
  simp only [LinearCode.isDivisible_iff]
  exact (hperm.isMonomialEquivalent.forall_dvd_hammingNorm_iff Δ).symm

/-- Default Step 1 puncture size $t = \lfloor \frac{1}{2} \min\{k, d, d^\perp\} \rfloor$. -/
noncomputable def step1DefaultT {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) : ℕ :=
  min (min (Module.finrank (ZMod 2) C) (C : Set (Fin n → ZMod 2)).hammingMinDist)
    (C.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist / 2

lemma step1DefaultT_def {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    step1DefaultT C =
      min (min (Module.finrank (ZMod 2) C) (C : Set (Fin n → ZMod 2)).hammingMinDist)
        (C.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist / 2 := by
  rfl

lemma step1DefaultT_le_finrank {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    step1DefaultT C ≤ Module.finrank (ZMod 2) C := by
  rw [step1DefaultT_def]; omega

lemma two_mul_step1DefaultT_le_hammingMinDist {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    2 * step1DefaultT C ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist := by
  rw [step1DefaultT_def]; omega

lemma two_mul_step1DefaultT_le_dual_hammingMinDist {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    2 * step1DefaultT C ≤ (C.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist := by
  rw [step1DefaultT_def]; omega

end SystematicForm

section Proposition6

private lemma systematicGenMatrix_row_eq {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (i : Fin k) :
    (systematicGenMatrix hkn A).row i =
      Sum.elim (fun j : Fin k ↦ if i = j then (1 : ZMod 2) else 0) (A.row i) ∘
        splitFinEquiv (Nat.add_sub_of_le hkn) := by
  ext c; rfl

/-- Appendix A Proposition 21, Part 1:
for $2 \le p \le \min(m, k)$ and $p$ distinct rows of $A$, their Schur product has Hamming weight
divisible by $2^{m - p + 1}$. -/
theorem proposition_6_part1 {k n m p : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hp2 : 2 ≤ p) (hpmk : p ≤ min m k) {ι : Fin p → Fin k} (hι : Function.Injective ι) :
    2 ^ (m - p + 1) ∣ hammingNorm (∏ j : Fin p, A.row (ι j)) := by
  have hprod_eq : (∏ j : Fin p, (systematicGenMatrix hkn A).row (ι j)) =
      Sum.elim (0 : Fin k → ZMod 2) (∏ j : Fin p, A.row (ι j)) ∘
        splitFinEquiv (Nat.add_sub_of_le hkn) := by
    ext c
    rcases hc : splitFinEquiv (Nat.add_sub_of_le hkn) c with r | r
    · rw [Function.comp_apply, hc, Sum.elim_inl, Pi.zero_apply, Finset.prod_apply]
      have h0 : ∃ j : Fin p, ι j ≠ r := by
        let j₀ : Fin p := ⟨0, by omega⟩
        let j₁ : Fin p := ⟨1, by omega⟩
        have hne : j₁ ≠ j₀ := by
          intro h; have := congrArg Fin.val h; dsimp [j₁, j₀] at this; omega
        by_cases h : ι j₀ = r
        · exact ⟨j₁, fun h1 ↦ absurd (hι (h1.trans h.symm)) hne⟩
        · exact ⟨j₀, h⟩
      obtain ⟨j, hj⟩ := h0
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      change (systematicGenMatrix hkn A).row (ι j) c = 0
      rw [systematicGenMatrix_row_eq, Function.comp_apply, hc, Sum.elim_inl]
      exact ite_eq_right_iff.mpr fun hc' ↦ absurd hc' hj
    · rw [Function.comp_apply, hc, Sum.elim_inr, Finset.prod_apply, Finset.prod_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [systematicGenMatrix_row_eq, Function.comp_apply, hc, Sum.elim_inr]
  have hdvd := isDivisible_pow_two_prod_dvd hdiv (by omega : 1 ≤ p) (by omega : p ≤ m)
    (fun j ↦ (systematicGenMatrix hkn A).row (ι j))
    (fun j ↦ Matrix.row_mem_generatedBy _ _)
  rwa [hprod_eq, hammingNorm_comp_splitFinEquiv, hammingNorm_zero, zero_add] at hdvd

/-- Appendix A Proposition 21, Part 2 (divisibility form):
every row $r$ of $A$ satisfies $2^m \mid w_H(r) + 1$. -/
theorem proposition_6_part2_dvd {k n m : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (i : Fin k) : 2 ^ m ∣ hammingNorm (A.row i) + 1 := by
  have hmem : (systematicGenMatrix hkn A).row i ∈ systematicCode hkn A :=
    Matrix.row_mem_generatedBy _ i
  have hdvd := (LinearCode.isDivisible_iff.mp hdiv) _ hmem
  have hwt : hammingNorm ((systematicGenMatrix hkn A).row i) = hammingNorm (A.row i) + 1 := by
    rw [systematicGenMatrix_row_eq, hammingNorm_comp_splitFinEquiv, add_comm]
    congr 1
    have hs : (fun j : Fin k ↦ if i = j then (1 : ZMod 2) else 0) = Pi.single i (1 : ZMod 2) := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [hs, hammingNorm, Finset.card_eq_one]
    exact ⟨i, by ext j; simp [Pi.single_apply]⟩
  rwa [hwt] at hdvd

/-- Appendix A Proposition 21, Part 2 (Eq. (19)):
every row $r$ of $A$ satisfies $w_H(r) \equiv -1 \pmod{2^m}$. -/
theorem proposition_6_part2 {k n m : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (i : Fin k) : ((hammingNorm (A.row i) : ℕ) : ZMod (2 ^ m)) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  exact_mod_cast (ZMod.natCast_eq_zero_iff (hammingNorm (A.row i) + 1) (2 ^ m)).mpr
    (proposition_6_part2_dvd hkn hdiv i)

/-- Every row of $A$ has odd Hamming weight when $m \ge 1$. -/
theorem proposition_6_part2_odd {k n m : ℕ} (hkn : k ≤ n) (hm : 1 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (i : Fin k) : Odd (hammingNorm (A.row i)) := by
  have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega : m ≠ 0)
  obtain ⟨q, hq⟩ := dvd_trans h2m (proposition_6_part2_dvd hkn hdiv i)
  refine ⟨q - 1, ?_⟩
  omega

/-- Appendix A Proposition 21, Part 3 (full row rank):
the rows of $A$ are linearly independent over $\mathbb{F}_2$. -/
theorem proposition_6_part3 {k n m : ℕ} (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    LinearIndependent (ZMod 2) A.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdot_eq : ∀ r : Fin k, A.row r ⬝ᵥ A.row i = if r = i then 1 else 0 := by
    intro r
    rw [dotProduct_eq_hammingNorm_mul]
    by_cases hri : r = i
    · subst hri
      have hmul : A.row r * A.row r = A.row r := by
        ext j; simp only [Pi.mul_apply, Matrix.row_apply]
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (A r j) with h | h <;> simp [h]
      rw [hmul, ite_eq_left_iff.mpr fun hc' ↦ absurd rfl hc']
      exact ZMod.natCast_eq_one_iff_odd.mpr (proposition_6_part2_odd hkn (by omega) hdiv r)
    · rw [ite_eq_right_iff.mpr fun hc' ↦ absurd hc' hri]
      have hk2 : 2 ≤ k := by
        by_contra hk
        have : Subsingleton (Fin k) := ⟨fun a b ↦ Fin.ext (by omega)⟩
        exact hri (Subsingleton.elim r i)
      let ι : Fin 2 → Fin k := ![r, i]
      have hι : Function.Injective ι := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hri
        · exact absurd hab.symm hri
        · rfl
      have hdvd := proposition_6_part1 hkn hdiv le_rfl (by omega : 2 ≤ min m k) hι
      have hmul : (∏ j : Fin 2, A.row (ι j)) = A.row r * A.row i := by
        rw [Fin.prod_univ_two]; rfl
      rw [hmul] at hdvd
      have h2 : 2 ∣ hammingNorm (A.row r * A.row i) :=
        dvd_trans (dvd_pow_self 2 (by omega : m - 2 + 1 ≠ 0)) hdvd
      exact ZMod.natCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr h2)
  have h0 : (∑ r : Fin k, c r • A.row r) ⬝ᵥ A.row i = 0 := by rw [hc, zero_dotProduct]
  rw [sum_dotProduct] at h0
  simp only [smul_dotProduct, smul_eq_mul, hdot_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact h0

/-- Full row rank of $A$ (`A.rank = k`) from Proposition 21, Part 3. -/
theorem proposition_6_part3_rank {k n m : ℕ} (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) : A.rank = k := by
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card (proposition_6_part3 hkn hm hdiv),
    Fintype.card_fin]

end Proposition6

section Step1Construction

/-- Top block $A_1 \in \mathbb{F}_2^{t \times (n - k)}$ of $A$. -/
def step1BlockA₁ {t k n : ℕ} (htk : t ≤ k)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : Matrix (Fin t) (Fin (n - k)) (ZMod 2) :=
  A.submatrix (Fin.castLE htk) id

/-- Bottom block $A_2 \in \mathbb{F}_2^{(k - t) \times (n - k)}$ of $A$. -/
def step1BlockA₂ {t k n : ℕ} (htk : t ≤ k)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : Matrix (Fin (k - t)) (Fin (n - k)) (ZMod 2) :=
  A.submatrix (fun i : Fin (k - t) ↦ ⟨t + i.1, by omega⟩) id

lemma step1BlockA₁_def {t k n : ℕ} (htk : t ≤ k) (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1BlockA₁ htk A = A.submatrix (Fin.castLE htk) id := by rfl

lemma step1BlockA₂_def {t k n : ℕ} (htk : t ≤ k) (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1BlockA₂ htk A = A.submatrix (fun i : Fin (k - t) ↦ ⟨t + i.1, by omega⟩) id := by rfl

@[simp] lemma step1BlockA₁_apply {t k n : ℕ} (htk : t ≤ k)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (i : Fin t) (j : Fin (n - k)) :
    step1BlockA₁ htk A i j = A ⟨i.1, by omega⟩ j := by rfl

@[simp] lemma step1BlockA₂_apply {t k n : ℕ} (htk : t ≤ k)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (i : Fin (k - t)) (j : Fin (n - k)) :
    step1BlockA₂ htk A i j = A ⟨t + i.1, by omega⟩ j := by rfl

/-- Rows of $G_{C_1 / C_2} = [0_{t \times (k - t)} \mid A_1]$. -/
def step1CosetBasis {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (i : Fin t) : Fin (n - t) → ZMod 2 :=
  Sum.elim (0 : Fin (k - t) → ZMod 2) ((step1BlockA₁ htk A).row i) ∘
    splitFinEquiv (by omega : (k - t) + (n - k) = n - t)

lemma step1CosetBasis_def {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (i : Fin t) :
    step1CosetBasis htk hkn A i =
      Sum.elim (0 : Fin (k - t) → ZMod 2) ((step1BlockA₁ htk A).row i) ∘
        (finSumFinEquiv.trans (finCongr (by omega : (k - t) + (n - k) = n - t))).symm := by
  rfl

@[simp] lemma step1CosetBasis_apply_lt {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (i : Fin t) {j : Fin (n - t)}
    (hj : j.1 < k - t) : step1CosetBasis htk hkn A i j = 0 := by
  rw [step1CosetBasis, Function.comp_apply, splitFinEquiv_apply_lt _ hj, Sum.elim_inl,
    Pi.zero_apply]

@[simp] lemma step1CosetBasis_apply_le {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (i : Fin t) {j : Fin (n - t)}
    (hj : k - t ≤ j.1) :
    step1CosetBasis htk hkn A i j = A ⟨i.1, by omega⟩ ⟨j.1 - (k - t), by omega⟩ := by
  rw [step1CosetBasis, Function.comp_apply, splitFinEquiv_apply_le _ hj, Sum.elim_inr,
    Matrix.row_apply, step1BlockA₁_apply]

/-- Generator matrix $G_{C_2} = [I_{k - t} \mid A_2]$ of $C_2$. -/
def step1Code₂GenMatrix {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    Matrix (Fin (k - t)) (Fin (n - t)) (ZMod 2) :=
  (fromCols (1 : Matrix (Fin (k - t)) (Fin (k - t)) (ZMod 2)) (step1BlockA₂ htk A)).submatrix
    id (splitFinEquiv (by omega : (k - t) + (n - k) = n - t))

lemma step1Code₂GenMatrix_def {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₂GenMatrix htk hkn A =
      (fromCols (1 : Matrix (Fin (k - t)) (Fin (k - t)) (ZMod 2))
        (step1BlockA₂ htk A)).submatrix id
          (finSumFinEquiv.trans (finCongr (by omega : (k - t) + (n - k) = n - t))).symm := by
  rfl

@[simp] lemma step1Code₂GenMatrix_apply_lt {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (r : Fin (k - t)) {j : Fin (n - t)}
    (hj : j.1 < k - t) :
    step1Code₂GenMatrix htk hkn A r j =
      (1 : Matrix (Fin (k - t)) (Fin (k - t)) (ZMod 2)) r ⟨j.1, hj⟩ := by
  rw [step1Code₂GenMatrix, Matrix.submatrix_apply, id_eq, splitFinEquiv_apply_lt _ hj,
    Matrix.fromCols_apply_inl]

@[simp] lemma step1Code₂GenMatrix_apply_le {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) (r : Fin (k - t)) {j : Fin (n - t)}
    (hj : k - t ≤ j.1) :
    step1Code₂GenMatrix htk hkn A r j = A ⟨t + r.1, by omega⟩ ⟨j.1 - (k - t), by omega⟩ := by
  rw [step1Code₂GenMatrix, Matrix.submatrix_apply, id_eq, splitFinEquiv_apply_le _ hj,
    Matrix.fromCols_apply_inr, step1BlockA₂_apply]

theorem linearIndependent_step1Code₂GenMatrix {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    LinearIndependent (ZMod 2) (step1Code₂GenMatrix htk hkn A).row := by
  let e := splitFinEquiv (by omega : (k - t) + (n - k) = n - t)
  have hrow : (step1Code₂GenMatrix htk hkn A).row =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap ∘
        (fromCols (1 : Matrix (Fin (k - t)) (Fin (k - t)) (ZMod 2))
          (step1BlockA₂ htk A)).row := by
    ext r j; rfl
  rw [hrow]
  exact (Matrix.linearIndependent_row_one_fromCols (step1BlockA₂ htk A)).map' _
    (LinearEquiv.ker (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e))

/-- Generator matrix $G_{C_1} = \begin{bmatrix} 0 & A_1 \\ I_{k-t} & A_2 \end{bmatrix}$ of $C_1$. -/
def step1Code₁GenMatrix {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : Matrix (Fin k) (Fin (n - t)) (ZMod 2) :=
  (fromRows (Matrix.of (step1CosetBasis htk hkn A))
    (step1Code₂GenMatrix htk hkn A)).submatrix (splitFinEquiv (Nat.add_sub_of_le htk)) id

lemma step1Code₁GenMatrix_def {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₁GenMatrix htk hkn A =
      (fromRows (Matrix.of (step1CosetBasis htk hkn A))
        (step1Code₂GenMatrix htk hkn A)).submatrix
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le htk))).symm id := by
  rfl

@[simp] lemma step1Code₁GenMatrix_row_lt {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) {r : Fin k} (hr : r.1 < t) :
    (step1Code₁GenMatrix htk hkn A).row r = step1CosetBasis htk hkn A ⟨r.1, hr⟩ := by
  ext j
  rw [Matrix.row_apply, step1Code₁GenMatrix, Matrix.submatrix_apply, id_eq,
    splitFinEquiv_apply_lt _ hr, Matrix.fromRows_apply_inl, Matrix.of_apply]

@[simp] lemma step1Code₁GenMatrix_row_le {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) {r : Fin k} (hr : t ≤ r.1) :
    (step1Code₁GenMatrix htk hkn A).row r =
      (step1Code₂GenMatrix htk hkn A).row ⟨r.1 - t, by omega⟩ := by
  ext j
  rw [Matrix.row_apply, step1Code₁GenMatrix, Matrix.submatrix_apply, id_eq,
    splitFinEquiv_apply_le _ hr, Matrix.fromRows_apply_inr, Matrix.row_apply]

/-- The punctured Step 1 code $C_1 \le \mathbb{F}_2^{n - t}$ generated by $G_{C_1}$. -/
def step1Code₁ {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : LinearCode (ZMod 2) (Fin (n - t)) :=
  (step1Code₁GenMatrix htk hkn A).generatedBy

lemma step1Code₁_def {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₁ htk hkn A = (step1Code₁GenMatrix htk hkn A).generatedBy := by rfl

/-- The shortened Step 1 code $C_2 \le \mathbb{F}_2^{n - t}$ generated by $G_{C_2}$. -/
def step1Code₂ {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) : LinearCode (ZMod 2) (Fin (n - t)) :=
  (step1Code₂GenMatrix htk hkn A).generatedBy

lemma step1Code₂_def {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₂ htk hkn A = (step1Code₂GenMatrix htk hkn A).generatedBy := by rfl

/-- CSS subcode inclusion $C_2 \le C_1$ (`main.tex:263`). -/
theorem step1Code₂_le_step1Code₁ {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₂ htk hkn A ≤ step1Code₁ htk hkn A := by
  rw [step1Code₂_def, step1Code₁_def, Matrix.generatedBy_le_iff]
  intro r
  have hrow : (step1Code₂GenMatrix htk hkn A).row r =
      (step1Code₁GenMatrix htk hkn A).row ⟨t + r.1, by omega⟩ := by
    rw [step1Code₁GenMatrix_row_le htk hkn A (by simp)]; congr 2; ext; simp
  rw [hrow]; exact Matrix.row_mem_generatedBy _ _

/-- Equivalence identifying `Fin (n - t)` with suffix coordinates `{j : Fin n | t ≤ j.1}`. -/
def step1CoordEquiv {t n : ℕ} (htn : t ≤ n) : Fin (n - t) ≃ {j : Fin n | t ≤ j.1} where
  toFun j := ⟨⟨t + j.1, by omega⟩, by simp⟩
  invFun j := ⟨j.1.1 - t, by have hj : t ≤ j.1.1 := j.2; omega⟩
  left_inv j := Fin.ext (by simp)
  right_inv j := Subtype.ext (Fin.ext (Nat.add_sub_cancel' j.2))

lemma step1CoordEquiv_def {t n : ℕ} (htn : t ≤ n) (j : Fin (n - t)) :
    (step1CoordEquiv htn j).1 = ⟨t + j.1, by omega⟩ := by rfl

@[simp] lemma step1CoordEquiv_apply {t n : ℕ} (htn : t ≤ n) (j : Fin (n - t)) :
    (step1CoordEquiv htn j).1.1 = t + j.1 := by rfl

@[simp] lemma step1CoordEquiv_symm_apply {t n : ℕ} (htn : t ≤ n) (j : {j : Fin n | t ≤ j.1}) :
    ((step1CoordEquiv htn).symm j).1 = j.1.1 - t := by rfl

private lemma step1Code₁GenMatrix_eq_submatrix {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₁GenMatrix htk hkn A =
      (systematicGenMatrix hkn A).submatrix id
        (Subtype.val ∘ step1CoordEquiv (htk.trans hkn)) := by
  ext r j
  rw [Matrix.submatrix_apply, id_eq, Function.comp_apply]
  change (step1Code₁GenMatrix htk hkn A).row r j = _
  rcases Nat.lt_or_ge r.1 t with hr | hr <;> rcases Nat.lt_or_ge j.1 (k - t) with hj | hj
  · rw [step1Code₁GenMatrix_row_lt htk hkn A hr,
      step1CosetBasis_apply_lt htk hkn A _ hj,
      systematicGenMatrix_apply_lt hkn A r (by simp; omega)]
    exact (Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)).symm
  · rw [step1Code₁GenMatrix_row_lt htk hkn A hr,
      step1CosetBasis_apply_le htk hkn A _ hj,
      systematicGenMatrix_apply_le hkn A r (by simp; omega)]
    congr 1; simp [Fin.ext_iff]; omega
  · rw [step1Code₁GenMatrix_row_le htk hkn A hr, Matrix.row_apply,
      step1Code₂GenMatrix_apply_lt htk hkn A _ hj,
      systematicGenMatrix_apply_lt hkn A r (by simp; omega)]
    have hcond : (⟨r.1 - t, by omega⟩ : Fin (k - t)) = ⟨j.1, hj⟩ ↔
        r = ⟨(step1CoordEquiv (htk.trans hkn) j).1.1, by simp; omega⟩ := by
      simp only [Fin.ext_iff, step1CoordEquiv_apply]; omega
    simp only [Matrix.one_apply, hcond]
  · rw [step1Code₁GenMatrix_row_le htk hkn A hr, Matrix.row_apply,
      step1Code₂GenMatrix_apply_le htk hkn A _ hj,
      systematicGenMatrix_apply_le hkn A r (by simp; omega)]
    congr 1 <;> simp [Fin.ext_iff] <;> omega

/-- Identification of $C_1$ with the puncturing of `systematicCode hkn A` on the last $n - t$
coordinates. -/
theorem step1Code₁_eq_reindex_puncture {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₁ htk hkn A =
      reindex (puncture (systematicCode hkn A) {j : Fin n | t ≤ j.1})
        (step1CoordEquiv (htk.trans hkn)) := by
  ext y
  rw [step1Code₁_def, step1Code₁GenMatrix_eq_submatrix, Matrix.mem_generatedBy_iff,
    mem_reindex, systematicCode_def]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun s ↦ (a ᵥ* systematicGenMatrix hkn A) s.1, mem_puncture.mpr ?_, fun _ ↦ rfl⟩
    exact ⟨a ᵥ* systematicGenMatrix hkn A, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, fun _ ↦ rfl⟩
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨w, hw, hzw⟩ := mem_puncture.mp hz
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
    refine ⟨a, funext fun j ↦ ?_⟩
    rw [← hzy j, ← hzw (step1CoordEquiv (htk.trans hkn) j)]
    rfl

/-- Identification of $C_2$ with the shortening of `systematicCode hkn A` to the last $n - t$
coordinates. -/
theorem step1Code₂_eq_reindex_shorten {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    step1Code₂ htk hkn A =
      reindex (shorten (systematicCode hkn A) {j : Fin n | t ≤ j.1})
        (step1CoordEquiv (htk.trans hkn)) := by
  ext y
  rw [step1Code₂_def, Matrix.mem_generatedBy_iff, mem_reindex, systematicCode_def]
  constructor
  · rintro ⟨b, rfl⟩
    let a : Fin k → ZMod 2 := fun r ↦ if hr : r.1 < t then 0 else b ⟨r.1 - t, by omega⟩
    have hvan : ∀ i : Fin n, i ∉ ({j : Fin n | t ≤ j.1} : Set (Fin n)) →
        (a ᵥ* systematicGenMatrix hkn A) i = 0 := by
      intro i hi
      simp only [Set.mem_ofPred_eq, not_le] at hi
      have hik : i.1 < k := lt_of_lt_of_le hi htk
      rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      change a r * (systematicGenMatrix hkn A) r i = 0
      rw [systematicGenMatrix_apply_lt hkn A r hik, Matrix.one_apply]
      split_ifs with hri
      · have hrt : r.1 < t := by rw [Fin.ext_iff] at hri; rw [hri]; exact hi
        simp [a, hrt]
      · simp
    refine ⟨fun s ↦ (a ᵥ* systematicGenMatrix hkn A) s.1,
      mem_shorten.mpr ⟨a ᵥ* systematicGenMatrix hkn A,
        Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, hvan, fun _ ↦ rfl⟩,
      fun j ↦ ?_⟩
    change (a ᵥ* systematicGenMatrix hkn A) (step1CoordEquiv (htk.trans hkn) j).1 =
      (b ᵥ* step1Code₂GenMatrix htk hkn A) j
    simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : (∑ r : Fin k, a r * (systematicGenMatrix hkn A) r
        (step1CoordEquiv (htk.trans hkn) j).1) =
        (∑ r : Fin t, a ⟨r.1, by omega⟩ * (systematicGenMatrix hkn A) ⟨r.1, by omega⟩
          (step1CoordEquiv (htk.trans hkn) j).1) +
        (∑ r : Fin (k - t), a ⟨t + r.1, by omega⟩ * (systematicGenMatrix hkn A) ⟨t + r.1, by omega⟩
          (step1CoordEquiv (htk.trans hkn) j).1) := by
      rw [← Fintype.sum_equiv (splitFinEquiv (Nat.add_sub_of_le htk)).symm _
        (fun r ↦ a r * systematicGenMatrix hkn A r (step1CoordEquiv (htk.trans hkn) j).1)
        fun _ ↦ rfl, Fintype.sum_sum_type]
      simp [splitFinEquiv_symm_inl, splitFinEquiv_symm_inr]
    rw [hsplit]
    have hzero : (∑ r : Fin t, a ⟨r.1, by omega⟩ * (systematicGenMatrix hkn A) ⟨r.1, by omega⟩
        (step1CoordEquiv (htk.trans hkn) j).1) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [a, r.isLt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : a ⟨t + r.1, by omega⟩ = b r := by
      dsimp only [a]; split_ifs with hlt
      · exfalso; omega
      · exact congrArg b (Fin.ext (by simp))
    have h2 : systematicGenMatrix hkn A ⟨t + r.1, by omega⟩
        (step1CoordEquiv (htk.trans hkn) j).1 = step1Code₂GenMatrix htk hkn A r j := by
      have hm := congrFun (congrFun (step1Code₁GenMatrix_eq_submatrix htk hkn A)
        ⟨t + r.1, by omega⟩) j
      rw [Matrix.submatrix_apply, id_eq, Function.comp_apply] at hm
      change (step1Code₁GenMatrix htk hkn A).row ⟨t + r.1, by omega⟩ j = _ at hm
      rw [step1Code₁GenMatrix_row_le htk hkn A (by simp)] at hm
      rw [← hm, Matrix.row_apply,
        show (⟨t + r.1 - t, by omega⟩ : Fin (k - t)) = r from Fin.ext (by simp)]
    rw [h1, h2]
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨w, hw, hvan, hzw⟩ := mem_shorten.mp hz
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
    have ha0 : ∀ r : Fin k, r.1 < t → a r = 0 := by
      intro r hr
      have hi := hvan ⟨r.1, lt_of_lt_of_le r.isLt hkn⟩ (by simp [hr])
      rw [Matrix.vecMul_eq_sum, Finset.sum_apply] at hi
      have hterm : (∑ x : Fin k, (a x • systematicGenMatrix hkn A x) ⟨r.1, by omega⟩) =
          a r := by
        rw [Finset.sum_eq_single r]
        · rw [Pi.smul_apply, smul_eq_mul, systematicGenMatrix_apply_lt hkn A r r.isLt,
            Matrix.one_apply_eq, mul_one]
        · intro x _ hxr
          rw [Pi.smul_apply, smul_eq_mul, systematicGenMatrix_apply_lt hkn A x r.isLt,
            Matrix.one_apply_ne hxr, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ r) hmem
      rwa [hterm] at hi
    refine ⟨fun r : Fin (k - t) ↦ a ⟨t + r.1, by omega⟩, funext fun j ↦ ?_⟩
    rw [← hzy j, ← hzw (step1CoordEquiv (htk.trans hkn) j)]
    change ((fun r : Fin (k - t) ↦ a ⟨t + r.1, by omega⟩) ᵥ* step1Code₂GenMatrix htk hkn A) j =
      (a ᵥ* systematicGenMatrix hkn A) (step1CoordEquiv (htk.trans hkn) j).1
    rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Finset.sum_apply, Finset.sum_apply]
    have hsplit : (∑ r : Fin k, (a r • systematicGenMatrix hkn A r)
        (step1CoordEquiv (htk.trans hkn) j).1) =
        (∑ r : Fin t, (a ⟨r.1, by omega⟩ • systematicGenMatrix hkn A ⟨r.1, by omega⟩)
          (step1CoordEquiv (htk.trans hkn) j).1) +
        (∑ r : Fin (k - t), (a ⟨t + r.1, by omega⟩ •
          systematicGenMatrix hkn A ⟨t + r.1, by omega⟩)
          (step1CoordEquiv (htk.trans hkn) j).1) := by
      rw [← Fintype.sum_equiv (splitFinEquiv (Nat.add_sub_of_le htk)).symm _
        (fun r ↦ (a r • systematicGenMatrix hkn A r)
          (step1CoordEquiv (htk.trans hkn) j).1) fun _ ↦ rfl, Fintype.sum_sum_type]
      simp [splitFinEquiv_symm_inl, splitFinEquiv_symm_inr]
    rw [hsplit]
    have hzero : (∑ r : Fin t, (a ⟨r.1, by omega⟩ •
        systematicGenMatrix hkn A ⟨r.1, by omega⟩)
        (step1CoordEquiv (htk.trans hkn) j).1) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [ha0 ⟨r.1, by omega⟩ r.isLt]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have hm := congrFun (congrFun (step1Code₁GenMatrix_eq_submatrix htk hkn A)
      ⟨t + r.1, by omega⟩) j
    rw [Matrix.submatrix_apply, id_eq, Function.comp_apply] at hm
    change (step1Code₁GenMatrix htk hkn A).row ⟨t + r.1, by omega⟩ j = _ at hm
    rw [step1Code₁GenMatrix_row_le htk hkn A (by simp)] at hm
    rw [← hm, Matrix.row_apply,
      show (⟨t + r.1 - t, by omega⟩ : Fin (k - t)) = r from Fin.ext (by simp)]

/-- Identification of $C_2^{\perp}$ with the puncturing of `C^{\perp}` on the last $n - t$
coordinates. -/
theorem step1Code₂_euclideanDual_eq_reindex_puncture {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    (step1Code₂ htk hkn A).euclideanDual =
      reindex (puncture (systematicCode hkn A).euclideanDual {j : Fin n | t ≤ j.1})
        (step1CoordEquiv (htk.trans hkn)) := by
  rw [step1Code₂_eq_reindex_shorten, TauCeti.euclideanDual_reindex, TauCeti.euclideanDual_shorten]

end Step1Construction

section Proposition22

/-- Appendix A Proposition 22, Part 1:
$C_2$ is $2^m$-divisible. -/
theorem proposition_22_part1 {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    (step1Code₂ htk hkn A).IsDivisible (2 ^ m) := by
  rw [LinearCode.isDivisible_iff]
  intro x hx
  rw [step1Code₂_eq_reindex_shorten, mem_reindex] at hx
  obtain ⟨z, hz, hzx⟩ := hx
  obtain ⟨w, hw, hvan, hzw⟩ := mem_shorten.mp hz
  have hwt : hammingNorm x = hammingNorm w := by
    let s : Set (Fin n) := {j : Fin n | t ≤ j.1}
    have hcomp : sᶜ.domRestrict w = 0 := funext fun i ↦ hvan i.1 i.2
    have hrest : s.domRestrict w ∘ step1CoordEquiv (htk.trans hkn) = x :=
      funext fun j ↦ (hzw _).trans (hzx j)
    rw [hammingNorm_eq_domRestrict_add_domRestrict_compl s w, hcomp, hammingNorm_zero, add_zero,
      ← hrest, Equiv.hammingNorm_comp]
  rw [hwt]
  exact (LinearCode.isDivisible_iff.mp hdiv) w hw

/-- Appendix A Proposition 22, Part 2:
for all $x \in C_2$ and $y \in C_1$, $2^{m - 1} \mid w_H(x * y)$. -/
theorem proposition_22_part2 {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)} (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    {x y : Fin (n - t) → ZMod 2} (hx : x ∈ step1Code₂ htk hkn A)
    (hy : y ∈ step1Code₁ htk hkn A) :
    2 ^ (m - 1) ∣ hammingNorm (x * y) := by
  rw [step1Code₂_eq_reindex_shorten, mem_reindex] at hx
  obtain ⟨zx, hzx, hzx_eq⟩ := hx
  obtain ⟨wx, hwx, hvan, hwzx⟩ := mem_shorten.mp hzx
  rw [step1Code₁_eq_reindex_puncture, mem_reindex] at hy
  obtain ⟨zy, hzy, hzy_eq⟩ := hy
  obtain ⟨wy, hwy, hwzy⟩ := mem_puncture.mp hzy
  have hwt : hammingNorm (x * y) = hammingNorm (wx * wy) := by
    let s : Set (Fin n) := {j : Fin n | t ≤ j.1}
    have hcomp : sᶜ.domRestrict (wx * wy) = 0 := funext fun i ↦ by
      simp [Set.domRestrict_apply, hvan i.1 i.2]
    have hrest : s.domRestrict (wx * wy) ∘ step1CoordEquiv (htk.trans hkn) = x * y :=
      funext fun j ↦ by
        simp only [Function.comp_apply, Set.domRestrict_apply, Pi.mul_apply]
        rw [hwzx, hzx_eq, hwzy, hzy_eq]
    rw [hammingNorm_eq_domRestrict_add_domRestrict_compl s (wx * wy), hcomp, hammingNorm_zero,
      add_zero, ← hrest, Equiv.hammingNorm_comp]
  have hdvd := isDivisible_pow_two_prod_dvd hdiv (by omega : 1 ≤ 2) hm ![wx, wy] fun j ↦ by
    fin_cases j <;> assumption
  rw [Fin.prod_univ_two] at hdvd
  change 2 ^ (m - 2 + 1) ∣ hammingNorm (wx * wy) at hdvd
  rwa [show m - 2 + 1 = m - 1 by omega, ← hwt] at hdvd

/-- Appendix A Proposition 22, Part 3:
every coset representative $y_a = \bigoplus_{i=1}^t a_i y_i$ satisfies
$w_H(y_a) \equiv -w_H(a) \pmod{2^m}$. -/
theorem proposition_22_part3 {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (a : Fin t → ZMod 2) :
    ((hammingNorm (cosetRep (step1CosetBasis htk hkn A) a) : ℕ) : ZMod (2 ^ m)) =
      -((hammingNorm a : ℕ) : ZMod (2 ^ m)) := by
  let y := step1CosetBasis htk hkn A
  change ((hammingNorm (cosetRep y a) : ℕ) : ZMod (2 ^ m)) = _
  rw [cosetRep_def]
  have hie := congrArg (Int.cast (R := ZMod (2 ^ m)))
    (hammingNorm_sum_inclusionExclusion_card a y)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat] at hie
  rw [hie]
  by_cases ht : t = 0
  · subst ht
    have ha0 : a = 0 := funext fun i ↦ Fin.elim0 i
    rw [ha0, hammingNorm_zero]; simp
  · have hpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    have hvan : ∀ r ∈ Finset.Icc 1 t, r ≠ 1 →
        ((-2 : ZMod (2 ^ m)) ^ (r - 1) *
          ∑ s ∈ (Finset.univ : Finset (Fin t)).powersetCard r,
            ((∏ i ∈ s, (a i).val : ℕ) : ZMod (2 ^ m)) *
              ((hammingNorm (∏ i ∈ s, y i) : ℕ) : ZMod (2 ^ m))) = 0 := by
      intro r hr hr1
      have hr_ge2 : 2 ≤ r := by
        rw [Finset.mem_Icc] at hr; omega
      have hrt : r ≤ t := (Finset.mem_Icc.mp hr).2
      by_cases hrm : r ≤ m
      · rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsc : s.card = r := (Finset.mem_powersetCard.mp hs).2
        let e_s : Fin r ≃ s := (Finset.equivFinOfCardEq hsc).symm
        let ι : Fin r → Fin k := fun j ↦ ⟨(e_s j).1.1, by omega⟩
        have hι : Function.Injective ι := fun j₁ j₂ h ↦ by
          have hval : (ι j₁).1 = (ι j₂).1 := congrArg Fin.val h
          exact e_s.injective (Subtype.ext (Fin.ext hval))
        have hprod_eq : (∏ i ∈ s, y i) =
            Sum.elim (0 : Fin (k - t) → ZMod 2) (∏ j : Fin r, A.row (ι j)) ∘
              splitFinEquiv (by omega : (k - t) + (n - k) = n - t) := by
          rw [← Finset.prod_coe_sort s,
            ← Fintype.prod_equiv e_s (fun j ↦ y (e_s j).1) (fun i : s ↦ y i.1) fun _ ↦ rfl]
          ext c
          rcases hc : splitFinEquiv (by omega : (k - t) + (n - k) = n - t) c with q | q
          · have hc_eq : c = ⟨q.1, by omega⟩ :=
              ((Equiv.eq_symm_apply _).mpr hc).trans (splitFinEquiv_symm_inl _ q)
            have hqc : c.1 < k - t := by rw [hc_eq]; exact q.isLt
            rw [Function.comp_apply, hc, Sum.elim_inl, Pi.zero_apply, Finset.prod_apply]
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin r)) ?_
            exact step1CosetBasis_apply_lt htk hkn A _ hqc
          · have hc_eq : c = ⟨(k - t) + q.1, by omega⟩ :=
              ((Equiv.eq_symm_apply _).mpr hc).trans (splitFinEquiv_symm_inr _ q)
            have hc_val : c.1 = (k - t) + q.1 := congrArg Fin.val hc_eq
            have hqc : k - t ≤ c.1 := by rw [hc_val]; exact Nat.le_add_right _ _
            have hq_idx : (⟨c.1 - (k - t), by omega⟩ : Fin (n - k)) = q :=
              Fin.ext (by dsimp only; omega)
            rw [Function.comp_apply, hc, Sum.elim_inr, Finset.prod_apply, Finset.prod_apply]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            change step1CosetBasis htk hkn A (e_s j).1 c = A.row (ι j) q
            rw [step1CosetBasis_apply_le htk hkn A _ hqc, hq_idx, Matrix.row_apply]
        have hdvd := proposition_6_part1 hkn hdiv hr_ge2 (by omega : r ≤ min m k) hι
        have hwt : hammingNorm (∏ i ∈ s, y i) = hammingNorm (∏ j : Fin r, A.row (ι j)) := by
          rw [hprod_eq, hammingNorm_comp_splitFinEquiv, hammingNorm_zero, zero_add]
        rw [← hwt] at hdvd
        have h2m : (2 ^ m : ℤ) ∣ (-2 : ℤ) ^ (r - 1) * (hammingNorm (∏ i ∈ s, y i) : ℤ) := by
          have h2a : (2 : ℤ) ^ (r - 1) ∣ (-2 : ℤ) ^ (r - 1) := by
            rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, mul_pow]; exact dvd_mul_left _ _
          have hmul := mul_dvd_mul h2a (Int.natCast_dvd_natCast.mpr hdvd)
          push_cast at hmul
          rwa [← pow_add, show (r - 1) + (m - r + 1) = m by omega] at hmul
        have hz : (((-2 : ℤ) ^ (r - 1) * (hammingNorm (∏ i ∈ s, y i) : ℤ) : ℤ) :
            ZMod (2 ^ m)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2m
        push_cast at hz
        rw [mul_left_comm, hz, mul_zero]
      · have h2m : (2 ^ m : ℤ) ∣ (-2 : ℤ) ^ (r - 1) := by
          have h1 : (2 : ℤ) ^ m ∣ (2 : ℤ) ^ (r - 1) := pow_dvd_pow 2 (by omega)
          have h2 : (2 : ℤ) ^ (r - 1) ∣ (-2 : ℤ) ^ (r - 1) := by
            rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, mul_pow]; exact dvd_mul_left _ _
          exact dvd_trans h1 h2
        have hz : (((-2 : ℤ) ^ (r - 1) : ℤ) : ZMod (2 ^ m)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2m
        push_cast at hz
        rw [hz, zero_mul]
    rw [Finset.sum_eq_single (1 : ℕ) (fun r hr hr1 ↦ hvan r hr hr1)
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩) h)]
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.powersetCard_one, Finset.sum_map,
      Function.Embedding.coeFn_mk, Finset.prod_singleton]
    have hwt_y : ∀ i : Fin t, ((hammingNorm (y i) : ℕ) : ZMod (2 ^ m)) = -1 := fun i ↦ by
      have hy_wt : hammingNorm (y i) = hammingNorm (A.row ⟨i.1, by omega⟩) := by
        change hammingNorm (step1CosetBasis htk hkn A i) = _
        rw [step1CosetBasis, hammingNorm_comp_splitFinEquiv, hammingNorm_zero, zero_add]
        rfl
      rw [hy_wt]
      exact proposition_6_part2 hkn hdiv ⟨i.1, by omega⟩
    simp_rw [hwt_y, mul_neg_one, Finset.sum_neg_distrib]
    congr 1
    rw [← Nat.cast_sum, sum_val_eq_hammingNorm a]

/-- Divisibility form of Proposition 22, Part 3: $2^m \mid w_H(y_a) + w_H(a)$. -/
theorem proposition_22_part3_dvd {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (a : Fin t → ZMod 2) :
    2 ^ m ∣ hammingNorm (cosetRep (step1CosetBasis htk hkn A) a) + hammingNorm a := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, proposition_22_part3 htk hkn hdiv a,
    neg_add_cancel]

end Proposition22

section Lemma7Remark10Lemma9a

private lemma linearIndependent_step1Code₁GenMatrix {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (hm : 2 ≤ m) {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    LinearIndependent (ZMod 2) (step1Code₁GenMatrix htk hkn A).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hb : ∀ r : Fin (k - t), c ⟨t + r.1, by omega⟩ = 0 := by
    intro r
    have h0 := congrFun hc ⟨r.1, by omega⟩
    rw [Finset.sum_apply, Pi.zero_apply] at h0
    have hsplit : (∑ i : Fin k, (c i • (step1Code₁GenMatrix htk hkn A).row i) ⟨r.1, by omega⟩) =
        (∑ i : Fin t, (c ⟨i.1, by omega⟩ •
          (step1Code₁GenMatrix htk hkn A).row ⟨i.1, by omega⟩) ⟨r.1, by omega⟩) +
        (∑ i : Fin (k - t), (c ⟨t + i.1, by omega⟩ •
          (step1Code₁GenMatrix htk hkn A).row ⟨t + i.1, by omega⟩) ⟨r.1, by omega⟩) := by
      rw [← Fintype.sum_equiv (splitFinEquiv (Nat.add_sub_of_le htk)).symm _
        (fun i ↦ (c i • (step1Code₁GenMatrix htk hkn A).row i) ⟨r.1, by omega⟩) fun _ ↦ rfl,
        Fintype.sum_sum_type]
      simp [splitFinEquiv_symm_inl, splitFinEquiv_symm_inr]
    rw [hsplit] at h0
    have htop : (∑ i : Fin t, (c ⟨i.1, by omega⟩ •
        (step1Code₁GenMatrix htk hkn A).row ⟨i.1, by omega⟩) ⟨r.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, step1Code₁GenMatrix_row_lt htk hkn A i.isLt,
          step1CosetBasis_apply_lt htk hkn A _ r.isLt, mul_zero]
    rw [htop, zero_add] at h0
    have hbot : (∑ i : Fin (k - t), (c ⟨t + i.1, by omega⟩ •
        (step1Code₁GenMatrix htk hkn A).row ⟨t + i.1, by omega⟩) ⟨r.1, by omega⟩) =
        c ⟨t + r.1, by omega⟩ := by
      rw [Finset.sum_eq_single r]
      · rw [Pi.smul_apply, smul_eq_mul, step1Code₁GenMatrix_row_le htk hkn A (by simp),
          Matrix.row_apply, step1Code₂GenMatrix_apply_lt htk hkn A _ r.isLt]
        have hidx : (⟨t + r.1 - t, by omega⟩ : Fin (k - t)) = r := Fin.ext (by simp)
        rw [hidx, Matrix.one_apply_eq, mul_one]
      · intro i _ hir
        rw [Pi.smul_apply, smul_eq_mul, step1Code₁GenMatrix_row_le htk hkn A (by simp),
          Matrix.row_apply, step1Code₂GenMatrix_apply_lt htk hkn A _ r.isLt]
        have hidx : (⟨t + i.1 - t, by omega⟩ : Fin (k - t)) = i := Fin.ext (by simp)
        rw [hidx, Matrix.one_apply_ne hir, mul_zero]
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
    rwa [hbot] at h0
  have ha : ∀ i : Fin t, c ⟨i.1, by omega⟩ = 0 := by
    have hsum_top : (∑ i : Fin t, c ⟨i.1, by omega⟩ • step1CosetBasis htk hkn A i) = 0 := by
      rw [← hc]
      rw [← Fintype.sum_equiv (splitFinEquiv (Nat.add_sub_of_le htk)).symm _
        (fun i ↦ c i • (step1Code₁GenMatrix htk hkn A).row i) fun _ ↦ rfl, Fintype.sum_sum_type]
      simp only [splitFinEquiv_symm_inl, splitFinEquiv_symm_inr]
      have h1 : (∑ i : Fin t, c ⟨i.1, by omega⟩ •
          (step1Code₁GenMatrix htk hkn A).row ⟨i.1, by omega⟩) =
          ∑ i : Fin t, c ⟨i.1, by omega⟩ • step1CosetBasis htk hkn A i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [step1Code₁GenMatrix_row_lt htk hkn A i.isLt]
      have h2 : (∑ i : Fin (k - t), c ⟨t + i.1, by omega⟩ •
          (step1Code₁GenMatrix htk hkn A).row ⟨t + i.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hb i]
      rw [h1, h2, add_zero]
    let c' : Fin k → ZMod 2 := fun r ↦ if hr : r.1 < t then c r else 0
    have hA0 : ∑ r : Fin k, c' r • A.row r = 0 := by
      ext j
      rw [Finset.sum_apply, Pi.zero_apply]
      have hsplit : (∑ r : Fin k, (c' r • A.row r) j) =
          (∑ r : Fin t, (c' ⟨r.1, by omega⟩ • A.row ⟨r.1, by omega⟩) j) +
          (∑ r : Fin (k - t), (c' ⟨t + r.1, by omega⟩ • A.row ⟨t + r.1, by omega⟩) j) := by
        rw [← Fintype.sum_equiv (splitFinEquiv (Nat.add_sub_of_le htk)).symm _
          (fun r ↦ (c' r • A.row r) j) fun _ ↦ rfl, Fintype.sum_sum_type]
        simp [splitFinEquiv_symm_inl, splitFinEquiv_symm_inr]
      rw [hsplit]
      have hbot0 : (∑ r : Fin (k - t), (c' ⟨t + r.1, by omega⟩ • A.row ⟨t + r.1, by omega⟩) j) =
          0 := Finset.sum_eq_zero fun r _ ↦ by simp [c']
      rw [hbot0, add_zero]
      have hcoord := congrFun hsum_top ⟨(k - t) + j.1, by omega⟩
      rw [Finset.sum_apply, Pi.zero_apply] at hcoord
      rw [← hcoord]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.row_apply,
        step1CosetBasis_apply_le htk hkn A i (by simp : k - t ≤ (k - t) + j.1),
        show (⟨(k - t) + j.1 - (k - t), by omega⟩ : Fin (n - k)) = j from Fin.ext (by simp)]
      simp only [c', i.isLt, ↓reduceDIte]
    have hc'0 := Fintype.linearIndependent_iff.mp (proposition_6_part3 hkn hm hdiv) c' hA0
    intro i
    simpa [c', i.isLt] using hc'0 ⟨i.1, by omega⟩
  intro r
  rcases Nat.lt_or_ge r.1 t with hr | hr
  · exact ha ⟨r.1, hr⟩
  · simpa [Nat.add_sub_cancel' hr] using hb ⟨r.1 - t, by omega⟩

/-- The rows of $G_{C_1 / C_2}$ form an $\mathbb{F}_2$-coset basis of $C_1 / C_2$. -/
theorem isCosetBasis_step1 {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    IsCosetBasis (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) (step1CosetBasis htk hkn A) := by
  have hmem : ∀ i : Fin t, step1CosetBasis htk hkn A i ∈ step1Code₁ htk hkn A := fun i ↦ by
    have hrow : step1CosetBasis htk hkn A i =
        (step1Code₁GenMatrix htk hkn A).row ⟨i.1, by omega⟩ := by
      rw [step1Code₁GenMatrix_row_lt htk hkn A i.isLt]
    rw [hrow, step1Code₁_def]
    exact Matrix.row_mem_generatedBy _ _
  refine ⟨hmem, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hquot : Submodule.Quotient.mk (p := (step1Code₂ htk hkn A).comap
        (step1Code₁ htk hkn A).subtype)
        ⟨∑ j : Fin t, a j • step1CosetBasis htk hkn A j,
          (step1Code₁ htk hkn A).sum_mem fun j _ ↦ (step1Code₁ htk hkn A).smul_mem _ (hmem j)⟩ =
        0 := by
      have hsum : (⟨∑ j : Fin t, a j • step1CosetBasis htk hkn A j,
          (step1Code₁ htk hkn A).sum_mem fun j _ ↦
            (step1Code₁ htk hkn A).smul_mem _ (hmem j)⟩ : step1Code₁ htk hkn A) =
          ∑ j : Fin t, a j • ⟨step1CosetBasis htk hkn A j, hmem j⟩ := by
        ext1; simp
      change ((step1Code₂ htk hkn A).comap (step1Code₁ htk hkn A).subtype).mkQ _ = 0
      rw [hsum, map_sum]; simp only [map_smul]; exact ha
    rw [Submodule.Quotient.mk_eq_zero] at hquot
    change ∑ j : Fin t, a j • step1CosetBasis htk hkn A j ∈ step1Code₂ htk hkn A at hquot
    rw [step1Code₂_def, Matrix.mem_generatedBy_iff] at hquot
    obtain ⟨b, hb⟩ := hquot
    have hb0 : b = 0 := funext fun r ↦ by
      have hr := congrFun hb ⟨r.1, by omega⟩
      rw [Matrix.vecMul_eq_sum, Finset.sum_apply, Finset.sum_apply] at hr
      have hL : (∑ x : Fin (k - t), (b x • step1Code₂GenMatrix htk hkn A x) ⟨r.1, by omega⟩) =
          b r := by
        rw [Finset.sum_eq_single r]
        · rw [Pi.smul_apply, smul_eq_mul, step1Code₂GenMatrix_apply_lt htk hkn A r r.isLt,
            Matrix.one_apply_eq, mul_one]
        · intro x _ hxr
          rw [Pi.smul_apply, smul_eq_mul, step1Code₂GenMatrix_apply_lt htk hkn A x r.isLt,
            Matrix.one_apply_ne hxr, mul_zero]
        · intro hr'; exact absurd (Finset.mem_univ r) hr'
      have hR : (∑ j : Fin t, (a j • step1CosetBasis htk hkn A j) ⟨r.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, step1CosetBasis_apply_lt htk hkn A j r.isLt, mul_zero]
      rw [hL, hR] at hr; exact hr
    rw [hb0, Matrix.zero_vecMul] at hb
    let c : Fin k → ZMod 2 := fun r ↦ if hr : r.1 < t then a ⟨r.1, hr⟩ else 0
    have hc0 : ∑ r : Fin k, c r • (step1Code₁GenMatrix htk hkn A).row r = 0 := by
      rw [← Fintype.sum_equiv (splitFinEquiv (Nat.add_sub_of_le htk)).symm _
        (fun r ↦ c r • (step1Code₁GenMatrix htk hkn A).row r) fun _ ↦ rfl, Fintype.sum_sum_type]
      simp only [splitFinEquiv_symm_inl, splitFinEquiv_symm_inr]
      have h1 : (∑ r : Fin t, c ⟨r.1, by omega⟩ •
          (step1Code₁GenMatrix htk hkn A).row ⟨r.1, by omega⟩) =
          ∑ r : Fin t, a r • step1CosetBasis htk hkn A r :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [step1Code₁GenMatrix_row_lt htk hkn A r.isLt]
          simp [c, r.isLt]
      have h2 : (∑ r : Fin (k - t), c ⟨t + r.1, by omega⟩ •
          (step1Code₁GenMatrix htk hkn A).row ⟨t + r.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [c]
      rw [h1, h2, add_zero, ← hb]
    have hres := Fintype.linearIndependent_iff.mp
      (linearIndependent_step1Code₁GenMatrix htk hkn hm hdiv) c hc0
    simpa [c, i.isLt] using hres ⟨i.1, by omega⟩
  · rw [eq_top_iff]
    rintro ⟨w, hw⟩ _
    rw [step1Code₁_def, Matrix.mem_generatedBy_iff] at hw
    obtain ⟨c, rfl⟩ := hw
    have hw_split : c ᵥ* step1Code₁GenMatrix htk hkn A =
        (∑ i : Fin t, c ⟨i.1, by omega⟩ • step1CosetBasis htk hkn A i) +
        ((fun r : Fin (k - t) ↦ c ⟨t + r.1, by omega⟩) ᵥ* step1Code₂GenMatrix htk hkn A) := by
      rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum]
      rw [← Fintype.sum_equiv (splitFinEquiv (Nat.add_sub_of_le htk)).symm _
        (fun r ↦ c r • step1Code₁GenMatrix htk hkn A r) fun _ ↦ rfl, Fintype.sum_sum_type]
      simp only [splitFinEquiv_symm_inl, splitFinEquiv_symm_inr]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        change c ⟨i.1, by omega⟩ • (step1Code₁GenMatrix htk hkn A).row ⟨i.1, by omega⟩ = _
        rw [step1Code₁GenMatrix_row_lt htk hkn A i.isLt]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        change c ⟨t + r.1, by omega⟩ • (step1Code₁GenMatrix htk hkn A).row ⟨t + r.1, by omega⟩ = _
        rw [step1Code₁GenMatrix_row_le htk hkn A (by simp),
          show (⟨t + r.1 - t, by omega⟩ : Fin (k - t)) = r from Fin.ext (by simp)]
        rfl
    let x := (fun r : Fin (k - t) ↦ c ⟨t + r.1, by omega⟩) ᵥ* step1Code₂GenMatrix htk hkn A
    have hx₂ : x ∈ step1Code₂ htk hkn A := by
      rw [step1Code₂_def]; exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
    have hx₁ : x ∈ step1Code₁ htk hkn A := step1Code₂_le_step1Code₁ htk hkn A hx₂
    have hdiff : (⟨c ᵥ* step1Code₁GenMatrix htk hkn A, hw⟩ : step1Code₁ htk hkn A) -
        (∑ i : Fin t, c ⟨i.1, by omega⟩ • ⟨step1CosetBasis htk hkn A i, hmem i⟩) =
        ⟨x, hx₁⟩ := by
      ext1; simp only [Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul]
      rw [hw_split, add_sub_cancel_left]
    let p := (step1Code₂ htk hkn A).comap (step1Code₁ htk hkn A).subtype
    have hq_eq : Submodule.Quotient.mk (p := p)
        ⟨c ᵥ* step1Code₁GenMatrix htk hkn A, hw⟩ =
        ∑ i : Fin t, c ⟨i.1, by omega⟩ • Submodule.Quotient.mk (p := p)
          ⟨step1CosetBasis htk hkn A i, hmem i⟩ := by
      change p.mkQ ⟨c ᵥ* step1Code₁GenMatrix htk hkn A, hw⟩ =
        ∑ i : Fin t, c ⟨i.1, by omega⟩ • p.mkQ ⟨step1CosetBasis htk hkn A i, hmem i⟩
      rw [← sub_eq_zero]
      simp_rw [← map_smul]
      rw [← map_sum, ← map_sub, hdiff]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx₂
    change Submodule.Quotient.mk (p := p) ⟨c ᵥ* step1Code₁GenMatrix htk hkn A, hw⟩ ∈ _
    rw [hq_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem finrank_step1Code₁ {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    Module.finrank (ZMod 2) (step1Code₁ htk hkn A) = k := by
  rw [step1Code₁_def]
  exact (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (step1Code₁GenMatrix htk hkn A))
    (linearIndependent_step1Code₁GenMatrix htk hkn hm hdiv)).symm.trans (Fintype.card_fin k)

@[simp] theorem finrank_step1Code₂ {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)) :
    Module.finrank (ZMod 2) (step1Code₂ htk hkn A) = k - t := by
  rw [step1Code₂_def]
  exact (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (step1Code₂GenMatrix htk hkn A))
    (linearIndependent_step1Code₂GenMatrix htk hkn A)).symm.trans (Fintype.card_fin (k - t))

/-- Lemma 1, Item 1 (§3.1):
$\dim(C_1) = k$ and $\dim(C_2) = k - t$. -/
theorem lemma_7_dim {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    Module.finrank (ZMod 2) (step1Code₁ htk hkn A) = k ∧
      Module.finrank (ZMod 2) (step1Code₂ htk hkn A) = k - t :=
  ⟨finrank_step1Code₁ htk hkn hm hdiv, finrank_step1Code₂ htk hkn A⟩

/-- Lemma 1, Item 2 (§3.1):
$d_{\min}(C_1) \ge t$ and $d_{\min}(C_2^{\perp}) \ge t$ whenever
$2t \le d_{\min}(C), d_{\min}(C^\perp)$. -/
theorem lemma_7_dist {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2))
    (hd : 2 * t ≤ (systematicCode hkn A : Set (Fin n → ZMod 2)).hammingMinDist)
    (hdDual : 2 * t ≤
      ((systematicCode hkn A).euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist) :
    t ≤ (step1Code₁ htk hkn A : Set (Fin (n - t) → ZMod 2)).hammingMinDist ∧
      t ≤ ((step1Code₂ htk hkn A).euclideanDual : Set (Fin (n - t) → ZMod 2)).hammingMinDist := by
  classical
  let s : Set (Fin n) := {j : Fin n | t ≤ j.1}
  let es : Fin t ≃ ↥(sᶜ) :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by simp [s]⟩
      invFun := fun j ↦ ⟨j.1.1, by have h := j.2; simp only [Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_le, s] at h; exact h⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  have hcard : Fintype.card ↥(sᶜ) = t := by rw [← Fintype.card_congr es, Fintype.card_fin]
  have hC₁ : (systematicCode hkn A : Set (Fin n → ZMod 2)).hammingMinDist ≤
      (step1Code₁ htk hkn A : Set (Fin (n - t) → ZMod 2)).hammingMinDist + t := by
    rw [step1Code₁_eq_reindex_puncture, hammingMinDist_reindex]
    have hp := hammingMinDist_le_hammingMinDist_puncture_add_card_compl (systematicCode hkn A) s
    rwa [hcard] at hp
  have hC₂d : ((systematicCode hkn A).euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist ≤
      ((step1Code₂ htk hkn A).euclideanDual : Set (Fin (n - t) → ZMod 2)).hammingMinDist + t := by
    rw [step1Code₂_euclideanDual_eq_reindex_puncture, hammingMinDist_reindex]
    have hp := hammingMinDist_le_hammingMinDist_puncture_add_card_compl
      (systematicCode hkn A).euclideanDual s
    rwa [hcard] at hp
  omega

/-- Lemma 1, Item 3 (§3.1):
if $C$ is self-dual, then $C_2 = C_1^{\perp}$. -/
theorem lemma_7_selfDual {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)} (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hsd : (systematicCode hkn A).IsSelfDual) :
    step1Code₂ htk hkn A = (step1Code₁ htk hkn A).euclideanDual := by
  have hle : step1Code₂ htk hkn A ≤ (step1Code₁ htk hkn A).euclideanDual := by
    intro x hx
    rw [Submodule.mem_euclideanDual']
    intro y hy
    have hdvd := proposition_22_part2 htk hkn hm hdiv hx hy
    have h2 : 2 ∣ hammingNorm (x * y) :=
      dvd_trans (dvd_pow_self 2 (by omega : m - 1 ≠ 0)) hdvd
    rw [dotProduct_eq_hammingNorm_mul]
    exact ZMod.natCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr h2)
  have h2k : 2 * k = n := by
    have h := hsd.two_mul_finrank_eq_card
    rwa [finrank_systematicCode, Fintype.card_fin] at h
  have hdual_dim :
      Module.finrank (ZMod 2) (step1Code₁ htk hkn A).euclideanDual = k - t := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (step1Code₁ htk hkn A)
    rw [finrank_step1Code₁ htk hkn hm hdiv, Fintype.card_fin] at hsum
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_step1Code₂, hdual_dim])

/-- Remark 2 (§3.1):
every nonzero $X$- or $Z$-stabilizer of $\mathrm{CSS}(C_1, C_2)$ has Hamming weight at least $t$. -/
theorem remark_10 {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod 2))
    (hd : 2 * t ≤ (systematicCode hkn A : Set (Fin n → ZMod 2)).hammingMinDist)
    (hdDual : 2 * t ≤
      ((systematicCode hkn A).euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist) :
    (∀ x ∈ step1Code₂ htk hkn A, x ≠ 0 → t ≤ hammingNorm x) ∧
      (∀ z ∈ (step1Code₁ htk hkn A).euclideanDual, z ≠ 0 → t ≤ hammingNorm z) := by
  obtain ⟨hd1, hd2⟩ := lemma_7_dist htk hkn A hd hdDual
  refine ⟨fun x hx hx0 ↦ hd1.trans ?_, fun z hz hz0 ↦ hd2.trans ?_⟩
  · exact Set.hammingMinDist_le_hammingNorm (step1Code₁ htk hkn A).zero_mem
      (step1Code₂_le_step1Code₁ htk hkn A hx) hx0
  · exact Set.hammingMinDist_le_hammingNorm (step1Code₂ htk hkn A).euclideanDual.zero_mem
      (Submodule.euclideanDual_antitone (step1Code₂_le_step1Code₁ htk hkn A) hz) hz0

/-- Lemma 3 (§3.1):
$\mathrm{CSS}(C_1, C_2)$ is an $[[n - t, t, \ge t]]_2$ quantum CSS code. -/
theorem lemma_9a {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)} (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m))
    (hd : 2 * t ≤ (systematicCode hkn A : Set (Fin n → ZMod 2)).hammingMinDist)
    (hdDual : 2 * t ≤
      ((systematicCode hkn A).euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist) :
    step1Code₂ htk hkn A ≤ step1Code₁ htk hkn A ∧
      Module.finrank ℂ (signedCSSCodeSpace (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0) =
        2 ^ t ∧
      t ≤ cssXDist (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) ∧
      t ≤ cssZDist (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) ∧
      t ≤ cssMinDist (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) := by
  have hle := step1Code₂_le_step1Code₁ htk hkn A
  have hdim : Module.finrank ℂ
      (signedCSSCodeSpace (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) 0 0) = 2 ^ t := by
    rw [finrank_signedCSSCodeSpace hle 0 0, finrank_step1Code₁ htk hkn hm hdiv,
      finrank_step1Code₂ htk hkn A, Nat.sub_sub_self htk]
  refine ⟨hle, hdim, ?_⟩
  by_cases ht : t = 0
  · subst ht; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · have hlt : step1Code₂ htk hkn A < step1Code₁ htk hkn A := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have h1 := finrank_step1Code₁ htk hkn hm hdiv
      have h2 := finrank_step1Code₂ htk hkn A
      rw [heq, h1] at h2
      omega
    obtain ⟨hd1, hd2⟩ := lemma_7_dist htk hkn A hd hdDual
    have hx : t ≤ cssXDist (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) :=
      hd1.trans (hammingMinDist_le_cssXDist hlt)
    have hz : t ≤ cssZDist (step1Code₁ htk hkn A) (step1Code₂ htk hkn A) :=
      hd2.trans (hammingMinDist_le_cssZDist hlt)
    refine ⟨hx, hz, ?_⟩
    rw [cssMinDist_def]
    exact le_min hx hz

end Lemma7Remark10Lemma9a

end Papers.arxiv_2601_08568
