module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.SaddlePoints
import Mathlib.Analysis.Matrix.Order

/-!
# Saddle-Point Examples and Errata Witnesses (`arXiv:2608.17830`, Section 2.4)

Concrete examples and counterexamples accompanying `Papers.arxiv_2608_17830.SaddlePoints`:

- **Erratum 1 (`\label{cor:ndcrit}`, `MinMax.tex:899-901`)**: `corNdcritCounterexampleProblem` and
  `cor_ndcrit_counterexample`, showing that omitting `s_O, s_I ≥ 0` in `cor:ndcrit` allows an
  inner non-degenerate `ȳ ∈ S(x̄)` where `(x̄, ȳ)` is a non-degenerate critical point
  (`σ = (1, 0, 0, 1)`), yet `x̄` is not stationary (`s_O = (-1, 0)` violates `s_O ≥ 0`).
- **Erratum 2 (`MinMax.tex:923, 954`)**: `linearIndexLiteralCounterexampleProblem` and
  `linearIndexLiteral_counterexample`, showing that the literal count `σ_k < 0` on `I_{z̄}`
  (`linearIndexLiteral`) equals `|I_{x̄}|` rather than `|I_{ȳ}|` and vanishes along with `QI` at a
  local saddle point.
- **Example 2.26**: `runningExample_sigma_signs` and
  `runningExample_localSaddlePoint` verifying `LI = 1`, `QI = 0`, `ϱ = 0`, the signs of `σ`, and
  that `(x̄, ȳ)` is a local saddle point of `f` on `Ω` for `delta > 4 / 3`.

## Formalization Notes

See `Papers.arxiv_2608_17830.SaddlePoints` and `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830
open QuadraticMinMaxProblem

/-! ### 1. Erratum 1 Counterexample (`cor:ndcrit`) -/

section CorNdcritCounterexample

private lemma inner_simplex_nonempty_S (x : Fin 2 → ℝ) :
    ∃ y : Fin 2 → ℝ,
      ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x + !![(1 : ℝ), 1] *ᵥ y = ![1] ∧ ∀ j, 0 ≤ y j) ∧
      ∀ y' : Fin 2 → ℝ,
        ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x + !![(1 : ℝ), 1] *ᵥ y' = ![1] ∧ ∀ j, 0 ≤ y' j) →
          x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y') -
              (1 / 2 : ℝ) * (y' ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y')) +
              ![(2 : ℝ), 0] ⬝ᵥ y' ≤
            x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) -
              (1 / 2 : ℝ) * (y ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)) +
              ![(2 : ℝ), 0] ⬝ᵥ y := by
  refine ⟨![1, 0], ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun y' hy' ↦ ?_⟩
  · fin_cases i
    simp
  · fin_cases j <;> norm_num
  · have hy0 := congrFun hy'.1 0
    simp only [Matrix.zero_mulVec, zero_add, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hy0
    have hnn1 : 0 ≤ y' 1 := hy'.2 1
    simp only [Matrix.zero_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    nlinarith

/-- Positive semidefiniteness of the `2 × 2` identity matrix. -/
theorem posSemidef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Minimal counterexample (`QuadraticMinMaxProblem 2 2 1 1`) to the literal statement of
`cor:ndcrit` (`MinMax.tex:899-901`) when `s_O ≥ 0` is omitted. -/
noncomputable def corNdcritCounterexampleProblem : QuadraticMinMaxProblem 2 2 1 1 where
  Q11 := 0
  Q22 := 1
  Q12 := 0
  cx := ![-1, 0]
  cy := ![2, 0]
  AO := !![1, 1]
  bO := ![1]
  AI := 0
  BI := !![1, 1]
  bI := ![1]
  Q11_posSemidef := Matrix.PosSemidef.zero
  Q22_posSemidef := posSemidef_one_fin2
  p_lt_n := by decide
  q_lt_m := by decide
  nonempty_S _ _ := by
    obtain ⟨y, hy1, hy2⟩ := inner_simplex_nonempty_S (0 : Fin 2 → ℝ)
    refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
    · simpa [Matrix.zero_mulVec] using hy1
    · have hle := hy2 y' (by simpa [Matrix.zero_mulVec] using hy')
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add, zero_sub] at hle ⊢
      linarith

private lemma cor_Q11 : corNdcritCounterexampleProblem.Q11 = 0 := rfl
private lemma cor_Q22 : corNdcritCounterexampleProblem.Q22 = 1 := rfl
private lemma cor_Q12 : corNdcritCounterexampleProblem.Q12 = 0 := rfl
private lemma cor_cx : corNdcritCounterexampleProblem.cx = ![-1, 0] := rfl
private lemma cor_cy : corNdcritCounterexampleProblem.cy = ![2, 0] := rfl
private lemma cor_AO : corNdcritCounterexampleProblem.AO = !![1, 1] := rfl
private lemma cor_bO : corNdcritCounterexampleProblem.bO = ![1] := rfl
private lemma cor_AI : corNdcritCounterexampleProblem.AI = 0 := rfl
private lemma cor_BI : corNdcritCounterexampleProblem.BI = !![1, 1] := rfl
private lemma cor_bI : corNdcritCounterexampleProblem.bI = ![1] := rfl

private lemma inner_simplex_hasILICQ {n p : ℕ} (P : QuadraticMinMaxProblem n 2 p 1)
    (hBI : P.BI = !![1, 1]) : P.HasILICQ ![1, 0] := by
  rw [QuadraticMinMaxProblem.hasILICQ_iff_mulVec_injective]; intro u₁ u₂ hu
  have h0 : Matrix.fromCols P.BIᵀ (activeYMat ![1, 0])ᵀ *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  rw [Matrix.fromCols_mulVec, hBI] at h0
  have hj0 := congrFun h0 0; have hj1 := congrFun h0 1
  rw [Pi.add_apply, activeYMat_transpose_mulVec] at hj0 hj1
  rw [dite_eq_right (by simp)] at hj0; rw [dite_eq_left (by simp)] at hj1
  simp only [Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Function.comp_apply,
    add_zero] at hj0 hj1
  have huL : ∀ i : Fin 1, (u₁ - u₂) (.inl i) = 0 := fun i ↦ by fin_cases i; exact hj0
  have huR : ∀ j : ↥(activeY (![1, 0] : Fin 2 → ℝ)), (u₁ - u₂) (.inr j) = 0 := fun ⟨j, hj⟩ ↦ by
    rw [mem_activeY_iff] at hj; fin_cases j
    · simp at hj
    · dsimp at *; linarith [huL 0]
  ext (i | j) <;> [exact sub_eq_zero.mp (huL i); exact sub_eq_zero.mp (huR j)]

/-- **Erratum 1 witness (`cor:ndcrit`)**: in `corNdcritCounterexampleProblem`, `ȳ = (1, 0) ∈ S(x̄)`
is inner non-degenerate at `x̄ = (0, 1)` and `(x̄, ȳ)` is a non-degenerate critical point with
`σ = (1, 0, 0, 1)`, yet `s_O = (-1, 0)` fails `s_O ≥ 0` and `x̄` is not stationary. -/
theorem cor_ndcrit_counterexample :
    let P := corNdcritCounterexampleProblem
    let xBar : Fin 2 → ℝ := ![0, 1]
    let yBar : Fin 2 → ℝ := ![1, 0]
    let lamO : Fin 1 → ℝ := ![0]
    let lamI : Fin 1 → ℝ := ![-1]
    let sO : Fin 2 → ℝ := ![-1, 0]
    let sI : Fin 2 → ℝ := ![0, 1]
    xBar ∈ P.outerSet ∧ yBar ∈ P.innerOptSet xBar ∧
      P.IsInnerNonDegenerate xBar yBar lamI sI ∧
      P.IsNonDegenerateCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI)
        (Sum.elim (-sO) sI) ∧
      sO 0 < 0 ∧ ¬ P.IsOuterNonDegenerate xBar yBar sO ∧ ¬ P.IsStationary xBar := by
  intro P xBar yBar lamO lamI sO sI
  have hxFeas : xBar ∈ P.outerSet := by
    rw [P.mem_outerSet_iff]; refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; rw [cor_AO, cor_bO]; simp [xBar, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases i <;> norm_num [xBar]
  have hInnKKT : P.InnerKKT xBar yBar lamI sI := by
    rw [P.innerKKT_iff]; refine ⟨⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_,
      funext fun j ↦ ?_⟩
    · fin_cases i
      rw [cor_AI, cor_BI, cor_bI]
      simp [xBar, yBar, Matrix.zero_mulVec]
    · fin_cases j <;> norm_num [yBar]
    · fin_cases j <;> norm_num [sI]
    · fin_cases j <;> norm_num [yBar, sI]
    · rw [cor_Q22, cor_Q12, cor_cy, cor_BI]
      fin_cases j <;> simp only [yBar, lamI, sI, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
        Matrix.one_mulVec, Matrix.transpose_zero, Matrix.zero_mulVec, mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero] <;>
        norm_num
  have hILICQ : P.HasILICQ yBar := inner_simplex_hasILICQ P cor_BI
  have hISCS : QuadraticMinMaxProblem.HasInnerStrictCompl yBar sI := by
    rw [QuadraticMinMaxProblem.hasInnerStrictCompl_iff]; intro j
    fin_cases j <;> norm_num [yBar, sI]
  have htanI : P.tangentI yBar = ⊥ := by
    rw [eq_bot_iff]; intro η hη; rw [P.mem_tangentI_iff, cor_BI] at hη
    have h0 := congrFun hη.1 0; have h1 := hη.2 1 (by simp [yBar])
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Pi.zero_apply] at h0 h1
    ext j; fin_cases j <;> simp <;> linarith
  have hISOSC : P.HasISOSC yBar := fun η hη hne ↦ by
    rw [htanI, Submodule.mem_bot] at hη; exact (hne hη).elim
  have hInn : P.IsInnerNonDegenerate xBar yBar lamI sI :=
    P.isInnerNonDegenerate_iff.mpr ⟨hInnKKT, hILICQ, hISCS, hISOSC⟩
  have hyOpt : yBar ∈ P.innerOptSet xBar := P.mem_innerOptSet_of_innerKKT hInnKKT
  have hOLICQ : P.HasOLICQ xBar := by
    rw [P.hasOLICQ_iff_mulVec_injective]; intro u₁ u₂ hu
    have h0 : Matrix.fromCols P.AOᵀ (activeXMat xBar)ᵀ *ᵥ (u₁ - u₂) = 0 := by
      rw [Matrix.mulVec_sub, hu, sub_self]
    rw [Matrix.fromCols_mulVec, cor_AO] at h0
    have hi0 := congrFun h0 0; have hi1 := congrFun h0 1
    rw [Pi.add_apply, activeXMat_transpose_mulVec] at hi0 hi1
    rw [dite_eq_left (by simp [xBar])] at hi0; rw [dite_eq_right (by simp [xBar])] at hi1
    simp only [Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Function.comp_apply,
      add_zero] at hi0 hi1
    have huL : ∀ i : Fin 1, (u₁ - u₂) (.inl i) = 0 := fun i ↦ by fin_cases i; exact hi1
    have huR : ∀ i : ↥(activeX xBar), (u₁ - u₂) (.inr i) = 0 := fun ⟨i, hi⟩ ↦ by
      rw [mem_activeX_iff] at hi; fin_cases i
      · dsimp at *; linarith [huL 0]
      · simp [xBar] at hi
    ext (i | i) <;> [exact sub_eq_zero.mp (huL i); exact sub_eq_zero.mp (huR i)]
  have htanO : P.tangentO xBar = ⊥ := by
    rw [eq_bot_iff]; intro d hd; rw [P.mem_tangentO_iff, cor_AO] at hd
    have h0 := congrFun hd.1 0; have h1 := hd.2 0 (by simp [xBar])
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Pi.zero_apply] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hOSOSC : P.HasOSOSC xBar yBar := fun d hd hne ↦ by
    rw [htanO, Submodule.mem_bot] at hd; exact (hne hd).elim
  have hOND_abs : P.IsOuterNonDegenerate xBar yBar (fun i ↦ |sO i|) :=
    P.isOuterNonDegenerate_iff.mpr ⟨hOLICQ, fun i ↦ by
      fin_cases i <;> norm_num [xBar, sO], hOSOSC.hasOSORC⟩
  have hCrit : P.IsCriticalPointWith (Sum.elim xBar yBar) (Sum.elim lamO lamI)
      (Sum.elim (-sO) sI) := by
    rw [P.isCriticalPointWith_iff]
    refine ⟨P.mem_jointSet_iff_outer_inner.mpr ⟨hxFeas, hInnKKT.1⟩, ?_⟩
    dsimp only [P]
    rw [psiMap_def, jointQ_def, jointC_def, jointA_def, jointB_def]
    ext ((i | j) | (i | j) | (i | j))
    · fin_cases i <;> simp [cor_Q11, cor_Q12, cor_cx, cor_AO, cor_AI,
        xBar, yBar, lamO, lamI, sO, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_transpose]
    · fin_cases j <;> simp [cor_Q22, cor_Q12, cor_cy, cor_BI,
        xBar, yBar, lamO, lamI, sI, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_transpose,
        mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases i; simp [cor_AO, cor_bO, xBar, Matrix.fromBlocks_mulVec]
    · fin_cases j; simp [cor_AI, cor_BI, cor_bI, xBar, yBar, Matrix.fromBlocks_mulVec]
    · fin_cases i <;> simp [xBar, sO]
    · fin_cases j <;> simp [yBar, sI]
  have hNDCrit :=
    (P.isNonDegenerateCriticalPointWith_iff_isOuterNonDegenerate hInn).mpr ⟨hCrit, hOND_abs⟩
  have hnotOND : ¬ P.IsOuterNonDegenerate xBar yBar sO := fun hOND ↦ by
    have h0 := (P.isOuterNonDegenerate_iff.mp hOND).2.1 0
    norm_num [xBar, sO] at h0
  have hnotStat : ¬ P.IsStationary xBar := fun hStat ↦ by
    rw [P.isStationary_iff] at hStat
    obtain ⟨y', hy'Stat⟩ := hStat
    rw [P.isStationaryWith_iff] at hy'Stat
    obtain ⟨hy'Opt, lamO', sO', lamI', sI', hOut', _⟩ := hy'Stat
    have hy'Feas := (P.mem_innerOptSet_iff.mp hy'Opt).1
    have hy'Max := (P.mem_innerOptSet_iff.mp hy'Opt).2 yBar hyOpt.1
    rw [P.mem_innerSet_iff, cor_AI, cor_BI, cor_bI] at hy'Feas
    have hy'Eq0 := congrFun hy'Feas.1 0
    simp only [xBar, Matrix.zero_mulVec, zero_add, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hy'Eq0
    rw [P.obj_def, P.obj_def, cor_Q11, cor_Q12, cor_Q22, cor_cx, cor_cy] at hy'Max
    simp only [xBar, yBar, Matrix.zero_mulVec, Matrix.one_mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
      zero_mul, add_zero, zero_add] at hy'Max
    have hy'1nn : 0 ≤ y' 1 := hy'Feas.2 1
    have hy'0 : y' 0 = 1 := by nlinarith
    have hy'1 : y' 1 = 0 := by linarith
    have hy'Eq : y' = ![1, 0] := by ext j; fin_cases j <;> simp [hy'0, hy'1]
    rw [P.outerKKT_iff, cor_Q11, cor_Q12, cor_cx, cor_AI, cor_AO] at hOut'
    have hs1 : sO' 1 = 0 := by
      have hcomp1 := hOut'.2.2.1 1
      simp only [xBar, Matrix.cons_val_zero, Matrix.cons_val_one] at hcomp1
      simpa using hcomp1
    have hst1 := congrFun hOut'.2.2.2 1
    have hst0 := congrFun hOut'.2.2.2 0
    simp only [hy'Eq, Matrix.zero_mulVec, zero_add, Matrix.transpose_zero, add_zero,
      Pi.add_apply, Pi.sub_apply, Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      at hst0 hst1
    have hs0_nn : 0 ≤ sO' 0 := hOut'.2.1 0
    linarith
  exact ⟨hxFeas, hyOpt, hInn, hNDCrit, by norm_num [sO], hnotOND, hnotStat⟩

end CorNdcritCounterexample

/-! ### 2. Erratum 2 Counterexample (`MinMax.tex:923, 954`) -/

section LinearIndexLiteralCounterexample

/-- Concrete `QuadraticMinMaxProblem 2 2 1 1` witnessing that counting negative entries `σ_k < 0`
(`linearIndexLiteral`) counts `|I_{x̄}| = 0` rather than `|I_{ȳ}| = 1`, even at a non-degenerate
local saddle point with `QI = 0`. -/
noncomputable def linearIndexLiteralCounterexampleProblem : QuadraticMinMaxProblem 2 2 1 1 where
  Q11 := 1
  Q22 := 1
  Q12 := 0
  cx := 0
  cy := ![2, 0]
  AO := !![1, 1]
  bO := ![2]
  AI := 0
  BI := !![1, 1]
  bI := ![1]
  Q11_posSemidef := posSemidef_one_fin2
  Q22_posSemidef := posSemidef_one_fin2
  p_lt_n := by decide
  q_lt_m := by decide
  nonempty_S x _ := by
    obtain ⟨y, hy1, hy2⟩ := inner_simplex_nonempty_S x
    refine ⟨y, hy1, fun y' hy' ↦ ?_⟩
    have hle := hy2 y' hy'
    simp only [Matrix.zero_mulVec, dotProduct_zero, zero_sub] at hle ⊢
    linarith

private lemma lit_Q11 : linearIndexLiteralCounterexampleProblem.Q11 = 1 := rfl
private lemma lit_Q22 : linearIndexLiteralCounterexampleProblem.Q22 = 1 := rfl
private lemma lit_Q12 : linearIndexLiteralCounterexampleProblem.Q12 = 0 := rfl
private lemma lit_cx : linearIndexLiteralCounterexampleProblem.cx = 0 := rfl
private lemma lit_cy : linearIndexLiteralCounterexampleProblem.cy = ![2, 0] := rfl
private lemma lit_AO : linearIndexLiteralCounterexampleProblem.AO = !![1, 1] := rfl
private lemma lit_bO : linearIndexLiteralCounterexampleProblem.bO = ![2] := rfl
private lemma lit_AI : linearIndexLiteralCounterexampleProblem.AI = 0 := rfl
private lemma lit_BI : linearIndexLiteralCounterexampleProblem.BI = !![1, 1] := rfl
private lemma lit_bI : linearIndexLiteralCounterexampleProblem.bI = ![1] := rfl

/-- **Erratum 2 witness (`MinMax.tex:923, 954`)**: at `(x̄, ȳ) = ((1, 1), (1, 0))`, `(z̄, λ, σ)` is
a non-degenerate critical point and a local saddle point with `linearIndexPos = 1 = |I_{ȳ}|` and
`quadraticIndex = 0`, yet `linearIndexLiteral = 0 = |I_{x̄}| ≠ |I_{ȳ}|`. -/
theorem linearIndexLiteral_counterexample :
    let P := linearIndexLiteralCounterexampleProblem
    let xBar : Fin 2 → ℝ := ![1, 1]
    let yBar : Fin 2 → ℝ := ![1, 0]
    let lamO : Fin 1 → ℝ := ![-1]
    let lamI : Fin 1 → ℝ := ![-1]
    let sO : Fin 2 → ℝ := ![0, 0]
    let sI : Fin 2 → ℝ := ![0, 1]
    let z := Sum.elim xBar yBar
    let lam := Sum.elim lamO lamI
    let sigma := Sum.elim (-sO) sI
    P.IsNonDegenerateCriticalPointWith z lam sigma ∧
      linearIndexPos z sigma = 1 ∧ P.quadraticIndex z = 0 ∧
      P.IsLocalSaddlePoint z ∧ ¬ IsLocalMinOn P.jointObj P.jointSet z ∧
      linearIndexLiteral z sigma = 0 ∧ (activeX xBar).card = 0 ∧ (activeY yBar).card = 1 := by
  intro P xBar yBar lamO lamI sO sI z lam sigma
  have hInnKKT : P.InnerKKT xBar yBar lamI sI := by
    rw [P.innerKKT_iff]; refine ⟨⟨funext fun i ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_,
      funext fun j ↦ ?_⟩
    · fin_cases i; rw [lit_AI, lit_BI, lit_bI]
      simp [xBar, yBar, Matrix.zero_mulVec]
    · fin_cases j <;> norm_num [yBar]
    · fin_cases j <;> norm_num [sI]
    · fin_cases j <;> norm_num [yBar, sI]
    · rw [lit_Q22, lit_Q12, lit_cy, lit_BI]
      fin_cases j <;> simp only [yBar, lamI, sI, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
        Matrix.one_mulVec, Matrix.transpose_zero, Matrix.zero_mulVec, mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero] <;>
        norm_num
  have htanI : P.tangentI yBar = ⊥ := by
    rw [eq_bot_iff]; intro η hη; rw [P.mem_tangentI_iff, lit_BI] at hη
    have h0 := congrFun hη.1 0; have h1 := hη.2 1 (by simp [yBar])
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Pi.zero_apply] at h0 h1
    ext j; fin_cases j <;> simp <;> linarith
  have hInn : P.IsInnerNonDegenerate xBar yBar lamI sI :=
    P.isInnerNonDegenerate_iff.mpr ⟨hInnKKT, inner_simplex_hasILICQ P lit_BI,
      fun j ↦ by fin_cases j <;> norm_num [yBar, sI],
      fun η hη hne ↦ by rw [htanI, Submodule.mem_bot] at hη; exact (hne hη).elim⟩
  have hOutKKT : P.OuterKKT xBar yBar lamO sO lamI := by
    rw [P.outerKKT_iff]; refine ⟨⟨funext fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_,
      funext fun i ↦ ?_⟩
    · fin_cases i; rw [lit_AO, lit_bO]; simp [xBar, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases i <;> norm_num [xBar]
    · fin_cases i <;> norm_num [sO]
    · fin_cases i <;> norm_num [xBar, sO]
    · dsimp only [P]
      rw [lit_Q11, lit_Q12, lit_cx, lit_AI, lit_AO]
      fin_cases i <;> simp only [xBar, lamO, sO, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
        Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.transpose_zero, add_zero, mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero] <;>
        norm_num
  have hOLICQ : P.HasOLICQ xBar := by
    rw [P.hasOLICQ_iff_mulVec_injective]; intro u₁ u₂ hu
    have h0 : Matrix.fromCols P.AOᵀ (activeXMat xBar)ᵀ *ᵥ (u₁ - u₂) = 0 := by
      rw [Matrix.mulVec_sub, hu, sub_self]
    rw [Matrix.fromCols_mulVec, lit_AO] at h0
    have hi0 := congrFun h0 0
    rw [Pi.add_apply, activeXMat_transpose_mulVec, dite_eq_right (by simp [xBar])] at hi0
    simp only [Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, one_mul, Function.comp_apply, add_zero] at hi0
    have huL : ∀ i : Fin 1, (u₁ - u₂) (.inl i) = 0 := fun i ↦ by fin_cases i; exact hi0
    have huR : ∀ i : ↥(activeX xBar), (u₁ - u₂) (.inr i) = 0 := fun ⟨i, hi⟩ ↦ by
      rw [mem_activeX_iff] at hi; fin_cases i <;> simp [xBar] at hi
    ext (i | i) <;> [exact sub_eq_zero.mp (huL i); exact sub_eq_zero.mp (huR i)]
  have hred : P.reducedHessian yBar = 1 := by
    rw [P.reducedHessian_def, P.couplingTopBlock_def, lit_Q11, lit_Q12, lit_AI]
    have hct : Matrix.fromCols (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.fromCols (0 : Matrix (Fin 1) (Fin 2) ℝ)ᵀ
          (0 : Matrix (Fin 2) ↥(activeY yBar) ℝ)) = 0 := by
      ext i (j | (j | j)) <;> simp
    rw [hct, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hOSOSC : P.HasOSOSC xBar yBar := by
    rw [P.hasOSOSC_iff]; intro d _ hne; rw [hred, Matrix.one_mulVec]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) (Finset.single_le_sum
      (f := fun k ↦ d k * d k) (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
  have hLMP : P.IsNonDegenerateLocalMinimalPt xBar yBar sO :=
    P.isNonDegenerateLocalMinimalPt_iff.mpr ⟨hOLICQ, by
      rw [hasOuterStrictCompl_iff]; intro i
      fin_cases i <;> norm_num [xBar, sO], hOSOSC⟩
  obtain ⟨hNDCrit, hLI, hQI⟩ :=
    P.nd_saddle_index_formula hInn hOutKKT hLMP.isOuterNonDegenerate
  have hRho := P.outerNegInertia_eq_zero_of_hasOSOSC hLMP.2.2
  have hSaddle := P.isLocalSaddlePoint_of_ososc hInn hOutKKT hLMP
  have hnotMin := (P.isLocalSaddlePoint_iff.mp hSaddle).2.1
  have hactX : activeX xBar = ∅ := by ext i; fin_cases i <;> simp [xBar]
  have hactY : activeY yBar = {1} := by ext j; fin_cases j <;> simp [yBar]
  have hLit := card_activeZ_neg_sigma_eq_activeX hLMP.2.1 hInn.2.2.1
  rw [hactX, Finset.card_empty] at hLit
  rw [hactY, Finset.card_singleton] at hLI hQI
  rw [hRho, add_zero] at hQI
  exact ⟨hNDCrit, hLI, by omega, hSaddle, hnotMin, hLit,
    by rw [hactX, Finset.card_empty], by rw [hactY, Finset.card_singleton]⟩

end LinearIndexLiteralCounterexample

/-! ### 3. Running Example Saddle-Point Indices (`ex:running5`) -/

section RunningExampleSaddle

private lemma runningExample_Q11 (d : ℝ) : (runningExample d).Q11 = !![1, 0; 0, 0] := rfl
private lemma runningExample_Q12 (d : ℝ) : (runningExample d).Q12 = 0 := rfl
private lemma runningExample_cx (d : ℝ) : (runningExample d).cx = ![-d, 0] := rfl
private lemma runningExample_AO (d : ℝ) : (runningExample d).AO = !![1, 1] := rfl
private lemma runningExample_bO (d : ℝ) : (runningExample d).bO = fun _ ↦ 4 := rfl
private lemma runningExample_AI (d : ℝ) : (runningExample d).AI = !![1, 0; -1, 0] := rfl

private lemma runningExample_outerKKT {delta : ℝ} (hdelta : 4 / 3 < delta) :
    (runningExample delta).OuterKKT ![4, 0] ![4, 0, 1] ![delta - 4 / 3]
      ![0, delta - 4 / 3] ![-8 / 3, 0] := by
  let P := runningExample delta
  rw [P.outerKKT_iff]
  refine ⟨⟨funext fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [runningExample_AO, runningExample_bO]; fin_cases i
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases i <;> norm_num
  · fin_cases i
    · simp
    · simp; linarith
  · fin_cases i <;> norm_num
  · simp only [P, runningExample_Q11, runningExample_Q12, runningExample_cx, runningExample_AI,
      runningExample_AO]
    fin_cases i <;> simp only [Pi.add_apply, Pi.sub_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- **Example 2.26 (`ex:running5`) — multiplier signs and indices**: for `delta > 4 / 3`,
`(z̄, λ, σ)` at `x̄ = (4, 0)`, `ȳ = (4, 0, 1)` is a non-degenerate critical point with
`σ (.inl 1) < 0`, `0 < σ (.inr 1)`, `LI = 1`, `QI = 0`, and `ϱ = 0`. -/
theorem runningExample_sigma_signs {delta : ℝ} (hdelta : 4 / 3 < delta) :
    let P := runningExample delta
    let z : Fin 2 ⊕ Fin 3 → ℝ := Sum.elim ![4, 0] ![4, 0, 1]
    let lam : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim ![delta - 4 / 3] ![-8 / 3, 0]
    let sigma : Fin 2 ⊕ Fin 3 → ℝ :=
      Sum.elim (-(![0, delta - 4 / 3] : Fin 2 → ℝ)) ![0, 8 / 3, 0]
    P.IsNonDegenerateCriticalPointWith z lam sigma ∧
      sigma (.inl 1) < 0 ∧ 0 < sigma (.inr 1) ∧
      linearIndexPos z sigma = 1 ∧ linearIndexLiteral z sigma = 1 ∧
      P.quadraticIndex z = 0 ∧ P.outerNegInertia ![4, 0] ![4, 0, 1] = 0 := by
  intro P z lam sigma
  obtain ⟨hInn, hOND, hLMP, _⟩ := runningExample_nonDegenerate hdelta
  have hOut := runningExample_outerKKT hdelta
  obtain ⟨hNDCrit, hLI, hQI⟩ := P.nd_saddle_index_formula hInn hOut hOND
  have hRho := P.outerNegInertia_eq_zero_of_hasOSOSC hLMP.2.2
  have hLit := card_activeZ_neg_sigma_eq_activeX hOND.2.1 hInn.2.2.1
  rw [runningExample_activeX, Finset.card_singleton] at hLit
  rw [runningExample_activeY, Finset.card_singleton] at hLI hQI
  rw [hRho, add_zero] at hQI
  refine ⟨hNDCrit, ?_, ?_, hLI, hLit, by omega, hRho⟩
  · simp [sigma]; linarith
  · norm_num [sigma]

/-- **Example 2.26 (`ex:running5`)**: for `delta > 4 / 3`, `z̄ = ((4, 0), (4, 0, 1))` is a local
saddle point of `f` on `Ω`. -/
theorem runningExample_localSaddlePoint {delta : ℝ} (hdelta : 4 / 3 < delta) :
    (runningExample delta).IsLocalSaddlePoint (Sum.elim ![4, 0] ![4, 0, 1]) := by
  obtain ⟨hInn, _, hLMP, _⟩ := runningExample_nonDegenerate hdelta
  exact (runningExample delta).isLocalSaddlePoint_of_ososc hInn
    (runningExample_outerKKT hdelta) hLMP

end RunningExampleSaddle

end Papers.arxiv_2608_17830
