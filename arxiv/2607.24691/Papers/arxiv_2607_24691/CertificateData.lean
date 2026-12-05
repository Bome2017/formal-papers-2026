module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certificate Data, Positive Semidefiniteness Criterion, and Box Bounds

Positive semidefiniteness criteria via diagonal dominance (`lem:domPSD`) and scaled
Gram-subtraction decomposition (`prop:psd`), a fast kernel-computable integer matrix PSD
verifier (`intMatPsdCheck`) with its soundness theorem, the 3D box corner monomial extrema
theorem (`eqn:threeInequalities`), and the explicit rational certificate matrices
`C₁, …, C₄` and diagonal weights `D₁, …, D₄` satisfying `(H4)` and `(H5)`.

## Main declarations

* `Papers.arxiv_2607_24691.posSemidef_of_isSymm_diagDom`: real symmetric diagonally dominant
  matrices are positive semidefinite (`lem:domPSD`).
* `Papers.arxiv_2607_24691.posSemidef_of_scaled_diagDom_sub_gram`: scaled Gram-subtraction
  criterion for positive semidefiniteness (`prop:psd`).
* `Papers.arxiv_2607_24691.intMatPsdCheck`, `posSemidef_of_intMatPsdCheck`,
  `dotProduct_mulVec_intMat_nonneg`: list-based integer PSD verifier and quadratic-form
  nonnegativity bridge.
* `Papers.arxiv_2607_24691.boxCorner`, `monomBoxMin`, `monomBoxMax`,
  `boxMonomialBounds_spec`: corner-attainment bounds for sums of trivariate monomials on
  boxes whose open coordinate intervals avoid `0` (`eqn:threeInequalities`).
* `Papers.arxiv_2607_24691.certWeightsRat`, `certDMat`, `certDMat_posDef`, `certCHatList`,
  `certWList`, `certScale`, `certS`, `certCMat`, `certCMat_isSymm`, `certCMat_posSemidef`,
  `certTraceSum_le`: explicit certificate data and proofs of `(H4)` and `(H5)`.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 6:
    - `\label{lem:domPSD}`: `posSemidef_of_isSymm_diagDom`.
    - `\label{prop:psd}`: `posSemidef_of_scaled_diagDom_sub_gram`,
      `posSemidef_of_intMatPsdCheck`.
    - `\label{subsec:C}` (`(H4)`): `certCMat`, `certCMat_isSymm`, `certCMat_posSemidef`
      (self-contained kernel-verified certificate matrices satisfying `(H4)`).
    - `\label{subsec:trace}` (`(H5)`): `certTraceSum_eq` (`= 187570269 / 33554432`) and
      `certTraceSum_le` (`≤ 23017 / 4096`), satisfying `(H5)` in place of the external
      `MRCode2026` tables cited in `\label{eq:trsumcheck}`.
  - Section 7:
    `monomBoxMin`, `monomBoxMax`, `boxMonomialBounds_spec`, `boxMonomial_neg_of_max_neg`,
    `boxMonomial_nonneg_of_min_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix

/-! ### 1. Diagonal Dominance (`lem:domPSD`) and Scaled Gram Criterion (`prop:psd`) -/

/-- **Lemma (`lem:domPSD`)**: A real symmetric matrix whose diagonal entries dominate the
row sums of absolute values of off-diagonal entries is positive semidefinite. -/
theorem posSemidef_of_isSymm_diagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hSymm : E.IsSymm)
    (hDom : ∀ i, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i) : E.PosSemidef := by
  have hHerm : E.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  have hDiag : ∀ i, 0 ≤ RCLike.re (E i i) := fun i ↦ by
    simpa only [RCLike.re_to_real] using
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg (E i j)).trans (hDom i)
  have hRowDom : E.IsRowDiagDominant := by
    rw [Matrix.isRowDiagDominant_iff]
    intro i
    rw [Matrix.offDiagRowSum_def]
    have hnn : 0 ≤ E i i := (Finset.sum_nonneg fun j _ ↦ abs_nonneg (E i j)).trans (hDom i)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hDom i
  exact hHerm.posSemidef_of_isRowDiagDominant hDiag hRowDom

/-- **Proposition (`prop:psd`)**: If `C = (1 / scale) • Chat` with `scale > 0`, `S > 0`,
and `E = S • Chat - Wᵀ * W` is symmetric and diagonally dominant, then `C` is positive
semidefinite. -/
theorem posSemidef_of_scaled_diagDom_sub_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {C Chat : Matrix ι ι ℝ} {W : Matrix κ ι ℝ} {scale S : ℝ}
    (hscale : 0 < scale) (hS : 0 < S) (hC : C = (1 / scale) • Chat)
    (hSymm : (S • Chat - Wᵀ * W).IsSymm)
    (hDom : ∀ i, ∑ j ∈ Finset.univ.erase i, |(S • Chat - Wᵀ * W) i j| ≤
      (S • Chat - Wᵀ * W) i i) :
    C.PosSemidef := by
  have hE : (S • Chat - Wᵀ * W).PosSemidef := posSemidef_of_isSymm_diagDom hSymm hDom
  have hGram : (Wᵀ * W).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self W
  have hSChat : (S • Chat).PosSemidef := by
    have hEq : S • Chat = (S • Chat - Wᵀ * W) + Wᵀ * W := by abel
    rw [hEq]
    exact hE.add hGram
  have hCeq : C = (1 / (scale * S)) • (S • Chat) := by
    rw [hC, smul_smul]
    congr 1
    field_simp
  rw [hCeq]
  exact hSChat.smul (by positivity)

/-! ### 2. Fast List-Based Integer PSD Verifier and Soundness Bridge -/

/-- Entry `(i, j)` of a row-major integer matrix stored as `List (List ℤ)`, defaulting to `0`. -/
@[expose] def intMatGet (M : List (List ℤ)) (i j : ℕ) : ℤ :=
  (M.getD i []).getD j 0

/-- Dot product of two integer lists. -/
@[expose] def dotList : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

/-- Transpose an `m × n` row-major integer matrix into an `n × m` list of columns. -/
@[expose] def listTranspose : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | n + 1, rows => rows.map (fun r ↦ r.headD 0) :: listTranspose n (rows.map List.tail)

/-- Accumulate `E_{i,i} - ∑_{j ≠ i} |E_{i,j}|` for row `i` of `E = S • Chat - Wᵀ * W`. -/
@[expose] def rowDomMarginAux (S : ℤ) (wi : List ℤ) (i j : ℕ) :
    List ℤ → List (List ℤ) → ℤ → ℤ
  | c :: cs, wj :: wts, acc =>
      let e := S * c - dotList wi wj
      let acc' := if i == j then acc + e else acc - (e.natAbs : ℤ)
      rowDomMarginAux S wi i (j + 1) cs wts acc'
  | _, _, acc => acc

/-- Check nonnegativity of the diagonal-dominance margin across all rows. -/
@[expose] def checkAllRows (S : ℤ) (wtAll : List (List ℤ)) :
    ℕ → List (List ℤ) → List (List ℤ) → Bool
  | i, crow :: crows, wi :: wts =>
      decide (0 ≤ rowDomMarginAux S wi i 0 crow wtAll 0) &&
      checkAllRows S wtAll (i + 1) crows wts
  | _, [], [] => true
  | _, _, _ => false

/-- Kernel-computable PSD certificate checker for `Chat` via `S • Chat - Wᵀ * W`. -/
@[expose] def intMatPsdCheck (n : ℕ) (S : ℤ) (Chat W : List (List ℤ)) : Bool :=
  decide (0 < S) &&
  (Chat.length == n) &&
  Chat.all (fun r ↦ r.length == n) &&
  W.all (fun r ↦ r.length == n) &&
  (listTranspose n Chat == Chat) &&
  let wt := listTranspose n W
  checkAllRows S wt 0 Chat wt

private lemma dotList_eq_sum : ∀ {m : ℕ} {u v : List ℤ},
    u.length = m → v.length = m →
    dotList u v = ∑ k : Fin m, u.getD k.1 0 * v.getD k.1 0
  | 0, [], [], _, _ => by simp [dotList]
  | m + 1, a :: as, b :: bs, hu, hv => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
      rw [dotList, dotList_eq_sum hu hv, Fin.sum_univ_succ]
      simp

private lemma listTranspose_length : ∀ (n : ℕ) (rows : List (List ℤ)),
    (listTranspose n rows).length = n
  | 0, _ => rfl
  | n + 1, rows => by simp [listTranspose, listTranspose_length n]

private lemma listTranspose_row_length : ∀ (n : ℕ) (rows : List (List ℤ)) (i : ℕ),
    i < n → ((listTranspose n rows).getD i []).length = rows.length
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, rows, 0, _ => by simp [listTranspose]
  | n + 1, rows, i + 1, hi => by
      simpa [listTranspose] using
        listTranspose_row_length n (rows.map List.tail) i (Nat.lt_of_succ_lt_succ hi)

private lemma listTranspose_getD : ∀ (n : ℕ) (rows : List (List ℤ)) (i k : ℕ),
    i < n → k < rows.length →
    ((listTranspose n rows).getD i []).getD k 0 = (rows.getD k []).getD i 0
  | 0, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, rows, 0, k, _, hk => by
      rw [listTranspose, List.getD_cons_zero]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some]
      cases rows[k] with
      | nil => rfl
      | cons x xs => rfl
  | n + 1, rows, i + 1, k, hi, hk => by
      have hk' : k < (rows.map List.tail).length := by simpa using hk
      have ih := listTranspose_getD n (rows.map List.tail) i k (Nat.lt_of_succ_lt_succ hi) hk'
      simp only [listTranspose, List.getD_cons_succ]
      rw [ih]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some]
      cases rows[k] with
      | nil => simp
      | cons x xs => simp

private lemma rowDomMarginAux_eq : ∀ {k : ℕ} (S : ℤ) (wi : List ℤ) (i j : ℕ)
    (cs : List ℤ) (wts : List (List ℤ)) (acc : ℤ),
    cs.length = k → wts.length = k →
    rowDomMarginAux S wi i j cs wts acc =
      acc + ∑ t : Fin k,
        let e := S * cs.getD t.1 0 - dotList wi (wts.getD t.1 [])
        if i = j + t.1 then e else -(e.natAbs : ℤ)
  | 0, _, _, _, _, [], [], acc, _, _ => by simp [rowDomMarginAux]
  | k + 1, S, wi, i, j, c :: cs, wj :: wts, acc, hcs, hwts => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs hwts
      rw [rowDomMarginAux, rowDomMarginAux_eq S wi i (j + 1) cs wts _ hcs hwts,
        Fin.sum_univ_succ]
      have htail :
          (∑ x : Fin k,
            let e := S * cs.getD x.1 0 - dotList wi (wts.getD x.1 [])
            if i = j + 1 + x.1 then e else -(e.natAbs : ℤ)) =
          (∑ x : Fin k,
            let e := S * (c :: cs).getD x.succ.1 0 -
              dotList wi ((wj :: wts).getD x.succ.1 [])
            if i = j + x.succ.1 then e else -(e.natAbs : ℤ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hidx : j + 1 + x.1 = j + x.succ.1 := by simp [Fin.val_succ]; omega
        simp only [Fin.val_succ, List.getD_cons_succ, hidx]
      rw [htail]
      simp only [Fin.val_zero, Nat.add_zero, List.getD_cons_zero, beq_iff_eq]
      split_ifs <;> ring

private lemma checkAllRows_spec : ∀ {m : ℕ} (S : ℤ) (wtAll : List (List ℤ)) (i : ℕ)
    (crows wts : List (List ℤ)),
    crows.length = m → wts.length = m →
    checkAllRows S wtAll i crows wts = true →
    ∀ t : Fin m, 0 ≤ rowDomMarginAux S (wts.getD t.1 []) (i + t.1) 0
      (crows.getD t.1 []) wtAll 0
  | 0, _, _, _, [], [], _, _, _, t => Fin.elim0 t
  | m + 1, S, wtAll, i, crow :: crows, wi :: wts, hc, hw, hchk, t => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hc hw
      simp only [checkAllRows, Bool.and_eq_true, decide_eq_true_eq] at hchk
      refine Fin.cases ?_ ?_ t
      · simpa using hchk.1
      · intro s
        have hs := checkAllRows_spec S wtAll (i + 1) crows wts hc hw hchk.2 s
        have hidx : i + 1 + s.1 = i + s.succ.1 := by simp [Fin.val_succ]; omega
        simpa only [Fin.val_succ, List.getD_cons_succ, hidx] using hs

/-- Soundness of `intMatPsdCheck`: if `intMatPsdCheck n S Chat W = true` and `0 < scale`,
then the real `n × n` matrix `Chat / scale` is positive semidefinite. -/
theorem posSemidef_of_intMatPsdCheck {n : ℕ} {S : ℤ} {Chat W : List (List ℤ)}
    {scale : ℝ} (hcheck : intMatPsdCheck n S Chat W = true) (hscale : 0 < scale) :
    (Matrix.of fun i j : Fin n ↦ ((intMatGet Chat i.1 j.1 : ℝ) / scale)).PosSemidef := by
  simp only [intMatPsdCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨hSpos, hClen⟩, hCrowLen⟩, _⟩, hCsymmList⟩, hRows⟩
  let wt := listTranspose n W
  have hwtLen : wt.length = n := listTranspose_length n W
  let ChatMat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (intMatGet Chat i.1 j.1 : ℝ)
  let WMat : Matrix (Fin W.length) (Fin n) ℝ :=
    Matrix.of fun k j ↦ (intMatGet W k.1 j.1 : ℝ)
  let CMat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (intMatGet Chat i.1 j.1 : ℝ) / scale
  have hCeq : CMat = (1 / scale) • ChatMat := by
    ext i j
    simp [CMat, ChatMat, div_eq_inv_mul]
  have hChatSymm : ∀ i j : Fin n, intMatGet Chat j.1 i.1 = intMatGet Chat i.1 j.1 := by
    intro i j
    have h1 := listTranspose_getD n Chat i.1 j.1 i.2 (hClen.symm ▸ j.2)
    rw [hCsymmList] at h1
    exact h1.symm
  have hDot : ∀ i j : Fin n,
      (dotList (wt.getD i.1 []) (wt.getD j.1 []) : ℝ) = (WMatᵀ * WMat) i j := by
    intro i j
    have hli : (wt.getD i.1 []).length = W.length := listTranspose_row_length n W i.1 i.2
    have hlj : (wt.getD j.1 []).length = W.length := listTranspose_row_length n W j.1 j.2
    rw [dotList_eq_sum hli hlj]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, WMat, Matrix.of_apply, intMatGet,
      Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [listTranspose_getD n W i.1 k.1 i.2 k.2, listTranspose_getD n W j.1 k.1 j.2 k.2]
  have hEentry : ∀ i j : Fin n,
      (((S : ℝ) • ChatMat - WMatᵀ * WMat) i j) =
        ((S * intMatGet Chat i.1 j.1 - dotList (wt.getD i.1 []) (wt.getD j.1 []) : ℤ) : ℝ) := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ChatMat, Matrix.of_apply,
      Int.cast_sub, Int.cast_mul]
    rw [hDot i j]
  have hESymm : ((S : ℝ) • ChatMat - WMatᵀ * WMat).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      ChatMat, Matrix.of_apply, Matrix.mul_apply]
    rw [hChatSymm j i]
    have hgram : ∑ k : Fin W.length, WMat k j * WMat k i =
        ∑ k : Fin W.length, WMat k i * WMat k j :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hgram]
  have hDom : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, |((S : ℝ) • ChatMat - WMatᵀ * WMat) i j| ≤
        ((S : ℝ) • ChatMat - WMatᵀ * WMat) i i := by
    intro i
    have hrow : 0 ≤ rowDomMarginAux S (wt.getD i.1 []) i.1 0 (Chat.getD i.1 []) wt 0 := by
      simpa using checkAllRows_spec S wt 0 Chat wt hClen hwtLen hRows i
    have hiLen : (Chat.getD i.1 []).length = n := by
      have hiLt : i.1 < Chat.length := by omega
      have hlen := hCrowLen _ (List.getElem_mem hiLt)
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
        using hlen
    rw [rowDomMarginAux_eq S (wt.getD i.1 []) i.1 0 (Chat.getD i.1 []) wt 0 hiLen hwtLen,
      zero_add] at hrow
    let f : Fin n → ℤ := fun j ↦
      S * intMatGet Chat i.1 j.1 - dotList (wt.getD i.1 []) (wt.getD j.1 [])
    have hsum :
        (∑ j : Fin n, if i.1 = 0 + j.1 then f j else -((f j).natAbs : ℤ)) =
          f i - ∑ j ∈ Finset.univ.erase i, ((f j).natAbs : ℤ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Nat.zero_add, ↓reduceIte, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h.symm)
      simp [hne]
    have hrow' : ∑ j ∈ Finset.univ.erase i, ((f j).natAbs : ℤ) ≤ f i := by
      have h1 : 0 ≤ f i - ∑ j ∈ Finset.univ.erase i, ((f j).natAbs : ℤ) := by
        rw [← hsum]
        exact hrow
      linarith
    have hcast :
        ((∑ j ∈ Finset.univ.erase i, ((f j).natAbs : ℤ) : ℤ) : ℝ) ≤ (f i : ℝ) := by
      exact_mod_cast hrow'
    rw [hEentry i i]
    have hlhs :
        (∑ j ∈ Finset.univ.erase i, |((S : ℝ) • ChatMat - WMatᵀ * WMat) i j|) =
          ((∑ j ∈ Finset.univ.erase i, ((f j).natAbs : ℤ) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hEentry i j]
    rw [hlhs]
    exact hcast
  exact posSemidef_of_scaled_diagDom_sub_gram hscale (by exact_mod_cast hSpos) hCeq hESymm hDom

/-- Symmetry of a real matrix certified by `intMatPsdCheck`. -/
theorem isSymm_of_intMatPsdCheck {n : ℕ} {S : ℤ} {Chat W : List (List ℤ)}
    {scale : ℝ} (hcheck : intMatPsdCheck n S Chat W = true) (hscale : 0 < scale) :
    (Matrix.of fun i j : Fin n ↦ ((intMatGet Chat i.1 j.1 : ℝ) / scale)).IsSymm := by
  have hHerm := (posSemidef_of_intMatPsdCheck hcheck hscale).isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hHerm

/-- Quadratic-form nonnegativity directly from `intMatPsdCheck`. -/
theorem dotProduct_mulVec_intMat_nonneg {n : ℕ} {S : ℤ} {Chat W : List (List ℤ)}
    {scale : ℝ} (hcheck : intMatPsdCheck n S Chat W = true) (hscale : 0 < scale)
    (v : Fin n → ℝ) :
    0 ≤ (1 / scale) * ∑ i : Fin n, ∑ j : Fin n,
      (intMatGet Chat i.1 j.1 : ℝ) * v i * v j := by
  have hpsd := (posSemidef_of_intMatPsdCheck hcheck hscale).dotProduct_mulVec_nonneg v
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum] at hpsd
  have hEq :
      (1 / scale) * ∑ i : Fin n, ∑ j : Fin n, (intMatGet Chat i.1 j.1 : ℝ) * v i * v j =
        ∑ i : Fin n, ∑ j : Fin n, v i * ((intMatGet Chat i.1 j.1 : ℝ) / scale * v j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hEq]
  exact hpsd

/-! ### 3. Box-Corner Monomial Bounds (`sec:cover`, `eqn:threeInequalities`) -/

/-- The eight corners of the closed box `[Lx, Rx] × [Ly, Ry] × [Lz, Rz]`. -/
def boxCorner (Lx Rx Ly Ry Lz Rz : ℝ) (c : Fin 2 × Fin 2 × Fin 2) : ℝ × ℝ × ℝ :=
  (if c.1 = 0 then Lx else Rx,
   if c.2.1 = 0 then Ly else Ry,
   if c.2.2 = 0 then Lz else Rz)

theorem boxCorner_def (Lx Rx Ly Ry Lz Rz : ℝ) (c : Fin 2 × Fin 2 × Fin 2) :
    boxCorner Lx Rx Ly Ry Lz Rz c =
      (if c.1 = 0 then Lx else Rx,
       if c.2.1 = 0 then Ly else Ry,
       if c.2.2 = 0 then Lz else Rz) := by
  rw [boxCorner]

/-- Minimum value of `γ * x^a * y^b * z^d` over the eight corners of
`[Lx, Rx] × [Ly, Ry] × [Lz, Rz]`. -/
noncomputable def monomBoxMin (Lx Rx Ly Ry Lz Rz γ : ℝ) (a b d : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun c : Fin 2 × Fin 2 × Fin 2 ↦
    let p := boxCorner Lx Rx Ly Ry Lz Rz c
    γ * p.1 ^ a * p.2.1 ^ b * p.2.2 ^ d

/-- Maximum value of `γ * x^a * y^b * z^d` over the eight corners of
`[Lx, Rx] × [Ly, Ry] × [Lz, Rz]`. -/
noncomputable def monomBoxMax (Lx Rx Ly Ry Lz Rz γ : ℝ) (a b d : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun c : Fin 2 × Fin 2 × Fin 2 ↦
    let p := boxCorner Lx Rx Ly Ry Lz Rz c
    γ * p.1 ^ a * p.2.1 ^ b * p.2.2 ^ d

private lemma pow_between_endpoints {L R x : ℝ} (hL : L ≤ x) (hR : x ≤ R)
    (h0 : 0 ≤ L ∨ R ≤ 0) (k : ℕ) :
    min (L ^ k) (R ^ k) ≤ x ^ k ∧ x ^ k ≤ max (L ^ k) (R ^ k) := by
  rcases h0 with hpos | hneg
  · have h1 : L ^ k ≤ x ^ k := pow_le_pow_left₀ hpos hL k
    have h2 : x ^ k ≤ R ^ k := pow_le_pow_left₀ (hpos.trans hL) hR k
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · have hx0 : 0 ≤ -x := neg_nonneg.mpr (hR.trans hneg)
    have hR0 : 0 ≤ -R := neg_nonneg.mpr hneg
    have h1 : (-R) ^ k ≤ (-x) ^ k := pow_le_pow_left₀ hR0 (neg_le_neg hR) k
    have h2 : (-x) ^ k ≤ (-L) ^ k := pow_le_pow_left₀ hx0 (neg_le_neg hL) k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : ∀ t : ℝ, (-t) ^ (m + m) = t ^ (m + m) := fun t ↦
        Even.neg_pow ⟨m, rfl⟩ t
      rw [hev R, hev x] at h1
      rw [hev x, hev L] at h2
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    · have hodd : ∀ t : ℝ, (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := fun t ↦
        Odd.neg_pow ⟨m, rfl⟩ t
      rw [hodd R, hodd x] at h1
      rw [hodd x, hodd L] at h2
      exact ⟨(min_le_left _ _).trans (by linarith), (by linarith : x ^ (2 * m + 1) ≤ _).trans
        (le_max_right _ _)⟩

private lemma between_mul_of_endpoints {m M u l r y : ℝ}
    (h1 : m ≤ u * l) (h2 : u * l ≤ M) (h3 : m ≤ u * r) (h4 : u * r ≤ M)
    (hy1 : min l r ≤ y) (hy2 : y ≤ max l r) :
    m ≤ u * y ∧ u * y ≤ M := by
  rcases le_total 0 u with hu | hu
  · rcases le_total l r with hlr | hlr
    · rw [min_eq_left hlr] at hy1
      rw [max_eq_right hlr] at hy2
      exact ⟨h1.trans (mul_le_mul_of_nonneg_left hy1 hu),
        (mul_le_mul_of_nonneg_left hy2 hu).trans h4⟩
    · rw [min_eq_right hlr] at hy1
      rw [max_eq_left hlr] at hy2
      exact ⟨h3.trans (mul_le_mul_of_nonneg_left hy1 hu),
        (mul_le_mul_of_nonneg_left hy2 hu).trans h2⟩
  · rcases le_total l r with hlr | hlr
    · rw [min_eq_left hlr] at hy1
      rw [max_eq_right hlr] at hy2
      exact ⟨h3.trans (mul_le_mul_of_nonpos_left hy2 hu),
        (mul_le_mul_of_nonpos_left hy1 hu).trans h2⟩
    · rw [min_eq_right hlr] at hy1
      rw [max_eq_left hlr] at hy2
      exact ⟨h1.trans (mul_le_mul_of_nonpos_left hy2 hu),
        (mul_le_mul_of_nonpos_left hy1 hu).trans h4⟩

private lemma monomBox_bounds {Lx Rx Ly Ry Lz Rz x y z γ : ℝ} {a b d : ℕ}
    (hx : Lx ≤ x ∧ x ≤ Rx) (hy : Ly ≤ y ∧ y ≤ Ry) (hz : Lz ≤ z ∧ z ≤ Rz)
    (hx0 : 0 ≤ Lx ∨ Rx ≤ 0) (hy0 : 0 ≤ Ly ∨ Ry ≤ 0) (hz0 : 0 ≤ Lz ∨ Rz ≤ 0) :
    monomBoxMin Lx Rx Ly Ry Lz Rz γ a b d ≤ γ * x ^ a * y ^ b * z ^ d ∧
      γ * x ^ a * y ^ b * z ^ d ≤ monomBoxMax Lx Rx Ly Ry Lz Rz γ a b d := by
  set m := monomBoxMin Lx Rx Ly Ry Lz Rz γ a b d
  set M := monomBoxMax Lx Rx Ly Ry Lz Rz γ a b d
  have hcorner : ∀ c : Fin 2 × Fin 2 × Fin 2,
      m ≤ γ * (boxCorner Lx Rx Ly Ry Lz Rz c).1 ^ a *
            (boxCorner Lx Rx Ly Ry Lz Rz c).2.1 ^ b *
            (boxCorner Lx Rx Ly Ry Lz Rz c).2.2 ^ d ∧
      γ * (boxCorner Lx Rx Ly Ry Lz Rz c).1 ^ a *
            (boxCorner Lx Rx Ly Ry Lz Rz c).2.1 ^ b *
            (boxCorner Lx Rx Ly Ry Lz Rz c).2.2 ^ d ≤ M := fun c ↦
    ⟨Finset.inf'_le (f := fun c : Fin 2 × Fin 2 × Fin 2 ↦
        let p := boxCorner Lx Rx Ly Ry Lz Rz c; γ * p.1 ^ a * p.2.1 ^ b * p.2.2 ^ d)
        (Finset.mem_univ c),
     Finset.le_sup' (f := fun c : Fin 2 × Fin 2 × Fin 2 ↦
        let p := boxCorner Lx Rx Ly Ry Lz Rz c; γ * p.1 ^ a * p.2.1 ^ b * p.2.2 ^ d)
        (Finset.mem_univ c)⟩
  have hxp := pow_between_endpoints hx.1 hx.2 hx0 a
  have hyp := pow_between_endpoints hy.1 hy.2 hy0 b
  have hzp := pow_between_endpoints hz.1 hz.2 hz0 d
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hstep1 : ∀ cy cz : Fin 2,
      let py := if cy = 0 then Ly else Ry
      let pz := if cz = 0 then Lz else Rz
      m ≤ γ * x ^ a * py ^ b * pz ^ d ∧ γ * x ^ a * py ^ b * pz ^ d ≤ M := by
    intro cy cz
    dsimp only
    have hc0 := hcorner (0, cy, cz)
    have hc1 := hcorner (1, cy, cz)
    simp only [boxCorner_def, h10, ↓reduceIte] at hc0 hc1
    have hmul := between_mul_of_endpoints (m := m) (M := M)
      (u := γ * (if cy = 0 then Ly else Ry) ^ b * (if cz = 0 then Lz else Rz) ^ d)
      (by convert hc0.1 using 1; ring) (by convert hc0.2 using 1; ring)
      (by convert hc1.1 using 1; ring) (by convert hc1.2 using 1; ring) hxp.1 hxp.2
    exact ⟨by convert hmul.1 using 1; ring, by convert hmul.2 using 1; ring⟩
  have hstep2 : ∀ cz : Fin 2,
      let pz := if cz = 0 then Lz else Rz
      m ≤ γ * x ^ a * y ^ b * pz ^ d ∧ γ * x ^ a * y ^ b * pz ^ d ≤ M := by
    intro cz
    dsimp only
    have hc0 := hstep1 0 cz
    have hc1 := hstep1 1 cz
    simp only [h10, ↓reduceIte] at hc0 hc1
    have hmul := between_mul_of_endpoints (m := m) (M := M)
      (u := γ * x ^ a * (if cz = 0 then Lz else Rz) ^ d)
      (by convert hc0.1 using 1; ring) (by convert hc0.2 using 1; ring)
      (by convert hc1.1 using 1; ring) (by convert hc1.2 using 1; ring) hyp.1 hyp.2
    exact ⟨by convert hmul.1 using 1; ring, by convert hmul.2 using 1; ring⟩
  have hc0 := hstep2 0
  have hc1 := hstep2 1
  simp only [h10, ↓reduceIte] at hc0 hc1
  exact between_mul_of_endpoints (m := m) (M := M) (u := γ * x ^ a * y ^ b)
    hc0.1 hc0.2 hc1.1 hc1.2 hzp.1 hzp.2

/-- **Box-corner monomial bounds (`sec:cover`, `eqn:threeInequalities`)**: on any closed box
`[Lx, Rx] × [Ly, Ry] × [Lz, Rz]` whose open coordinate intervals avoid `0`, every finite sum
of trivariate monomials is sandwiched between the sums of its cornerwise monomial minima and
maxima. -/
theorem boxMonomialBounds_spec {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (a b d : ι → ℕ)
    {Lx Rx Ly Ry Lz Rz x y z : ℝ}
    (hx : Lx ≤ x ∧ x ≤ Rx) (hy : Ly ≤ y ∧ y ≤ Ry) (hz : Lz ≤ z ∧ z ≤ Rz)
    (hx0 : 0 ≤ Lx ∨ Rx ≤ 0) (hy0 : 0 ≤ Ly ∨ Ry ≤ 0) (hz0 : 0 ≤ Lz ∨ Rz ≤ 0) :
    (∑ t ∈ s, monomBoxMin Lx Rx Ly Ry Lz Rz (γ t) (a t) (b t) (d t)) ≤
        ∑ t ∈ s, γ t * x ^ a t * y ^ b t * z ^ d t ∧
      (∑ t ∈ s, γ t * x ^ a t * y ^ b t * z ^ d t) ≤
        ∑ t ∈ s, monomBoxMax Lx Rx Ly Ry Lz Rz (γ t) (a t) (b t) (d t) :=
  ⟨Finset.sum_le_sum fun _ _ ↦ (monomBox_bounds hx hy hz hx0 hy0 hz0).1,
   Finset.sum_le_sum fun _ _ ↦ (monomBox_bounds hx hy hz hx0 hy0 hz0).2⟩

/-- Strict negativity on a zero-avoiding box from a negative cornerwise upper bound. -/
theorem boxMonomial_neg_of_max_neg {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (a b d : ι → ℕ)
    {Lx Rx Ly Ry Lz Rz x y z : ℝ}
    (hx : Lx ≤ x ∧ x ≤ Rx) (hy : Ly ≤ y ∧ y ≤ Ry) (hz : Lz ≤ z ∧ z ≤ Rz)
    (hx0 : 0 ≤ Lx ∨ Rx ≤ 0) (hy0 : 0 ≤ Ly ∨ Ry ≤ 0) (hz0 : 0 ≤ Lz ∨ Rz ≤ 0)
    (hM : ∑ t ∈ s, monomBoxMax Lx Rx Ly Ry Lz Rz (γ t) (a t) (b t) (d t) < 0) :
    ∑ t ∈ s, γ t * x ^ a t * y ^ b t * z ^ d t < 0 :=
  (boxMonomialBounds_spec s γ a b d hx hy hz hx0 hy0 hz0).2.trans_lt hM

/-- Nonnegativity on a zero-avoiding box from a nonnegative cornerwise lower bound. -/
theorem boxMonomial_nonneg_of_min_nonneg {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (a b d : ι → ℕ)
    {Lx Rx Ly Ry Lz Rz x y z : ℝ}
    (hx : Lx ≤ x ∧ x ≤ Rx) (hy : Ly ≤ y ∧ y ≤ Ry) (hz : Lz ≤ z ∧ z ≤ Rz)
    (hx0 : 0 ≤ Lx ∨ Rx ≤ 0) (hy0 : 0 ≤ Ly ∨ Ry ≤ 0) (hz0 : 0 ≤ Lz ∨ Rz ≤ 0)
    (hm : 0 ≤ ∑ t ∈ s, monomBoxMin Lx Rx Ly Ry Lz Rz (γ t) (a t) (b t) (d t)) :
    0 ≤ ∑ t ∈ s, γ t * x ^ a t * y ^ b t * z ^ d t :=
  hm.trans (boxMonomialBounds_spec s γ a b d hx hy hz hx0 hy0 hz0).1

/-! ### 4. Explicit Certificate Data (`C₁..C₄`, `D₁..D₄`) and Proofs of `(H4)` and `(H5)` -/

/-- Common denominator `2^20` of the self-contained rational certificate matrices `C_ℓ`. -/
@[expose] def certScale : ℤ := 1048576

/-- Scaling factor `S = 2^26` in the PSD decompositions `E_ℓ = S • Chat_ℓ - W_ℓᵀ W_ℓ`. -/
@[expose] def certS : ℤ := 67108864

/-- Positive rational diagonal weight lists `w^ℓ_1, …, w^ℓ_{2ℓ+1}` for `ℓ = 1, …, 4`. -/
@[expose] def certWeightsList : Fin 4 → List ℚ
  | ⟨0, _⟩ => [1 / 3, 1 / 3, 1 / 3]
  | ⟨1, _⟩ => [4 / 5, 1 / 15, 1 / 15, 4 / 15, 1 / 15]
  | ⟨2, _⟩ => [4 / 7, 8 / 21, 8 / 21, 4 / 105, 1 / 105, 8 / 35, 8 / 35]
  | ⟨3, _⟩ => [64 / 9, 8 / 45, 8 / 45, 16 / 45, 4 / 45, 8 / 315, 8 / 315, 64 / 315, 4 / 315]

/-- Positive rational diagonal weights `w^ℓ_i` for `ℓ = 1, …, 4` (`Fin 4`). -/
@[expose] def certWeightsRat (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) : ℚ :=
  (certWeightsList ℓ).getD i.1 0

theorem certWeightsRat_pos (ℓ : Fin 4) (i : Fin (2 * (ℓ.1 + 1) + 1)) :
    0 < certWeightsRat ℓ i := by
  fin_cases ℓ <;> fin_cases i <;> norm_num [certWeightsRat, certWeightsList]

/-- Real diagonal weight matrix `D_ℓ = diag(w^ℓ_1, …, w^ℓ_{2ℓ+1})`. -/
noncomputable def certDMat (ℓ : Fin 4) :
    Matrix (Fin (2 * (ℓ.1 + 1) + 1)) (Fin (2 * (ℓ.1 + 1) + 1)) ℝ :=
  Matrix.diagonal fun i ↦ (certWeightsRat ℓ i : ℝ)

theorem certDMat_def (ℓ : Fin 4) :
    certDMat ℓ = Matrix.diagonal fun i ↦ (certWeightsRat ℓ i : ℝ) := by
  rw [certDMat]

/-- Each diagonal weight matrix `D_ℓ` is positive definite. -/
theorem certDMat_posDef (ℓ : Fin 4) : (certDMat ℓ).PosDef := by
  rw [certDMat_def, Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast certWeightsRat_pos ℓ i

/-- Self-contained integer certificate matrices `Chat_ℓ = 2^20 C_ℓ` for `ℓ = 1, …, 4`. -/
@[expose] def certCHatList : Fin 4 → List (List ℤ)
  | ⟨0, _⟩ =>
    [[3388, 0, 0],
     [0, 787, 0],
     [0, 0, 774472]]
  | ⟨1, _⟩ =>
    [[1260542, 0, 0, 324439, 0],
     [0, 382, 0, 0, 0],
     [0, 0, 199, 0, 0],
     [324439, 0, 0, 84079, 0],
     [0, 0, 0, 0, 434]]
  | ⟨2, _⟩ =>
    [[264178, 0, 0, 84353, 0, 0, 0],
     [0, 324, 0, 0, 0, -142, 0],
     [0, 0, 209, 0, 0, 0, -141],
     [84353, 0, 0, 27024, 0, 0, 0],
     [0, 0, 0, 0, 34, 0, 0],
     [0, -142, 0, 0, 0, 359, 0],
     [0, 0, -141, 0, 0, 0, 374]]
  | ⟨3, _⟩ =>
    [[286506, 0, 0, 189774, 0, 0, 0, 44139, 0],
     [0, 140, 0, 0, 0, 116, 0, 0, 0],
     [0, 0, 20, 0, 0, 0, -5, 0, 0],
     [189774, 0, 0, 125960, 0, 0, 0, 29431, 0],
     [0, 0, 0, 0, 29, 0, 0, 0, -6],
     [0, 116, 0, 0, 0, 132, 0, 0, 0],
     [0, 0, -5, 0, 0, 0, 30, 0, 0],
     [44139, 0, 0, 29431, 0, 0, 0, 7184, 0],
     [0, 0, 0, 0, -6, 0, 0, 0, 26]]

/-- Self-contained integer factor matrices `W_ℓ` certifying `C_ℓ ⪰ 0` via `prop:psd`. -/
@[expose] def certWList : Fin 4 → List (List ℤ)
  | ⟨0, _⟩ =>
    [[0, 162503, 0],
     [448283, 0, 0],
     [0, 0, 7207463]]
  | ⟨1, _⟩ =>
    [[0, 0, 81715, 0, 0],
     [0, -137689, 0, 0, 0],
     [0, 0, 0, 0, 149826],
     [-42824, 0, 0, 166312, 0],
     [-9197012, 0, 0, -2368145, 0]]
  | ⟨2, _⟩ =>
    [[0, 0, 0, 0, 33776, 0, 0],
     [-20013, 0, 0, 62658, 0, 0, 0],
     [0, 0, -74916, 0, 0, 0, -42964],
     [0, 82657, 0, 0, 0, 73096, 0],
     [0, 0, -85279, 0, 0, 0, 148701],
     [0, 117346, 0, 0, 0, -132696, 0],
     [-4210362, 0, 0, -1344799, 0, 0, 0]]
  | ⟨3, _⟩ =>
    [[0, 0, -22660, 0, 0, 0, -9386, 0, 0],
     [0, 18849, 0, 0, 0, -19510, 0, 0, 0],
     [0, 0, 0, 0, 17718, 0, 0, 0, 22692],
     [0, 0, 15069, 0, 0, 0, -36381, 0, 0],
     [0, 0, 0, 0, 32104, 0, 0, 0, -25066],
     [-32767, 0, 0, 58225, 0, 0, 0, -37720, 0],
     [0, 91860, 0, 0, 0, 88747, 0, 0, 0],
     [-61937, 0, 0, 59492, 0, 0, 0, 145636, 0],
     [4384242, 0, 0, 2906114, 0, 0, 0, 677404, 0]]

/-- Real certificate matrices `C_ℓ = (1 / 2^20) Chat_ℓ` for `ℓ = 1, …, 4`. -/
noncomputable def certCMat (ℓ : Fin 4) :
    Matrix (Fin (2 * (ℓ.1 + 1) + 1)) (Fin (2 * (ℓ.1 + 1) + 1)) ℝ :=
  Matrix.of fun i j ↦ (intMatGet (certCHatList ℓ) i.1 j.1 : ℝ) / (certScale : ℝ)

theorem certCMat_def (ℓ : Fin 4) :
    certCMat ℓ =
      Matrix.of fun i j ↦ (intMatGet (certCHatList ℓ) i.1 j.1 : ℝ) / (certScale : ℝ) := by
  rw [certCMat]

private lemma certCMat_psdCheck (ℓ : Fin 4) :
    intMatPsdCheck (2 * (ℓ.1 + 1) + 1) certS (certCHatList ℓ) (certWList ℓ) = true := by
  fin_cases ℓ <;> decide

/-- Hypothesis `(H4)`: every certificate matrix `C_ℓ` (`ℓ = 1, …, 4`) is positive semidefinite. -/
theorem certCMat_posSemidef (ℓ : Fin 4) : (certCMat ℓ).PosSemidef := by
  rw [certCMat_def]
  exact posSemidef_of_intMatPsdCheck (certCMat_psdCheck ℓ) (by norm_num [certScale])

/-- Every certificate matrix `C_ℓ` (`ℓ = 1, …, 4`) is symmetric. -/
theorem certCMat_isSymm (ℓ : Fin 4) : (certCMat ℓ).IsSymm := by
  rw [certCMat_def]
  exact isSymm_of_intMatPsdCheck (certCMat_psdCheck ℓ) (by norm_num [certScale])

/-- Exact rational trace sum `∑_{ℓ=1}^4 tr(D_ℓ⁻¹ C_ℓ)`. -/
@[expose] def certTraceSumRat : ℚ :=
  ∑ ℓ : Fin 4, ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
    ((intMatGet (certCHatList ℓ) i.1 i.1 : ℚ) / (certScale : ℚ)) / certWeightsRat ℓ i

theorem certTraceSumRat_eq : certTraceSumRat = 187570269 / 33554432 := by
  simp only [certTraceSumRat, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    certWeightsRat, certWeightsList, certCHatList, certScale, intMatGet,
    List.getD_cons_zero, List.getD_cons_succ]
  norm_num

/-- Exact value of the real trace sum `∑_{ℓ=1}^4 ∑_i (C_ℓ)_{ii} / w^ℓ_i`. -/
theorem certTraceSum_eq :
    (∑ ℓ : Fin 4, ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
      certCMat ℓ i i / (certWeightsRat ℓ i : ℝ)) = 187570269 / 33554432 := by
  have hcast : (certTraceSumRat : ℝ) = (187570269 / 33554432 : ℚ) := by
    rw [certTraceSumRat_eq]
  rw [certTraceSumRat] at hcast
  push_cast at hcast
  simpa only [certCMat_def, Matrix.of_apply] using hcast

/-- Hypothesis `(H5)`: the trace sum satisfies `∑_{ℓ=1}^4 tr(D_ℓ⁻¹ C_ℓ) ≤ 23017 / 4096`. -/
theorem certTraceSum_le :
    (∑ ℓ : Fin 4, ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
      certCMat ℓ i i / (certWeightsRat ℓ i : ℝ)) ≤ 23017 / 4096 := by
  rw [certTraceSum_eq]
  norm_num

end Papers.arxiv_2607_24691
